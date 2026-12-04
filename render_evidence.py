"""Draw review assets from the installed Afterglow replay's timing and ArtDMX receipts."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import math
from pathlib import Path
import re

from PIL import Image, ImageColor, ImageDraw, ImageFont


BACKGROUND = "#111c25"
PANEL = "#192832"
FOREGROUND = "#f2f7f8"
SECONDARY = "#a8bbc8"
GRID = "#344653"
BASELINE = "#a5bdde"
TYPED = "#69e3cb"
BUDGET = "#ffd08c"
WIDTH = 960
FRAME_COUNT = 40
UNIVERSES = (1, 2, 9)
HEADER_BYTES = 18
PACKET_BYTES = HEADER_BYTES + 512
FIXTURE_COLS, FIXTURE_ROWS = 32, 6
CASES = (
    ("wash", "Wash alone"),
    ("keyhole-translucent", "Wash + keyhole at 60%"),
    ("keyhole", "Wash + keyhole at 100%"),
)


@lru_cache
def font(size, bold=False):
    face = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
    return ImageFont.truetype(face, size)


def label(draw, xy, content, size=20, *, color=FOREGROUND, bold=False, anchor="lt"):
    draw.text(xy, content, font=font(size, bold), fill=color, anchor=anchor)


def decode_capture(path, expected_digest):
    source = path.read_bytes()
    if sha256(source).hexdigest() != expected_digest:
        raise ValueError(f"Capture hash differs for {path.name}")
    frame_size = PACKET_BYTES * len(UNIVERSES)
    if len(source) != FRAME_COUNT * frame_size:
        raise ValueError(f"Unexpected capture size for {path.name}: {len(source)}")

    frames = []
    for start in range(0, len(source), frame_size):
        packets = {}
        for index, universe in enumerate(UNIVERSES):
            offset = start + index * PACKET_BYTES
            packet = source[offset:offset + PACKET_BYTES]
            signature = packet[:10]
            port_address = int.from_bytes(packet[14:16], "little")
            payload_length = int.from_bytes(packet[16:18], "big")
            if (signature, port_address, payload_length) != (b"Art-Net\0\x00\x50", universe - 1, 512):
                raise ValueError(f"Invalid ArtDMX header at byte {offset} in {path.name}")
            packets[universe] = packet[HEADER_BYTES:]
        rgb_bytes = packets[1][:510] + packets[2][:66]
        rgb = list(zip(rgb_bytes[::3], rgb_bytes[1::3], rgb_bytes[2::3], strict=True))
        frames.append((rgb, packets[9][0]))
    return frames


def capture_frame(captures, index, commit, animated=False):
    image = Image.new("RGB", (WIDTH, 645), BACKGROUND)
    draw = ImageDraw.Draw(image)
    label(draw, (34, 29), "The moving keyhole in captured RGB", 37, bold=True)
    label(draw, (35, 79), "192 RGB fixtures · ArtDMX slots mapped to their fixture positions", 22, color=SECONDARY)

    first_y = 159
    cell_width, cell_height = 27, 15
    for lane, (case, name) in enumerate(CASES):
        top = first_y + lane * 139
        label(draw, (47, top - 32), name, 23, bold=True)
        values, white = captures[case][index]
        draw.rectangle((44, top - 3, 914, top + 92), fill=PANEL, outline=GRID)
        for fixture, color in enumerate(values):
            row, column = divmod(fixture, FIXTURE_COLS)
            x = 47 + column * cell_width
            y = top + (FIXTURE_ROWS - 1 - row) * cell_height
            draw.rectangle((x, y, x + cell_width - 2, y + cell_height - 2), fill=color)
        if white != 102:
            raise ValueError(f"Unexpected white-only capture for {case} frame {index + 1}: {white}")

    y = 554
    label(draw, (47, y), f"Frame {index + 1:02d} / {FRAME_COUNT}  ·  {(index + 1) * 25:>4d} ms logical time", 19, bold=True)
    label(draw, (913, y), "White-only fixture · DMX 102/255", 19, color=SECONDARY, anchor="rt")
    draw.line((47, 585, 913, 585), fill=GRID)
    playback = "4× slower · GIF palette reduced" if animated else "Exact 8-bit RGB from the captured slots"
    label(draw, (47, 601), f"Afterglow {commit[:8]}  ·  {playback}", 18, color=SECONDARY)
    if animated:
        progress_end = 47 + round(866 * (index + 1) / FRAME_COUNT)
        draw.line((47, 585, progress_end, 585), fill=TYPED, width=3)
    return image


def gif_frame(captures, index, commit):
    # Each fixture contributes equally to the palette, regardless of panel and text area.
    swatches = Image.new("RGB", (FIXTURE_COLS * FIXTURE_ROWS, len(CASES)))
    swatches.putdata([color for case, _ in CASES for color in captures[case][index][0]])
    ui = [ImageColor.getrgb(ink) for ink in (BACKGROUND, PANEL, FOREGROUND, SECONDARY, GRID, TYPED)]
    for ink in (ui[2], ui[3]):
        for strength in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9):
            ui.append(tuple(round(a + (b - a) * strength) for a, b in zip(ui[0], ink, strict=True)))
    color_entries = swatches.quantize(256 - len(ui), method=Image.Quantize.MAXCOVERAGE).getpalette()
    palette = Image.new("P", (1, 1))
    palette.putpalette([channel for rgb in ui for channel in rgb] + color_entries)
    return capture_frame(captures, index, commit, animated=True).quantize(palette=palette, dither=Image.Dither.NONE)


def percentile(samples, fraction):
    return samples[math.ceil(len(samples) * fraction) - 1]


def parse_receipt(path, commit):
    rows = path.read_text().splitlines()
    environment = next((row for row in rows if row.startswith("{") and ":kind :environment" in row), "")
    if ':variant :candidate' not in environment or f':afterglow "{commit}"' not in environment:
        raise ValueError("Timing receipt and candidate commit differ")

    def field(row, key, pattern):
        match = re.search(rf"(?:[{{, ]):{key} ({pattern})", row)
        if not match:
            raise ValueError(f"Missing {key} in a timing row")
        return match[1]

    timing, digests = [], {}
    for row in rows:
        if row.startswith("{") and ":kind :timing" in row:
            samples = [int(ns) for ns in field(row, "samples-ns", r"\[[0-9 ]+\]")[1:-1].split()]
            if sum(sample <= 25_000_000 for sample in samples) != int(field(row, "within-25ms", r"\d+")):
                raise ValueError("Budget counts disagree with samples")
            timing.append({
                "cue": field(row, "case", r":([\w-]+)")[1:],
                "route": field(row, "mode", r":([\w-]+)")[1:],
                "pass": int(field(row, "pass", r"[1-4]")),
                "samples_ns": samples,
            })
        if row.startswith("{") and ":kind :candidate" in row and ":matches-pinned-baseline true" in row:
            case = field(row, "case", r":([\w-]+)")[1:]
            digests[case] = field(row, "artdmx-sha256", r'"[a-f0-9]{64}"')[1:-1]
    return timing, digests


def draw_timing(timing, commit):
    image = Image.new("RGB", (WIDTH, 654), BACKGROUND)
    canvas = ImageDraw.Draw(image)
    label(canvas, (34, 29), "Whole-tick latency for the rich keyhole", 36, bold=True)
    label(canvas, (35, 81), "192 RGB fixtures + 1 white fixture · elapsed show/tick! with a capture sink", 20, color=SECONDARY)

    groups = defaultdict(dict)
    for row in timing:
        group = groups[row["cue"], row["route"]]
        if row["pass"] in group:
            raise ValueError("Repeated timing pass")
        samples = row["samples_ns"]
        if len(samples) != FRAME_COUNT or any(sample <= 0 for sample in samples):
            raise ValueError("Expected forty positive tick samples in each pass")
        group[row["pass"]] = samples
    expected_groups = {(case, route) for case, _ in CASES[1:] for route in ("general", "typed")}
    if set(groups) != expected_groups or any(len(passes) != 2 for passes in groups.values()):
        raise ValueError(f"Expected measured trials for {expected_groups}, got {set(groups)}")

    x_start, x_end = 172, 724
    max_ms = max(max(samples) for passes in groups.values() for samples in passes.values()) / 1_000_000
    step = next(step for step in (10, 20, 50, 100, 200, 500, 1000) if max_ms <= 8 * step)
    end_ms = max(40, math.ceil(max_ms / step) * step)

    def plot_x(milliseconds):
        return x_start + (milliseconds / end_ms) * (x_end - x_start)

    axis_top, axis_bottom = 157, 523
    for tick in range(0, end_ms + 1, step):
        x = plot_x(tick)
        canvas.line((x, axis_top, x, axis_bottom), fill=GRID)
        label(canvas, (x, axis_bottom + 12), str(tick), 17, color=SECONDARY, anchor="mt")
    label(canvas, ((x_start + x_end) / 2, 563), "Elapsed milliseconds", 19, color=SECONDARY, anchor="mt")

    x_budget = plot_x(25)
    for y in range(axis_top - 2, axis_bottom, 10):
        canvas.line((x_budget, y, x_budget, y + 5), fill=BUDGET, width=2)
    label(canvas, (x_budget, 128), "25 ms at 40 Hz", 18, color=BUDGET, bold=True, anchor="mt")
    label(canvas, (924, 129), "Within budget", 18, color=SECONDARY, bold=True, anchor="rt")

    groups_y = (("keyhole", "100% keyhole", 159), ("keyhole-translucent", "60% keyhole", 343))
    for group_index, (case, name, top) in enumerate(groups_y):
        if group_index:
            canvas.line((35, top - 15, 925, top - 15), fill=GRID)
        # Give the row-group title a short interrupt in the grid, without covering data.
        canvas.rectangle((28, top, 188, top + 30), fill=BACKGROUND)
        label(canvas, (35, top + 3), name, 21, bold=True)
        for index, (route, color, caption) in enumerate((("general", BASELINE, "General"), ("typed", TYPED, "Typed"))):
            center = top + 64 + index * 60
            passes = groups[case, route]
            times = sorted(sample for trial in passes.values() for sample in trial)
            samples = [sample / 1_000_000 for sample in times]
            label(canvas, (36, center), caption, 22, color=color, bold=True, anchor="lm")
            offsets = (0, -4, 4, -7, 7)
            for pass_index, trial in enumerate(sorted(passes)):
                counts = defaultdict(int)
                for time in sorted(passes[trial]):
                    x = plot_x(time / 1_000_000)
                    bucket = round(x / 4)
                    y = center - 11 + pass_index * 22 + offsets[counts[bucket] % len(offsets)]
                    counts[bucket] += 1
                    canvas.ellipse((x - 2, y - 2, x + 2, y + 2), fill=color)
            median = percentile(samples, 0.5)
            median_x = plot_x(median)
            canvas.line((median_x, center - 25, median_x, center + 25), fill=BACKGROUND, width=7)
            canvas.line((median_x, center - 25, median_x, center + 25), fill=FOREGROUND, width=2)
            in_budget = sum(sample <= 25_000_000 for sample in times)
            label(canvas, (924, center - 16), f"{in_budget}/{len(times)}", 23, color=color, bold=True, anchor="rt")
            label(canvas, (924, center + 10), f"p50 {median:.1f} · p95 {percentile(samples, 0.95):.1f} ms", 15, color=SECONDARY, anchor="rt")

    canvas.line((35, 598, 925, 598), fill=GRID)
    label(canvas, (35, 613), "Each row shows two 40-tick passes · White marks show pooled medians", 17, color=SECONDARY)
    label(canvas, (925, 614), f"Afterglow {commit[:8]}", 18, color=SECONDARY, anchor="rt")
    return image


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--capture-dir", type=Path, required=True)
    parser.add_argument("--candidate-edn", type=Path, required=True)
    parser.add_argument("--candidate", required=True, help="Installed Afterglow commit")
    parser.add_argument("--wash-sha256", required=True, help="Hash of the wash-only control capture")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    timings, digests = parse_receipt(args.candidate_edn, args.candidate)
    digests["wash"] = args.wash_sha256
    captures = {case: decode_capture(args.capture_dir / f"{case}.artdmx", digests[case]) for case, _ in CASES}
    if any(len({tuple(values) for values, _ in capture}) < 2 for capture in captures.values()):
        raise ValueError("Every capture case must contain moving RGB frames")
    for case, _ in CASES[1:]:
        if any(captured == wash for captured, wash in zip(captures[case], captures["wash"], strict=True)):
            raise ValueError(f"Expected {case} to change the wash in every frame")
    capture_frame(captures, 19, args.candidate).save(args.output / "fixture-capture.png", optimize=True)
    gif = [gif_frame(captures, index, args.candidate) for index in range(FRAME_COUNT)]
    gif[0].save(args.output / "fixture-capture.gif", save_all=True, append_images=gif[1:], duration=100, loop=0, optimize=True)
    draw_timing(timings, args.candidate).save(args.output / "whole-tick-timing.png", optimize=True)


if __name__ == "__main__":
    main()
