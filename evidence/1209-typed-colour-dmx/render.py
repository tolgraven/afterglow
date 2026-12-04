"""Render the checked-in Afterglow frame captures as a PNG and a short GIF."""

import json
from fractions import Fraction
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont, PngImagePlugin


HERE = Path(__file__).resolve().parent
CAPTURE_MODES = ("rich", "compact")
OPACITY_CASES = (
    ("member-opacity", "Member"),
    ("lower-batch", "Lower batch"),
    ("lower-assignment", "Lower assignment"),
    ("positive-underflow", "Lower backdrop"),
)
HDR_CASE = "hdr-scalar-overflow"
BEFORE = "b9e79ca3d5631f72adf602e5de284e0b4c51eb11"
AFTER = "cfa786f2dd8a298cce1c2460106b6e24dfb733ee"

BACKGROUND = "#111721"
PANEL = "#19212e"
FOCUSED = "#223347"
BORDER = "#344154"
TEXT = "#f5f8fc"
MUTED = "#b2c0d4"
AMBER = "#ffd294"
MINT = "#aee6ce"
FOCUS = "#9cbdf0"


def load_capture(name, revision):
    path = HERE / f"{name}.json"
    capture = json.loads(path.read_text())
    if capture["revision"] != revision:
        raise ValueError(f"Unexpected revision in {path.name}")
    if (
        capture["dmx-channels"] != ["red", "green", "blue", "dimmer"]
        or Fraction(capture["almost-one"]) != 1 - Fraction(1, 10**24)
        or capture["positive-underflow"] != "1E-400M"
    ):
        raise ValueError(f"Unexpected fixture or opacity inputs in {path.name}")
    rows = {(row["case"], row["mode"]): row for row in capture["rows"]}
    expected = {
        (case, mode)
        for case in (*[key for key, _ in OPACITY_CASES], HDR_CASE)
        for mode in CAPTURE_MODES
    }
    if rows.keys() != expected or len(capture["rows"]) != len(expected):
        raise ValueError(f"Missing or duplicate reproduction rows in {path.name}")
    return rows


def comparison(before, after, case, mode):
    old = before[case, mode]
    fixed = after[case, mode]
    if old["general"] != fixed["general"] or fixed["typed-enabled"] != fixed["general"]:
        raise ValueError(f"Reference or candidate parity changed in {case}/{mode}")
    return old["typed-enabled"], fixed["typed-enabled"], fixed["general"]


def read_evidence():
    before = load_capture("baseline", BEFORE)
    after = load_capture("candidate", AFTER)
    opacity_rows = []
    for case, label in OPACITY_CASES:
        rich = [row["dmx"][0] for row in comparison(before, after, case, "rich")]
        compact = [row["dmx"][0] for row in comparison(before, after, case, "compact")]
        if rich != compact:
            raise ValueError(f"Red bytes differ between output modes for {case}")
        opacity_rows.append((label, rich))
    hdr_before, *hdr_faults = comparison(before, after, HDR_CASE, "compact")
    rich_before, rich_after, _ = comparison(before, after, HDR_CASE, "rich")
    if rich_before != rich_after:
        raise ValueError("Rich HDR fault attribution changed")
    hdr_labels = [(str(hdr_before["dmx"][3]), "Dimmer byte")]
    hdr_labels.extend((row["error"], row["effect-source"]) for row in hdr_faults)
    return opacity_rows, hdr_labels


class Figure:
    def __init__(self):
        self.image = Image.new("RGB", (768, 646), BACKGROUND)
        self.draw = ImageDraw.Draw(self.image)

    def text(self, x, y, value, size, fill=TEXT, *, bold=False, anchor="lm"):
        family = "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"
        font = ImageFont.truetype(family, size)
        self.draw.text((x, y), str(value), font=font, fill=fill, anchor=anchor)

    def panel(self, top, bottom, focus):
        self.draw.rounded_rectangle(
            (32, top, 736, bottom),
            radius=12,
            fill=FOCUSED if focus else PANEL,
            outline=FOCUS if focus else BORDER,
            width=2 if focus else 1,
        )

    def rule(self, y):
        self.draw.line((52, y, 716, y), fill=BORDER)


def render(opacity_rows, hdr_labels, focus=None):
    fig = Figure()
    fig.text(32, 49, "Typed colour DMX parity", 40, bold=True)
    fig.text(34, 89, "Hardware-free frame capture  ·  Tolglow #1209", 21, MUTED)

    x_values = (412, 539, 668)
    fig.text(476, 127, "Typed layers enabled", 16, MUTED, anchor="mm")
    fig.draw.line((367, 140, 590, 140), fill=BORDER)
    fig.text(53, 157, "Red DMX byte", 17, MUTED, bold=True)
    for x, label in zip(x_values, ("Before fix", "After fix", "General path")):
        fig.text(x, 157, label, 17, bold=True, anchor="mm")

    fig.panel(181, 355, focus == "near-one")
    fig.text(53, 207, "Near-one opacity", 21, bold=True)
    fig.text(300, 207, "1 − 10⁻²⁴", 19, MUTED)
    fig.rule(228)

    fig.panel(367, 454, focus == "underflow")
    fig.text(53, 392, "Positive underflow", 21, bold=True)
    fig.text(300, 392, "1 × 10⁻⁴⁰⁰", 19, MUTED)
    fig.rule(413)

    for y, (label, values) in zip((251, 293, 334, 435), opacity_rows):
        fig.text(53, y, label, 20)
        for x, value, color in zip(x_values, values, (AMBER, MINT, TEXT)):
            fig.text(x, y, value, 28, color, bold=True, anchor="mm")

    fig.panel(467, 577, focus == "hdr")
    fig.text(53, 493, "Compact HDR overflow", 21, bold=True)
    fig.rule(513)
    fig.text(53, 545, "Dimmer outcome", 20)
    for x, (outcome, detail), color in zip(x_values, hdr_labels, (AMBER, MINT, TEXT)):
        fig.text(x, 537, outcome, 15, color, bold=True, anchor="mm")
        fig.text(x, 559, detail, 16, MUTED, anchor="mm")

    fig.text(34, 601, "Same red bytes in rich and compact output for each route.", 17, MUTED)
    fig.text(34, 624, f"Afterglow {BEFORE[:8]} → {AFTER[:8]}  ·  DMX universe 1", 17, MUTED)
    return fig.image


def main():
    evidence = read_evidence()
    cover = render(*evidence)
    description = PngImagePlugin.PngInfo()
    description.add_text(
        "Description",
        "Captured DMX and overflow outcomes for Tolglow #1209. "
        "Full data and accessible text are in the sibling capture files and README.",
    )
    cover.save(HERE / "dmx-parity.png", pnginfo=description, optimize=True)
    frames = [cover, *(render(*evidence, focus) for focus in ("near-one", "underflow", "hdr"))]
    frames = [frame.quantize(colors=96) for frame in frames]
    frames[0].save(
        HERE / "dmx-parity.gif",
        save_all=True,
        append_images=frames[1:],
        duration=[1400, 1800, 1800, 2200],
        loop=0,
        disposal=1,
        optimize=True,
    )


if __name__ == "__main__":
    main()
