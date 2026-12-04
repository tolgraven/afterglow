"""Draw a comparison from the two captured TSVs."""

import csv
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

directory = Path(__file__).parent


def captured(filename):
    with (directory / filename).open(newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def font(size, bold=False):
    suffix = "-Bold" if bold else ""
    return ImageFont.truetype(f"DejaVuSans{suffix}.ttf", size)


def text(draw, xy, value, size=22, color="#e6edf3", bold=False):
    draw.text(xy, value, font=font(size, bold), fill=color)


def panel(draw, x, y, width, row):
    draw.rounded_rectangle((x, y, x + width, y + 112), 12, fill="#171f2a", outline="#303c4b")
    title = row["rendered_title"] or "Live parameters"
    tint = "#8be0ad" if row["presented"] == "true" else "#e6edf3"
    text(draw, (x + 18, y + 12), title, 22, tint, True)
    acknowledgement = "Overlay acknowledged" if row["presented"] == "true" else "No overlay receipt"
    text(draw, (x + 18, y + 45), f"{acknowledgement}   ·   Level {row['level']}", 18, "#acbdce")
    text(draw, (x + 18, y + 76), f"Host button calls {row['host_calls']}   ·   Parameter writes {row['parameter_writes']}", 18, "#acbdce")


def comparison(before, after, step):
    image = Image.new("RGB", (1040, 650), "#0e141e")
    draw = ImageDraw.Draw(image)
    text(draw, (32, 24), "Held encoder pad overlay", 34, bold=True)
    text(draw, (32, 73), "Virtual MIDI and display capture", 18, "#acbdce")
    text(draw, (32, 105), step, 24, "#95bef6", True)
    text(draw, (32, 149), "Baseline", 18, bold=True)
    text(draw, (532, 149), "Host hook", 18, bold=True)
    labels = ["Push 2", "Push 3 · Poly Aftertouch", "Push 3 · Mono Aftertouch"]
    earlier = [row for row in before if row["step"] == step]
    later = [row for row in after if row["step"] == step]
    for index, (label, old, new) in enumerate(zip(labels, earlier, later, strict=True)):
        y = 181 + 151 * index
        text(draw, (32, y), label, 18, bold=True)
        panel(draw, 32, y + 26, 476, old)
        panel(draw, 532, y + 26, 476, new)
    return image


before = captured("before.tsv")
after = captured("after.tsv")
steps = list(dict.fromkeys(row["step"] for row in after))
comparison(before, after, "Acknowledge feedback").save(directory / "comparison.png", optimize=True)
frames = [comparison(before, after, step) for step in steps]
frames[0].save(directory / "capture.gif", save_all=True, append_images=frames[1:],
               duration=[1500, 1500, 1800, 1800, 2400, 1600], loop=0, optimize=True)
