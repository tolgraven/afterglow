"""Render the recorded gradient stop values without simulating a device display."""
import json
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

root = Path(__file__).parent
records = json.loads((root / "archive.json").read_text())["stages"]
font_dir = Path("/usr/share/fonts/truetype/dejavu")
body = ImageFont.truetype(str(font_dir / "DejaVuSans.ttf"), 18)
small = ImageFont.truetype(str(font_dir / "DejaVuSans.ttf"), 16)
title = ImageFont.truetype(str(font_dir / "DejaVuSans-Bold.ttf"), 26)
labels = [("two-pads", "Two pads held"), ("first-finger", "First finger moves"),
          ("second-finger", "Second finger moves"), ("commit", "Encoder released")]

def srgb(x):
    return round(255 * (12.92 * x if x <= .0031308 else 1.055 * x ** (1 / 2.4) - .055))

def swatch(draw, box, stops):
    if not stops:
        draw.text((box[0], box[1] + 8), "Closed", fill="#9ea8b1", font=small)
        return
    a, b = stops[0]["color"], stops[-1]["color"]
    left, top, right, bottom = box
    for x in range(left, right + 1):
        fraction = (x - left) / (right - left)
        rgb = tuple(srgb(v * (1 - fraction) + w * fraction) for v, w in zip(a, b))
        draw.line((x, top, x, bottom), fill=rgb)

def figure(count):
    im = Image.new("RGB", (880, 368), "#12191e")
    d = ImageDraw.Draw(im)
    d.text((25, 16), "Two-finger gradient edit", font=title, fill="#ffffff")
    d.text((25, 54), "Virtual MIDI replay from the archived Push 3 editor", font=small, fill="#a5b2bb")
    for x, label in [(25, "Input"), (262, "Pad editor draft"), (573, "Stored cue value")]:
        d.text((x, 95), label, font=body, fill="#c6dedb")
    for i, (key, label) in enumerate(labels[:count]):
        y = 131 + i * 55
        d.text((25, y + 6), label, font=body, fill="#ffffff")
        for x, field in [(262, "draft"), (573, "stored")]:
            swatch(d, (x, y, x + 278, y + 33), records[key][field])
    return im

frames = [figure(i) for i in range(1, 5)]
frames[-1].save(root / "gradient.png")
frames[0].save(root / "gradient.gif", save_all=True, append_images=frames[1:],
               duration=[800, 900, 900, 2000], loop=0, disposal=2)
