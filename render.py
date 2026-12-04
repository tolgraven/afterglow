"""Render reference/candidate wire captures as PNG and GIF from EDN replay logs."""

import re
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont

ROOT = Path(__file__).resolve().parent
FONTS = Path("/usr/share/fonts/truetype/dejavu")
BG = "#111923"
PANEL = "#1A2632"
LINE = "#334654"
TEXT = "#F3F6F7"
MUTED = "#B0C0CD"
AMBER = "#FFBE81"
GREEN = "#93E2C0"


def font(size, face="DejaVuSans"):
    return ImageFont.truetype(str(FONTS / f"{face}.ttf"), size)


def capture(log, case_name, fixture):
    label = re.compile(r":case " + re.escape(case_name) + r"(?=[,}])")
    case = next(line for line in log.splitlines() if label.search(line))
    return [
        re.search(r":" + phase + r" \{[^}]*:" + fixture + r" \[([0-9 ]+)\]", case)
        .group(1)
        .split()
        for phase in ("before", "after")
    ]


def comparison(reference, candidate, highlight):
    canvas = Image.new("RGB", (1130, 642), BG)
    draw = ImageDraw.Draw(canvas)
    draw.text((36, 26), "Fine control through indexed outputs", fill=TEXT, font=font(37))
    draw.text((38, 82), "One Shift detent recorded by the Tolglow show output sink", fill=MUTED, font=font(20))

    reference_rev = re.search(r"^Afterglow ([0-9a-f]+)", reference, re.MULTILINE).group(1)[:10]
    candidate_rev = re.search(r"^Afterglow ([0-9a-f]+)", candidate, re.MULTILINE).group(1)[:10]
    for x, heading, revision, color in [
        (36, "Reference", reference_rev, AMBER),
        (574, "Candidate", candidate_rev, GREEN),
    ]:
        draw.text((x + 20, 133), heading, fill=color, font=font(24, "DejaVuSans-Bold"))
        draw.text((x + 20, 166), revision, fill=MUTED, font=font(17, "DejaVuSansMono"))

    samples = [
        ("Haze · indexed fog", "8-bit", ":ship-indexed", "hazer-1"),
        ("Haze · named fog", "8-bit", ":ship-named", "hazer-1"),
        ("Mixed rig · indexed dimmer", "16-bit, coarse / fine", ":mixed-indexed", "fine"),
    ]
    for row, (title, width, case_name, fixture) in enumerate(samples):
        y = 203 + row * 136
        for x, log, accent in [(36, reference, AMBER), (574, candidate, GREEN)]:
            before, after = capture(log, case_name, fixture)
            draw.rounded_rectangle((x, y, x + 520, y + 125), radius=12, fill=PANEL, outline=LINE, width=2)
            draw.text((x + 20, y + 13), title, fill=TEXT, font=font(19, "DejaVuSans-Bold"))
            draw.text((x + 495, y + 16), width, anchor="ra", fill=MUTED, font=font(14))
            draw.text((x + 20, y + 47), "BEFORE", fill=MUTED, font=font(13, "DejaVuSans-Bold"))
            draw.text((x + 287, y + 47), "AFTER", fill=MUTED, font=font(13, "DejaVuSans-Bold"))
            draw.text((x + 229, y + 81), "→", fill=MUTED, font=font(22))
            for phase, values, start in (("before", before, 20), ("after", after, 287)):
                selected = phase == highlight or (highlight is None and phase == "after")
                for column, value in enumerate(values):
                    left = x + start + 75 * column
                    draw.rounded_rectangle(
                        (left, y + 69, left + 64, y + 109), radius=7,
                        fill=accent if selected else BG,
                        outline=accent if selected else LINE, width=2,
                    )
                    draw.text(
                        (left + 32, y + 89), value, anchor="mm",
                        fill=BG if selected else TEXT, font=font(23, "DejaVuSansMono-Bold"),
                    )
    return canvas


def main():
    reference = (ROOT / "reference.log").read_text()
    candidate = (ROOT / "candidate.log").read_text()
    comparison(reference, candidate, None).save(ROOT / "detent.png", optimize=True)
    before = comparison(reference, candidate, "before")
    after = comparison(reference, candidate, "after")
    before.save(ROOT / "detent.gif", save_all=True, append_images=[after], duration=[1350, 1850], loop=0)


if __name__ == "__main__":
    main()
