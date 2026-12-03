#!/usr/bin/env python3
"""Project complete frames already compared by frame-capture.clj."""
import io
import math
import runpy
import struct
import subprocess
from pathlib import Path

from PIL import Image, ImageDraw

root = Path(__file__).resolve().parent
layout = runpy.run_path(str(root / 'render-replay.py'))
draw_panel = layout['draw_panel']
colors = layout['COLORS']
fonts = layout['FONTS']
phases = layout['STAGE_PHASES']
pixels, movers, universes = 20000, 64, 158
packet_bytes = 530
wire_frame_bytes = 4 + universes * (4 + packet_bytes)


def position(i):
    strand = i % 24
    time = 0.015 * (i // 24)
    azimuth = time + strand * (math.pi / 12)
    radius = 7 + 2 * math.sin(2 * time + strand)
    return radius * math.cos(azimuth), 4 + 3 * math.sin(0.7 * time + strand), radius * math.sin(azimuth)


def mover_position(i):
    azimuth = 2 * math.pi * (i / movers)
    return 8 * math.cos(azimuth), 5 + math.sin(3 * azimuth), 8 * math.sin(azimuth)


def payload_from_wire(raw):
    with io.BytesIO(raw) as wire:
        assert struct.unpack('>I', wire.read(4))[0] == universes
        payloads = []
        for u in range(universes):
            assert struct.unpack('>I', wire.read(4))[0] == packet_bytes
            packet = wire.read(packet_bytes)
            assert packet[:10] == b'Art-Net\0\0P'
            assert int.from_bytes(packet[14:16], 'little') == u
            payloads.append(packet[18:])
        return b''.join(payloads)


def draw_frame(i, payload, count, positions):
    image = Image.new('RGB', (1280, 720), colors['canvas'])
    draw = ImageDraw.Draw(image)
    draw.text((39, 28), 'Opaque fixture coverage replay', fill=colors['heading'], font=fonts['title'])
    draw.text((40, 84), '20,000 RGBW pixels  /  64 moving heads  /  158 ArtDMX universes',
              fill=colors['body'], font=fonts['subtitle'])
    draw_panel(image, 40, 'Verified ArtDMX output', payload, positions, [{}] * movers, pixels)
    draw.rounded_rectangle((650, 137, 1240, 603), 17, fill=colors['well'], outline=colors['edge'])
    draw.text((678, 167), 'Current Afterglow and prototype', fill=colors['heading'], font=fonts['panel'])
    detail = [
        'Each image comes from captured 512-byte universe payloads.',
        'The renderer compared both complete frames before capture.',
        'The invalid covered row reported the same source and value.',
    ]
    for slot, line in enumerate(detail):
        draw.text((678, 228 + 41 * slot), line, fill=colors['body'], font=fonts['detail'])
    phase = phases[max(key for key in phases if key <= i)]
    draw.text((678, 438), f'FRAME {i + 1:02d} / {count:02d}', fill=colors['match'], font=fonts['meta'])
    draw.text((678, 476), phase, fill=colors['heading'], font=fonts['panel'])
    draw.text((40, 648), 'Complete compositing and DMX packing  /  headless CPU replay',
              fill=colors['body'], font=fonts['detail'])
    return image


raw = (root / 'stage-reference-overlap.artdmx').read_bytes()
count = len(raw) // wire_frame_bytes
assert count >= 7
source = raw[:count * wire_frame_bytes]
(root / 'verified-artdmx-prefix.bin').write_bytes(source)
positions = [position(i) for i in range(pixels)] + [mover_position(i) for i in range(movers)]

movie = root / 'indexed-coverage-verified-output.mp4'
with subprocess.Popen([
    'ffmpeg', '-hide_banner', '-loglevel', 'error', '-y', '-f', 'rawvideo', '-pixel_format', 'rgb24',
    '-video_size', '1280x720', '-framerate', '3', '-i', 'pipe:0', '-vf', 'fps=24',
    '-c:v', 'libx264', '-threads', '1', '-pix_fmt', 'yuv420p', '-movflags', 'faststart', str(movie)
], stdin=subprocess.PIPE) as encoder:
    for i in range(count):
        start = i * wire_frame_bytes
        frame = draw_frame(i, payload_from_wire(source[start:start + wire_frame_bytes]), count, positions)
        if i == 2:
            frame.save(root / 'indexed-coverage-verified-output.png')
        encoder.stdin.write(frame.tobytes())
    encoder.stdin.close()
    if encoder.wait() != 0:
        raise SystemExit('Could not encode verified render output')
print(f'{count} whole frames rendered from verified payloads')
