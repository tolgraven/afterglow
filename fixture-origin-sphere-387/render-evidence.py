#!/usr/bin/env python3
"""Draw the Linux owner-CPU summaries and replay their ABBA run order."""

import pathlib
import re
import subprocess
import tempfile

import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import MultipleLocator


ROOT = pathlib.Path(__file__).resolve().parent
ARMS = ['A1', 'B1', 'B2', 'A2']
LABELS = ['A1\nReference', 'B1\nCandidate', 'B2\nCandidate', 'A2\nReference']
COLORS = ['#485977', '#007d75', '#007d75', '#485977']
TEXT = '#192c43'
MUTED = '#506078'
GRID = '#d9e2ef'
PAPER = '#f6f9fd'


def summaries(arm):
    report = (ROOT / 'timing' / f'{arm}.log').read_text()
    pattern = r':cpu-ms \{:p50 (\S+), :p95 (\S+), :p99 ([^}]+)\}'
    stats = [tuple(map(float, match)) for match in re.findall(pattern, report)]
    if len(stats) != 3:
        raise ValueError(f'Expected three CPU timing summaries in {arm}')
    return stats


def figure(data, arms, caption):
    fig, (query, control) = plt.subplots(1, 2, figsize=(12.8, 6.7), dpi=100,
                                         gridspec_kw={'width_ratios': [1.50, 1]})
    fig.patch.set_facecolor(PAPER)
    fig.subplots_adjust(left=.095, right=.95, bottom=.242, top=.735, wspace=.23)
    fig.text(.064, .92, 'Four fixture-origin queries used less owner CPU', size=25,
             weight='bold', color=TEXT)
    fig.text(.064, .862, 'Isolated Linux A/B/B/A · 20,000 RGBW pixels and 64 moving heads',
             size=13, color=MUTED)
    for ax, title in [(query, 'Origin membership'), (control, 'Unchanged controls · p50')]:
        ax.set_title(title, loc='left', color=TEXT, fontweight='bold', size=14, pad=10)
        ax.set_facecolor('white')
        ax.set_xlim(-.48, 3.48)
        ax.set_ylim(0, 8)
        ax.set_xticks(range(len(LABELS)), LABELS, color=TEXT, fontsize=11)
        ax.yaxis.set_major_locator(MultipleLocator(2))
        ax.tick_params(length=0, pad=8, colors=MUTED)
        ax.grid(axis='y', color=GRID, linewidth=.9)
        ax.set_axisbelow(True)
        for spine in ax.spines.values():
            spine.set_visible(False)
    query.set_ylabel('Owner CPU per four-query batch (ms)', color=MUTED, fontsize=11)
    for index in range(arms):
        p50, p95, _ = data[index][0]
        accent = COLORS[index]
        query.vlines(index, p50, p95, color=accent, linewidth=4, alpha=.7)
        query.scatter(index, p50, color=accent, s=90, zorder=3)
        query.scatter(index, p95, color=accent, marker='_', linewidth=2, s=154, zorder=3)
        query.text(index, p50 - .37, f'{p50:.2f}', ha='center', va='top', color=accent,
                   size=11, weight='bold')
        query.text(index, p95 + .24, f'{p95:.2f}', ha='center', color=accent,
                   size=10)
    for row, name, marker, color in [(1, 'Primitive hypot', 'o', '#876329'),
                                      (2, 'Translated sphere', 'D', '#754c83')]:
        control.plot(range(arms), [entries[row][0] for entries in data[:arms]],
                     label=name, marker=marker, markersize=6.5, color=color, linewidth=1.5)
    query.legend(handles=[Line2D([], [], color=TEXT, marker='o', linestyle='', label='p50'),
                          Line2D([], [], color=TEXT, marker='_', linestyle='', label='p95')],
                 loc='upper left', bbox_to_anchor=(-.01, -.18), frameon=False, ncol=2)
    control.legend(loc='upper left', bbox_to_anchor=(-.02, -.18), frameon=False, ncol=2,
                   handletextpad=.4, columnspacing=.9)
    fig.text(.064, .076, caption, size=13, color=TEXT, weight='bold')
    fig.text(.064, .038, 'Java 21 · 1 JVM-visible CPU · 80 warmup and 100 measured batches per arm',
             size=10, color=MUTED)
    return fig


def main():
    data = [summaries(arm) for arm in ARMS]
    captions = [
        'A1 measures the original nested hypot predicate on the prepared rig.',
        'B1 uses squared distance away from the boundary and the original predicate near it.',
        'B2 repeats the candidate in a fresh JVM against the same frozen inputs.',
        'A2 repeats the reference. Both candidate arms had lower p50 and p95.',
        'Both controls varied. Whole-show cadence and Mac performance remain open.',
    ]
    poster = figure(data, 4, captions[-1])
    poster.savefig(ROOT / 'origin-query-timing.png')
    plt.close(poster)
    with tempfile.TemporaryDirectory(prefix='origin-sphere-demo-') as scratch:
        folder = pathlib.Path(scratch)
        order = []
        for index, caption in enumerate(captions):
            frame = folder / f'{index}.png'
            slide = figure(data, min(index + 1, 4), caption)
            slide.savefig(frame)
            plt.close(slide)
            order.extend([f"file '{frame}'", 'duration 1.65'])
        order.append(f"file '{frame}'")
        sequence = folder / 'sequence.txt'
        sequence.write_text('\n'.join(order) + '\n')
        subprocess.run(['ffmpeg', '-y', '-hide_banner', '-loglevel', 'error', '-f', 'concat',
                        '-safe', '0', '-i', str(sequence), '-c:v', 'libx264', '-r', '24',
                        '-pix_fmt', 'yuv420p', '-movflags', '+faststart',
                        str(ROOT / 'origin-query-replay.mp4')], check=True)


if __name__ == '__main__':
    main()
