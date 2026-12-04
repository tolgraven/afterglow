#!/usr/bin/env python3
import csv
import math
from pathlib import Path
import sys


def read_rows(path):
    cases = {}
    with path.open() as source:
        for sample in csv.DictReader(source, delimiter="\t"):
            cases.setdefault(sample["workload"], []).append(sample)
    return cases


def percentile(values, quantile):
    return sorted(values)[math.ceil(len(values) * quantile) - 1]


def rates(samples, metric):
    return [int(row[metric]) / int(row["calls"]) for row in samples]


def comparable(rows):
    keys = ("sample", "calls", "checksum", "output_sha256")
    return [tuple(row[key] for key in keys) for row in rows]


def main(output):
    run_names = ("base-1", "head-1", "head-2", "base-2")
    runs = {name: read_rows(output / f"{name}.tsv") for name in run_names}
    metrics = ("wall_ns", "cpu_ns", "allocated_bytes")
    labels = [f"{metric}_{q}" for metric in metrics for q in ("p50", "p95", "p99")]
    print("\t".join(("workload", "fork", "samples", *labels)))
    for workload, base_rows in runs["base-1"].items():
        expected = comparable(base_rows)
        for name in run_names:
            rows = runs[name][workload]
            if comparable(rows) != expected:
                raise SystemExit(f"Mismatched output or call counts for {workload}, {name}")
            stats = [percentile(rates(rows, metric), q)
                     for metric in metrics for q in (0.50, 0.95, 0.99)]
            print("\t".join((workload, name, str(len(rows)), *(f"{v:.3f}" for v in stats))))
        for revision in ("base", "head"):
            first, second = (runs[f"{revision}-{i}"][workload] for i in (1, 2))
            rows = [*first, *second]
            stats = [percentile(rates(rows, metric), q)
                     for metric in metrics for q in (0.50, 0.95, 0.99)]
            print("\t".join((workload, f"{revision}-pooled", str(len(rows)),
                             *(f"{v:.3f}" for v in stats))))


if __name__ == "__main__":
    main(Path(sys.argv[1]))
