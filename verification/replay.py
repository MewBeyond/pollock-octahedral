"""Re-execute the numerical tests with the two compiled verifiers.

By default verify the small table, selected segments and negative controls.
Use --all to repeat all positive intervals and --controls to select the
zero-padded control series. With --run N, run only the indicated interval.
No command overwrites a transcript.
"""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import PIPE, run

from audit import HEADER, HERE, SMALL, controls, parameters, plan, require


def execute(exe, *args):
    r = run([str(exe), *map(str, args)], stdout=PIPE, check=True,
            text=True, encoding="ascii")
    return r.stdout.splitlines()


def command(sieve, dense, spec, first, last, threads):
    if spec.dense:
        tail = ("positive",) if spec.positive else ()
        return execute(dense, first, last, threads, *tail)
    return execute(sieve, "positive" if spec.positive else "range", first, last)


def segment(sieve, dense, spec, line):
    first, last, *_ = line.split(",")
    actual = command(sieve, dense, spec, first, last, 1)
    require(actual == [HEADER, line, "PASS"], f"segment mismatch at {first}")


def quick(sieve, dense, runs):
    require(execute(sieve, "small", SMALL) ==
            (HERE / "small.txt").read_text(encoding="ascii").splitlines(),
            "small-table disagreement")
    spec = runs[0]
    lines = spec.file.read_text(encoding="ascii").splitlines()
    spec.parse("\n".join(lines))
    # The first record includes the unique point lookup.
    for record in (lines[1], lines[2], lines[-2]):
        segment(sieve, dense, spec, record)
    if len(runs) > 1 and runs[1].dense:
        seg = runs[1].file.read_text(encoding="ascii").splitlines()[1]
        segment(sieve, dense, runs[1], seg)
    for positive in (False, True):
        mode = "positive" if positive else "range"
        tail = ("positive",) if positive else ()
        # Check partial words, segment cuts, halos, tiny ranges and both
        # possible origins of the octahedral sequence.
        for start, end in ((1_500_000_007, 1_519_876_541),
                           (2**30-17, 2**30+94),
                           (2**31+63, 2**31+63),
                           (2**32-64, 2**32+63)):
            left = execute(sieve, mode, start, end)
            right = execute(dense, start, end, 2, *tail)
            require(right == execute(dense, start, end, 1, *tail), "worker mismatch")
            require(left[0] == right[0] == HEADER and left[-1] == right[-1] == "PASS",
                    "missing cross-check transcript")
            require(len(left) == len(right) == end//2**30-start//2**30+3, "segment count")
            for a, b in zip(left[1:-1], right[1:-1]):
                x, y = a.split(","), b.split(",")
                require(x[:4] == y[:4] and x[5] == y[5], "packed words disagree")
        r = run([str(sieve), mode, "65285683", "65285683"], stdout=PIPE,
                stderr=PIPE, text=True, encoding="ascii")
        require(r.returncode != 0 and "NOT REPRESENTED 65285683" in r.stderr
                and "PASS" not in r.stdout, "negative control")
        r = run([str(dense), "172398398", "172398398", "1", *tail],
                stdout=PIPE, stderr=PIPE, text=True, encoding="ascii")
        require(r.returncode != 0 and "uncovered 172398398" in r.stderr
                and "PASS" not in r.stdout, "word-only negative control")
    print("PASS small, endpoint, alignment, worker and negative controls")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sieve", type=Path)
    parser.add_argument("dense", type=Path)
    parser.add_argument("--threads", choices=(1, 2), default=2, type=int)
    parser.add_argument("--controls", action="store_true")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true")
    mode.add_argument("--run", type=int, default=None)
    args = parser.parse_args()
    sieve = args.sieve.resolve(strict=True)
    dense = args.dense.resolve(strict=True)
    runs = list(controls()) if args.controls else list(plan(parameters()[0]))
    if args.run is None:
        quick(sieve, dense, runs)
    if args.run is not None:
        require(1 <= args.run <= len(runs), "unknown run number")
        runs = [runs[args.run-1]]
    elif not args.all:
        return
    for spec in runs:
        print(f"Replaying {spec.file.name}", flush=True)
        expected = spec.file.read_text(encoding="ascii")
        spec.parse(expected)
        observed = command(sieve, dense, spec, spec.first, spec.last, args.threads)
        require(observed == expected.splitlines(), f"replay mismatch in run {spec.index}")
        print(f"PASS run {spec.index:02}", flush=True)


if __name__ == "__main__":
    main()
