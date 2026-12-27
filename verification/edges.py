"""Reconstruct the first, middle and last record of each run without pair tables."""
from argparse import ArgumentParser
from pathlib import Path
from subprocess import PIPE, run
from audit import START, controls, parameters, plan, require


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("sweep", type=Path)
    args = parser.parse_args()
    exe = args.sweep.resolve(strict=True)
    checked = positions = 0
    for spec in [*plan(parameters()[0]), *controls()]:
        data = spec.file.read_text(encoding="ascii")
        count, _, _ = spec.parse(data)
        rows = data.splitlines()[1:-1]
        for i in sorted({0, count//2, count-1}):
            expected = rows[i]
            a, b = expected.split(",")[:2]
            cmd = [str(exe), a, b, str(int(spec.positive)), "26" if spec.dense else "1"]
            result = run(cmd, check=True, stdout=PIPE, text=True, encoding="ascii")
            require(result.stdout.splitlines() == [expected], (spec.file.name, i, "disagreement"))
            positions += int(b) - int(a) + 1
            checked += 1
        print("PASS", spec.file.name, "boundary and middle segments", flush=True)
    for start in ("0", "1"):
        n = str(START-1)
        neg = run([str(exe), n, n, start, "1"], stdout=PIPE, stderr=PIPE)
        require(neg.returncode == 1 and not neg.stdout and b"uncovered bit" in neg.stderr,
                "negative control")
    print("PASS", checked, "segments,", positions, "positions and two negative controls")


if __name__ == "__main__":
    main()
