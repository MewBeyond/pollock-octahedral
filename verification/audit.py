"""Audit the segment transcripts and recompute the inclusive endpoints.

A transcript audit checks consistency. Run replay.py to repeat the bit tests.
Python 3.10+, standard library only.
"""
from dataclasses import dataclass
from math import isqrt
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
HEADER = "first,last,word_hits,point_hits,probes,fingerprint"
LINE = re.compile(r"(0|[1-9][0-9]*),(0|[1-9][0-9]*),(0|[1-9][0-9]*),"
                  r"(0|[1-9][0-9]*),(0|[1-9][0-9]*),([0-9a-f]{16})")
START = 65_285_684
SMALL = 10**8
PERIOD = 2**30
POINT = 172_398_398


def require(ok, message):
    if not ok:
        raise ValueError(message)


def octahedral(i):
    numerator = i*(2*i*i+1)
    require(numerator % 3 == 0, "term divisibility")
    return numerator // 3


def check_point():
    """Identify the unique extra point independently of the C++ fallback."""
    require(sum(octahedral(i) for i in (14, 379, 428, 501)) == POINT, "point proof")
    require(octahedral(369) <= 2**25 < octahedral(370), "last shift")
    o = []
    while octahedral(len(o)) <= POINT:
        o.append(octahedral(len(o)))
    # A triple of the tested kind is P+c with P<=c.
    pairs = {x+y for x in o for y in o if x+y <= POINT//2}
    for d in o[:370]:
        for c in o:
            r = POINT-d-c
            require(r > c or r not in pairs, "point is present in the word test")


def greedy(endpoint, count, positive=False):
    left = START
    for k in range(5, 5+count):
        j = (1+isqrt(1+2*(endpoint-left)))//2
        require(2*j*(j-1) <= endpoint-left < 2*j*(j+1), "maximal step")
        require(octahedral(j)-octahedral(j-1) == 2*j*(j-1)+1, "gap formula")
        left += int(positive)
        endpoint += octahedral(j)
        yield k, j, endpoint


@dataclass(frozen=True)
class Run:
    index: int
    first: int
    last: int
    positive: bool = False

    @property
    def file(self):
        kind = "strict" if self.positive else "range"
        return HERE / f"{kind}{self.index:02}.csv"

    @property
    def dense(self):
        return self.index >= (2 if self.positive else 3)

    def parse(self, text):
        lines = text.splitlines()
        require(len(lines) >= 3 and lines[0] == HEADER and lines[-1] == "PASS",
                f"missing header or PASS in run {self.index}")
        expected = self.first
        word_hits = point_hits = 0
        for number, line in enumerate(lines[1:-1], 2):
            tag = f"run {self.index}, line {number}"
            m = LINE.fullmatch(line)
            require(m is not None, f"{tag} malformed record")
            first, last, word, point, probes = map(int, m.groups()[:5])
            require(first == expected and first <= last, f"{tag} gap or overlap")
            require(last == min(self.last, (first//PERIOD+1)*PERIOD-1),
                    f"{tag} wrong segment boundary")
            require(word+point == last-first+1 and point == int(first <= POINT <= last),
                    f"{tag} hit count")
            words = last//64-first//64+1
            require((26 if self.dense else 1)*words <= probes <= (370-int(self.positive))*words,
                    f"{tag} probe count")
            word_hits += word
            point_hits += point
            expected = last+1
        require(expected == self.last+1, f"run {self.index} truncated")
        return len(lines)-2, word_hits, point_hits


def controls():
    """Independent zero-padded runs, outside the positive-index proof."""
    for i, (a,b) in enumerate(((SMALL+1,10**12), (10**12+1,10**13),
                               (10**13+1,2*10**13), (2*10**13+1,3*10**13)), 1):
        yield Run(i,a,b)


def plan(limit):
    require(limit == 10**10 or (10**13 <= limit <= 10**14 and limit % 10**13 == 0),
            "unexpected B4")
    yield Run(1, START, 10**10, True)
    for i in range(limit//10**13):
        first = 10**10+1 if i == 0 else i*10**13+1
        yield Run(i+2, first, (i+1)*10**13, True)


def parameters():
    source = (HERE.parent/"lean"/"Pollock"/"Range.lean").read_text(encoding="utf-8")
    b4, b7 = [int(re.search(r"^def "+name+r" : ℕ := ([0-9]+)$", source, re.M)[1])
              for name in ("B₄", "B₇")]
    indices = list(map(int, re.search(
        r"Strict\.positive_seven \(i := ([0-9]+)\) \(j := ([0-9]+)\) \(l := ([0-9]+)\)",
        source).groups()))
    steps = list(greedy(b4, 3, positive=True))
    require([j for _, j, _ in steps] == indices and steps[-1][-1] == b7,
            "Lean parameter mismatch")
    tex = (HERE.parent/"paper"/"bounds.tex").read_text(encoding="ascii")
    macros = dict(re.findall(r"\\newcommand\{\\(\w+)\}\{(.+)\}", tex))
    exp = len(str(b4))-1
    expected = "10^{"+str(exp)+"}" if b4 == 10**exp else str(b4)
    require(macros.get("Bfour") == expected, "paper B4")
    for (k, j, b), js, bs in zip(steps, ("jone", "jtwo", "jthree"),
                                 ("Bone", "Btwo", "Bseven")):
        require(macros.get(js) == str(j) and macros.get(bs) == str(b), f"paper k={k}")
    finite = list(greedy(SMALL, 4))
    require(int(macros["Bkernel"]) == finite[2][-1] == 29411936678556244965131
            and finite[-1][-1] == 1188910550135063535623538391963875,
            "kernel endpoints")
    return b4, steps


def transcripts(runs, first, endpoint):
    records = word = point = 0
    last = first-1
    for spec in runs:
        require(last+1 == spec.first, "run discontinuity")
        rows, w, p = spec.parse(spec.file.read_text(encoding="ascii"))
        records += rows
        word += w
        point += p
        print(f"{spec.file.name} [{spec.first}, {spec.last}] segments {rows}")
        last = spec.last
    require(last == endpoint and point == int(first <= POINT <= endpoint)
            and word+point == endpoint-first+1, "incomplete total")
    print("segments", records, "word hits", word, "point hits", point)
    return records, word, point


def main():
    b4, steps = parameters()
    check_point()
    transcripts(controls(), SMALL+1, 3*10**13)
    transcripts(plan(b4), START, b4)
    for k, j, end in steps:
        print(f"k={k} j={j} endpoint={end}")
    print("PASS transcript and endpoint audit")


if __name__ == "__main__":
    main()
