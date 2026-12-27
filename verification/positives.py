"""Independent checks for strictly positive indices. Python 3.10+."""
import re

from audit import HERE, START, greedy, octahedral, require

MODULES = HERE.parent / "lean" / "Pollock"


def read_set(file, name):
    source = (MODULES/file).read_text(encoding="utf-8")
    m = re.search(r"def "+name+r" : Finset ℕ :=\s*\{([0-9,\s]+)\}", source)
    require(m is not None, name)
    return list(map(int, m[1].split(",")))


def small_positive():
    b = 500000
    mask = (1 << (b+1))-1
    shifts = []
    i = 1
    while octahedral(i) <= b:
        shifts.append(octahedral(i))
        i += 1
    require(len(shifts) == 90 and shifts[0] == 1, "strict shift endpoints")
    expected = {
        7: read_set("StrictSmall.lean", "exceptions"),
        8: read_set("PositiveEight.lean", "exceptions8"),
    }
    support = 1
    for k in range(1, 9):
        r = 0
        for v in shifts:
            r |= support << v
        support = r & mask
        # Drop the zero index from the domain of the assertion.
        missing = (mask ^ support) & ~1
        if k in (5, 6, 7, 8):
            require(missing.bit_length()-1 == {5:14173, 6:1508, 7:250, 8:220}[k],
                    "last strict gap")
        if k in expected:
            holes = [j for j in range(1, missing.bit_length()) if missing >> j & 1]
            require(holes == expected[k] and len(holes) == (85 if k == 7 else 68),
                    "strict exception list")
            print("Positive summands", k, "exceptions", len(holes), "last", holes[-1])


def advance(a, b, indices):
    """Use each translate starting at O(1), increasing a at every step."""
    for j in indices:
        require(j >= 1 and 2*j*(j-1) <= b-a, "positive interval step")
        a += 1
        b += octahedral(j)
    return a, b


def closed():
    require(advance(14174, 100000, (207, 1732, 41652)) == (14177, 48177870464343),
            "eight positive extension")
    require(advance(1509, 500000, (499,)) == (1510, 83334499), "seven positive bridge")
    src = (MODULES/"StrictKernel.lean").read_text(encoding="utf-8")
    top = int(re.search(r"def kernelLimit : ℕ := ([0-9]+)", src)[1])
    steps = list(greedy(10**10, 3, positive=True))
    indices = [j for _, j, _ in steps]
    require(indices == [70479, 10802847, 20499665322], "kernel indices")
    require(advance(START, 10**10, indices) ==
            (START+3, top) == (START+3, 5743135375240498142992904298156),
            "kernel endpoint")
    print("Closed seven-term limit", top)
    batch = (MODULES/"Batch"/"Result.lean").read_text(encoding="utf-8")
    high = int(re.search(r"def batchLimit : ℕ := ([0-9]+)", batch)[1])
    js = [j for _, j, _ in greedy(10**11, 3, positive=True)]
    require(js == [223534, 61017958, 275185716287], "batch indices")
    require(advance(START, 10**11, js) ==
            (START+3, high) == (START+3, 13892691895960432335033106033033339),
            "batch endpoint")
    require(high >= 135*10**32, "conditional overlap")
    print("Extended kernel endpoint parameter", high)
    left = START
    for j in range(1, 45):
        src = (MODULES/"Batch"/f"Four{j:02}.lean").read_text(encoding="utf-8")
        values = re.search(r"makeInterval [^\n]+ 2097152 13500000000 (\d+) (\d+)\)", src)
        require(values and int(values[1]) == left <= int(values[2]), "batch boundary")
        left = int(values[2])+1
    require(left == 10**11+1, "batch final boundary")


if __name__ == "__main__":
    small_positive()
    closed()
    print("PASS positive-index checks")
