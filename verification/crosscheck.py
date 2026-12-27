"""Independent small table using integer polynomials with Boolean coefficients."""
from pathlib import Path
from itertools import count
from struct import iter_unpack

ROOT = Path(__file__).resolve().parent
END = 100_000_000


def numbers():
    # O_i is the sum of the square pyramids with sides i-1 and i.
    pyramid = 0
    yield 0
    for i in count(1):
        value = 2 * pyramid + i * i
        if value > END:
            return
        yield value
        pyramid += i * i


def fingerprint(bits):
    h = 14695981039346656037
    data = bits.to_bytes(8 * (END // 64 + 1), "little")
    for (word,) in iter_unpack("<Q", data):
        h = ((h ^ word) * 1099511628211) % (1 << 64)
    return f"{h:016x}"


def run():
    full = (1 << (END + 1)) - 1
    support = 1
    for k in range(1, 8):
        result = 0
        for v in numbers():
            result |= support << v
            # Higher shifts cannot change anything below v.
            if k >= 5 and result & full == full:
                break
        support = result & full
        if k < 3:
            continue
        missing = full ^ support
        gaps = missing.bit_count()
        last = max(0, missing.bit_length() - 1)
        yield f"k={k} end={END} missing={gaps} last={last} fingerprint={fingerprint(support)}"
        if k >= 5 and gaps:
            yield f"holes{k} " + " ".join(str(i) for i in range(last + 1) if (missing >> i) & 1)
    if support != full:
        raise ArithmeticError("a seven-term gap remains")
    yield "PASS"


if __name__ == "__main__":
    observed = list(run())
    if observed != (ROOT / "small.txt").read_text(encoding="ascii").splitlines():
        raise ArithmeticError("small table mismatch")
    print("PASS independent small-table replay")
