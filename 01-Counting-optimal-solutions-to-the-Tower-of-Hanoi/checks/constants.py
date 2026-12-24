"""Certify the four-peg constants via the marked-path recurrence.

Use Python 3.10 or later. No third-party packages or external data are needed.
Nonzero counts use dyadic intervals. The integer zero denotes exact zero.
"""
from collections import Counter, deque
from functools import cache
from fractions import Fraction
from itertools import permutations
from math import isqrt
from pathlib import Path


def triangle(k):
    return k * (k + 1) // 2


def level(n):
    k = (isqrt(8*n + 1) - 1) // 2
    return k, n - triangle(k)


def moves(x, n):
    # Two bits per disc, starting with the smallest. A peg is a number 0..3.
    top = [n] * 4
    for d in range(n-1, -1, -1):
        top[(x >> (2*d)) & 3] = d
    for i, a in enumerate(top):
        for j, b in enumerate(top):
            if a < b:
                yield x + ((j-i) << (2*a))


@cache
def small_words(n):
    """Histogram of the two-peg supports along all shortest paths, n <= 9."""
    size = 4**n
    goal = size // 3
    distance = [-1] * size
    distance[goal] = 0
    queue = deque([goal])
    while queue:
        x = queue.popleft()
        if x == 0:
            break
        for y in moves(x, n):
            if distance[y] < 0:
                distance[y] = distance[x] + 1
                queue.append(y)

    @cache
    def visit(x):
        if x == goal:
            return Counter({(): 1})
        mask = 0
        for i in range(n):
            mask |= 1 << ((x >> (2*i)) & 3)
        letter = (mask,) if mask.bit_count() == 2 else ()
        counts = Counter()
        for y in moves(x, n):
            if distance[y] == distance[x] - 1:
                for word, count in visit(y).items():
                    counts[letter + word] += count
        return counts

    counts = visit(0)
    visit.cache_clear()
    return counts


def embeddings(word, marks):
    ways = [1] + [0] * len(marks)
    for x in word:
        for j in range(len(marks)-1, -1, -1):
            if x == marks[j]:
                ways[j+1] += ways[j]
    return ways[-1]


class Interval:
    """[lo,hi] * 2**shift with at most 91 significant bits, nonnegative."""
    __slots__ = ('lo', 'hi', 'shift')

    def __init__(self, lo, hi, shift=0):
        drop = hi.bit_length() - 90
        if drop > 0:
            lo >>= drop
            hi = ((hi-1) >> drop) + 1
            shift += drop
        self.lo, self.hi, self.shift = lo, hi, shift

    def __add__(self, other):
        if not other:
            return self
        if isinstance(other, int):
            other = Interval(other, other)
        if self.shift < other.shift:
            return other + self
        # For any shift difference >= 91, the smaller positive term has
        # floor zero and ceiling one in the units of the larger interval.
        d = min(100, self.shift-other.shift)
        return Interval(self.lo + (other.lo >> d),
                        self.hi + ((other.hi-1) >> d) + 1, self.shift)

    __radd__ = __add__

    def __mul__(self, other):
        if not other:
            return 0
        if isinstance(other, int):
            other = Interval(other, other)
        return Interval(self.lo*other.lo, self.hi*other.hi, self.shift+other.shift)

    __rmul__ = __mul__


# A word is a byte string of four-bit masks, each with two bits set.
rename = {}
for perm in permutations(range(4)):
    rename[perm] = bytes(sum(((mask >> rod) & 1) << i for i, rod in enumerate(perm))
                         for mask in range(16)) + bytes(240)


class Counter4:
    def __init__(self, interval=Interval):
        self.interval = interval
        self.count = cache(self._count)
        self.half = cache(self._half)

    def marked(self, n, s, t, word):
        a, b = (i for i in range(4) if i != s and i != t)
        # Symmetry only saves cache entries. Both spare choices still count.
        u = word.translate(rename[s, t, a, b])
        v = word.translate(rename[s, t, b, a])
        return self.count(n, min(u, v))

    def _count(self, n, word):
        # Here the source is 0 and the target is 1.
        if n <= 9:
            ans = sum(num*embeddings(w, word) for w, num in small_words(n).items())
            return self.interval(ans, ans) if ans else 0
        last = next((i for i,x in enumerate(word) if not x & 1), len(word))
        first = next((i+1 for i in range(len(word)-1, -1, -1)
                      if not word[i] & 2), 0)
        if first > last:
            return 0
        k, r = level(n)
        ans = 0
        for b in ((k, k+1) if r else (k,)):
            m = n-b
            for y in (2,3):
                for cut in range(first, last+1):
                    left = self.half(m, b, 0, 1, y, word[:cut])
                    if left:
                        ans += left * self.half(m, b, 1, 0, y, word[cut:][::-1])
        return ans

    def _half(self, m, b, s, t, y, word):
        # The two original pegs are 0 and 1, the spare pegs are 2 and 3.
        z = 5-y
        omitted = (z,t,s) if b % 2 else (t,z,s)
        ans = self.marked(m, s, y, word)
        # A final marker right at completion of the child, with no early
        # move of a large disc, is not an interior child marker.
        if word and word[-1] == ((1 << s) | (1 << y)):
            ans += self.marked(m, s, y, word[:-1])
        for j in range(min(m, 2**(b-1)-1)):
            word += bytes([(1 << y) | (1 << omitted[j % 3])])
            term = self.marked(m, s, y, word)
            if not term:  # no embedding of this prefix, hence none of its extensions
                break
            ans += term
        return ans

    def paths(self, n):
        return self.count(n, b'')


def stage_digits(k_max, interval=Interval):
    """Determine each bit length in a closed stage by interval arithmetic."""
    if k_max < 4:
        raise ValueError("the tail estimate requires a stage of at least 4")
    calc = Counter4(interval)
    for k in range(1, k_max + 1):
        digits = []
        # The right endpoint is the start of the next stage.
        for r in range(k + 1 + (k == k_max)):
            v = calc.paths(triangle(k) + r)
            if not v or v.lo <= 0 or v.lo.bit_length() != v.hi.bit_length():
                raise ArithmeticError(f"unresolved bit length at k={k}, r={r}")
            digits.append(v.lo.bit_length() + v.shift)
        calc.half.cache_clear()
    return digits


def check_stage42(digits):
    """Compare the recomputed bit lengths with the saved values for n=903..946."""
    path = Path(__file__).with_name("stage42_bits.txt")
    reference = [int(line) for line in path.read_text(encoding="ascii").splitlines()]
    if len(reference) != 44 or len(digits) != 44:
        raise ValueError("stage 42 must have exactly 44 bit lengths")
    for n, (actual, expected) in enumerate(zip(digits, reference), start=903):
        if actual != expected:
            raise ArithmeticError(
                f"n={n}: computed bit length {actual}, expected {expected}"
            )


def enclosure(k, d):
    tail = 4 * (k**3 + 6*k**2 + 18*k + 26)
    return Fraction(d - 1, 2**k), Fraction(d + tail, 2**k)


def main():
    k = 42
    digits = stage_digits(k)
    check_stage42(digits)
    print(f"Stage {k}, disks {triangle(k)} through {triangle(k+1)}")
    for label, d in (("A", digits[0]), ("C", max(digits))):
        lo, hi = enclosure(k, d)
        places = 10**9
        lower = (lo * places).__floor__()
        upper = (hi * places).__ceil__()
        print(f"{label}: d = {d}, r = {digits.index(d)}")
        print(f"  exact enclosure [{lo}, {hi}]")
        print(f"  decimal enclosure [{lower // places}.{lower % places:09d}, "
              f"{upper // places}.{upper % places:09d}]")
        if round(lo * 10**6) != round(hi * 10**6):
            raise ArithmeticError(f"{label} is not certified to six decimals")


if __name__ == "__main__":
    main()
