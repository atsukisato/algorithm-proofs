"""Compare the dyadic count enclosures with exact integer calculations.

Run python3 checks/test_exact.py from the project directory. This alternate
implementation uses the same marked-path identities from Section 5. It finds
splits by exhaustive minimization, generates the three-peg moves recursively,
and uses the independent BFS in test_counts for the base cases.
"""

from functools import cache
import unittest

from constants import Counter4
from test_counts import marked_counts, shortest_words


# Jason Behrstock, OEIS A143807, n=1 through 11, https://oeis.org/A143807
A143807 = (1, 2, 2, 22, 40, 18, 2468, 11698, 11426, 2178, 74056628)
PEGS = frozenset(range(4))


def optimal_splits(limit):
    """Find all minimizing small-tower sizes from the length recurrence."""
    lengths = [0]
    splits = {}
    for n in range(1, limit + 1):
        costs = [2 * lengths[m] + 2**(n - m) - 1 for m in range(n)]
        best = min(costs)
        lengths.append(best)
        splits[n] = [m for m, cost in enumerate(costs) if cost == best]
    return splits


def omitted_pegs(n, start, end, spare):
    """Yield the unused peg of each move of a three-peg transfer."""
    if n:
        yield from omitted_pegs(n - 1, start, spare, end)
        yield spare
        yield from omitted_pegs(n - 1, spare, end, start)


def exact_counts(limit):
    """Return P_4(1), ..., P_4(limit) using full integers and labeled pegs."""
    splits = optimal_splits(limit)
    base = {}
    for n in range(1, min(limit, 9) + 1):
        _, histogram = shortest_words(n)
        base[n] = marked_counts(histogram)

    @cache
    def half(n, m, start, end, park, marks):
        # No early insertion. A mark at completion of the small tower
        # is an additional possibility outside the child's interior.
        total = count(m, start, park, marks)
        if marks and marks[-1] == {start, park}:
            total += count(m, start, park, marks[:-1])

        # Before the central move, the large disks transfer n-m-1 disks
        # to the remaining spare peg. Try each prefix of those moves.
        extra, = PEGS - {start, end, park}
        for peg in omitted_pegs(n - m - 1, start, extra, end):
            marks += (frozenset((park, peg)),)
            ways = count(m, start, park, marks)
            if not ways:
                break
            total += ways
        return total

    @cache
    def count(n, start, end, marks):
        if n <= 9:
            # Only the BFS lookup needs conversion from sets to bit masks.
            order = [start, end] + sorted(PEGS - {start, end})
            key = bytes(sum(1 << order.index(p) for p in pair) for pair in marks)
            return base[n][key]

        total = 0
        for cut in range(len(marks) + 1):
            left, right = marks[:cut], marks[cut:][::-1]
            if any(start not in pair for pair in left):
                continue
            if any(end not in pair for pair in right):
                continue
            for m in splits[n]:
                for park in PEGS - {start, end}:
                    total += half(n, m, start, end, park, left) * half(
                        n, m, end, start, park, right
                    )
        return total

    results = [count(n, 0, 1, ()) for n in range(1, limit + 1)]
    half.cache_clear()
    count.cache_clear()
    return results


class ExactTests(unittest.TestCase):
    def test_oeis(self):
        calc = Counter4()
        for n, expected in enumerate(A143807, start=1):
            with self.subTest(n=n):
                value = calc.paths(n)
                self.assertEqual(value.lo << value.shift, expected)
                self.assertEqual(value.hi << value.shift, expected)

    def test_integer_enclosures(self):
        # Stage 9 ends at 55 disks. Some counts already exceed 1,000 bits.
        calc = Counter4()
        for n, exact in enumerate(exact_counts(55), start=1):
            with self.subTest(n=n):
                value = calc.paths(n)
                lo = value.lo << value.shift
                hi = value.hi << value.shift
                self.assertLessEqual(lo, exact)
                self.assertLessEqual(exact, hi)
                self.assertEqual(lo.bit_length(), exact.bit_length())
                self.assertEqual(hi.bit_length(), exact.bit_length())


if __name__ == "__main__":
    unittest.main()
