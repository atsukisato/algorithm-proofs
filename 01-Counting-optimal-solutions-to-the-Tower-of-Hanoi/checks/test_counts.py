"""Independent four-peg BFS regression tests for the counting recurrence.

Run python3 test_counts.py in this directory with Python 3.10 or newer.
The BFS uses the full configuration graph and assumes no optimal split.
"""

from collections import Counter, deque
from functools import cache
from itertools import combinations, product
import unittest

from constants import Counter4, Interval


PAIRS = tuple(combinations(range(4), 2))
MASKS = tuple((1 << a) | (1 << b) for a, b in PAIRS)


def neighbors(state, size):
    """A base-four digit is a disk's peg, smallest disk first."""
    # In each unordered pair of pegs, only the smaller top can move.
    top = [size] * 4
    weight = 1
    digits = state
    while weight < size:
        peg = digits & 3
        if top[peg] == size:
            top[peg] = weight
        digits >>= 2
        weight *= 4
    for a, b in PAIRS:
        if top[a] < top[b]:
            yield state + (b - a) * top[a]
        elif top[b] < top[a]:
            yield state - (b - a) * top[b]


def shortest_words(n):
    """Find the length and support-word histogram for towers 0 -> 1."""
    size = 4**n
    goal = (size - 1) // 3
    # The distances for these test cases fit in a byte.
    unseen = 255
    distance = bytearray([unseen]) * size
    distance[0] = 0
    queue = deque([0])
    while distance[goal] == unseen:
        state = queue.popleft()
        for other in neighbors(state, size):
            if distance[other] == unseen:
                distance[other] = distance[state] + 1
                queue.append(other)
    queue.clear()

    # BFS has reached every vertex closer than the target. Recover only
    # shortest paths by walking backward one layer per move.
    @cache
    def words(state):
        if state == 0:
            return Counter({b"": 1})
        support = {(state >> (2 * i)) & 3 for i in range(n)}
        suffix = bytes([sum(1 << p for p in support)]) if len(support) == 2 else b""
        result = Counter()
        for prev in neighbors(state, size):
            if distance[prev] == distance[state] - 1:
                for word, count in words(prev).items():
                    result[word + suffix] += count
        return result

    result = words(goal)
    words.cache_clear()
    return distance[goal], result


def marked_counts(histogram):
    """Choose subsets of support times directly, including the empty subset."""
    result = Counter()
    for word, count in histogram.items():
        for length in range(len(word) + 1):
            for marks in combinations(word, length):
                if all(a != b for a, b in zip(marks, marks[1:])):
                    result[bytes(marks)] += count
    return result


class CountTests(unittest.TestCase):
    def test_bfs(self):
        # The base cases end at 9. At 10 there is one optimal split.
        # At 11 there are two, involving both parities for the larger group.
        calc = Counter4()
        for n, length, paths in ((10, 49, 2178), (11, 65, 74056628)):
            distance, histogram = shortest_words(n)
            self.assertEqual(distance, length)
            self.assertEqual(sum(histogram.values()), paths)
            expected = marked_counts(histogram)

            # Test every realizable word and all one-letter extensions,
            # including impossible ones. Adjacent marks must be distinct.
            queries = {b""}
            for word in expected:
                for mask in MASKS:
                    if not word or mask != word[-1]:
                        queries.add(word + bytes([mask]))
            for word in sorted(queries):
                with self.subTest(n=n, marks=tuple(word)):
                    value = calc.marked(n, 0, 1, word) if word else calc.paths(n)
                    count = expected[word]
                    if not count:
                        # Exact zero must be false for the pruning step.
                        self.assertFalse(value)
                        self.assertEqual(value, 0)
                    else:
                        self.assertIsInstance(value, Interval)
                        self.assertTrue(value)
                        self.assertEqual(value.lo << value.shift, count)
                        self.assertEqual(value.hi << value.shift, count)
            print(f"n={n}: {distance} moves, {paths:,} shortest solutions, "
                  f"{len(expected):,} feasible words, {len(queries):,} queries checked")

    def test_interval_arithmetic(self):
        # Exercise rounding, carry into a new bit, and both operand orders
        # for shift gaps larger than the retained precision.
        values = (1, 2**90 - 1, 2**90 + 1, 2**181 - 1, 2**500 + 3)
        for x, y in product(values, repeat=2):
            a, b = Interval(x, x), Interval(y, y)
            for interval, exact in ((a + b, x + y), (a * b, x * y)):
                self.assertLessEqual(interval.lo << interval.shift, exact)
                self.assertLessEqual(exact, interval.hi << interval.shift)
                self.assertLessEqual(interval.hi.bit_length(), 91)
            self.assertEqual(a * 0, 0)
            self.assertEqual(0 * a, 0)


if __name__ == "__main__":
    unittest.main()
