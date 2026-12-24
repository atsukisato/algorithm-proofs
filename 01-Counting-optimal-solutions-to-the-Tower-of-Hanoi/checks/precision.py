"""Repeat the stage-42 recurrence with an alternative 120-bit interval type.

Run python3 checks/precision.py from the project directory. The counting
recurrence is shared with constants.py. Only the arithmetic is independent.
"""

from constants import check_stage42, stage_digits


class Interval120:
    """A nonnegative dyadic enclosure with outward rounding at 120 bits.

    The count recurrence represents exact zero by the integer 0. It uses
    this class for all positive values, including both factors in products.
    """

    __slots__ = ("lo", "hi", "shift")

    def __init__(self, lo, hi, shift=0):
        drop = max(0, hi.bit_length() - 120)
        self.lo = lo >> drop
        # Negating before and after a right shift gives the ceiling.
        self.hi = -(-hi >> drop)
        self.shift = shift + drop

    def __add__(self, other):
        if other == 0:
            return self
        power = max(self.shift, other.shift)
        a, b = power - self.shift, power - other.shift
        lo = (self.lo >> a) + (other.lo >> b)
        hi = -(-self.hi >> a) - (-other.hi >> b)
        return Interval120(lo, hi, power)

    __radd__ = __add__

    def __mul__(self, other):
        if other == 0:
            return 0
        return Interval120(
            self.lo * other.lo, self.hi * other.hi, self.shift + other.shift
        )

    __rmul__ = __mul__


def main():
    digits = stage_digits(42, interval=Interval120)
    check_stage42(digits)
    print("120-bit arithmetic agrees with all 44 saved bit lengths for n=903..946.")


if __name__ == "__main__":
    main()
