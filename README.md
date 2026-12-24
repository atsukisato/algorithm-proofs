# Algorithm proofs

Research notes, proofs and reproducible checks for algorithms and data structures by Atsuki Sato.

## Results

### 01 · [Counting optimal solutions to the Tower of Hanoi](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/)

<!-- hanoi-badges -->
[![Lean 4.36.0 verified](https://img.shields.io/badge/Lean_4.36.0-verified-218739)](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/README.md)
[![Palomar unregistered](https://img.shields.io/badge/Palomar-unregistered-lightgrey)](docs/HANOI_RELEASE.md#palomar)
[![Hexagon unpublished](https://img.shields.io/badge/Hexagon-unpublished-lightgrey)](docs/HANOI_RELEASE.md#hexagon)
<!-- /hanoi-badges -->

25 December 2026 · [Paper](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/paper/main.pdf) · [Lean theorem](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/Hanoi/Main.lean) · [Reproduce the checks](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/#reproduction)

For every fixed number of pegs $p\ge 4$, the normalized logarithm of the number of shortest solutions has the same liminf $A$ and limsup $C$, with $0.948107<A\le0.948108$ and $2.301503<C\le2.301504$.

Lean proves both limits on the stage scale and certifies the decimal intervals. Section 5 of the paper converts the stage scale to the continuous normalization.

## About this repository

The [publishing guide](PUBLISHING.md) explains how to reproduce and release each project. The [MIT license](LICENSE) covers this repository, including the manuscripts. The [Frame–Stewart sources](01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/vendor/frame-stewart/) retain agolkjaoi’s MIT license.
