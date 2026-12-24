# Algorithm proofs

Research notes, proofs, and reproducible checks for algorithms and data structures by Atsuki Sato.

The [MIT license](LICENSE) covers this repository, including the manuscripts. The [Frame–Stewart sources](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/vendor/frame-stewart/) retain agolkjaoi’s MIT license.

## Results

### 01 · [Counting optimal solutions to the Tower of Hanoi](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/)

For every fixed number of pegs $p\ge 4$, the normalized logarithm of the number of shortest solutions has universal lower and upper limits $A$ and $C$.

Theorem 1 bounds the same constants by $0.948107<A\le0.948108$ and $2.301503<C\le2.301504$. The [Lean proof](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/) uses stage normalization and proves the path decompositions and the finite checks internally.

Prepublication version · [Paper](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/paper/main.pdf) · [Lean](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/) · [Reproducible checks](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/#reproduction)

## Reading a project

Each numbered directory describes one result. Start with its README for the problem, assumptions, and proof idea. The verification table connects individual claims to the proof or experiment that supports them. See the [project layout and publication guide](PUBLISHING.md) for the branch, review, and release process.
