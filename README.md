# Algorithm proofs

Research notes, proofs, and reproducible checks for algorithms and data structures.

## Results

### 01 · [Counting optimal solutions to the Tower of Hanoi](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/)

For every fixed number of pegs $p\ge 4$, the normalized logarithm of the number of shortest solutions has the same two sharp limiting values, approximately $0.948108$ and $2.301503$.

The paper gives the asymptotic proof. Lean verifies the path count and conditional four-peg estimates. Python computes the constants and checks small cases independently.

Prepublication version · [Paper](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/paper/main.pdf) · [Lean](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/lean/) · [Reproducible checks](./01-Counting-optimal-solutions-to-the-Tower-of-Hanoi/#reproduction)

## Reading a project

Each numbered directory describes one result. Start with its README for the problem, assumptions, and proof idea. The verification table connects individual claims to the proof or experiment that supports them. See the [project layout and publication guide](PUBLISHING.md) for the branch, review, and release process.
