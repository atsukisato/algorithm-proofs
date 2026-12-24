# Counting optimal solutions to the Tower of Hanoi

Atsuki Sato · [MIT license](../LICENSE) · [Paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Lean proofs](lean/) · [Numerical checks](checks/) · [Reproduce](#reproduction)

With four pegs, a tower of ten disks takes 49 moves to transfer. There are **2,178** ways to do it in 49 moves. Add just one disk and the shortest length rises to 65 moves, with **74,056,628** different shortest solutions. What governs the growth of that count?

## Main theorem

Fix two distinct pegs among $p$ labeled pegs. A move transfers one top disk to an empty peg or onto a larger disk. Let $P_p(n)$ count all shortest sequences that take the $n$-disk tower from the first peg to the second. Distinct choices of spare pegs and interleavings count separately whenever they change the move sequence. The empty tower has one solution.

For every fixed integer $p\ge4$, set

$$
x=\bigl((p-2)!\,n\bigr)^{1/(p-2)},\qquad
f_p(n)=\frac{x^{p-4}2^{x-(p-3)/2}}{(p-4)!}.
$$

There are universal constants $A\simeq0.948108$ and $C\simeq2.301503$ such that

$$
2^{(A-o(1))f_p(n)} \le P_p(n) \le 2^{(C+o(1))f_p(n)}.
$$

Both coefficients in the exponent are sharp.

$$
\liminf_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=A,\qquad
\limsup_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=C.
$$

The scale and the error terms can depend on $p$. **The same two constants work for every fixed peg count.** Along different subsequences the normalized logarithm approaches each extreme. For four pegs, the scale simplifies to $2^{\sqrt{2n}-1/2}$.

## Why counting is harder than finding the minimum

[Frame–Stewart optimality](https://github.com/agolkjaoi/frame-stewart-lean/tree/941154e5b43051f800da2db9b5345c36c0b02c5d) determines the minimum number of moves. One way to attain it is to park a smaller tower on a spare peg, move the remaining disks without that peg, then restore the smaller tower. Simply multiplying the counts of these three transfers misses solutions in which the moves interleave.

1. **Recover the split.** Section 2 projects a sufficiently large shortest solution onto smaller and larger disks. Each projection has the optimal length required by the split. The peg holding the smallest disk when the largest disk moves identifies the parked tower.
2. **Control the interleavings.** Section 3 bounds the information needed to reconstruct the full sequence from its projections. After taking logarithms, the resulting error is small enough to sum over the recursion.
3. **Reduce to four pegs.** Expanding the recurrence leaves copies of four-peg arrays. A stage begins at $N_p(k)=\binom{k+p-3}{p-2}$. Its left endpoint gives the lower limit. For four pegs, moving $\lfloor\sqrt{k}\rfloor$ disks into the stage gives the upper limit. For more pegs, Section 3 distributes such offsets among the copies.
4. **Evaluate the constants.** Section 4 proves that the decomposition works for four pegs starting at $n=10$. Section 5 counts interleavings by marking times at which exactly two pegs are occupied. Integer intervals control roundoff, and a separate bound controls all later stages.

## Evidence by claim

| Claim | Evidence | Scope |
| --- | --- | --- |
| Every shortest legal path is counted exactly once | [Lean model and enumeration](lean/Hanoi/AllPaths.lean) | All $p\ge3$, including $n=0$ |
| Counting through intermediate configurations | [Lean solution](lean/Solution.lean) and [segment bounds](lean/Hanoi/Counting.lean) | Given an optimal length. The decomposition into the particular disk groups used in the paper is separate. |
| Four-peg split lower bound and both stage-scale limit identities | [Embedding](lean/Hanoi/Embedding.lean), [propagation](lean/Hanoi/FourLimits.lean) and [four-peg limits](lean/Hanoi/FourPeg.lean) | Conditional on the optimal lengths of the splits in Section 1. No numerical data required. |
| Both stage-scale limits for every fixed $p\ge4$ | [Main Lean theorem](lean/Hanoi/Main.lean) and [transfer across peg counts](lean/Hanoi/Transfer.lean) | `sharp_of_interleavings` assumes the optimal length formula and the upper counting estimate for five or more pegs. `universal_brackets` also takes the four-peg upper estimate and the stage-42 bit lengths. |
| Structural decomposition and normalization by $f_p(n)$ | [Paper, Sections 1–4](paper/main.pdf) | The written proof uses the cited length and distance bounds. Lean takes the upper counting estimates as inputs and uses the equivalent stage scale. |
| Four-peg counts and marked paths | [Independent BFS](checks/test_counts.py) | Every feasible word and its admissible one-letter extensions for 10 and 11 disks, including the empty word |
| Exact checks on the recurrence | [Second implementation](checks/test_exact.py) and [OEIS A143807](https://oeis.org/A143807) | Checks all 11 tabulated counts and compares the intervals with unrounded integer counts from 1 through 55 disks. |
| Stage 42 bit lengths | [90-bit calculation](checks/constants.py), [120-bit arithmetic](checks/precision.py), [bit lengths](checks/stage42_bits.txt) and [enclosures](checks/expected.txt) | Both computations use the marked recurrence from Section 5. All 44 bit lengths for 903 through 946 disks agree. |
| Propagation and rounding | [Stage bounds](lean/Hanoi/Stage.lean), [interior offsets](lean/Hanoi/Interior.lean) and [arithmetic](lean/Hanoi/Enclosures.lean) | Conditional on the four-peg inequalities and finite bit lengths for the stage bounds. The arithmetic uses exact integers. |

## Reproduction

Use Python 3.10 or later with the standard library, [elan](https://github.com/leanprover/elan) with Lean 4.36.0, and a TeX distribution with pdfLaTeX and latexmk. From this directory run

```sh
./verify.sh --full
```

The script builds the paper, checks the Lean proofs and axiom list, compares the eight selected statements and definitions, and replays the proofs with Lean and con-ron. It also runs the independent search and exact-integer tests, then recomputes all 44 bit lengths using two implementations of interval arithmetic. The local replay supports macOS and Linux. Omit `--full` to skip the stage-42 computation. Set `PYTHON` to select an interpreter.

| Constant | Offset at stage 42 | Bit length | Outward-rounded interval |
| --- | ---: | ---: | --- |
| $A$ | 0 | 4,169,821,264,014 | $[0.948107586,\,0.948107665]$ |
| $C$ | 22 | 10,122,118,733,640 | $[2.301503339,\,2.301503418]$ |

To run only the numerical checks with a compatible interpreter, use

```sh
python3 checks/test_counts.py
python3 checks/test_exact.py
python3 checks/constants.py
python3 checks/precision.py
```

The two precision runs share the same counting recurrence. The exact-integer test uses a separate implementation that minimizes over every split and explicitly generates the three-peg moves. The independent search makes 1,372 comparisons at ten disks and 6,092 at eleven. No external data or random seeds are used. See the [Lean guide](lean/README.md) for the exact hypotheses and the separate Linux Comparator command.

## Sources and review

The supplied manuscript contained the theorem, its proof, and the counting algorithm. AI assistance was used to prepare the English exposition, separate the Python implementation from the paper, add independent tests, and develop the Lean files. Section 1 identifies the external results used for optimal lengths and essential paths. Section 4 uses Bousch's distance estimates. The bibliography gives the primary references.

This is the first prepublication version. No independent human review or registry verification is claimed.
