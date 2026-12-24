# Counting optimal solutions to the Tower of Hanoi

Atsuki Sato · [Paper](paper/main.pdf) · [Source](paper/main.tex) · [Lean](lean/) · [Reproduction](#reproduction) · [MIT](../LICENSE)

Fix distinct source and destination pegs among $p$ labeled pegs. Write $P_p(n)$ for the number of shortest move sequences that transfer a tower of $n$ disks between them.

## Theorem 1. Universal constants

For each fixed $p\ge4$, put

$$
x=((p-2)!\,n)^{1/(p-2)},\qquad
f_p(n)=\frac{x^{p-4}2^{x-(p-3)/2}}{(p-4)!}.
$$

There exist constants $A,C$, independent of $p$, such that

$$
\liminf_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=A,\qquad
\limsup_{n\to\infty}\frac{\log_2 P_p(n)}{f_p(n)}=C,
$$

and

$$
0.948107<A\le0.948108,\qquad 2.301503<C\le2.301504.
$$

## Proof and verification

Sections 1 and 2 and Appendix A describe the structure of shortest paths. Section 3 derives a four-peg recurrence. Section 4 bounds its truncation error and certifies both decimal intervals. Section 5 proves that the same constants work for every fixed $p\ge4$.

[Hanoi.main_theorem](lean/Hanoi/Main.lean) combines the limit identities on the stage scale with both decimal intervals. The [Lean proof](lean/README.md) derives the path decompositions and verifies all four initial rows in the kernel. The paper gives the conversion to $f_p(n)$.

## Reproduction

Use Lean 4.36.0 and Lake. The full check also needs pdfLaTeX, latexmk, leanexport, leanchecker and con-ron.

~~~sh
./verify.sh --main   # build and check the Lean statement
./verify.sh          # also compile the paper and replay the proof
~~~

The [vendored Frame–Stewart proof](lean/vendor/frame-stewart/) by agolkjaoi retains its MIT license. OpenAI Codex assisted with the paper, proofs and verification. This is a local prepublication version.
