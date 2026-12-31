# A sharp frequency bound for weighted union-closed families

Supplementary material for the paper *A sharp frequency bound for weighted union-closed families* by Bogdan Dumitru.

Give every element $a$ a real weight $x_a$, let $v$ be a positive increasing function on the members of a family $\mathcal F$, and put $w(A)=v(A)\prod_{a\in A}x_a$. Let $s_{\ast}=1.549595\ldots$ be the unique solution $s\ge3/2$ of $s\bigl((1+s)^{2/s}-(1+s)^{(1+s)/s^2}\bigr)=1$. Theorem A states that in every finite union-closed family $\mathcal F$ of finite sets with a nonempty member, if $x_a\gt s_{\ast}$ for all $a$, then some element $a$ of the union satisfies

$$\sum_{A\in\mathcal F,\ a\in A}w(A)\ \ge\ \frac{x_a}{1+x_a}\sum_{A\in\mathcal F}w(A).$$

If $v$ is constant, the family of all subsets of a finite set attains this bound. If $v=1$ and all weights are $1$, the statement is Frankl's conjecture, which remains open.

For weights $x_a\ge2.29316\ldots$ the theorem was proved by Andres Aguilera in [Biased sampling and products of frequencies in intersection-closed families](https://doi.org/10.5281/zenodo.25533525). The first step of our proof is from that paper.

| Directory | Contents |
| --- | --- |
| [lean/](lean/) | Lean 4 proof of Theorem A, Theorem 2.1, Corollary 1.1 and Corollary 1.2, with no unproved hypotheses |
| [numerics/](numerics/) | Program for the check of small families in Section 7. The proof does not use it. |

The exact statements are in [lean/Challenge.lean](lean/Challenge.lean).

## Check the proof

On Linux with [Lean](https://lean-lang.org), Lake and bubblewrap installed, run this from the repository root.

~~~sh
cd lean
lake exe cache get
./verify.sh
~~~

A successful run ends with

~~~text
PASS  Theorem A, Corollaries 1.1 and 1.2
~~~

The [Lean guide](lean/README.md) lists the statements and the files.

## Check the small families

The program lists all intersection-closed families of subsets of $[n]$ that contain the empty set, for $n\le5$, and checks the conclusion of Theorem 2.1 for equal weights $1.05,1.10,\ldots,1.50$ in exact integer arithmetic. It needs a C compiler and runs for a few seconds.

~~~sh
cc -O2 numerics/small_families.c -o small_families
./small_families
~~~

A successful run reports 2747402 families for $n=5$ and ends with `PASS`.

## License

The contents of this repository are available under the [Apache License 2.0](LICENSE).
