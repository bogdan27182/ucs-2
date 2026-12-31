# Lean 4 formalization

This project proves Theorem A with its case of equality, Theorem 2.1, Corollary 1.1 and Corollary 1.2 of the paper. It also proves that $s_{\ast}$ exists and is unique, that $1.549595\lt s_{\ast}\lt 1.549596$, and that the family of all subsets of a finite set attains the bound of Theorem A. Nothing is assumed beyond the hypotheses of these statements. The remarks in Section 7 of the paper are not formalized.

## Build and inspect

The project uses Lean 4.37.1. The Lake manifest pins Mathlib to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. With Lean and Lake installed, run the following in this directory.

~~~sh
lake exe cache get
./verify.sh
~~~

To read what is proved, it is enough to read [Challenge.lean](Challenge.lean). It contains the statements without proofs and uses only notions from Mathlib. [Solution.lean](Solution.lean) proves the same statements. The script `verify.sh` builds the project, checks that the proofs use only `propext`, `Classical.choice` and `Quot.sound`, and runs `lake comparator`. This tool checks that the statements in the two files agree, and it replays the proofs in Lean's kernel and in the independent kernels NanoDa and con-ron. It needs Linux and bubblewrap (`bwrap`).

## Files

| File | Content |
| --- | --- |
| [Challenge.lean](Challenge.lean) | The statements `threshold_existsUnique` and `threshold_bounds` for the number $s_{\ast}$, `theoremA`, `theoremA_strict`, `bound_attained`, `corollary_1_1` and `corollary_1_2` |
| [Solution.lean](Solution.lean) | The proofs of these statements from the library |
| [Defs.lean](WeightedUnionClosed/Defs.lean) | The product law, the closure of a set, the functions $G_i$ and equation (1.1) |
| [Generator.lean](WeightedUnionClosed/Generator.lean) | Section 3 of the paper, due to Aguilera: the law of the random set $Y$ |
| [Layers.lean](WeightedUnionClosed/Layers.lean) | The levels of a monotone weight, at the end of Section 3 |
| [Correlation.lean](WeightedUnionClosed/Correlation.lean) | Section 4: the correlation inequality |
| [Main.lean](WeightedUnionClosed/Main.lean) | Section 5: the main inequality |
| [Threshold.lean](WeightedUnionClosed/Threshold.lean) | Lemma 6.1 and the inequality in one variable at the end of the proof |
| [Dual.lean](WeightedUnionClosed/Dual.lean) | The proof of Theorem 2.1 from these parts |
| [Family.lean](WeightedUnionClosed/Family.lean) | The deduction of Theorem A from Theorem 2.1 by taking complements |
| [TheoremA.lean](WeightedUnionClosed/TheoremA.lean) | Theorem 2.1, Theorem A and the family of all subsets |
| [Classes.lean](WeightedUnionClosed/Classes.lean) | The deduction of Corollary 1.2 from Theorem A |
| [comparator.json](comparator.json) | The settings for `lake comparator` |
| [formalization.yaml](formalization.yaml) | Sources, authorship, use of AI, scope and review status |

The union of a family `F` is written `F.sup id`, and the partition in Corollary 1.2 is a `Finpartition` of it.

## Differences from the paper

* Lemma 3.1 is proved by induction for the weights of the law of $Y$, without a random process.
* The laws are not normalized, so the constants $Z$ and $N$ appear as factors.
* The proof of Lemma 6.1 uses slightly different estimates.
