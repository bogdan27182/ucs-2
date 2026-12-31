module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions

`wt q S A` is the probability of the set `A` under the product law `π` of the paper, on the subsets of `S`:
every `i ∈ S` belongs to the random set independently with probability `q i`.
-/

@[expose] public section

open Finset

namespace WeightedUnionClosed

/-- The probability of `A ⊆ S` under the product law with probabilities `q i`, `i ∈ S`. -/
noncomputable def wt {ι : Type*} [DecidableEq ι] (q : ι → ℝ) (S A : Finset ι) : ℝ :=
  ∏ i ∈ S, if i ∈ A then q i else 1 - q i

variable {n : ℕ}

/-- The smallest member of `K` that contains `y` (and the full set if there is none). In the paper it is written
with a bar over `y`. -/
def cl (K : Finset (Finset (Fin n))) (y : Finset (Fin n)) : Finset (Fin n) :=
  {i | ∀ x ∈ K, y ⊆ x → i ∈ x}

/-- The down-set `H` of all subsets of members of `K`. -/
def low (K : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) := {y | ∃ x ∈ K, y ⊆ x}

/-- `G K i y` says that `i` lies in the smallest member of `K` that contains the elements of `y` below `i` and the
elements of `cl K y` above `i`. This is `G_i(y) = 1` in the paper. -/
def G (K : Finset (Finset (Fin n))) (i : Fin n) (y : Finset (Fin n)) : Prop :=
  i ∈ cl K ({j ∈ y | j < i} ∪ {j ∈ cl K y | i < j})

instance (K : Finset (Finset (Fin n))) (i : Fin n) (y : Finset (Fin n)) : Decidable (G K i y) := by
  unfold G; infer_instance

/-- `term q r = -(1 - r) ln (1 - r) - r ln ((1 - q) r / q)` is `L - k(r)` in the notation of the paper. -/
noncomputable def term (q r : ℝ) : ℝ :=
  -((1 - r) * Real.log (1 - r)) - r * Real.log ((1 - q) * r / q)

/-- The left side of the equation (1.1) that defines `s_*`. -/
noncomputable def crit (s : ℝ) : ℝ := s * ((1 + s) ^ (2 / s) - (1 + s) ^ ((1 + s) / s ^ 2))

end WeightedUnionClosed
