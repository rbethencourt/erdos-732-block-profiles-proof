module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Filter.AtTopBot.Defs

@[expose] public section

namespace Finset

variable {V : Type*} [DecidableEq V]

/-- A pairwise balanced design, permitting a block equal to the ground set. -/
def IsPairwiseBalancedDesign (H : Finset (Finset V)) : Prop :=
  (∀ e ∈ H, 2 ≤ e.card) ∧
    ∀ S : Finset V, S.card = 2 → ∃! e, e ∈ H ∧ S ⊆ e

/-- The nondecreasing block-size sequence, retaining repeated sizes. -/
def blockSizeProfile (H : Finset (Finset V)) : List ℕ :=
  (H.val.map Finset.card).sort (· ≤ ·)

end Finset

namespace Hypergraph

open scoped Classical in
/-- All block-size sequences of pairwise balanced designs on `n` labeled vertices. -/
noncomputable def blockSizeProfiles (n : ℕ) : Finset (List ℕ) :=
  (((Finset.univ : Finset (Fin n)).powerset.powerset).filter
    Finset.IsPairwiseBalancedDesign).image Finset.blockSizeProfile

end Hypergraph

namespace Erdos732

open Filter

/--
Is there some constant $c>0$ such that for all large $n$ there are at least
$\exp(c n^{1/2}\log n)$ block-compatible sequences?

Alon has proved there are at least $2^{(\frac{1}{2}+o(1))n^{1/2}\log n}$ many sequences
which are block-compatible for $n$.
-/
theorem erdos_732.parts.ii :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    Real.exp (c * Real.sqrt n * Real.log n) ≤ (Hypergraph.blockSizeProfiles n).card := by
  sorry

end Erdos732
