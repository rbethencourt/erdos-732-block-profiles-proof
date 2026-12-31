module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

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

section Helpers

private lemma count_blockSizeProfile {V : Type*} [DecidableEq V]
    (H : Finset (Finset V)) (k : ℕ) :
    H.blockSizeProfile.count k = (H.filter (fun e => e.card = k)).card := by
  rw [Finset.blockSizeProfile, ← Multiset.coe_count, Multiset.sort_eq,
    Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
  simp only [Function.comp_def, eq_comm]
  rfl

private lemma card_zmod_filter_lt (p s : ℕ) [NeZero p] (hs : s ≤ p) :
    (Finset.univ.filter fun x : ZMod p => x.val < s).card = s := by
  have h : (Finset.univ.filter fun x : ZMod p => x.val < s) =
      Finset.univ.image (fun i : Fin s => (i.val : ZMod p)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, ZMod.natCast_zmod_val x⟩
    · rintro ⟨i, rfl⟩
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hs)]
      exact i.isLt
  rw [h, Finset.card_image_of_injective]
  · exact Fintype.card_fin s
  · intro i j hij
    apply Fin.ext
    have hval := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hs),
         ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hs)] at hval

private def linePts (p : ℕ) [Fact p.Prime] :
    Option (ZMod p) × ZMod p → Finset (ZMod p × ZMod p)
  | (some m, b) => Finset.univ.image fun x : ZMod p => (x, m * x + b)
  | (none, b) => Finset.univ.image fun y : ZMod p => (b, y)

private def shrunkLinePts (p : ℕ) [Fact p.Prime] (s : ℕ) :
    Option (ZMod p) × ZMod p → Finset (ZMod p × ZMod p)
  | (some m, b) =>
    (Finset.univ.filter fun x : ZMod p => x.val < s).image fun x : ZMod p => (x, m * x + b)
  | (none, b) =>
    (Finset.univ.filter fun y : ZMod p => y.val < s).image fun y : ZMod p => (b, y)

private lemma mem_linePts_iff (p : ℕ) [Fact p.Prime]
    (ℓ : Option (ZMod p) × ZMod p) (q : ZMod p × ZMod p) :
    q ∈ linePts p ℓ ↔
      match ℓ.1 with
      | some m => q.2 = m * q.1 + ℓ.2
      | none => q.1 = ℓ.2 := by
  rcases ℓ with ⟨_ | m, b⟩ <;> rcases q with ⟨x, y⟩ <;>
    simp only [linePts, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  · constructor
    · rintro ⟨_, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨y, rfl, rfl⟩
  · constructor
    · rintro ⟨_, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨x, rfl, rfl⟩

private lemma shrunkLinePts_subset_linePts (p : ℕ) [Fact p.Prime] (s : ℕ)
    (ℓ : Option (ZMod p) × ZMod p) :
    shrunkLinePts p s ℓ ⊆ linePts p ℓ := by
  rcases ℓ with ⟨_ | m, b⟩ <;>
    exact Finset.image_subset_image (Finset.filter_subset _ _)

private lemma card_shrunkLinePts (p s : ℕ) [Fact p.Prime] (hs : s ≤ p)
    (ℓ : Option (ZMod p) × ZMod p) :
    (shrunkLinePts p s ℓ).card = s := by
  rcases ℓ with ⟨_ | m, b⟩
  · simp only [shrunkLinePts]
    rw [Finset.card_image_of_injective]
    · exact card_zmod_filter_lt p s hs
    · intro y₁ y₂ h; exact (Prod.mk.inj h).2
  · simp only [shrunkLinePts]
    rw [Finset.card_image_of_injective]
    · exact card_zmod_filter_lt p s hs
    · intro x₁ x₂ h; exact (Prod.mk.inj h).1

private lemma existsUnique_linePts (p : ℕ) [Fact p.Prime]
    {u v : ZMod p × ZMod p} (huv : u ≠ v) :
    ∃! ℓ : Option (ZMod p) × ZMod p, u ∈ linePts p ℓ ∧ v ∈ linePts p ℓ := by
  by_cases hx : u.1 = v.1
  · refine ⟨(none, u.1), ?_, ?_⟩
    · simp [mem_linePts_iff, hx]
    · rintro ⟨_ | m, b⟩ ⟨hu, hv⟩
      · simp only [mem_linePts_iff] at hu hv
        exact Prod.ext rfl (hu.symm)
      · simp only [mem_linePts_iff] at hu hv
        have hy : u.2 = v.2 := by rw [hu, hv, hx]
        exact absurd (Prod.ext hx hy) huv
  · let m : ZMod p := (v.2 - u.2) / (v.1 - u.1)
    let b : ZMod p := u.2 - m * u.1
    have hsub : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    refine ⟨(some m, b), ?_, ?_⟩
    · simp only [mem_linePts_iff]
      refine ⟨by dsimp [b]; ring, ?_⟩
      dsimp [b, m]
      have hm : (v.2 - u.2) / (v.1 - u.1) * (v.1 - u.1) = v.2 - u.2 :=
        div_mul_cancel₀ _ hsub
      linear_combination -hm
    · rintro ⟨_ | m', b'⟩ ⟨hu, hv⟩
      · simp only [mem_linePts_iff] at hu hv
        exact absurd (hu.trans hv.symm) hx
      · simp only [mem_linePts_iff] at hu hv
        have h1 : m' * (v.1 - u.1) = v.2 - u.2 := by linear_combination hu - hv
        have hm' : m' = m := by
          dsimp [m]
          exact eq_div_of_mul_eq hsub h1
        have hb' : b' = b := by
          dsimp [b]
          rw [← hm']
          linear_combination -hu
        exact Prod.ext (congrArg some hm') hb'

private lemma eq_of_shrunkLinePts_eq (p s₁ s₂ : ℕ) [Fact p.Prime]
    {ℓ₁ ℓ₂ : Option (ZMod p) × ZMod p}
    (hs₁ : 2 ≤ s₁) (hs₁p : s₁ ≤ p)
    (heq : shrunkLinePts p s₁ ℓ₁ = shrunkLinePts p s₂ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have hcard : 1 < (shrunkLinePts p s₁ ℓ₁).card := by
    rw [card_shrunkLinePts p s₁ hs₁p]; omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard
  have h1u : u ∈ linePts p ℓ₁ := shrunkLinePts_subset_linePts p s₁ ℓ₁ hu
  have h1v : v ∈ linePts p ℓ₁ := shrunkLinePts_subset_linePts p s₁ ℓ₁ hv
  have h2u : u ∈ linePts p ℓ₂ := shrunkLinePts_subset_linePts p s₂ ℓ₂ (heq ▸ hu)
  have h2v : v ∈ linePts p ℓ₂ := shrunkLinePts_subset_linePts p s₂ ℓ₂ (heq ▸ hv)
  obtain ⟨ℓ₀, _, huniq⟩ := existsUnique_linePts p huv
  exact (huniq ℓ₁ ⟨h1u, h1v⟩).trans (huniq ℓ₂ ⟨h2u, h2v⟩).symm

private def planeEmb (p n : ℕ) [NeZero p] (hp : p * p ≤ n) : ZMod p × ZMod p ↪ Fin n where
  toFun q := ⟨q.1.val * p + q.2.val, by
    have h1 := q.1.val_lt
    have h2 := q.2.val_lt
    nlinarith⟩
  inj' q₁ q₂ h := by
    have hv : q₁.1.val * p + q₁.2.val = q₂.1.val * p + q₂.2.val := congrArg Fin.val h
    have h1 := q₁.1.val_lt; have h2 := q₁.2.val_lt
    have h3 := q₂.1.val_lt; have h4 := q₂.2.val_lt
    have hf1 : q₁.1.val = q₂.1.val := by nlinarith
    have hf2 : q₁.2.val = q₂.2.val := by nlinarith
    exact Prod.ext (ZMod.val_injective p hf1) (ZMod.val_injective p hf2)

private def shrinkBlocks {V : Type*} [DecidableEq V] (L L' : Finset V) : Finset (Finset V) :=
  insert L' (L.powersetCard 2 \ L'.powersetCard 2)

private lemma card_ge_two_of_mem_shrinkBlocks {V : Type*} [DecidableEq V]
    {L L' e : Finset V} (hL' : 2 ≤ L'.card) (he : e ∈ shrinkBlocks L L') :
    2 ≤ e.card := by
  simp only [shrinkBlocks, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_powersetCard] at he
  rcases he with rfl | ⟨⟨_, hc⟩, _⟩
  · exact hL'
  · omega

private lemma subset_of_mem_shrinkBlocks {V : Type*} [DecidableEq V]
    {L L' e : Finset V} (hsub : L' ⊆ L) (he : e ∈ shrinkBlocks L L') :
    e ⊆ L := by
  simp only [shrinkBlocks, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_powersetCard] at he
  rcases he with rfl | ⟨⟨hs, _⟩, _⟩
  · exact hsub
  · exact hs

private lemma existsUnique_mem_shrinkBlocks {V : Type*} [DecidableEq V]
    {L L' S : Finset V} (hsub : L' ⊆ L) (hSc : S.card = 2) (hSL : S ⊆ L) :
    ∃! e, e ∈ shrinkBlocks L L' ∧ S ⊆ e := by
  by_cases hSL' : S ⊆ L'
  · refine ⟨L', ⟨by simp [shrinkBlocks], hSL'⟩, ?_⟩
    rintro e ⟨he, hSe⟩
    simp only [shrinkBlocks, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_powersetCard] at he
    rcases he with rfl | ⟨⟨_, hec⟩, hnot⟩
    · rfl
    · have hEq : S = e := Finset.eq_of_subset_of_card_le hSe (by omega)
      exact absurd ⟨hEq ▸ hSL', by omega⟩ hnot
  · refine ⟨S, ?_, ?_⟩
    · simp [shrinkBlocks, hSL, hSc, hSL']
    · rintro e ⟨he, hSe⟩
      simp only [shrinkBlocks, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_powersetCard] at he
      rcases he with rfl | ⟨⟨_, hec⟩, _⟩
      · exact absurd hSe hSL'
      · exact (Finset.eq_of_subset_of_card_le hSe (by omega)).symm

private lemma mem_shrinkBlocks_and_card_eq_iff {V : Type*} [DecidableEq V]
    {L L' e : Finset V} {k : ℕ} (hk : 3 ≤ k) :
    (e ∈ shrinkBlocks L L' ∧ e.card = k) ↔ (e = L' ∧ L'.card = k) := by
  constructor
  · rintro ⟨he, hec⟩
    simp only [shrinkBlocks, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_powersetCard] at he
    rcases he with rfl | ⟨⟨_, h2⟩, _⟩
    · exact ⟨rfl, hec⟩
    · omega
  · rintro ⟨rfl, hc⟩
    exact ⟨by simp [shrinkBlocks], hc⟩

private def targetSize (p : ℕ) [Fact p.Prime] (a : Fin (p - 3) → Fin p) :
    Option (ZMod p) × ZMod p → ℕ
  | (some m, b) =>
    if h : m.val < p - 3 then
      if b.val < (a ⟨m.val, h⟩).val then m.val + 3 else p
    else p
  | (none, _) => p

private lemma targetSize_ge_three (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p)
    (a : Fin (p - 3) → Fin p) (ℓ : Option (ZMod p) × ZMod p) :
    3 ≤ targetSize p a ℓ := by
  rcases ℓ with ⟨_ | m, b⟩
  · dsimp [targetSize]; omega
  · dsimp [targetSize]; split_ifs <;> omega

private lemma targetSize_le (p : ℕ) [Fact p.Prime]
    (a : Fin (p - 3) → Fin p) (ℓ : Option (ZMod p) × ZMod p) :
    targetSize p a ℓ ≤ p := by
  rcases ℓ with ⟨_ | m, b⟩
  · rfl
  · dsimp [targetSize]; split_ifs <;> omega

private lemma targetSize_eq_iff (p : ℕ) [Fact p.Prime]
    (a : Fin (p - 3) → Fin p) (ℓ : Option (ZMod p) × ZMod p) (r : Fin (p - 3)) :
    targetSize p a ℓ = r.val + 3 ↔ ℓ.1 = some (r.val : ZMod p) ∧ ℓ.2.val < (a r).val := by
  rcases ℓ with ⟨_ | m, b⟩
  · simp only [targetSize, reduceCtorEq, false_and, iff_false]
    omega
  · dsimp only [targetSize]
    by_cases hm : m.val < p - 3
    · rw [dite_eq_left hm]
      by_cases hb : b.val < (a ⟨m.val, hm⟩).val
      · rw [ite_eq_left hb]
        constructor
        · intro heq
          have hmr : m.val = r.val := by omega
          have hmcast : m = (r.val : ZMod p) := by
            rw [← hmr, ZMod.natCast_zmod_val]
          have hfin : (⟨m.val, hm⟩ : Fin (p - 3)) = r := Fin.ext hmr
          exact ⟨congrArg some hmcast, hfin ▸ hb⟩
        · rintro ⟨hsome, hbr⟩
          have hmcast : m = (r.val : ZMod p) := Option.some.inj hsome
          have hmr : m.val = r.val := by
            rw [hmcast, ZMod.val_natCast_of_lt (by omega)]
          omega
      · rw [ite_eq_right hb]
        constructor
        · intro heq; omega
        · rintro ⟨hsome, hbr⟩
          have hmcast : m = (r.val : ZMod p) := Option.some.inj hsome
          have hmr : m.val = r.val := by
            rw [hmcast, ZMod.val_natCast_of_lt (by omega)]
          have hfin : (⟨m.val, hm⟩ : Fin (p - 3)) = r := Fin.ext hmr
          exact absurd (hfin ▸ hbr) hb
    · rw [dite_eq_right hm]
      constructor
      · intro heq; omega
      · rintro ⟨hsome, _⟩
        have hmcast : m = (r.val : ZMod p) := Option.some.inj hsome
        have hmr : m.val = r.val := by
          rw [hmcast, ZMod.val_natCast_of_lt (by omega)]
        omega

private def designOf (p n : ℕ) [Fact p.Prime] (hp : p * p ≤ n)
    (a : Fin (p - 3) → Fin p) : Finset (Finset (Fin n)) :=
  let ι := planeEmb p n hp
  let P : Finset (Fin n) := Finset.univ.map ι
  let outer : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard 2).filter fun S => ¬ S ⊆ P
  let lines : Finset (Finset (Fin n)) :=
    Finset.univ.biUnion fun ℓ =>
      shrinkBlocks ((linePts p ℓ).map ι) ((shrunkLinePts p (targetSize p a ℓ) ℓ).map ι)
  outer ∪ lines

private lemma isPairwiseBalancedDesign_designOf (p n : ℕ) [Fact p.Prime]
    (hp4 : 4 ≤ p) (hp : p * p ≤ n) (a : Fin (p - 3) → Fin p) :
    (designOf p n hp a).IsPairwiseBalancedDesign := by
  let ι := planeEmb p n hp
  let P : Finset (Fin n) := Finset.univ.map ι
  constructor
  · intro e he
    simp only [designOf, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at he
    rcases he with ⟨⟨_, hc⟩, _⟩ | ⟨ℓ, hℓ⟩
    · omega
    · refine card_ge_two_of_mem_shrinkBlocks ?_ hℓ
      rw [Finset.card_map, card_shrunkLinePts p _ (targetSize_le p a ℓ)]
      have := targetSize_ge_three p hp4 a ℓ
      omega
  · intro S hSc
    by_cases hSP : S ⊆ P
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hSc
      have hxP : x ∈ P := hSP (by simp)
      have hyP : y ∈ P := hSP (by simp)
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hxP
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hyP
      have huv : u ≠ v := fun h => hxy (congrArg ι h)
      obtain ⟨ℓ₀, ⟨hu₀, hv₀⟩, huniqℓ⟩ := existsUnique_linePts p huv
      have hSsub₀ : ({ι u, ι v} : Finset (Fin n)) ⊆ (linePts p ℓ₀).map ι := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact Finset.mem_map_of_mem ι hu₀
        · exact Finset.mem_map_of_mem ι hv₀
      have hsub₀ : (shrunkLinePts p (targetSize p a ℓ₀) ℓ₀).map ι ⊆ (linePts p ℓ₀).map ι :=
        Finset.map_subset_map.mpr (shrunkLinePts_subset_linePts p _ ℓ₀)
      obtain ⟨e₀, ⟨he₀mem, hSe₀⟩, he₀uniq⟩ :=
        existsUnique_mem_shrinkBlocks hsub₀ (Finset.card_pair hxy) hSsub₀
      refine ⟨e₀, ⟨?_, hSe₀⟩, ?_⟩
      · simp only [designOf, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact Or.inr ⟨ℓ₀, he₀mem⟩
      · rintro e ⟨he, hSe⟩
        simp only [designOf, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨_, hec⟩, hnot⟩ | ⟨ℓ, hℓ⟩
        · have hEq : ({ι u, ι v} : Finset (Fin n)) = e :=
            Finset.eq_of_subset_of_card_le hSe (by rw [Finset.card_pair hxy]; omega)
          exact absurd (hEq ▸ hSP) hnot
        · have hSsubℓ : ({ι u, ι v} : Finset (Fin n)) ⊆ (linePts p ℓ).map ι :=
            hSe.trans (subset_of_mem_shrinkBlocks
              (Finset.map_subset_map.mpr (shrunkLinePts_subset_linePts p _ ℓ)) hℓ)
          have huℓ : u ∈ linePts p ℓ := by
            have : ι u ∈ (linePts p ℓ).map ι := hSsubℓ (by simp)
            exact (Finset.mem_map' ι).mp this
          have hvℓ : v ∈ linePts p ℓ := by
            have : ι v ∈ (linePts p ℓ).map ι := hSsubℓ (by simp)
            exact (Finset.mem_map' ι).mp this
          have hℓeq : ℓ = ℓ₀ := huniqℓ ℓ ⟨huℓ, hvℓ⟩
          subst hℓeq
          exact he₀uniq e ⟨hℓ, hSe⟩
    · refine ⟨S, ⟨?_, Finset.Subset.rfl⟩, ?_⟩
      · simp only [designOf, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact Or.inl ⟨hSc, hSP⟩
      · rintro e ⟨he, hSe⟩
        simp only [designOf, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.mem_biUnion, Finset.mem_univ, true_and] at he
        rcases he with ⟨⟨_, hec⟩, _⟩ | ⟨ℓ, hℓ⟩
        · exact (Finset.eq_of_subset_of_card_le hSe (by omega)).symm
        · have hSL : S ⊆ (linePts p ℓ).map ι :=
            hSe.trans (subset_of_mem_shrinkBlocks
              (Finset.map_subset_map.mpr (shrunkLinePts_subset_linePts p _ ℓ)) hℓ)
          have hLP : (linePts p ℓ).map ι ⊆ P := Finset.map_subset_map.mpr (Finset.subset_univ _)
          exact absurd (hSL.trans hLP) hSP

private lemma count_blockSizeProfile_designOf (p n : ℕ) [Fact p.Prime]
    (hp4 : 4 ≤ p) (hp : p * p ≤ n) (a : Fin (p - 3) → Fin p) (r : Fin (p - 3)) :
    (designOf p n hp a).blockSizeProfile.count (r.val + 3) = (a r).val := by
  let ι := planeEmb p n hp
  rw [count_blockSizeProfile]
  have hfilt :
      (designOf p n hp a).filter (fun e => e.card = r.val + 3) =
      (Finset.univ.filter fun b : ZMod p => b.val < (a r).val).image
        fun b => (shrunkLinePts p (r.val + 3) (some (r.val : ZMod p), b)).map ι := by
    ext e
    simp only [Finset.mem_filter, designOf, Finset.mem_union, Finset.mem_powersetCard,
      Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨_, hec⟩, _⟩ | ⟨ℓ, hℓ⟩, hcard⟩
      · omega
      · obtain ⟨rfl, hlc⟩ := (mem_shrinkBlocks_and_card_eq_iff (by omega)).mp ⟨hℓ, hcard⟩
        rw [Finset.card_map, card_shrunkLinePts p _ (targetSize_le p a ℓ)] at hlc
        obtain ⟨h1, h2⟩ := (targetSize_eq_iff p a ℓ r).mp hlc
        refine ⟨ℓ.2, h2, ?_⟩
        have hℓeq : ℓ = (some (r.val : ZMod p), ℓ.2) := Prod.ext h1 rfl
        rw [hlc, hℓeq]
    · rintro ⟨b, hb, rfl⟩
      let ℓ : Option (ZMod p) × ZMod p := (some (r.val : ZMod p), b)
      have hts : targetSize p a ℓ = r.val + 3 := (targetSize_eq_iff p a ℓ r).mpr ⟨rfl, hb⟩
      refine ⟨Or.inr ⟨ℓ, ?_⟩, ?_⟩
      · rw [hts]
        exact Finset.mem_insert_self _ _
      · rw [Finset.card_map, card_shrunkLinePts p _ (by omega)]
  rw [hfilt, Finset.card_image_of_injective]
  · exact card_zmod_filter_lt p (a r).val (le_of_lt (a r).isLt)
  · intro b₁ b₂ heq
    have hpts : shrunkLinePts p (r.val + 3) (some (r.val : ZMod p), b₁) =
        shrunkLinePts p (r.val + 3) (some (r.val : ZMod p), b₂) :=
      Finset.map_injective ι heq
    exact (Prod.mk.inj (eq_of_shrunkLinePts_eq p (r.val + 3) (r.val + 3) (by omega) (by omega) hpts)).2

private lemma pow_le_card_blockSizeProfiles (p n : ℕ) (hp : p.Prime)
    (hp4 : 4 ≤ p) (hpn : p * p ≤ n) :
    p ^ (p - 3) ≤ (Hypergraph.blockSizeProfiles n).card := by
  have : Fact p.Prime := ⟨hp⟩
  let φ : (Fin (p - 3) → Fin p) → List ℕ := fun a => (designOf p n hpn a).blockSizeProfile
  have hinj : Function.Injective φ := by
    intro a b hab
    funext r
    apply Fin.ext
    have h := congrArg (List.count (r.val + 3)) hab
    dsimp [φ] at h
    rwa [count_blockSizeProfile_designOf p n hp4 hpn a r,
         count_blockSizeProfile_designOf p n hp4 hpn b r] at h
  have hsub : Finset.univ.image φ ⊆ Hypergraph.blockSizeProfiles n := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    simp only [Hypergraph.blockSizeProfiles, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset]
    refine ⟨designOf p n hpn a, ?_, rfl⟩
    exact ⟨fun e _ => Finset.mem_powerset.mpr (Finset.subset_univ e),
      isPairwiseBalancedDesign_designOf p n hp4 hpn a⟩
  calc p ^ (p - 3)
      = Fintype.card (Fin (p - 3) → Fin p) := by simp
    _ = (Finset.univ : Finset (Fin (p - 3) → Fin p)).card := rfl
    _ = (Finset.univ.image φ).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (Hypergraph.blockSizeProfiles n).card := Finset.card_le_card hsub

end Helpers

/--
Is there some constant $c>0$ such that for all large $n$ there are at least
$\exp(c n^{1/2}\log n)$ block-compatible sequences?

Alon has proved there are at least $2^{(\frac{1}{2}+o(1))n^{1/2}\log n}$ many sequences
which are block-compatible for $n$.
-/
theorem erdos_732.parts.ii :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    Real.exp (c * Real.sqrt n * Real.log n) ≤ (Hypergraph.blockSizeProfiles n).card := by
  refine ⟨1 / 12, by norm_num, Filter.eventually_atTop.mpr ⟨400, fun n hn => ?_⟩⟩
  let m := Nat.sqrt n
  have hm : 20 ≤ m := by
    rw [show m = Nat.sqrt n from rfl, Nat.le_sqrt]
    omega
  obtain ⟨p, hp, hpm_lt, hpm_le⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hp11 : 11 ≤ p := by omega
  have hpm : p ≤ m := by omega
  have hpn : p * p ≤ n := le_trans (Nat.mul_le_mul hpm hpm) (Nat.sqrt_le n)
  have hcard : p ^ (p - 3) ≤ (Hypergraph.blockSizeProfiles n).card :=
    pow_le_card_blockSizeProfiles p n hp (by omega) hpn
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ 2 * (p : ℝ) := by
    have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
    have hle : m + 1 ≤ 2 * p := by omega
    have hn_le : (n : ℝ) ≤ (2 * (p : ℝ)) ^ 2 := by
      have : n ≤ (2 * p) * (2 * p) := le_trans (le_of_lt hlt) (Nat.mul_le_mul hle hle)
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      linarith
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hn_le⟩
  have hsub_ge : Real.sqrt (n : ℝ) / 3 ≤ ((p - 3 : ℕ) : ℝ) := by
    have hnat : 2 * p ≤ 3 * (p - 3) := by omega
    have hreal : (2 : ℝ) * (p : ℝ) ≤ 3 * ((p - 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog_ge : Real.log (n : ℝ) / 4 ≤ Real.log (p : ℝ) := by
    have hnat : n ≤ p ^ 4 := by
      have hlt : n < (m + 1) * (m + 1) := Nat.lt_succ_sqrt n
      have hle : m + 1 ≤ 2 * p := by omega
      have h1 : n ≤ 4 * (p * p) := by
        have := le_trans (le_of_lt hlt) (Nat.mul_le_mul hle hle)
        nlinarith
      have h2 : 4 ≤ p * p := by nlinarith
      nlinarith
    have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hreal : (n : ℝ) ≤ (p : ℝ) ^ 4 := by exact_mod_cast hnat
    have hlog := Real.log_le_log hpos_n hreal
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hexp_arg : (1 / 12 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
      ((p - 3 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    have hsq_nn : 0 ≤ Real.sqrt (n : ℝ) / 3 := by positivity
    have hlg_nn : 0 ≤ Real.log (n : ℝ) / 4 := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith [Real.log_nonneg h1]
    have hmul := mul_le_mul hsub_ge hlog_ge hlg_nn (by positivity)
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  calc Real.exp ((1 / 12 : ℝ) * Real.sqrt (n : ℝ) * Real.log (n : ℝ))
      ≤ Real.exp (((p - 3 : ℕ) : ℝ) * Real.log (p : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ = (p : ℝ) ^ (p - 3) := by rw [Real.exp_nat_mul, Real.exp_log hp_pos]
    _ = ((p ^ (p - 3) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((Hypergraph.blockSizeProfiles n).card : ℝ) := by exact_mod_cast hcard

end Erdos732
