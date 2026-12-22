/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading
public import TauCeti.QuantumGroups.HalfAlgebra.Reversal

/-!
# The skew derivatives and the reversal on the multidegree components

The skew derivatives `Lᵢ` and `Rᵢ` of the half algebra lower the multidegree by the `i`th unit
vector, and vanish on the components whose `i`th coordinate is zero. The reversal preserves the
components.

## Main results

* `TauCeti.halfReverse_mem_halfGradedPiece_iff`: the reversal preserves multidegrees.
* `TauCeti.halfRemove_mem_halfGradedPiece`, `TauCeti.halfRemoveRight_mem_halfGradedPiece`: the skew
  derivatives lower multidegrees.
* `TauCeti.decompose_halfRemove`: the components of `Lᵢ x`.
-/

public section

noncomputable section

namespace TauCeti

open Finsupp

open TauCeti.GradedAlgebra (prod_mem_wordSpan wordSpan_induction)

variable {R I : Type*} [CommRing R] [DecidableEq I] {χ : I → I → R} {hχ : ∀ i j, χ i j = χ j i}

local notation "θ" => halfGenerator χ hχ
local notation "𝒜" => halfGradedPiece χ hχ

theorem halfReverse_mem_halfGradedPiece {ν : I →₀ ℕ} {x : Half χ hχ} (hx : x ∈ 𝒜 ν) :
    halfReverse χ hχ x ∈ 𝒜 ν := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  induction hx using wordSpan_induction with
  | word l hl =>
    subst hl
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, halfReverse_mul,
        halfReverse_generator]
      rw [add_comm]
      exact SetLike.mul_mem_graded ih (halfGenerator_mem_halfGradedPiece χ hχ j)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The reversal preserves multidegrees. -/
@[simp]
theorem halfReverse_mem_halfGradedPiece_iff {ν : I →₀ ℕ} {x : Half χ hχ} :
    halfReverse χ hχ x ∈ 𝒜 ν ↔ x ∈ 𝒜 ν :=
  ⟨fun h => by simpa using halfReverse_mem_halfGradedPiece h, halfReverse_mem_halfGradedPiece⟩

private theorem halfRemove_word (i : I) (l : List I) :
    (∀ γ, (l.map fun j => single j 1).sum = γ + single i 1 →
      halfRemove χ hχ i (l.map θ).prod ∈ 𝒜 γ) ∧
    ((l.map fun j => single j 1).sum i = 0 → halfRemove χ hχ i (l.map θ).prod = 0) := by
  have hmem (l : List I) : (l.map θ).prod ∈ 𝒜 (l.map fun j => single j 1).sum := by
    rw [halfGradedPiece_eq_wordSpan]
    exact prod_mem_wordSpan _ _ l
  induction l with
  | nil => simp
  | cons j l ih =>
    set μ := (l.map fun j => single j (1 : ℕ)).sum with hμ
    simp only [List.map_cons, List.sum_cons, List.prod_cons, SigmaDerivation.leibniz,
      halfRemove_generator, halfScale_generator, smul_mul_assoc, ← hμ]
    refine ⟨fun γ hγ => add_mem (Submodule.smul_mem _ _ ?_) ?_, fun h => ?_⟩
    · rcases Nat.eq_zero_or_pos (μ i) with h0 | h0
      · rw [ih.2 h0, mul_zero]; exact zero_mem _
      · have h1 : μ = (μ - single i 1) + single i 1 :=
          (tsub_add_cancel_of_le (single_le_iff.2 h0)).symm
        have h2 : γ = single j 1 + (μ - single i 1) := by
          refine add_right_cancel (b := single i 1) ?_
          rw [← hγ, add_assoc, ← h1]
        rw [h2]
        exact SetLike.mul_mem_graded (halfGenerator_mem_halfGradedPiece χ hχ j) (ih.1 _ h1)
    · by_cases hij : i = j
      · subst hij
        rw [add_comm] at hγ
        rw [ite_eq_left rfl, one_mul, ← add_right_cancel hγ]
        exact hmem l
      · rw [ite_eq_right hij, zero_mul]; exact zero_mem _
    · rw [add_apply] at h
      have hij : i ≠ j := by
        rintro rfl
        simp at h
      rw [ih.2 (by omega), ite_eq_right hij, zero_mul, mul_zero, smul_zero, add_zero]

/-- The left skew derivative `Lᵢ` lowers the multidegree by the `i`th unit vector. -/
theorem halfRemove_mem_halfGradedPiece {i : I} {γ : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ 𝒜 (γ + single i 1)) : halfRemove χ hχ i x ∈ 𝒜 γ := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  induction hx using wordSpan_induction with
  | word l hl => exact (halfRemove_word i l).1 γ hl
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The left skew derivative `Lᵢ` vanishes on the components with `i`th coordinate zero. -/
theorem halfRemove_eq_zero_of_mem_halfGradedPiece {i : I} {β : I →₀ ℕ} (hβ : β i = 0)
    {x : Half χ hχ} (hx : x ∈ 𝒜 β) : halfRemove χ hχ i x = 0 := by
  rw [halfGradedPiece_eq_wordSpan] at hx
  induction hx using wordSpan_induction with
  | word l hl => exact (halfRemove_word i l).2 (by rw [hl, hβ])
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- The right skew derivative `Rᵢ` lowers the multidegree by the `i`th unit vector. -/
theorem halfRemoveRight_mem_halfGradedPiece {i : I} {γ : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ 𝒜 (γ + single i 1)) : halfRemoveRight χ hχ i x ∈ 𝒜 γ := by
  rw [← halfReverse_mem_halfGradedPiece_iff, ← halfRemove_halfReverse]
  exact halfRemove_mem_halfGradedPiece (halfReverse_mem_halfGradedPiece hx)

/-- The right skew derivative `Rᵢ` vanishes on the components with `i`th coordinate zero. -/
theorem halfRemoveRight_eq_zero_of_mem_halfGradedPiece {i : I} {β : I →₀ ℕ} (hβ : β i = 0)
    {x : Half χ hχ} (hx : x ∈ 𝒜 β) : halfRemoveRight χ hχ i x = 0 := by
  rw [← (halfReverse χ hχ).map_eq_zero_iff, ← halfRemove_halfReverse]
  exact halfRemove_eq_zero_of_mem_halfGradedPiece hβ (halfReverse_mem_halfGradedPiece hx)

/-- The component of `Lᵢ x` in multidegree `γ` is `Lᵢ` of the component of `x` in multidegree
`γ + αᵢ`. -/
theorem decompose_halfRemove (i : I) (γ : I →₀ ℕ) (x : Half χ hχ) :
    (DirectSum.decompose 𝒜 (halfRemove χ hχ i x) γ : Half χ hχ) =
      halfRemove χ hχ i (DirectSum.decompose 𝒜 x (γ + single i 1)) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply,
      Submodule.coe_add, hx, hy]
  | @homogeneous δ x =>
    by_cases h : δ = γ + single i 1
    · subst h
      rw [DirectSum.decompose_of_mem_same 𝒜 x.property,
        DirectSum.decompose_of_mem_same 𝒜 (halfRemove_mem_halfGradedPiece x.property)]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 x.property h, map_zero]
      rcases Nat.eq_zero_or_pos (δ i) with h0 | h0
      · rw [halfRemove_eq_zero_of_mem_halfGradedPiece h0 x.property]; simp
      · have h1 : δ - single i 1 + single i 1 = δ := tsub_add_cancel_of_le (single_le_iff.2 h0)
        have h2 : (x : Half χ hχ) ∈ 𝒜 (δ - single i 1 + single i 1) := by rw [h1]; exact x.property
        exact DirectSum.decompose_of_mem_ne 𝒜 (halfRemove_mem_halfGradedPiece h2)
          fun h3 => h (by rw [← h3, h1])

private theorem halfRemove_pow_eq_zero (i : I) (n : ℕ) : ∀ {β : I →₀ ℕ} {x : Half χ hχ},
    β i = n → x ∈ 𝒜 β → (((halfRemove χ hχ i).toLinearMap ^ (n + 1) :
      Module.End R (Half χ hχ))) x = 0 := by
  induction n with
  | zero =>
    intro β x hβ hx
    simpa using halfRemove_eq_zero_of_mem_halfGradedPiece hβ hx
  | succ n ih =>
    intro β x hβ hx
    have h1 : β - single i 1 + single i 1 = β :=
      tsub_add_cancel_of_le (single_le_iff.2 (by omega))
    rw [pow_succ, mul_apply_eq_comp]
    exact ih (β := β - single i 1) (by simp [hβ])
      (halfRemove_mem_halfGradedPiece (by rw [h1]; exact hx))

/-- `Lᵢ` is nilpotent of order at most `βᵢ + 1` on the component of multidegree `β`. -/
theorem halfRemove_pow_eq_zero_of_mem_halfGradedPiece {i : I} {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ 𝒜 β) : ((halfRemove χ hχ i).toLinearMap ^ (β i + 1) :
      Module.End R (Half χ hχ)) x = 0 :=
  halfRemove_pow_eq_zero i _ rfl hx

/-- `Rᵢ` is nilpotent of order at most `βᵢ + 1` on the component of multidegree `β`. -/
theorem halfRemoveRight_pow_eq_zero_of_mem_halfGradedPiece {i : I} {β : I →₀ ℕ} {x : Half χ hχ}
    (hx : x ∈ 𝒜 β) : (halfRemoveRight χ hχ i ^ (β i + 1) : Module.End R (Half χ hχ)) x = 0 := by
  have h (n : ℕ) (x : Half χ hχ) : halfReverse χ hχ ((halfRemoveRight χ hχ i ^ n :
      Module.End R (Half χ hχ)) x) =
      ((halfRemove χ hχ i).toLinearMap ^ n : Module.End R (Half χ hχ)) (halfReverse χ hχ x) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]
      congr 1
      exact (halfRemove_halfReverse _ _ i x).symm
  rw [← (halfReverse χ hχ).map_eq_zero_iff, h]
  exact halfRemove_pow_eq_zero_of_mem_halfGradedPiece (halfReverse_mem_halfGradedPiece hx)

end TauCeti
