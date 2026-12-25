/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.AnnularRing.Eval.Basic
public import TauCeti.NumberTheory.Padics.AnnularRing.Gauge
import scripts.DocRoles

set_option doc.verso true

/-!
# Annulus evaluations and the $`T`-adic Tate gauge on $`H[1/T]`

This file compares the annulus evaluations {name}`TauCeti.AnnularRing.localizedEval₂` and
{name}`TauCeti.AnnularRing.localizedEval` with the $`T`-adic Tate gauge
{name}`TauCeti.Huber.awayNormedCommRing` of radius $`\alpha \in (0, 1)` on any localization
$`A = H[1/T]` away from $`T`.

Every annulus evaluation is continuous for the $`T`-adic Tate gauge of any radius
$`\alpha \in (0, 1)` ({forward}`TauCeti.AnnularRing.continuous_localizedEval₂_awayNormedCommRing`).
However, for evaluation at a point $`t` in a complete normed division ring $`K / \mathbb{Q}_p` with
$`p^{-1} < \|t\| < 1`:
* when $`\alpha = \|t\|`, evaluation is contractive:
  $`\|\operatorname{localizedEval}(t, x)\| \le \|x\|`
  ({forward}`TauCeti.AnnularRing.norm_localizedEval_le_of_eq`);
* when $`\alpha \ne \|t\|`, evaluation is not bounded by any constant multiple of the
  $`\alpha`-gauge norm, and in particular is not Lipschitz
  ({forward}`TauCeti.AnnularRing.not_exists_bound_localizedEval_of_ne`,
  {forward}`TauCeti.AnnularRing.not_lipschitzWith_localizedEval_of_ne`): for $`\alpha < \|t\|` the
  powers $`T^n` blow up $`(\|t\| / \alpha)^n`, while for $`\|t\| < \alpha` the negative powers
  $`T^{-n}` blow up $`(\alpha / \|t\|)^n`.

## Main results

* {forward}`TauCeti.AnnularRing.continuous_localizedEval₂_awayNormedCommRing`: continuity of
  {name (full := TauCeti.AnnularRing.localizedEval₂)}`localizedEval₂` for the $`\alpha`-gauge.
* {forward}`TauCeti.AnnularRing.norm_localizedEval_le_of_eq`: contractivity of
  {name (full := TauCeti.AnnularRing.localizedEval)}`localizedEval` for the $`\|t\|`-gauge.
* {forward}`TauCeti.AnnularRing.not_exists_bound_localizedEval_of_ne`,
  {forward}`TauCeti.AnnularRing.not_lipschitzWith_localizedEval_of_ne`: failure of boundedness and
  Lipschitz continuity when $`\alpha \ne \|t\|`.

## References

* R. Liu, D. Wan and L. Xiao, _The eigencurve over the boundary of weight space_, Duke Math. J.
  166 (2017), §§2–3.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.AnnularRing

section LocalizedEval₂

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedRing K] [CompleteSpace K]
  (f : ℤ_[p] →+* K) (hf : ∃ C : ℝ, ∀ a : ℤ_[p], ‖f a‖ ≤ C * ‖a‖)
  (t : Kˣ) (ht : ‖(t : K)‖ < 1) (htinv : ‖((t⁻¹ : Kˣ) : K)‖ < p)
  {A : Type*} [CommRing A] [Algebra (AnnularRing p) A]
  [IsLocalization.Away (T : AnnularRing p) A]

/-- Every annulus evaluation (a ring homomorphism from $`H[1/T]` to $`K`) is continuous for the
{name}`T`-adic Tate gauge of any radius $`\alpha \in (0, 1)`. -/
theorem continuous_localizedEval₂_awayNormedCommRing {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    letI := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
    Continuous (localizedEval₂ f hf t ht htinv (A := A)) := by
  let := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
  exact continuous_localizedEval₂ f hf t ht htinv
    (Huber.hasBasis_nhds_zero_awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors
      hα₀ hα₁)

end LocalizedEval₂

section LocalizedEval

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℚ_[p] K]
  [CompleteSpace K] {A : Type*} [CommRing A] [Algebra (AnnularRing p) A]
  [IsLocalization.Away (T : AnnularRing p) A]

/-- When the {name}`T`-gauge radius equals $`\|t\|`, evaluation at {lean}`t` is contractive:
$`\|\operatorname{localizedEval}(t, x)\| \le \|x\|`. -/
theorem norm_localizedEval_le_of_eq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (t : K) (ht₀ : (p : ℝ)⁻¹ < ‖t‖) (ht₁ : ‖t‖ < 1) (hα : α = ‖t‖) (x : A) :
    letI := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
    ‖localizedEval t ht₀ ht₁ x‖ ≤ ‖x‖ := by
  subst hα
  let := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
  rw [Huber.norm_awayNormedCommRing]
  set d := Huber.awayTateNormDatum
    (Huber.hasBasis_nhds_zero_awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors
      hα₀ hα₁)
    hα₀ hα₁
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨n, hmem, hnr⟩ := (Huber.tateNorm_lt_iff d).1 hr
  rw [Huber.awayTateNormDatum_pseudoUniformizer, Huber.awayTateNormDatum_ringOfDefinition] at hmem
  obtain ⟨a, ha⟩ := hmem
  have hx : x = (((IsLocalization.Away.algebraMap_isUnit (T : AnnularRing p)).unit ^ n : Aˣ) : A) *
      algebraMap (AnnularRing p) A a := by
    rw [← Units.inv_mul_eq_iff_eq_mul, ← zpow_neg]
    exact ha.symm
  have hr' : ‖t‖ ^ n < r := by simpa only [d, Huber.awayTateNormDatum_radius] using hnr
  calc ‖localizedEval t ht₀ ht₁ x‖
      = ‖t ^ n * eval t ht₀ ht₁ a‖ := by
        rw [hx, map_mul, localizedEval_T_zpow, localizedEval_algebraMap]
    _ = ‖t‖ ^ n * ‖eval t ht₀ ht₁ a‖ := by rw [norm_mul, norm_zpow]
    _ ≤ ‖t‖ ^ n := mul_le_of_le_one_right (zpow_nonneg (norm_nonneg _) _)
        (norm_eval_le_one ht₀ ht₁ a)
    _ < r := hr'

/-- For any {name}`T`-gauge radius $`\alpha \in (0, 1)` different from $`\|t\|`, evaluation at
{lean}`t` is not bounded by any constant multiple of the {lean}`α`-gauge norm (even though it is
continuous for the {name}`T`-adic topology): positive powers $`T^n` witness unboundedness when
$`\alpha < \|t\|`, and negative powers $`T^{-n}` witness it when $`\|t\| < \alpha`. -/
theorem not_exists_bound_localizedEval_of_ne {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (t : K) (ht₀ : (p : ℝ)⁻¹ < ‖t‖) (ht₁ : ‖t‖ < 1) (hne : α ≠ ‖t‖) :
    letI := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
    ¬ ∃ C : ℝ, ∀ x : A, ‖localizedEval t ht₀ ht₁ x‖ ≤ C * ‖x‖ := by
  let := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
  have : Nontrivial A := (algebraMap_injective (p := p) (A := A)).nontrivial
  have : NormOneClass A :=
    Huber.normOneClass_awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
  rintro ⟨C, hC⟩
  have htpos : 0 < ‖t‖ := (inv_pos.2 (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)).trans ht₀
  have hpow (k : ℤ) : ‖t‖ ^ k ≤ C * α ^ k := by
    set u : Aˣ := (IsLocalization.Away.algebraMap_isUnit (T : AnnularRing p)).unit
    have hnorm_u : ‖((u ^ k : Aˣ) : A)‖ = α ^ k := by
      have h1 := Huber.norm_pseudoUniformizer_zpow_mul_awayNormedCommRing
        (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁ k 1
      rw [mul_one, norm_one, mul_one] at h1
      exact h1
    have hc := hC ((u ^ k : Aˣ) : A)
    rw [hnorm_u] at hc
    rwa [localizedEval_T_zpow, norm_zpow] at hc
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨n, hn⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hα₀).2 hlt)).eventually_gt_atTop C).exists
    have hle : (‖t‖ / α) ^ n ≤ C := by
      rw [div_pow, div_le_iff₀ (pow_pos hα₀ n)]
      simpa only [zpow_natCast] using hpow (n : ℤ)
    exact hn.not_ge hle
  · obtain ⟨n, hn⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div htpos).2 hgt)).eventually_gt_atTop C).exists
    have h := hpow (-(n : ℤ))
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast] at h
    have hle : (α / ‖t‖) ^ n ≤ C := calc
      (α / ‖t‖) ^ n = α ^ n * (‖t‖ ^ n)⁻¹ := by rw [div_pow, div_eq_mul_inv]
      _ ≤ α ^ n * (C * (α ^ n)⁻¹) := mul_le_mul_of_nonneg_left h (pow_nonneg hα₀.le n)
      _ = C := by field_simp
    exact hn.not_ge hle

/-- In particular, evaluation at {lean}`t` is not Lipschitz for the {lean}`α`-gauge whenever
$`\alpha \ne \|t\|`. -/
theorem not_lipschitzWith_localizedEval_of_ne {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (t : K) (ht₀ : (p : ℝ)⁻¹ < ‖t‖) (ht₁ : ‖t‖ < 1) (hne : α ≠ ‖t‖) :
    letI := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
    ¬ ∃ L : NNReal, LipschitzWith L (localizedEval (A := A) t ht₀ ht₁) := by
  let := Huber.awayNormedCommRing (T : AnnularRing p) A T_mem_nonZeroDivisors hα₀ hα₁
  rintro ⟨L, hL⟩
  refine not_exists_bound_localizedEval_of_ne (A := A) hα₀ hα₁ t ht₀ ht₁ hne ⟨(L : ℝ), fun x ↦ ?_⟩
  have := hL.dist_le_mul x 0
  simpa only [map_zero, dist_zero_right] using this

end LocalizedEval

end TauCeti.AnnularRing
