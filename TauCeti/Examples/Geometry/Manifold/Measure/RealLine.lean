/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Measure.MemLpLoc
import TauCeti.Geometry.Manifold.Measure.SmoothDensity
import TauCeti.MeasureTheory.Function.MemLpLoc.NormInv
import TauCeti.MeasureTheory.Integral.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Examples: null sets, density measures and local $`L^p` on the real line

Checks for null sets, positive continuous density measures and local $`L^p` functions on a manifold
({name}`TauCeti.IsNullSet`, {name}`TauCeti.IsPositiveDensityMeasure`, {name}`TauCeti.MemLpLocM`), on
the real line seen as a manifold over itself.

* *Density measures.* Lebesgue measure $`dx` is a positive continuous density measure
  ({forward}`TauCeti.RealLineMeasureCheck.isPositiveDensityMeasure_volume`), and so are $`e^x dx`
  ({forward}`TauCeti.RealLineMeasureCheck.expMeasure`) and $`(2 + \sin x)\, dx`
  ({forward}`TauCeti.RealLineMeasureCheck.sinMeasure`). The density $`e^x` is unbounded, yet
  $`e^x dx` has the same null sets as $`dx`, namely the chartwise null sets
  ({forward}`TauCeti.RealLineMeasureCheck.isNullSet_iff_expMeasure_eq_zero`,
  {forward}`TauCeti.RealLineMeasureCheck.volume_eq_zero_iff_expMeasure_eq_zero`). Since
  $`1 \le 2 + \sin x \le 3`, the measures $`dx` and $`(2 + \sin x)\, dx` have the same global $`L^p`
  functions with equivalent norms ({forward}`TauCeti.RealLineMeasureCheck.memLp_sinMeasure_iff`,
  {forward}`TauCeti.RealLineMeasureCheck.eLpNorm_le_eLpNorm_sinMeasure`,
  {forward}`TauCeti.RealLineMeasureCheck.eLpNorm_sinMeasure_le`).
* *Local versus global $`L^p`.* The constant $`1` is locally $`L^p` for every $`p`, but for
  $`0 < p < \infty` it is not in $`L^p(e^x dx)`, since $`\int e^x \, dx = \infty`
  ({forward}`TauCeti.RealLineMeasureCheck.not_memLp_one_expMeasure`); at $`p = \infty` it is, with
  $`\|1\|_{L^{\infty}} = 1` ({forward}`TauCeti.RealLineMeasureCheck.eLpNorm_one_top_expMeasure`).
* *A singular power.* For finite $`p`, $`|x|^{-1/2}` is locally $`L^p` exactly when $`p < 2`
  ({forward}`TauCeti.RealLineMeasureCheck.memLpLocM_abs_rpow_neg_half_iff`), and is then locally
  $`L^p` in every chart of the $`C^1` maximal atlas
  ({forward}`TauCeti.RealLineMeasureCheck.memLpLoc_extend_abs_rpow_neg_half`).
* *Charts must be $`C^1` diffeomorphisms.* $`u(x) = |x|^{-1/3}` is locally $`L^2`
  ({forward}`TauCeti.RealLineMeasureCheck.memLpLocM_abs_rpow_neg_third`), with
  $`\int_{-1}^1 |x|^{-2/3} dx = 6`
  ({forward}`TauCeti.RealLineMeasureCheck.integral_abs_rpow_neg_two_thirds`). Composed with the
  homeomorphism $`y \mapsto y^3`, which is not a $`C^1` diffeomorphism at $`0`, it becomes
  $`|y|^{-1}` ({forward}`TauCeti.RealLineMeasureCheck.abs_rpow_neg_third_comp_cube`), which is not
  locally integrable ({forward}`TauCeti.RealLineMeasureCheck.not_memLpLoc_abs_inv`).
* *Null sets and preimages.* A point is null and the line is not
  ({forward}`TauCeti.RealLineMeasureCheck.isNullSet_singleton`,
  {forward}`TauCeti.RealLineMeasureCheck.not_isNullSet_univ`), so a constant map
  $`\mathbb{R} \to \mathbb{R}` has a non-null preimage of a null set
  ({forward}`TauCeti.RealLineMeasureCheck.not_isNullSet_preimage_const`). For the covering
  $`t \mapsto e^{2\pi i t}` of the circle, the preimage of the point $`1` is $`\mathbb{Z}`
  ({name (scope := "TauCeti.Analysis.SpecialFunctions.Complex.Circle.Basic")}`Real.preimage_fourierChar_one`),
  which is null ({forward}`TauCeti.RealLineMeasureCheck.isNullSet_range_intCast`).
-/

public section

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal Manifold Topology

namespace TauCeti.RealLineMeasureCheck

/-! ## Density measures on the line -/

/-- Lebesgue measure on the real line is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_volume :
    IsPositiveDensityMeasure 𝓘(ℝ, ℝ) (volume : Measure ℝ) :=
  hasSmoothPositiveDensity_volume.isPositiveDensityMeasure

/-- The measure $`e^x dx` on the real line. -/
def expMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (exp x)

/-- The measure $`(2 + \sin x)\, dx` on the real line. -/
def sinMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (2 + sin x)

/-- $`e^x dx` is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_expMeasure : IsPositiveDensityMeasure 𝓘(ℝ, ℝ) expMeasure :=
  isPositiveDensityMeasure_volume.withDensity continuous_exp exp_pos

/-- $`(2 + \sin x)\, dx` is a positive continuous density measure. -/
theorem isPositiveDensityMeasure_sinMeasure : IsPositiveDensityMeasure 𝓘(ℝ, ℝ) sinMeasure :=
  isPositiveDensityMeasure_volume.withDensity (continuous_const.add continuous_sin)
    fun x ↦ by linarith [neg_one_le_sin x]

/-- The null sets of $`e^x dx` are the chartwise null sets of the line. -/
theorem isNullSet_iff_expMeasure_eq_zero {s : Set ℝ} :
    IsNullSet 𝓘(ℝ, ℝ) s ↔ expMeasure s = 0 :=
  isPositiveDensityMeasure_expMeasure.isNullSet_iff_measure_eq_zero

/-- Although the density $`e^x` is unbounded, $`dx` and $`e^x dx` have the same null sets. -/
theorem volume_eq_zero_iff_expMeasure_eq_zero {s : Set ℝ} :
    volume s = 0 ↔ expMeasure s = 0 := by
  rw [← isNullSet_iff_expMeasure_eq_zero,
    isPositiveDensityMeasure_volume.isNullSet_iff_measure_eq_zero]

/-- $`dx \le (2 + \sin x) dx`, since $`1 \le 2 + \sin x`. -/
theorem volume_le_sinMeasure : (volume : Measure ℝ) ≤ sinMeasure := by
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure ℝ))]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 2 + sin x by linarith [neg_one_le_sin x])

/-- $`(2 + \sin x) dx \le 3 dx`, since $`2 + \sin x \le 3`. -/
theorem sinMeasure_le : sinMeasure ≤ (3 : ℝ≥0∞) • (volume : Measure ℝ) := by
  rw [← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun x ↦ ?_)
  have h := ENNReal.ofReal_le_ofReal (show 2 + sin x ≤ 3 by linarith [sin_le_one x])
  simpa using h

/-- $`dx` and $`(2 + \sin x)\, dx` have the same global $`L^p` functions. -/
theorem memLp_sinMeasure_iff {p : ℝ≥0∞} {u : ℝ → ℝ} :
    MemLp u p sinMeasure ↔ MemLp u p volume :=
  ⟨fun h ↦ h.of_measure_le_smul ENNReal.one_ne_top (by rw [one_smul]; exact volume_le_sinMeasure),
    fun h ↦ h.of_measure_le_smul (by simp) sinMeasure_le⟩

/-- The lower comparison of the $`L^p` norms of $`dx` and $`(2 + \sin x)\, dx`. -/
theorem eLpNorm_le_eLpNorm_sinMeasure {p : ℝ≥0∞} (u : ℝ → ℝ) :
    eLpNorm u p volume ≤ eLpNorm u p sinMeasure :=
  eLpNorm_mono_measure u volume_le_sinMeasure

/-- The upper comparison of the $`L^p` norms of $`(2 + \sin x)\, dx` and $`dx`. -/
theorem eLpNorm_sinMeasure_le {p : ℝ≥0∞} (u : ℝ → ℝ) :
    eLpNorm u p sinMeasure ≤ (3 : ℝ≥0∞) ^ (1 / p).toReal * eLpNorm u p volume :=
  eLpNorm_le_of_measure_le_smul sinMeasure_le

/-! ### Local versus global $`L^p` -/

/-- The total mass of $`e^x dx` is infinite. -/
theorem expMeasure_univ : expMeasure univ = ∞ := by
  refine top_le_iff.1 ?_
  calc (∞ : ℝ≥0∞) = volume (Ici (0 : ℝ)) := by simp
    _ ≤ expMeasure (Ici 0) := by
        rw [expMeasure, withDensity_apply _ measurableSet_Ici]
        calc volume (Ici (0 : ℝ)) = ∫⁻ _ in Ici (0 : ℝ), 1 := by simp
          _ ≤ ∫⁻ x in Ici (0 : ℝ), ENNReal.ofReal (exp x) := by
              refine setLIntegral_mono (by fun_prop) fun x hx ↦ ?_
              simpa using ENNReal.ofReal_le_ofReal (one_le_exp (mem_Ici.1 hx))
    _ ≤ expMeasure univ := measure_mono (subset_univ _)

/-- The constant $`1` is locally $`L^p` on the line for every {lean}`p`. -/
theorem memLpLocM_one {p : ℝ≥0∞} : MemLpLocM 𝓘(ℝ, ℝ) p (fun _ : ℝ ↦ (1 : ℝ)) :=
  memLpLocM_const 1

/-- For $`0 < p < \infty`, the constant $`1` is not in $`L^p(e^x dx)`. -/
theorem not_memLp_one_expMeasure {p : ℝ≥0∞} (_hp0 : p ≠ 0) (hp : p ≠ ∞) :
    ¬ MemLp (fun _ : ℝ ↦ (1 : ℝ)) p expMeasure := by
  rw [memLp_const_iff hp, expMeasure_univ]
  simp

/-- The $`L^{\infty}(e^x dx)` norm of the constant $`1` is $`1`. -/
theorem eLpNorm_one_top_expMeasure : eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) ∞ expMeasure = 1 := by
  have h : expMeasure ≠ 0 := fun h ↦ by simpa [h] using expMeasure_univ
  simp [eLpNorm_const _ ENNReal.top_ne_zero h]

/-! ### A singular power -/

/-- For finite {lean}`p`, $`|x|^{-1/2}` is locally $`L^p` on the line exactly when $`p < 2`. -/
theorem memLpLocM_abs_rpow_neg_half_iff {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLpLocM 𝓘(ℝ, ℝ) p (fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) ↔ p < 2 := by
  simp only [memLpLocM_modelWithCornersSelf_iff, ← Real.norm_eq_abs,
    memLpLoc_norm_rpow_iff Filter.univ_mem hp, Module.finrank_self, Nat.cast_one]
  rw [← ENNReal.toReal_lt_toReal hp (by simp), ENNReal.toReal_ofNat]
  constructor <;> intro h <;> linarith

/-- For $`p < 2`, $`|x|^{-1/2}` is locally $`L^p` in every chart of the $`C^1` maximal atlas of the
line, not only in the identity chart. -/
theorem memLpLoc_extend_abs_rpow_neg_half {p : ℝ≥0∞} (hp : p < 2)
    {e : OpenPartialHomeomorph ℝ ℝ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ) 1 ℝ) :
    MemLpLoc p (e.extend 𝓘(ℝ, ℝ)).target
      ((fun x : ℝ ↦ |x| ^ (-1 / 2 : ℝ)) ∘ (e.extend 𝓘(ℝ, ℝ)).symm) :=
  ((memLpLocM_abs_rpow_neg_half_iff (hp.trans_le le_top).ne).2 hp).memLpLoc_extend he

/-! ### Charts must be $`C^1` diffeomorphisms -/

/-- $`|x|^{-1/3}` is locally $`L^2` on the line. -/
theorem memLpLocM_abs_rpow_neg_third :
    MemLpLocM 𝓘(ℝ, ℝ) 2 (fun x : ℝ ↦ |x| ^ (-1 / 3 : ℝ)) := by
  simp only [memLpLocM_modelWithCornersSelf_iff, ← Real.norm_eq_abs,
    memLpLoc_norm_rpow_iff Filter.univ_mem ENNReal.ofNat_ne_top]
  norm_num

/-- $`\int_{-1}^1 |x|^{-2/3} dx = 6`. -/
theorem integral_abs_rpow_neg_two_thirds : ∫ x in (-1 : ℝ)..1, |x| ^ (-2 / 3 : ℝ) = 6 := by
  have h := integral_norm_rpow_ball (E := ℝ) (mu := volume) (s := -2 / 3) (by norm_num)
    zero_le_one
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at h
  simp only [Real.norm_eq_abs] at h
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo, h]
  norm_num [Real.volume_real_Ioo]

/-- Composing $`|x|^{-1/3}` with the homeomorphism $`y \mapsto y^3` gives $`|y|^{-1}`. -/
theorem abs_rpow_neg_third_comp_cube :
    (fun x : ℝ ↦ |x| ^ (-1 / 3 : ℝ)) ∘ (fun y : ℝ ↦ y ^ 3) = fun y ↦ |y|⁻¹ := by
  ext y
  simp only [Function.comp_apply, abs_pow]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg y)]
  norm_num [Real.rpow_neg_one]

/-- $`|y|^{-1}` is not locally integrable on the line. -/
theorem not_memLpLoc_abs_inv : ¬ MemLpLoc 1 univ (fun y : ℝ ↦ |y|⁻¹) := by
  simp only [← Real.norm_eq_abs]
  rw [memLpLoc_norm_inv_iff_lt_finrank Filter.univ_mem]
  simp

/-! ### Null sets and preimages -/

/-- A point of the line is null. -/
theorem isNullSet_singleton (c : ℝ) : IsNullSet 𝓘(ℝ, ℝ) ({c} : Set ℝ) :=
  (countable_singleton c).isNullSet

/-- The line itself is not null. -/
theorem not_isNullSet_univ : ¬ IsNullSet 𝓘(ℝ, ℝ) (univ : Set ℝ) := fun h ↦ by
  simpa using h.interior_eq_empty

/-- A constant map $`\mathbb{R} \to \mathbb{R}` has a non-null preimage of the null set
{lean}`({c} : Set ℝ)`. -/
theorem not_isNullSet_preimage_const (c : ℝ) :
    ¬ IsNullSet 𝓘(ℝ, ℝ) ((fun _ : ℝ ↦ c) ⁻¹' {c}) := by
  simpa using not_isNullSet_univ

/-- The integers form a null subset of the line. -/
theorem isNullSet_range_intCast : IsNullSet 𝓘(ℝ, ℝ) (range ((↑) : ℤ → ℝ)) :=
  (countable_range _).isNullSet

end TauCeti.RealLineMeasureCheck
