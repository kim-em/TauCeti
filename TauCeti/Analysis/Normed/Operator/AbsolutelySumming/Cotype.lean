/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Gaussian
public import TauCeti.Analysis.Normed.Module.RademacherSum.TypeCotype

import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Comparison
import TauCeti.Analysis.Normed.Module.GaussianSum.Rademacher
import TauCeti.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Cotype-2 summing bounds

Let $`Y` be a seminormed space of Rademacher cotype $`2` with constant $`C`, and let $`U`, a
continuous $`\mathbb{k}`-linear map from $`E` to $`Y`, be a bounded operator from a
finite-dimensional inner product space $`E` with orthonormal basis $`b` over
$`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}` (or any {name}`RCLike` field).

Passing to {name}`SeparationQuotient` of $`Y` for seminormed targets and combining the Gaussian
summing bound
({name}`ContinuousLinearMap.summingENorm_two_le_ofReal_one_add_norm_I_mul_gaussianSecondMoment`)
with Pisier's Gaussian-to-Rademacher comparison
({name}`TauCeti.gaussianSecondMoment_le_two_mul_rademacherSecondMoment`) yields Pisier's cotype-$`2`
summing bounds (Pisier, Theorem 3.9):
$`\pi_2(U) \le (1 + \|I\|) \cdot (2 \cdot C \cdot t) \cdot R_2(U \circ b)` (with $`I` the imaginary
unit {name}`RCLike.I` of $`\mathbb{k}`) whenever
$`C \cdot \sqrt{\int_{|r| > t} r^2 \, d\gamma_1} \le 1 / 2`, specializing to
$`\pi_2(U) \le 2 \cdot C \cdot t \cdot R_2(U \circ b)` over $`\mathbb{R}` and to
$`\pi_2(U) \le 4 \cdot C \cdot t \cdot R_2(U \circ b)` and
$`\pi_2(U) \le 16 \cdot C^2 \cdot R_2(U \circ b)` over any {name}`RCLike` field, while
$`t = 2 \sqrt{3} C` gives the sharper real bound $`\pi_2(U) \le 4 \sqrt{3} C^2 R_2(U e_i)` for
seminormed $`Y`.

## Main declarations

* {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_one_add_norm_I_mul_rademacherSecondMoment`:
  unified {name}`RCLike` threshold-form cotype-$`2` summing bound retaining the factor $`1 + \|I\|`.
* {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_two_mul_rademacherSecondMoment`,
  {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_four_mul_rademacherSecondMoment`:
  threshold-form cotype-$`2` summing bounds over $`\mathbb{R}` and over any {name}`RCLike` field.
* {forward}`ContinuousLinearMap.summingENorm_two_le_ofReal_sixteen_mul_sq_mul_rademacherSecondMoment`:
  explicit-constant cotype-$`2` summing bound $`\pi_2(U) \le 16 \cdot C^2 \cdot R_2(U \circ b)` over
  any {name}`RCLike` field.
* {forward}`ContinuousLinearMap.summingENorm_two_le_mul_rademacherSecondMoment_of_hasGaussianCotype`,
  {forward}`ContinuousLinearMap.summingENorm_two_le_mul_rademacherSecondMoment_of_hasCotype`:
  $`\pi_2(U) \le 4 \sqrt{3} C^2 R_2(U e_i)` over $`\mathbb{R}`.

## References

* G. Pisier, _Factorization of Linear Operators and Geometry of Banach Spaces_,
  §3, Theorem 3.9, pp. 36–37.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti
open scoped BigOperators ENNReal NNReal

namespace ContinuousLinearMap

/-- *Pisier's cotype-$`2` summing bound (unified {name}`RCLike` threshold form).* If {lean}`Y` has
Rademacher cotype $`2` with constant {lean}`C` and
$`C \cdot \sqrt{\int_{|r| > t} r^2 \, d\gamma_1} \le 1 / 2`, then every bounded {lean}`𝕜`-linear
operator {lean}`U : E →L[𝕜] Y` from an inner product space with a finite orthonormal basis {lean}`b`
satisfies $`\pi_2(U) \le (1 + \|I\|) \cdot (2 \cdot C \cdot t) \cdot R_2(U \circ b)` (with $`I` the
imaginary unit {name}`RCLike.I` of $`\mathbb{k}`). -/
theorem summingENorm_two_le_ofReal_one_add_norm_I_mul_rademacherSecondMoment
    {𝕜 ι E Y : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {C : ℝ≥0} (hY : HasCotype Y 2 C) {t : ℝ}
    (ht : (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2)
    (b : OrthonormalBasis ι 𝕜 E) (U : E →L[𝕜] Y) :
    U.summingENorm 2 ≤
      ENNReal.ofReal ((1 + ‖(RCLike.I : 𝕜)‖) * (2 * C * t) * rademacherSecondMoment (U ∘ b)) := by
  let : NormedSpace ℝ (SeparationQuotient Y) :=
    NormedSpace.restrictScalars ℝ 𝕜 (SeparationQuotient Y)
  let Uq : E →L[𝕜] SeparationQuotient Y := (SeparationQuotient.mkCLM 𝕜 Y).comp U
  have hYq : HasGaussianCotype (SeparationQuotient Y) 2 C :=
    hY.separationQuotient.hasGaussianCotype_two
  have hrad : rademacherSecondMoment (Uq ∘ b) = rademacherSecondMoment (U ∘ b) := by
    simp [Uq, Function.comp_def]
  rw [← summingENorm_comp_separationQuotient U, ← hrad]
  refine (Uq.summingENorm_two_le_ofReal_one_add_norm_I_mul_gaussianSecondMoment hYq b).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hG := gaussianSecondMoment_le_two_mul_rademacherSecondMoment hYq ht (Uq ∘ b)
  calc
    (1 + ‖(RCLike.I : 𝕜)‖) * (C : ℝ) * gaussianSecondMoment (Uq ∘ b)
        ≤ (1 + ‖(RCLike.I : 𝕜)‖) * C * (2 * t * rademacherSecondMoment (Uq ∘ b)) := by gcongr
    _ = (1 + ‖(RCLike.I : 𝕜)‖) * (2 * C * t) * rademacherSecondMoment (Uq ∘ b) := by ring

/-- *Pisier's cotype-$`2` summing bound (real case, threshold form).* If {lean}`Y` has Rademacher
cotype $`2` with constant {lean}`C` and $`C \cdot \sqrt{\int_{|r| > t} r^2 \, d\gamma_1} \le 1 / 2`,
then every bounded real-linear operator {lean}`U : E →L[ℝ] Y` from an inner product space with a
finite orthonormal basis {lean}`b` satisfies $`\pi_2(U) \le 2 \cdot C \cdot t \cdot R_2(U \circ b)`.
-/
theorem summingENorm_two_le_ofReal_two_mul_rademacherSecondMoment
    {ι E Y : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : ℝ≥0} (hY : HasCotype Y 2 C) {t : ℝ}
    (ht : (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2)
    (b : OrthonormalBasis ι ℝ E) (U : E →L[ℝ] Y) :
    U.summingENorm 2 ≤ ENNReal.ofReal (2 * C * t * rademacherSecondMoment (U ∘ b)) := by
  simpa [RCLike.norm_I] using
    summingENorm_two_le_ofReal_one_add_norm_I_mul_rademacherSecondMoment hY ht b U

/-- *Pisier's cotype-$`2` summing bound ({name}`RCLike` case, threshold form).* If {lean}`Y` has
Rademacher cotype $`2` with constant {lean}`C` and
$`C \cdot \sqrt{\int_{|r| > t} r^2 \, d\gamma_1} \le 1 / 2`, then every bounded {lean}`𝕜`-linear
operator {lean}`U : E →L[𝕜] Y` from an inner product space with a finite orthonormal basis {lean}`b`
satisfies $`\pi_2(U) \le 4 \cdot C \cdot t \cdot R_2(U \circ b)`. -/
theorem summingENorm_two_le_ofReal_four_mul_rademacherSecondMoment
    {𝕜 ι E Y : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {C : ℝ≥0} (hY : HasCotype Y 2 C) {t : ℝ}
    (ht : (C : ℝ) * √(∫ r in {r : ℝ | t < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2)
    (b : OrthonormalBasis ι 𝕜 E) (U : E →L[𝕜] Y) :
    U.summingENorm 2 ≤ ENNReal.ofReal (4 * C * t * rademacherSecondMoment (U ∘ b)) := by
  refine (summingENorm_two_le_ofReal_one_add_norm_I_mul_rademacherSecondMoment hY ht b U).trans ?_
  rcases le_or_gt t 0 with ht0 | ht_neg
  · have h1 : (1 + ‖(RCLike.I : 𝕜)‖) * (2 * C * t) * rademacherSecondMoment (U ∘ b) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht0))
        (rademacherSecondMoment_nonneg _)
    simp [ENNReal.ofReal_of_nonpos h1]
  · apply ENNReal.ofReal_le_ofReal
    have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := RCLike.norm_I_le_one
    have hnonneg : 0 ≤ (C : ℝ) * t * rademacherSecondMoment (U ∘ b) :=
      mul_nonneg (mul_nonneg C.val_nonneg ht_neg.le) (rademacherSecondMoment_nonneg _)
    nlinarith

/-- *Pisier's cotype-$`2` summing bound ({name}`RCLike` case, explicit constant).* If {lean}`Y` has
Rademacher cotype $`2` with constant {lean}`C`, then every bounded {lean}`𝕜`-linear operator
{lean}`U : E →L[𝕜] Y` from an inner product space with a finite orthonormal basis {lean}`b`
satisfies $`\pi_2(U) \le 16 \cdot C^2 \cdot R_2(U \circ b)`. -/
theorem summingENorm_two_le_ofReal_sixteen_mul_sq_mul_rademacherSecondMoment
    {𝕜 ι E Y : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {C : ℝ≥0} (hY : HasCotype Y 2 C)
    (b : OrthonormalBasis ι 𝕜 E) (U : E →L[𝕜] Y) :
    U.summingENorm 2 ≤ ENNReal.ofReal (16 * (C : ℝ) ^ 2 * rademacherSecondMoment (U ∘ b)) := by
  rcases eq_or_ne C 0 with rfl | hC
  · simpa using summingENorm_two_le_ofReal_four_mul_rademacherSecondMoment hY (t := 0) (by simp) b U
  have : 0 < (C : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hC)
  have ht : (C : ℝ) * √(∫ r in {r : ℝ | 4 * (C : ℝ) < |r|}, r ^ 2 ∂gaussianReal 0 1) ≤ 1 / 2 :=
    mul_sqrt_setIntegral_sq_tail_gaussianReal_le (by positivity) (by
      rw [show (C : ℝ) * √3 / (4 * C) = √3 / 4 by field_simp]
      have h3 : √3 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith)
  exact (summingENorm_two_le_ofReal_four_mul_rademacherSecondMoment hY ht b U).trans_eq (by ring_nf)

section RademacherSecondMoment

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ℝ≥0}

/-- *The $`2`-summing norm under Gaussian cotype $`2`, by Rademacher averages.* If {lean}`Y` has
Gaussian cotype $`2` with constant {lean}`C`, every operator {lean}`U` from a real inner product
space with orthonormal basis $`(e_i)` into {lean}`Y` satisfies
$`\pi_2(U) \le 4 \sqrt{3} C^2 R_2(U e_i)`. -/
theorem summingENorm_two_le_mul_rademacherSecondMoment_of_hasGaussianCotype
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : E →L[ℝ] Y) (b : OrthonormalBasis ι ℝ E) (h : HasGaussianCotype Y 2 C) :
    U.summingENorm 2 ≤
      ENNReal.ofReal (4 * √3 * C ^ 2 * rademacherSecondMoment fun i ↦ U (b i)) := by
  refine (U.summingENorm_two_le_of_hasGaussianCotype b h).trans (ENNReal.ofReal_le_ofReal ?_)
  calc (C : ℝ) * gaussianSecondMoment (fun i ↦ U (b i))
      ≤ C * (4 * √3 * C * rademacherSecondMoment fun i ↦ U (b i)) :=
        mul_le_mul_of_nonneg_left (h.gaussianSecondMoment_le _) C.coe_nonneg
    _ = _ := by ring

/-- *The cotype-$`2` summing bound.* If {lean}`Y` has Rademacher cotype $`2` with constant
{lean}`C`, every operator {lean}`U` from a real inner product space with orthonormal basis $`(e_i)`
into a seminormed space {lean}`Y` satisfies $`\pi_2(U) \le 4 \sqrt{3} C^2 R_2(U e_i)`, with a
constant independent of the dimension. -/
theorem summingENorm_two_le_mul_rademacherSecondMoment_of_hasCotype
    {Y : Type*} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : E →L[ℝ] Y) (b : OrthonormalBasis ι ℝ E) (h : HasCotype Y 2 C) :
    U.summingENorm 2 ≤
      ENNReal.ofReal (4 * √3 * C ^ 2 * rademacherSecondMoment fun i ↦ U (b i)) := by
  let Uq : E →L[ℝ] SeparationQuotient Y := (SeparationQuotient.mkCLM ℝ Y).comp U
  have hrad : rademacherSecondMoment (fun i ↦ Uq (b i)) =
      rademacherSecondMoment (fun i ↦ U (b i)) := by
    simp [Uq]
  rw [← summingENorm_comp_separationQuotient U, ← hrad]
  exact Uq.summingENorm_two_le_mul_rademacherSecondMoment_of_hasGaussianCotype b
    h.separationQuotient.hasGaussianCotype_two

end RademacherSecondMoment

end ContinuousLinearMap
