/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.AddHaar
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The embedding $`H^1(E, F) \to L^4(E, F)` in dimensions two to four

Let $`E` be a real inner product space of dimension $`d \in \{2, 3, 4\}` with its volume measure and
$`F` a real Hilbert space. A field $`u \in L^2(E, F)` with a weak derivative $`\nabla u \in L^2`
lies in $`L^4`, with Ladyzhenskaya's inequality

$`\|u\|_4 \le C(d) \|u\|_2^{1 - d / 4} \|\nabla u\|_2^{d / 4}`.

The constant $`C(d)` = {forward}`TauCeti.ladyzhenskayaConst` $`d` depends only on the dimension, and
$`C(2) = 1`. The norm $`\|\nabla u\|_2` is the $`L^2` norm of the pointwise operator norm of
$`\nabla u(x)`, a continuous $`\mathbb{R}`-linear map from $`E` to $`F`. The operator norm is at
most the Hilbert–Schmidt norm, so the inequality also holds with the Hilbert–Schmidt norm, for which
the classical constant in dimension two is $`2^{1 / 4}`. The two cases $`d = 2` and $`d = 3`, with
exponents $`(1 / 2, 1 / 2)` and $`(1 / 4, 3 / 4)`, are the ones used for the Navier–Stokes
equations. In the limiting case $`d = 4` the inequality is the Sobolev inequality
$`\|u\|_4 \le C(4) \|\nabla u\|_2`.

Let $`u(t)` be a family in $`H^1(E, F)`, the graph space {name}`TauCeti.WeakDerivStep` over
$`L^2(E, F)`, indexed by an arbitrary measure space. Integrating the inequality in $`t` gives

$`\|u\|_{L^{8/d}(L^4)} \le C(d) \|u\|_{L^{\infty}(L^2)}^{1 - d / 4} \|\nabla u\|_{L^2(L^2)}^{d / 4}`.

Hence the energy class $`L^{\infty}(L^2) \cap L^2(H^1)` lies in $`L^4(L^4)` in dimension two and in
$`L^{8/3}(L^4)` in dimension three.

## Main declarations

* {forward}`TauCeti.HasWeakFDerivOn.eLpNorm_four_le`, {forward}`TauCeti.HasWeakFDerivOn.memLp_four`:
  the inequality and the resulting membership in $`L^4`, with the constant
  {forward}`TauCeti.ladyzhenskayaConst`; the membership holds for every additive Haar measure.
* {forward}`TauCeti.WeakDerivStep.toLpFourL`: the embedding $`H^1(E, F) \to L^4(E, F)`, an instance
  of {name}`TauCeti.WeakDerivStep.toLpOfInterpolationL`.
* {forward}`TauCeti.WeakDerivStep.eLpNorm_toLpFourL_comp_le`,
  {forward}`TauCeti.WeakDerivStep.memLp_toLpFourL_comp`: the energy class lies in $`L^{8/d}(L^4)`.

## References

* O. A. Ladyzhenskaya, _The Mathematical Theory of Viscous Incompressible Flow_, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The constant $`C(d)` in Ladyzhenskaya's inequality
$`\|u\|_4 \le C(d) \|u\|_2^{1 - d / 4} \|\nabla u\|_2^{d / 4}`, for $`d \in \{2, 3, 4\}`. It is $`1`
for $`d = 2`, and otherwise the power $`d / 4` of the constant of the Sobolev inequality
$`\|u\|_{2^\star} \le C \|\nabla u\|_2`. -/
def ladyzhenskayaConst (d : ℕ) : ℝ≥0 := if d = 2 then 1 else sobolevConst d 2 ^ (d / 4 : ℝ)

/-- In dimension two Ladyzhenskaya's inequality holds with constant $`1`. -/
@[simp]
theorem ladyzhenskayaConst_two : ladyzhenskayaConst 2 = 1 := by
  simp [ladyzhenskayaConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem ladyzhenskayaConst_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    ladyzhenskayaConst d = sobolevConst d 2 ^ (d / 4 : ℝ) := by
  simp [ladyzhenskayaConst, hd]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- For $`d \le 4` the exponent $`d / 4` lies in $`[0, 1]`. -/
private theorem div_four_mem_Icc {d : ℕ} (hd : d ≤ 4) : (d / 4 : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, by rw [div_le_one four_pos]; exact_mod_cast hd⟩

/-- *Ladyzhenskaya's inequality* in dimension $`d \in \{2, 3, 4\}`: a field $`u \in L^2` with values
in a real Hilbert space and with a weak derivative $`U \in L^2` satisfies
$`\|u\|_4 \le C(d) \|u\|_2^{1 - d / 4} \|U\|_2^{d / 4}` with $`C(d)` =
{forward}`TauCeti.ladyzhenskayaConst` $`d`. -/
theorem HasWeakFDerivOn.eLpNorm_four_le (hd : finrank ℝ E ∈ Icc 2 4) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u 4 volume ≤ ladyzhenskayaConst (finrank ℝ E) *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / 4 : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / 4 : ℝ) := by
  have hθ := div_four_mem_Icc hd.2
  rcases hd.1.eq_or_lt with h2 | h3
  · rw [← h2, ladyzhenskayaConst_two, ENNReal.coe_one, one_mul, Nat.cast_ofNat,
      (by norm_num : (1 - 2 / 4 : ℝ) = 2⁻¹), (by norm_num : (2 / 4 : ℝ) = 2⁻¹)]
    exact ENNReal.sq_le_mul_iff.1 (hu.eLpNorm_four_sq_le_of_finrank_eq_two h2.symm hu2 hU)
  · rw [ladyzhenskayaConst_of_ne_two h3.ne', ENNReal.coe_rpow_of_nonneg _ hθ.1]
    have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast (by omega : finrank ℝ E ≠ 0)
    exact hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ (q := 4)
      (by rw [NNReal.coe_ofNat]; field_simp; norm_num) hu2 hU

/-- In dimension $`d \in \{2, 3, 4\}`, a field in $`L^2` with a weak derivative in $`L^2` lies in
$`L^4`, for every additive Haar measure {lean}`μ`: the three conditions are unchanged when {lean}`μ`
is rescaled to the volume. -/
theorem HasWeakFDerivOn.memLp_four (hd : finrank ℝ E ∈ Icc 2 4) {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : E → F} {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn μ ⊤ u U)
    (hu2 : MemLp u 2 μ) (hU : MemLp U 2 μ) : MemLp u 4 μ := by
  have hu2' := hu2.of_isAddHaarMeasure volume
  have hU' := hU.of_isAddHaarMeasure volume
  have hθ := div_four_mem_Icc hd.2
  have h4 : MemLp u 4 volume := (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    (((hu.of_isAddHaarMeasure volume).eLpNorm_four_le hd hu2' hU').trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hu2'.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 hU'.eLpNorm_ne_top)))
  exact h4.of_isAddHaarMeasure μ

namespace WeakDerivStep

variable [CompleteSpace F]

/-- A field in $`H^1(E, F)` lies in $`L^4` when {lean}`E` has dimension two, three or four. -/
theorem memLp_prev_four (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp (⇑(prev _ u)) 4 volume :=
  (hasWeakFDerivOn_base_prev _ u).memLp_four hd (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _)

/-- Ladyzhenskaya's inequality for a field in $`H^1(E, F)`. -/
private theorem eLpNorm_prev_four_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    eLpNorm (⇑(prev _ u)) 4 volume ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / 4 : ℝ) := by
  rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top, eLpNorm_restrict_coe_opens_top]
  exact (hasWeakFDerivOn_base_prev _ u).eLpNorm_four_le hd (Lp.memLp_of_restrict_coe_opens_top _)
    (Lp.memLp_of_restrict_coe_opens_top _)

/-- *The embedding $`H^1(E, F) \to L^4(E, F)`* in dimension $`d \in \{2, 3, 4\}`, given by
Ladyzhenskaya's inequality. -/
def toLpFourL (hd : finrank ℝ E ∈ Icc 2 4) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F 4 (volume : Measure E) :=
  toLpOfInterpolationL (div_four_mem_Icc hd.2) (ladyzhenskayaConst (finrank ℝ E))
    (eLpNorm_prev_four_le hd)

/-- The embedding into $`L^4` does not change the field. -/
theorem coeFn_toLpFourL (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(toLpFourL hd u) =ᵐ[volume] ⇑(prev _ u) :=
  coeFn_toLpOfInterpolationL _ u

/-- Ladyzhenskaya's inequality on $`H^1(E, F)`, in $`\mathbb{R}\ge0\infty`. -/
private theorem eNorm_toLpFourL_apply_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpFourL hd u‖ₑ ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / 4 : ℝ) :=
  eNorm_toLpOfInterpolationL_apply_le _ u

/-- *Ladyzhenskaya's inequality on $`H^1(E, F)`* in dimension $`d \in \{2, 3, 4\}`:
$`\|u\|_4 \le C(d) \|u\|_2^{1 - d / 4} \|\nabla u\|_2^{d / 4}`. -/
theorem norm_toLpFourL_apply_le (hd : finrank ℝ E ∈ Icc 2 4)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpFourL hd u‖ ≤ ladyzhenskayaConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (1 - finrank ℝ E / 4 : ℝ) * ‖weakFDeriv _ u‖ ^ (finrank ℝ E / 4 : ℝ) :=
  norm_toLpOfInterpolationL_apply_le _ u

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- *Parabolic interpolation in $`L^4`* in dimension $`d \in \{2, 3, 4\}`. An almost everywhere
strongly measurable family $`u(t)` in $`H^1(E, F)`, indexed by a measure space, satisfies
$`\|u\|_{L^{8/d}(L^4)} \le C(d) \|u\|_{L^{\infty}(L^2)}^{1 - d / 4} \|\nabla u\|_{L^2(L^2)}^{d / 4}`.
-/
theorem eLpNorm_toLpFourL_comp_le (hd : finrank ℝ E ∈ Icc 2 4) (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ toLpFourL hd (u t)) (8 / finrank ℝ E) ν ≤
      ladyzhenskayaConst (finrank ℝ E) *
        eLpNorm (fun t ↦ prev _ (u t)) ∞ ν ^ (1 - finrank ℝ E / 4 : ℝ) *
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 ν ^ (finrank ℝ E / 4 : ℝ) := by
  have hθ := div_four_mem_Icc hd.2
  refine eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le hθ ?_
    ((toLpFourL hd).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [prevL_apply] using (prevL _).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [weakFDerivL_apply] using
      (weakFDerivL _).continuous.comp_aestronglyMeasurable hu)
    (.of_forall fun t ↦ eNorm_toLpFourL_apply_le hd (u t))
  rw [ENNReal.inv_eight_div_natCast]
  simp

/-- *The energy class lies in $`L^{8/d}(L^4)`* in dimension $`d \in \{2, 3, 4\}`: an almost
everywhere strongly measurable family in $`H^1(E, F)` with $`u \in L^{\infty}(L^2)` and
$`\nabla u \in L^2(L^2)` lies in $`L^{8/d}(L^4)`. -/
theorem memLp_toLpFourL_comp (hd : finrank ℝ E ∈ Icc 2 4) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    MemLp (fun t ↦ toLpFourL hd (u t)) (8 / finrank ℝ E) ν := by
  have hθ := div_four_mem_Icc hd.2
  have hp : (8 / finrank ℝ E : ℝ≥0∞) ≠ 0 :=
    (ENNReal.div_pos (by norm_num) (ENNReal.natCast_ne_top _)).ne'
  exact (memLp_iff_eLpNorm_of_ne_zero hp).2
    ((eLpNorm_toLpFourL_comp_le hd hu).trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.2) hu2.eLpNorm_ne_top))
      (ENNReal.rpow_lt_top_of_nonneg hθ.1 hU.eLpNorm_ne_top)))

end WeakDerivStep

end TauCeti
