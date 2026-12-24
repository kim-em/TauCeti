/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GraphStep.Basic
public import TauCeti.Data.ENNReal.Inv
import TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The embedding $`H^1(E, F) \to L^{2 + 4 / d}(E, F)` and the energy class

Let $`E` be a real inner product space of dimension $`d \ge 2` with its volume measure and $`F` a
real Hilbert space. A field $`u \in L^2(E, F)` with a weak derivative $`\nabla u \in L^2` lies in
$`L^q`, $`q = 2 + 4 / d`, with the Gagliardo–Nirenberg inequality

$`\|u\|_q \le C(d) \|u\|_2^{2 / (d + 2)} \|\nabla u\|_2^{d / (d + 2)}`.

The constant $`C(d)`, given by {forward}`TauCeti.energyClassConst` at $`d` depends only on the
dimension, and $`C(2) = 1`. The norm $`\|\nabla u\|_2` is the $`L^2` norm of the pointwise operator
norm of $`\nabla u(x)`, a continuous $`\mathbb{R}`-linear map from $`E` to $`F`. In dimension two
$`q = 4` and this is Ladyzhenskaya's inequality; in dimension three $`q = 10 / 3`.

The exponent $`q = 2 + 4 / d` is the one for which the energy class
$`L^\infty(0, T; L^2) \cap L^2(0, T; H^1)` of the Navier–Stokes equations lies in $`L^q` of
space-time: since $`q(d / (d + 2)) = 2`, integrating the $`q`-th power of the inequality in time
gives, for a family $`u(t)` in $`H^1(E, F)` indexed by an arbitrary measure space,

$`\|u\|_{L^q(L^q)} \le C(d) \|u\|_{L^\infty(L^2)}^{2 / (d + 2)} \|\nabla u\|_{L^2(L^2)}^{d / (d + 2)}`.

For real-valued functions in $`W^{1,2}_0(\Omega)` the same space-time bound is
{name}`TauCeti.W1p0.exists_memLp_prod_ae_ae_eq_value` in dimension at least three. This file treats
fields with values in a Hilbert space, in every dimension $`d \ge 2`, through the graph space
{name}`TauCeti.WeakDerivStep` over $`L^2(E, F)`.

## Main declarations

* {forward}`TauCeti.HasWeakFDerivOn.eLpNorm_two_add_four_div_le`,
  {forward}`TauCeti.HasWeakFDerivOn.memLp_two_add_four_div`: the inequality and the resulting
  membership in $`L^{2 + 4 / d}`, with the constant {forward}`TauCeti.energyClassConst`.
* {forward}`TauCeti.WeakDerivStep.toLpTwoAddFourDivL`: the embedding
  $`H^1(E, F) \to L^{2 + 4 / d}(E, F)`, an instance of
  {name}`TauCeti.WeakDerivStep.toLpOfInterpolationL`.
* {forward}`TauCeti.WeakDerivStep.eLpNorm_toLpTwoAddFourDivL_comp_le`,
  {forward}`TauCeti.WeakDerivStep.memLp_toLpTwoAddFourDivL_comp`: the energy class lies in
  $`L^{2 + 4 / d}(L^{2 + 4 / d})`.

## Implementation notes

As for the $`L^4` embedding {name}`TauCeti.WeakDerivStep.toLpFourL` in
{module}`TauCeti.Analysis.Sobolev.Ladyzhenskaya.Embedding`, the embedding
{forward}`TauCeti.WeakDerivStep.toLpTwoAddFourDivL` is built by
{name}`TauCeti.WeakDerivStep.toLpOfInterpolationL` from the interpolation inequality, and the
space-time bound {forward}`TauCeti.WeakDerivStep.eLpNorm_toLpTwoAddFourDivL_comp_le` is the case
$`p_0 = \infty`, $`p_1 = 2` of
{name}`MeasureTheory.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le`.

## References

* O. A. Ladyzhenskaya, _The Mathematical Theory of Viscous Incompressible Flow_, 2nd ed.,
  Gordon and Breach, 1969, Chapter 1, §1.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorem A.26.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

/-- The constant $`C(d)` in the Gagliardo–Nirenberg inequality
$`\|u\|_{2 + 4 / d} \le C(d) \|u\|_2^{2 / (d + 2)} \|\nabla u\|_2^{d / (d + 2)}`, for $`d \ge 2`. It
is $`1` for $`d = 2`, where the inequality is Ladyzhenskaya's, and otherwise the power
$`d / (d + 2)` of the constant of the Sobolev inequality $`\|u\|_{2^\star} \le C \|\nabla u\|_2`. -/
def energyClassConst (d : ℕ) : ℝ≥0 :=
  if d = 2 then 1 else sobolevConst d 2 ^ (d / (d + 2) : ℝ)

/-- In dimension two the inequality holds with constant $`1`. -/
@[simp]
theorem energyClassConst_two : energyClassConst 2 = 1 := by
  simp [energyClassConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem energyClassConst_of_ne_two {d : ℕ} (hd : d ≠ 2) :
    energyClassConst d = sobolevConst d 2 ^ (d / (d + 2) : ℝ) := by
  simp [energyClassConst, hd]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- *The Gagliardo–Nirenberg inequality in $`L^{2 + 4 / d}`* in dimension $`d \ge 2`: a field
$`u \in L^2` with values in a real Hilbert space and with a weak derivative $`U \in L^2` satisfies
$`\|u\|_{2 + 4 / d} \le C(d) \|u\|_2^{2 / (d + 2)} \|U\|_2^{d / (d + 2)}` with
$`C(d)`, given by {forward}`TauCeti.energyClassConst` at $`d`. -/
theorem HasWeakFDerivOn.eLpNorm_two_add_four_div_le (hd : 2 ≤ finrank ℝ E) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u (2 + 4 / finrank ℝ E) volume ≤ energyClassConst (finrank ℝ E) *
      eLpNorm u 2 volume ^ (2 / (finrank ℝ E + 2) : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rcases hd.eq_or_lt with h2 | h3
  · have h := hu.eLpNorm_four_le ⟨hd, by omega⟩ hu2 hU
    rw [← h2] at h ⊢
    rw [Nat.cast_ofNat, ← (ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top).2
      (by norm_num : (2 : ℝ≥0∞) * 2 = 4)]
    norm_num at h ⊢
    exact h
  · have hd0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
    have hθ : (finrank ℝ E / (finrank ℝ E + 2) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    have hq : ((2 + 4 / finrank ℝ E : ℝ≥0) : ℝ≥0∞) = 2 + 4 / finrank ℝ E := by
      push_cast [ENNReal.coe_div (by exact_mod_cast hd0.ne' : (finrank ℝ E : ℝ≥0) ≠ 0)]
      rfl
    have h1θ : 1 - (finrank ℝ E / (finrank ℝ E + 2) : ℝ) = 2 / (finrank ℝ E + 2) := by
      field_simp
      ring
    have h := hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ
      (q := 2 + 4 / finrank ℝ E) (by push_cast; field_simp; ring) hu2 hU
    rw [hq, ← ENNReal.coe_rpow_of_nonneg _ hθ.1, ← energyClassConst_of_ne_two h3.ne', h1θ] at h
    exact h

/-- In dimension $`d \ge 2`, a field in $`L^2` with a weak derivative in $`L^2` lies in
$`L^{2 + 4 / d}`. -/
theorem HasWeakFDerivOn.memLp_two_add_four_div (hd : 2 ≤ finrank ℝ E) {u : E → F}
    {U : E → E →L[ℝ] F} (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    MemLp u (2 + 4 / finrank ℝ E) := by
  refine (memLp_iff_eLpNorm_of_ne_zero (by simp)).2
    ((hu.eLpNorm_two_add_four_div_le hd hu2 hU).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top ?_) ?_))
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top

namespace WeakDerivStep

variable [CompleteSpace F]

/-- A field in $`H^1(E, F)` lies in $`L^{2 + 4 / d}` when {lean}`E` has dimension $`d \ge 2`. -/
theorem memLp_prev_two_add_four_div (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    MemLp (⇑(prev _ u)) (2 + 4 / finrank ℝ E) volume :=
  (hasWeakFDerivOn_base_prev _ u).memLp_two_add_four_div hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- The interpolation exponent $`\theta = d / (d + 2)` of the Gagliardo–Nirenberg inequality in
$`L^{2 + 4 / d}` lies in $`[0, 1]`. -/
private theorem div_add_two_mem_Icc (d : ℕ) : (d / (d + 2) : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩

/-- The complementary exponent $`1 - \theta` for $`\theta = d / (d + 2)`. -/
private theorem one_sub_div_add_two (d : ℕ) : 1 - (d / (d + 2) : ℝ) = 2 / (d + 2) := by
  field_simp
  ring

/-- The Gagliardo–Nirenberg inequality for a field in $`H^1(E, F)`, with the exponents written as
$`1 - \theta` and $`\theta`, $`\theta = d / (d + 2)`. -/
private theorem eLpNorm_prev_two_add_four_div_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    eLpNorm (⇑(prev _ u)) (2 + 4 / finrank ℝ E) volume ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rw [one_sub_div_add_two, Lp.eNorm_def, Lp.eNorm_def, eLpNorm_restrict_coe_opens_top,
    eLpNorm_restrict_coe_opens_top]
  exact (hasWeakFDerivOn_base_prev _ u).eLpNorm_two_add_four_div_le hd
    (Lp.memLp_of_restrict_coe_opens_top _) (Lp.memLp_of_restrict_coe_opens_top _)

/-- *The embedding $`H^1(E, F) \to L^{2 + 4 / d}(E, F)`* in dimension $`d \ge 2`, given by the
Gagliardo–Nirenberg inequality. -/
def toLpTwoAddFourDivL (hd : 2 ≤ finrank ℝ E) :
    WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E)))) →L[ℝ]
      Lp F (2 + 4 / finrank ℝ E) (volume : Measure E) :=
  toLpOfInterpolationL (div_add_two_mem_Icc _) (energyClassConst (finrank ℝ E))
    (eLpNorm_prev_two_add_four_div_le hd)

/-- The embedding into $`L^{2 + 4 / d}` does not change the field. -/
theorem coeFn_toLpTwoAddFourDivL (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ⇑(toLpTwoAddFourDivL hd u) =ᵐ[volume] ⇑(prev _ u) :=
  coeFn_toLpOfInterpolationL _ u

/-- The Gagliardo–Nirenberg inequality on $`H^1(E, F)`, in $`\mathbb{R}\ge0\infty`. -/
private theorem eNorm_toLpTwoAddFourDivL_apply_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpTwoAddFourDivL hd u‖ₑ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ₑ ^ (1 - finrank ℝ E / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ₑ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) :=
  eNorm_toLpOfInterpolationL_apply_le _ u

/-- *The Gagliardo–Nirenberg inequality on $`H^1(E, F)`* in dimension $`d \ge 2`:
$`\|u\|_{2 + 4 / d} \le C(d) \|u\|_2^{2 / (d + 2)} \|\nabla u\|_2^{d / (d + 2)}`. -/
theorem norm_toLpTwoAddFourDivL_apply_le (hd : 2 ≤ finrank ℝ E)
    (u : WeakDerivStep volume ⊤ 2
      (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))) :
    ‖toLpTwoAddFourDivL hd u‖ ≤ energyClassConst (finrank ℝ E) *
      ‖prev _ u‖ ^ (2 / (finrank ℝ E + 2) : ℝ) *
      ‖weakFDeriv _ u‖ ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  refine (norm_toLpOfInterpolationL_apply_le _ u).trans_eq ?_
  rw [one_sub_div_add_two]

/-! ### The energy class -/

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
  {u : α → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp F 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- *Parabolic interpolation in $`L^{2 + 4 / d}`* in dimension $`d \ge 2`. An almost everywhere
strongly measurable family $`u(t)` in $`H^1(E, F)`, indexed by a measure space, satisfies
$`\|u\|_{L^q(L^q)} \le C(d) \|u\|_{L^\infty(L^2)}^{2 / (d + 2)} \|\nabla u\|_{L^2(L^2)}^{d / (d + 2)}`
for $`q = 2 + 4 / d`. -/
theorem eLpNorm_toLpTwoAddFourDivL_comp_le (hd : 2 ≤ finrank ℝ E)
    (hu : AEStronglyMeasurable u ν) :
    eLpNorm (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) ν ≤
      energyClassConst (finrank ℝ E) *
        eLpNorm (fun t ↦ prev _ (u t)) ∞ ν ^ (2 / (finrank ℝ E + 2) : ℝ) *
        eLpNorm (fun t ↦ weakFDeriv _ (u t)) 2 ν ^ (finrank ℝ E / (finrank ℝ E + 2) : ℝ) := by
  rw [← one_sub_div_add_two]
  refine eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (div_add_two_mem_Icc _) ?_
    ((toLpTwoAddFourDivL hd).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [prevL_apply] using (prevL _).continuous.comp_aestronglyMeasurable hu)
    (by simpa only [weakFDerivL_apply] using
      (weakFDerivL _).continuous.comp_aestronglyMeasurable hu)
    (.of_forall fun t ↦ eNorm_toLpTwoAddFourDivL_apply_le hd (u t))
  rw [ENNReal.inv_top, mul_zero, zero_add, ENNReal.inv_two_add_four_div_natCast (by omega)]

/-- *The energy class lies in $`L^{2 + 4 / d}(L^{2 + 4 / d})`* in dimension $`d \ge 2`: an almost
everywhere strongly measurable family in $`H^1(E, F)` with $`u \in L^{\infty}(L^2)` and
$`\nabla u \in L^2(L^2)` lies in $`L^{2 + 4 / d}(L^{2 + 4 / d})`. -/
theorem memLp_toLpTwoAddFourDivL_comp (hd : 2 ≤ finrank ℝ E) (hu : AEStronglyMeasurable u ν)
    (hu2 : MemLp (fun t ↦ prev _ (u t)) ∞ ν) (hU : MemLp (fun t ↦ weakFDeriv _ (u t)) 2 ν) :
    MemLp (fun t ↦ toLpTwoAddFourDivL hd (u t)) (2 + 4 / finrank ℝ E) ν := by
  exact (memLp_iff_eLpNorm_of_ne_zero (by simp)).2
    ((eLpNorm_toLpTwoAddFourDivL_comp_le hd hu).trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hu2.eLpNorm_ne_top))
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) hU.eLpNorm_ne_top)))

end WeakDerivStep

end TauCeti
