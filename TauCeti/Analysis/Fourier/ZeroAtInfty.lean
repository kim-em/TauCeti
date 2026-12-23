/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Fourier.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fourier transform from $`L^1` to $`C_0`

On a finite-dimensional real inner product space $`V`, the Fourier transform of an integrable
function $`f : V \to E` is continuous, bounded by $`\|f\|_1` and, by the Riemann–Lebesgue lemma,
tends to $`0` at infinity. Mathlib packages the first two facts as the continuous linear map
{name}`Real.Lp.fourierTransformCLM` from $`L^1(V; E)` into the bounded continuous functions. This
file records the third one in the codomain: the Fourier transform is a continuous linear map
$`L^1(V; E) \to C_0(V, E)` into the continuous functions vanishing at infinity, and its operator
norm is exactly $`1` as soon as $`E` is a nontrivial complete space. The norm is attained, for
instance, by a nonnegative function times a fixed vector, whose transform at $`0` is its integral.

Since every function in $`C_0(V, E)` is uniformly continuous, so is the Fourier transform of an
integrable function; the Fourier integral of a non-integrable function is $`0`, so $`\mathcal{F} f`
and $`\mathcal{F}^- f` are uniformly continuous for every $`f`.

## Main declarations

* {forward}`TauCeti.fourierL1ToC0`: the Fourier transform a continuous $`\mathbb{C}`-linear map from
  $`L^1(V; E)` to $`C_0(V, E)`.
* {forward}`TauCeti.fourierL1ToC0_apply`: its value at an $`L^1` class is the Fourier integral of a
  representative.
* {forward}`TauCeti.toBCF_fourierL1ToC0`: as a bounded continuous function, it is Mathlib's
  {name}`Real.Lp.fourierTransformCLM`.
* {forward}`TauCeti.coe_fourierL1ToC0_toLp`: its value at the $`L^1` class of an integrable $`f` is
  $`\mathcal{F} f`.
* {forward}`TauCeti.norm_fourierL1ToC0`: its operator norm is $`1` when $`E` is nontrivial and
  complete.
* {forward}`Real.uniformContinuous_fourier`, {forward}`Real.uniformContinuous_fourierInv`: the
  Fourier transform and the inverse Fourier transform of any function are uniformly continuous.

## References

* L. Grafakos, _Classical Fourier Analysis_, 3rd ed., Proposition 2.2.17 and Exercise 2.2.6(a).
* V. Serov, _Fourier Series, Fourier Transform and Their Applications to Mathematical Physics_,
  Theorem 17.4.
-/

public section

open MeasureTheory Filter
open scoped FourierTransform ZeroAtInfty BoundedContinuousFunction

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (V E) in
/-- The *Fourier transform $`L^1(V; E) \to C_0(V, E)`*. Its value at an $`L^1` class is the Fourier
integral $`\mathcal{F} f` of any representative ({forward}`fourierL1ToC0_apply`), which vanishes at
infinity by the Riemann–Lebesgue lemma {name}`tendsto_integral_exp_inner_smul_cocompact`; as a
bounded continuous function it is Mathlib's {name}`Real.Lp.fourierTransformCLM`
({forward}`toBCF_fourierL1ToC0`), and its operator norm is $`1` for nontrivial complete {lean}`E`
({forward}`norm_fourierL1ToC0`). -/
def fourierL1ToC0 : Lp E 1 (volume : Measure V) →L[ℂ] C₀(V, E) :=
  LinearMap.mkContinuous
    { toFun f :=
        { toFun := 𝓕 (f : V → E)
          continuous_toFun := (L1.integrable_coeFn f).continuous_fourier
          zero_at_infty' := (tendsto_integral_exp_inner_smul_cocompact (f : V → E)).congr
            fun w => (Real.fourier_eq _ w).symm }
      map_add' f g := by
        ext w
        simpa using DFunLike.congr_fun ((Real.Lp.fourierTransformCLM V E).map_add f g) w
      map_smul' c f := by
        ext w
        simp [← Real.Lp.fourierTransform_apply, ← Real.Lp.fourierTransformCLM_apply] }
    1 fun f => by
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, one_mul,
        BoundedContinuousFunction.norm_le (norm_nonneg _)]
      intro w
      rw [LinearMap.coe_mk, AddHom.coe_mk, ZeroAtInftyContinuousMap.toBCF_apply,
        ZeroAtInftyContinuousMap.coe_mk]
      refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
      exact (L1.norm_eq_integral_norm f).symm.le

/-- The value of {name}`fourierL1ToC0` at {lean}`w` is the Fourier integral at {lean}`w` of a
representative. -/
@[simp]
theorem fourierL1ToC0_apply (f : Lp E 1 (volume : Measure V)) (w : V) :
    fourierL1ToC0 V E f w = 𝓕 (f : V → E) w :=
  (rfl)

/-- As a function, {lean}`fourierL1ToC0 V E f` is the Fourier integral of a representative of
{lean}`f`. -/
theorem coe_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    ⇑(fourierL1ToC0 V E f) = 𝓕 (f : V → E) :=
  (rfl)

/-- On the $`L^1` class of an integrable function {lean}`f`, {name}`fourierL1ToC0` is the Fourier
integral {lean}`𝓕 f`. -/
@[simp]
theorem coe_fourierL1ToC0_toLp {f : V → E} (hf : MemLp f 1) :
    ⇑(fourierL1ToC0 V E hf.toLp) = 𝓕 f :=
  funext (Real.fourier_congr_ae hf.coeFn_toLp)

/-- The value at {lean}`w` of {name}`fourierL1ToC0` on the $`L^1` class of an integrable function
{lean}`f` is {lean}`𝓕 f w`. Its {tactic}`simp` priority is high so that it fires before the general
{name}`fourierL1ToC0_apply`, which would leave the Fourier integral of the representative
{lean}`hf.toLp` instead of {lean}`f`. -/
@[simp high]
theorem fourierL1ToC0_toLp_apply {f : V → E} (hf : MemLp f 1) (w : V) :
    fourierL1ToC0 V E hf.toLp w = 𝓕 f w :=
  Real.fourier_congr_ae hf.coeFn_toLp w

/-- As a bounded continuous function, {lean}`fourierL1ToC0 V E f` is Mathlib's
{lean}`Real.Lp.fourierTransformCLM V E f`. -/
theorem toBCF_fourierL1ToC0 (f : Lp E 1 (volume : Measure V)) :
    (fourierL1ToC0 V E f).toBCF = Real.Lp.fourierTransformCLM V E f :=
  BoundedContinuousFunction.ext fun w => by simp

/-- *The norm of the Fourier transform $`L^1 \to C_0` is one* for a nontrivial complete target
space: the bound $`\|\mathcal{F} f\|_\infty \le \|f\|_1` holds for every $`f` and is an equality for
some nonzero $`f`. -/
theorem norm_fourierL1ToC0 [CompleteSpace E] [Nontrivial E] : ‖fourierL1ToC0 V E‖ = 1 := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ zero_le_one _) ?_
  -- The indicator of the unit ball times a nonzero vector `e` attains the bound: its transform
  -- at `0` is its integral `vol(B) • e`, whose norm is its `L¹` norm.
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set s := Metric.ball (0 : V) 1
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hμs : volume s ≠ ⊤ := measure_ball_lt_top.ne
  have hμs₀ : volume s ≠ 0 := (Metric.measure_ball_pos volume 0 one_pos).ne'
  set f : Lp E 1 (volume : Measure V) := indicatorConstLp 1 hs hμs e
  have hf : ‖f‖ = ‖e‖ * volume.real s := by
    simp [f, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
  have hpos : 0 < ‖f‖ := by
    rw [hf]
    exact mul_pos (norm_pos_iff.mpr he) (ENNReal.toReal_pos hμs₀ hμs)
  have h0 : ‖f‖ ≤ ‖fourierL1ToC0 V E f‖ := by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine le_of_eq_of_le ?_ ((fourierL1ToC0 V E f).toBCF.norm_coe_le_norm 0)
    rw [hf]
    simp [f, Real.fourier_apply_zero, integral_indicatorConstLp, norm_smul, mul_comm,
      abs_of_nonneg measureReal_nonneg]
  exact (le_mul_iff_one_le_left hpos).mp (h0.trans ((fourierL1ToC0 V E).le_opNorm f))

end TauCeti

namespace Real

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The Fourier transform of any function is uniformly continuous: for integrable {lean}`f` it is an
element of $`C_0(V, E)`, and otherwise it is $`0`. -/
theorem uniformContinuous_fourier (f : V → E) : UniformContinuous (𝓕 f) := by
  by_cases hf : Integrable f
  · rw [← TauCeti.coe_fourierL1ToC0_toLp (memLp_one_iff_integrable.mpr hf)]
    exact ZeroAtInftyContinuousMap.uniformContinuous _
  · rw [fourier_eq_zero_of_not_integrable hf]
    exact uniformContinuous_const

/-- The inverse Fourier transform of any function is uniformly continuous, since
$`\mathcal{F}^- f w = \mathcal{F} f (-w)`. -/
theorem uniformContinuous_fourierInv (f : V → E) : UniformContinuous (𝓕⁻ f) := by
  have h : 𝓕⁻ f = 𝓕 f ∘ Neg.neg := funext (fourierInv_eq_fourier_neg f)
  rw [h]
  exact (uniformContinuous_fourier f).comp _root_.uniformContinuous_neg

end Real
