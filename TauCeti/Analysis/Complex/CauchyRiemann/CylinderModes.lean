/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Analysis.Fourier.FourierCoeffOn
public import TauCeti.Analysis.ODE.TrajectoryOperator.FourierMode
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.ODE.ScalarLinear.Vanishing
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier modes of the operator $`\partial s + i \partial t - \nu(s)` on the cylinder

Let $`f : \mathbb{R} \times \mathbb{R} \to \mathbb{C}` be a $`C^1` function of period one in the
second variable, a function on the cylinder $`\mathbb{R} \times S^1`, and let
$`\nu : \mathbb{R} \to \mathbb{R}` be continuous. If $`f` solves

$`\partial s f + i \partial t f = \nu(s) f`,

then each Fourier coefficient of its slices, $`b_k(s) = \int_0^1 e^{-2\pi i k t} f(s, t)\, dt`,
solves the scalar linear equation $`b_k' = (\nu(s) + 2\pi k) b_k`, with the coefficient
{forward_lean}`TauCeti.fourierModeCoeff ν k` of the $`k`-th Fourier mode
({forward}`TauCeti.hasDerivAt_fourierCoeffOn_of_cauchyRiemann`), since $`\partial t` multiplies the
$`k`-th coefficient by $`2\pi i k`. Such a solution vanishes identically as soon as it is square
integrable on a half-line where it cannot decay
({name}`TauCeti.eq_zero_of_hasDerivAt_of_integrableOn_Ioi`) or bounded on a half-line where it must
grow exponentially ({name}`TauCeti.eq_zero_of_hasDerivAt_of_bounded_Iic`); by Parseval's identity,
square integrability of $`f` on $`S \times [0, 1]` passes to each $`b_k` on $`S`
({forward}`TauCeti.integrableOn_norm_fourierCoeffOn_slice_sq`). Since a continuous function on the
circle is determined by its Fourier coefficients
({forward}`TauCeti.eq_zero_of_fourierCoeffOn_slice_eq_zero`), this gives a vanishing theorem for
$`f`: if $`\nu \le c < 2\pi` near $`-\infty` and $`\nu \ge 0` near $`+\infty`, and $`f` is bounded
near $`-\infty` and square integrable near $`+\infty`, then $`f = 0`
({forward}`TauCeti.eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn`). The modes $`k \le -1` grow
exponentially at $`-\infty`, and the modes $`k \ge 0` cannot decay at $`+\infty`.

This is the vanishing statement for the kernel of the linearized operator of a Floer plane for a
quadratic Hamiltonian, read on the end of the plane, where the operator is
$`\partial s + i \partial t` minus a multiple of a cutoff function of $`s` alone.

## References

* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 2, on the operators $`\partial s + J \partial t + S(s)` on the
  cylinder and their Fourier modes.
-/

public section

open Complex MeasureTheory Set Filter Topology
open scoped Real Interval

namespace TauCeti

/-! ### Fourier modes of the slices -/

section Modes

variable {f : ℝ × ℝ → ℂ}

/-- The {lean}`k`-th Fourier coefficient of the slices $`t \mapsto f(s, t)` of a $`C^1` function is
differentiable in {lean}`s`, with derivative the {lean}`k`-th coefficient of the slices of
$`\partial s f`. -/
theorem hasDerivAt_fourierCoeffOn_slice (hf : ContDiff ℝ 1 f) (k : ℤ) (s : ℝ) :
    HasDerivAt (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k)
      (AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ fderiv ℝ f (s, t) (1, 0)) k) s := by
  simp only [AddCircle.fourierCoeffOn_eq_integral]
  set e : ℝ → ℂ := fun t ↦ AddCircle.fourier (-k) (t : AddCircle ((1 : ℝ) - 0))
  have he : ContDiff ℝ 1 e := by
    simp only [e, AddCircle.fourier_coe_apply]
    exact ((contDiff_const.mul ofRealCLM.contDiff).div_const _).cexp
  refine (hasDerivAt_intervalIntegral_of_contDiffAt (G := fun z ↦ e z.2 • f z)
    (r := fun t ↦ e t • fderiv ℝ f (s, t) (1, 0))
    (fun t _ ↦ ((he.comp contDiff_snd).smul hf).contDiffAt) fun t _ ↦ ?_).const_smul _
  refine HasDerivAt.const_smul (e t) ?_
  simpa only [Function.comp_def] using
    ((hf.differentiable one_ne_zero) (s, t)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))

/-- *The $`\partial t` derivative multiplies the Fourier coefficients by $`2\pi i k`.* For a $`C^1`
function of period one in the second variable, the {lean}`k`-th Fourier coefficient of the slices of
$`\partial t f` is $`2\pi i k` times that of the slices of {lean}`f`. -/
theorem fourierCoeffOn_slice_fderiv_snd (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) (k : ℤ) (s : ℝ) :
    AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ fderiv ℝ f (s, t) (0, 1)) k =
      2 * π * I * k * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k := by
  have hslice (t : ℝ) : HasDerivAt (fun t ↦ f (s, t)) (fderiv ℝ f (s, t) (0, 1)) t := by
    simpa only [Function.comp_def] using
      ((hf.differentiable one_ne_zero) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id' t))
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have h := fourierCoeffOn_iteratedDeriv (T := 1) (k := 1) (j := 1) (f := fun t ↦ f (s, t))
    (hf.comp (contDiff_const.prodMk contDiff_id)) (fun t ↦ hper s t) 0 k le_rfl
  have hd : iteratedDeriv 1 (fun t ↦ f (s, t)) = fun t ↦ fderiv ℝ f (s, t) (0, 1) := by
    rw [iteratedDeriv_one]
    exact funext fun t ↦ (hslice t).deriv
  rw [hd, pow_one, ofReal_one, div_one] at h
  convert h using 2 <;> simp

/-- *The Fourier modes of a solution of $`\partial s f + i \partial t f = \nu(s) f`.* For a $`C^1`
function {lean}`f` of period one in the second variable with
$`\partial s f + i \partial t f = \nu(s) f`, the {lean}`k`-th Fourier coefficient $`b_k(s)` of its
slices solves $`b_k' = (\nu(s) + 2\pi k) b_k`. -/
theorem hasDerivAt_fourierCoeffOn_of_cauchyRiemann (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {ν : ℝ → ℝ}
    (hν : ∀ z, fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) = ν z.1 * f z) (k : ℤ) (s : ℝ) :
    HasDerivAt (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k)
      (fourierModeCoeff ν k s * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) s := by
  convert hasDerivAt_fourierCoeffOn_slice hf k s using 1
  have hc (v : ℝ × ℝ) : Continuous fun t ↦ fderiv ℝ f (s, t) v :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  have hfs : Continuous fun t ↦ f (s, t) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  -- `∂s f = ν f - i ∂t f` on the slice.
  have heq : (fun t ↦ fderiv ℝ f (s, t) (1, 0)) =
      fun t ↦ (ν s : ℂ) * f (s, t) - I * fderiv ℝ f (s, t) (0, 1) := by
    funext t
    rw [eq_sub_iff_add_eq, hν (s, t)]
  rw [heq, fourierCoeffOn_sub zero_lt_one (f := fun t ↦ (ν s : ℂ) * f (s, t))
    (g := fun t ↦ I * fderiv ℝ f (s, t) (0, 1))
    ((continuous_const.mul hfs).intervalIntegrable _ _)
    ((continuous_const.mul (hc _)).intervalIntegrable _ _),
    AddCircle.fourierCoeffOn_const_mul, AddCircle.fourierCoeffOn_const_mul,
    fourierCoeffOn_slice_fderiv_snd hf hper, fourierModeCoeff_def]
  push_cast
  linear_combination (2 * π * k * AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) * I_sq

end Modes

/-! ### Vanishing theorems -/

section Vanishing

variable {f : ℝ × ℝ → ℂ}

/-- *Square integrability of the Fourier coefficients of the slices.* For a continuous {lean}`f`,
square integrability on $`S \times [0, 1]` gives square integrability on {lean}`S` of each Fourier
coefficient of the slices $`t \mapsto f(s, t)`, since by Parseval's identity one coefficient is at
most the mean square of the slice. -/
theorem integrableOn_norm_fourierCoeffOn_slice_sq (hf : Continuous f) {S : Set ℝ}
    (hS : MeasurableSet S) (hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (S ×ˢ Icc 0 1)) (k : ℤ) :
    IntegrableOn (fun s ↦ ‖AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k‖ ^ 2) S := by
  have hprod : Integrable (fun z ↦ ‖f z‖ ^ 2)
      ((volume.restrict S).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hi
  have hb : Continuous fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k := by
    simp only [AddCircle.fourierCoeffOn_eq_integral]
    have hc : Continuous fun z : ℝ × ℝ ↦ AddCircle.fourier (-k) (z.2 : AddCircle ((1 : ℝ) - 0)) :=
      (AddCircle.fourier (-k)).continuous.comp ((AddCircle.continuous_mk' _).comp continuous_snd)
    exact continuous_const.smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc.smul hf) 0 1)
  have hint := hprod.integral_prod_left
  refine hint.mono' (hb.norm.pow 2).aestronglyMeasurable
    (ae_restrict_of_forall_mem hS fun s _ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  -- By Parseval's identity one coefficient is at most the mean square of the slice.
  have hfs : Continuous fun t ↦ f (s, t) := hf.comp (continuous_const.prodMk continuous_id)
  have h := le_hasSum (AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one
    (hfs.memLp_restrict_Ioc 2)) k fun _ _ ↦ sq_nonneg _
  refine h.trans (le_of_eq ?_)
  rw [sub_zero, inv_one, one_smul, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- *Fourier uniqueness on the cylinder.* A continuous function of period one in the second
variable whose slices have vanishing Fourier coefficients on $`[0, 1]` vanishes. -/
theorem eq_zero_of_fourierCoeffOn_slice_eq_zero (hf : Continuous f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t))
    (h : ∀ k s, AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k = 0) : f = 0 := by
  funext ⟨s, t⟩
  have hfs : Continuous fun t ↦ f (s, t) := hf.comp (continuous_const.prodMk continuous_id)
  have heq := eqOn_Icc_of_fourierCoeffOn_eq zero_lt_one hfs.continuousOn continuousOn_const
    (g := fun _ ↦ (0 : ℂ)) fun k ↦ by
      rw [h k s, AddCircle.fourierCoeffOn_eq_integral]
      simp
  -- Reduce `t` to `[0, 1)` by periodicity.
  have hper' : Function.Periodic (fun t ↦ f (s, t)) 1 := fun t ↦ hper s t
  have h : f (s, Int.fract t) = 0 := heq ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have h2 := (hper'.int_mul ⌊t⌋) (Int.fract t)
  simp only [mul_one, Int.fract_add_floor] at h2
  simpa [h2] using h

/-- *Vanishing of solutions of $`\partial s f + i \partial t f = \nu(s) f` bounded at $`-\infty`.*
Let {lean}`f` be a $`C^1` function of period one in the second variable with
$`\partial s f + i \partial t f = \nu(s) f` for a continuous {lean}`ν` with $`\nu \le c` on
$`(-\infty, s_1]` for some $`c < 2\pi` and $`\nu \ge 0` on $`[s_2, \infty)`. If {lean}`f` is bounded
on $`(-\infty, s_1] \times \mathbb{R}` and square integrable on $`(s_2, \infty) \times [0, 1]`, then
$`f = 0`. -/
theorem eq_zero_of_cauchyRiemann_of_bounded_of_integrableOn (hf : ContDiff ℝ 1 f)
    (hper : ∀ s t, f (s, t + 1) = f (s, t)) {ν : ℝ → ℝ} (hνc : Continuous ν)
    (hν : ∀ z, fderiv ℝ f z (1, 0) + I * fderiv ℝ f z (0, 1) = ν z.1 * f z) {s₁ s₂ c : ℝ}
    (hc : c < 2 * π) (h₁ : ∀ s ≤ s₁, ν s ≤ c) (h₂ : ∀ s, s₂ ≤ s → 0 ≤ ν s) {C : ℝ}
    (hC : ∀ s ≤ s₁, ∀ t, ‖f (s, t)‖ ≤ C)
    (hi : IntegrableOn (fun z ↦ ‖f z‖ ^ 2) (Ioi s₂ ×ˢ Icc 0 1)) : f = 0 := by
  refine eq_zero_of_fourierCoeffOn_slice_eq_zero hf.continuous hper fun k s ↦ ?_
  have hb (s : ℝ) := (hasDerivAt_fourierCoeffOn_of_cauchyRiemann hf hper hν k s).congr_deriv
    Complex.real_smul.symm
  have hμ : Continuous (fourierModeCoeff ν k) := by
    rw [show fourierModeCoeff ν k = fun s ↦ ν s + 2 * π * k from funext (fourierModeCoeff_def ν k)]
    exact hνc.add continuous_const
  suffices hz : (fun s ↦ AddCircle.fourierCoeffOn zero_lt_one (fun t ↦ f (s, t)) k) = 0 by
    simpa using congrFun hz s
  rcases le_or_gt 0 k with hk | hk
  · -- `k ≥ 0`: the mode cannot decay at `+∞`.
    refine eq_zero_of_hasDerivAt_of_integrableOn_Ioi hμ hb (s₀ := s₂) (fun s hs ↦ ?_)
      (integrableOn_norm_fourierCoeffOn_slice_sq hf.continuous measurableSet_Ioi hi k)
    have : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [fourierModeCoeff_def]
    nlinarith [h₂ s hs, Real.pi_pos]
  · -- `k ≤ -1`: the mode grows exponentially at `-∞`.
    refine eq_zero_of_hasDerivAt_of_bounded_Iic hμ hb (s₀ := s₁) (δ := 2 * π - c)
      (sub_pos.2 hc) (fun s hs ↦ ?_) (C := C) fun s hs ↦
        norm_fourierCoeffOn_le zero_lt_one (fun t _ ↦ hC s hs t) k
    have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [fourierModeCoeff_def]
    nlinarith [h₁ s hs, Real.pi_pos]

end Vanishing


end TauCeti
