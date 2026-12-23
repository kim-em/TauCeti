/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayRegularization.Solution
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds on Leray's regularized solutions that are uniform in the kernel

Let $`E` be a finite-dimensional real inner product space with an additive Haar measure $`\mu`, let
$`\nu > 0`, and let $`u` be a weak solution of Leray's regularized Navier–Stokes equations

$`\partial_t u + \mathbb{P}((\rho \star u) \cdot \nabla) u = \nu \Delta u + \mathbb{P} f`,
$`\operatorname{div}(u) = 0`, $`u(a) = u_0`

on $`(a, b) \times E` ({name}`TauCeti.IsLerayRegularizedSolution`), for a scalar kernel $`\rho`, a
force $`f \in L^2(a, b; L^2(E; E))` and $`u_0 \in L^2_{\sigma}(E)`. Leray obtains weak solutions of
the Navier–Stokes equations as limits of such solutions as $`\rho` runs through a mollifying
sequence. The compactness argument needs bounds on $`u` and on its time derivative that do not
depend on the kernel. This file proves them, with

$`M = \|u_0\|_2 + \int_a^b \|f\|_2`.

* The energy class: the convective term drops out of the energy equality, so
  $`\|u(t)\|_2^2 + 2\nu \int_a^t \|\nabla u\|_2^2 \le \left(\|u_0\|_2 + \int_a^t \|f\|_2\right)^2`
  for every $`t \in [a, b]`. Hence $`\|u\|_{L^{\infty}(L^2)} \le M`,
  $`\|\nabla u\|_{L^2(L^2)} \le M / \sqrt{2\nu}` and
  $`\|u\|_{L^2(H^1_{\sigma})} \le M \sqrt{b - a + 1 / (2\nu)}`, none of which depends on $`\rho`.
* The time derivative: in dimension $`d \in \{2, 3, 4\}` and for Lebesgue measure,
  $`\partial_t u = \mathbb{P} f - \mathbb{P}((\rho \star u) \cdot \nabla) u - \nu A u` lies in
  $`L^{4/d}(a, b; (H^1_{\sigma})^*)`, with a bound that depends on $`\rho` only through
  $`\|\rho\|_1`, which is $`1` for every mollifier. The convective term is bounded by
  Ladyzhenskaya's inequality and the energy bounds, through
  {name}`TauCeti.SolenoidalW1p.eLpNorm_lerayConvectiveL_comp_le`, and the viscous term by the bound
  on $`\nabla u` in $`L^2(L^2)` and Hölder's inequality in time.

## Main declarations

* {forward}`TauCeti.IsLerayRegularizedSolution.norm_sq_add_two_mul_integral_le_sq`: the a priori
  energy bound at every time.
* {forward}`TauCeti.IsLerayRegularizedSolution.norm_le_add_integral`:
  $`\|u(t)\|_2 \le \|u_0\|_2 + \int_a^t \|f\|_2`, and
  {forward}`TauCeti.IsLerayRegularizedSolution.norm_le_add_integral_Icc`: $`\|u(t)\|_2 \le M` on
  $`[a, b]`.
* {forward}`TauCeti.IsLerayRegularizedSolution.eLpNorm_toLpL_comp_top_le`,
  {forward}`TauCeti.IsLerayRegularizedSolution.eLpNorm_weakFDerivL_comp_le`,
  {forward}`TauCeti.IsLerayRegularizedSolution.eLpNorm_two_le`: the bounds in $`L^{\infty}(L^2)`, in
  $`L^2(L^2)` for the gradient, and in $`L^2(H^1_{\sigma})`.
* {forward}`TauCeti.IsLerayRegularizedSolution.eLpNorm_gelfandDual_add_neg_lerayConvectiveL_sub_le`:
  the bound on the time derivative in $`L^{4/d}(a, b; (H^1_{\sigma})^*)`.

## References

* J. Leray, _Sur le mouvement d'un liquide visqueux emplissant l'espace_, Acta Math. *63*
  (1934), 193–248.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Theorem 4.2 and Lemma 4.3 (the energy bounds for the regularized solutions, uniform in the
  mollifier).
* R. Temam, _Navier–Stokes Equations: Theory and Numerical Analysis_, AMS Chelsea, 2001,
  Chapter III, §3 (the bound on the time derivative in $`L^{4/d}` that gives compactness).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace IsLerayRegularizedSolution

/-! ### The energy class -/

section Energy

variable {μ : Measure E} [μ.IsAddHaarMeasure] {ν a b : ℝ} {ρ : Lp ℝ 2 μ} {f : ℝ → Lp E 2 μ}
  {u : ℝ → SolenoidalW1p E 2 μ} {w : ℝ → (solenoidalLp E 2 μ).toSubmodule}

/-- *The a priori energy bound at every time.* Let $`\nu \ge 0` and $`f \in L^2(a, b; L^2)`, and let
{lean}`w` be the continuous representative of a weak solution {lean}`u` of Leray's regularized
equations. Then
$`\|w(t)\|^2 + 2\nu \int_a^t \|\nabla u\|^2 \le \left(\|w(a)\| + \int_a^t \|f\|\right)^2` for every
$`t \in [a, b]`, where $`\|\nabla u\|^2` is {name}`TauCeti.SolenoidalW1p.gradientForm` on the
diagonal. The bound does not depend on the kernel {lean}`ρ`. -/
theorem norm_sq_add_two_mul_integral_le_sq (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hν : 0 ≤ ν) (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ^ 2 + 2 * ν * ∫ s in a..t, gradientForm μ (u s) (u s) ≤
      (‖w a‖ + ∫ s in a..t, ‖f s‖) ^ 2 :=
  norm_sq_add_two_mul_integral_le_sq_of_forall_le hν (hf.integrable one_le_two)
    (h.integrableOn_inner hf) hae ht fun _ hs ↦ (h.norm_sq_add_two_mul_integral_eq hf hw hae
      (left_mem_Icc.2 (ht.1.trans ht.2)) (Icc_subset_Icc_right ht.2 hs)).le

/-- *The a priori bound.* Let $`\nu \ge 0` and $`f \in L^2(a, b; L^2)`. The continuous
representative {lean}`w` of a weak solution of Leray's regularized equations satisfies
$`\|w(t)\| \le \|w(a)\| + \int_a^t \|f\|` for every $`t \in [a, b]`, whatever the kernel {lean}`ρ`.
-/
theorem norm_le_add_integral (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ ‖w a‖ + ∫ s in a..t, ‖f s‖ :=
  norm_le_add_integral_of_forall_le hν (hf.integrable one_le_two) (h.integrableOn_inner hf) hae
    ht fun _ hs ↦ (h.norm_sq_add_two_mul_integral_eq hf hw hae (left_mem_Icc.2 (ht.1.trans ht.2))
      (Icc_subset_Icc_right ht.2 hs)).le

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The integral of $`\|f\|` over $`[a, t]` is at most its integral over $`[a, b]`. -/
private theorem integral_norm_le (hf : MemLp f 2 (volume.restrict (Ioo a b))) {t : ℝ}
    (ht : t ∈ Icc a b) : ∫ s in a..t, ‖f s‖ ≤ ∫ s in a..b, ‖f s‖ :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (.of_forall fun _ ↦ norm_nonneg _)
    (IntegrableOn.intervalIntegrable_of_mem_Icc (hf.integrable one_le_two).norm
      (left_mem_Icc.2 (ht.1.trans ht.2)) (right_mem_Icc.2 (ht.1.trans ht.2)))

/-- *The uniform a priori bound.* Let $`\nu \ge 0` and $`f \in L^2(a, b; L^2)`. The continuous
representative {lean}`w` of a weak solution of Leray's regularized equations satisfies
$`\|w(t)\| \le \|w(a)\| + \int_a^b \|f\|` for every $`t \in [a, b]`, whatever the kernel {lean}`ρ`.
-/
theorem norm_le_add_integral_Icc (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) {t : ℝ}
    (ht : t ∈ Icc a b) :
    ‖w t‖ ≤ ‖w a‖ + ∫ s in a..b, ‖f s‖ :=
  (h.norm_le_add_integral hν hf hw hae ht).trans (add_le_add_right (integral_norm_le hf ht) _)

/-- The bound $`\|w(a)\| + \int_a^b \|f\|` is nonnegative. -/
theorem norm_add_integral_nonneg (hab : a ≤ b) : 0 ≤ ‖w a‖ + ∫ s in a..b, ‖f s‖ :=
  add_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)

/-- The dissipation of a weak solution of Leray's regularized equations on $`(a, b)` is at most
$`\left(\|w(a)\| + \int_a^b \|f\|\right)^2 / (2\nu)`. -/
private theorem integral_gradientForm_le (h : IsLerayRegularizedSolution ν ρ f a b u)
    (hν : 0 < ν) (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) (hab : a ≤ b) :
    ∫ t in Ioo a b, gradientForm μ (u t) (u t) ≤
      (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ 2 / (2 * ν) := by
  have hE := h.norm_sq_add_two_mul_integral_le_sq hν.le hf hw hae (right_mem_Icc.2 hab)
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hE
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖w b‖]

/-- *The bound in $`L^{\infty}(L^2)`.* Let $`\nu \ge 0` and $`f \in L^2(a, b; L^2)`. A weak solution
of Leray's regularized equations with continuous representative {lean}`w` satisfies
$`\|u\|_{L^{\infty}(a, b; L^2)} \le \|w(a)\| + \int_a^b \|f\|`, whatever the kernel {lean}`ρ`. -/
theorem eLpNorm_toLpL_comp_top_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 ≤ ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ toLpL E 2 μ (u t)) ∞ (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (‖w a‖ + ∫ s in a..b, ‖f s‖) := by
  rw [eLpNorm_exponent_top
    ((toLpL E 2 μ).continuous.comp_aestronglyMeasurable h.memLp.aestronglyMeasurable)]
  refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
  rw [hwt]
  exact h.norm_le_add_integral_Icc hν hf hw hae (Ioo_subset_Icc_self ht)

/-- *The bound on the gradient in $`L^2(L^2)`.* Let $`\nu > 0` and $`f \in L^2(a, b; L^2)`. A weak
solution of Leray's regularized equations with continuous representative {lean}`w` satisfies
$`\|\nabla u\|_{L^2(a, b; L^2)} \le \left(\|w(a)\| + \int_a^b \|f\|\right) / \sqrt{2\nu}`, whatever
the kernel {lean}`ρ`. Here $`\nabla u(t)` is measured in the norm of
{lean}`MeasureTheory.Lp (E →L[ℝ] E) 2 μ`, with pointwise operator norms. -/
theorem eLpNorm_weakFDerivL_comp_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ weakFDerivL E 2 μ (u t)) 2 (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le]
  rw [div_eq_mul_inv, ← Real.sqrt_inv]
  refine MemLp.eLpNorm_two_le_ofReal_mul_sqrt ((weakFDerivL E 2 μ).comp_memLp' h.memLp)
    (norm_add_integral_nonneg hab) ((integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      h.memLp.integrable_gradientForm_self
        (.of_forall fun t ↦ norm_weakFDerivL_sq_le_gradientForm (u t))).trans ?_)
  rw [← div_eq_mul_inv]
  exact h.integral_gradientForm_le hν hf hw hae hab

/-- *The bound in $`L^2(H^1_{\sigma})`.* Let $`\nu > 0` and $`f \in L^2(a, b; L^2)`. A weak solution
of Leray's regularized equations with continuous representative {lean}`w` satisfies
$`\|u\|_{L^2(a, b; H^1_{\sigma})} \le \left(\|w(a)\| + \int_a^b \|f\|\right) \sqrt{b - a + 1 / (2\nu)}`,
whatever the kernel {lean}`ρ`. -/
theorem eLpNorm_two_le (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 μ (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm u 2 (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) * √(b - a + (2 * ν)⁻¹)) := by
  rcases lt_or_ge b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba.le]
  set M := ‖w a‖ + ∫ s in a..b, ‖f s‖ with hMdef
  have hG := h.memLp.integrable_gradientForm_self
  refine MemLp.eLpNorm_two_le_ofReal_mul_sqrt h.memLp (norm_add_integral_nonneg hab)
    ((integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity)
      ((integrable_const (M ^ 2)).add hG) ?_).trans ?_)
  -- Pointwise, `‖u‖²_{H¹} = ‖u‖²_{L²} + ‖∇u‖²_{L²} ≤ M² + ‖∇u‖²`.
  · filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t hwt ht
    have hL := h.norm_le_add_integral_Icc hν.le hf hw hae (Ioo_subset_Icc_self ht)
    rw [← hwt] at hL
    have hL2 : ‖toLpL E 2 μ (u t)‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hG := norm_weakFDerivL_sq_le_gradientForm (u t)
    rw [Pi.add_apply, norm_sq_eq_norm_toLpL_sq_add_norm_weakFDerivL_sq]
    linarith
  -- Integrated, the dissipation is at most `M² / (2ν)`.
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hG, setIntegral_const, Real.volume_real_Ioo_of_le hab,
      smul_eq_mul]
    have hD := h.integral_gradientForm_le hν hf hw hae hab
    rw [← hMdef] at hD
    rw [div_eq_mul_inv] at hD
    nlinarith

end Energy

/-! ### The time derivative -/

section Derivative

variable (hd : finrank ℝ E ∈ Icc 2 4) {ν a b : ℝ} {ρ : Lp ℝ 2 (volume : Measure E)}
  {f : ℝ → Lp E 2 (volume : Measure E)} {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
include hd

/-- *The time derivative of a regularized solution, uniformly in the kernel.* In dimension
$`d \in \{2, 3, 4\}`, let $`\nu > 0`, $`\rho \in L^1 \cap L^2` and $`f \in L^2(a, b; L^2)`, and let
{lean}`w` be the continuous representative of a weak solution {lean}`u` of Leray's regularized
equations, with $`M = \|w(a)\| + \int_a^b \|f\|`. Then the time derivative
$`\mathbb{P} f - \mathbb{P}((\rho \star u) \cdot \nabla) u - \nu A u` of {lean}`u`
({name}`TauCeti.IsLerayRegularizedSolution.hasWeakLineDerivOn_gelfandDual`) has norm in
$`L^{4/d}(a, b; (H^1_{\sigma})^*)` at most

$`\|f\|_{L^{4/d}(L^2)} + \|\rho\|_1 C^2 M^{2 - d/2} (M / \sqrt{2\nu})^{d/2} + \nu d (b - a)^{d/4 - 1/2} M / \sqrt{2\nu}`,

where {forward_lean}`C = TauCeti.ladyzhenskayaConst d` and $`A` is the gradient form
{name}`TauCeti.SolenoidalW1p.gradientForm`. The bound depends on the kernel only through
$`\|\rho\|_1`, so it is uniform over mollifiers. The exponent $`4 / d` is $`2` for $`d = 2` and
$`4 / 3` for $`d = 3`.
-/
theorem eLpNorm_gelfandDual_add_neg_lerayConvectiveL_sub_le (hρ : MemLp ρ 1 volume)
    (h : IsLerayRegularizedSolution ν ρ f a b u) (hν : 0 < ν)
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w) :
    eLpNorm (fun t ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t)) +
        -lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)) -
        (ν • gradientForm volume) (u t)) (4 / finrank ℝ E) (volume.restrict (Ioo a b)) ≤
      eLpNorm f (4 / finrank ℝ E) (volume.restrict (Ioo a b)) +
        eLpNorm ρ 1 volume * (ladyzhenskayaConst (finrank ℝ E) : ℝ≥0∞) ^ 2 *
          ENNReal.ofReal (‖w a‖ + ∫ s in a..b, ‖f s‖) ^ (2 - finrank ℝ E / 2 : ℝ) *
          ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) ^ (finrank ℝ E / 2 : ℝ) +
        ENNReal.ofReal (ν * finrank ℝ E) * ENNReal.ofReal (b - a) ^ (finrank ℝ E / 4 - 1 / 2 : ℝ) *
          ENNReal.ofReal ((‖w a‖ + ∫ s in a..b, ‖f s‖) / √(2 * ν)) := by
  have h1 : (1 : ℝ≥0∞) ≤ 4 / finrank ℝ E := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), one_mul]
    exact_mod_cast hd.2
  have h2 : 4 / (finrank ℝ E : ℝ≥0∞) ≤ 2 :=
    ENNReal.div_le_of_le_mul (by have := hd.1; norm_cast; omega)
  have hu := h.memLp.aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun t ↦ toLpL E 2 volume (u t)) (volume.restrict (Ioo a b)) :=
    (toLpL E 2 volume).continuous.comp_aestronglyMeasurable hu
  have hF : AEStronglyMeasurable
      (fun t ↦ (toLpL E 2 volume).gelfandDual (solenoidalProjection volume (f t)))
      (volume.restrict (Ioo a b)) :=
    ((toLpL E 2 volume).gelfandDual.comp (solenoidalProjection volume)).continuous
      |>.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hN : AEStronglyMeasurable
      (fun t ↦ -lerayConvectiveL ρ (toLpL E 2 volume (u t)) (toLpL E 2 volume (u t)))
      (volume.restrict (Ioo a b)) :=
    (ContinuousLinearMap.aestronglyMeasurable_comp₂ (𝕜 := ℝ) (lerayConvectiveL ρ) hv hv).neg
  have hA : AEStronglyMeasurable (fun t ↦ (ν • gradientForm volume) (u t))
      (volume.restrict (Ioo a b)) :=
    (ν • gradientForm volume).continuous.comp_aestronglyMeasurable hu
  refine (eLpNorm_sub_le h1).trans (add_le_add ((eLpNorm_add_le h1).trans (add_le_add ?_ ?_)) ?_)
  -- The force: `‖ℙf‖_{(H¹_σ)*} ≤ ‖f‖₂`.
  · exact eLpNorm_mono hF fun t ↦ norm_gelfandDual_toLpL_solenoidalProjection_le (f t)
  -- The convective term, by Ladyzhenskaya's inequality and the energy bounds.
  · refine (eLpNorm_mono hN fun t ↦ (norm_neg _).le).trans
      ((eLpNorm_lerayConvectiveL_comp_le hd hρ hu).trans ?_)
    have hd4 : 0 ≤ (2 - finrank ℝ E / 2 : ℝ) := by
      have : (finrank ℝ E : ℝ) ≤ 4 := by exact_mod_cast hd.2
      linarith
    gcongr
    · exact h.eLpNorm_toLpL_comp_top_le hν.le hf hw hae
    · exact h.eLpNorm_weakFDerivL_comp_le hν hf hw hae
  -- The viscous term, by the bound on the gradient and Hölder's inequality in time.
  · refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2 hA).trans ?_
    have hexp : 1 / (4 / (finrank ℝ E : ℝ≥0∞)).toReal - 1 / (2 : ℝ≥0∞).toReal =
        finrank ℝ E / 4 - 1 / 2 := by
      rw [ENNReal.toReal_div]
      simp
    rw [hexp, Measure.restrict_apply_univ, Real.volume_Ioo, mul_right_comm]
    gcongr
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun t ↦ weakFDerivL E 2 volume (u t))
      (c := ν * finrank ℝ E) hA (.of_forall fun t ↦ ?_) 2).trans ?_
    · rw [smul_apply, norm_smul, Real.norm_of_nonneg hν.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_gradientForm_apply_le (u t)) hν.le
    · gcongr
      exact h.eLpNorm_weakFDerivL_comp_le hν hf hw hae

end Derivative

end IsLerayRegularizedSolution

end TauCeti
