/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UnitDisc.AdjointBoundary
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Green
import TauCeti.MeasureTheory.Integral.Circle.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import scripts.DocRoles

set_option doc.verso true

/-!
# The duality for the rotating-line problem on the disc

On the unit disc with boundary values of $`\xi` on the rotating line $`w^{k / 2} \mathbb{R}`, the
cokernel of $`\bar{\partial}` is represented by the adjoint solutions
{forward_lean}`TauCeti.unitDiscAdjointKernel k`: the forms
$`\eta = \operatorname{conj}(g) \, d(\operatorname{conj}(z))` with $`g` holomorphic and
$`\eta(\partial_\theta)` on the same line. The pairing of $`\eta` with
$`\bar{\partial}\xi \, d(\operatorname{conj}(z))` is a positive multiple of
$`\int \operatorname{Re}(g \, \bar{\partial}\xi)`. By Green's formula for $`\bar{\partial}`
({name}`TauCeti.integral_ball_smul_conjWirtingerDeriv_eq_circleIntegral_of_diffContOnCl`) it reduces
to the boundary term $`\frac{1}{2} \int \operatorname{Re}(w g \xi) \, d\theta`, and the adjoint
boundary condition is exactly the condition that makes $`w g \xi` purely imaginary on the circle for
every admissible $`\xi` ({name}`TauCeti.adjoint_boundary_iff_forall_re_mul_eq_zero`). So every
adjoint solution is orthogonal to the image of $`\bar{\partial}`: this is one direction of the
duality (C.1.3) of McDuff–Salamon on the disc model. The other direction, that a function orthogonal
to all adjoint solutions lies in the image, is the solvability of the Riemann–Hilbert problem and is
not treated here.

## Main results

* {forward}`TauCeti.integral_ball_re_mul_conjWirtingerDeriv_eq_zero_of_mem_unitDiscAdjointKernel`:
  the orthogonality $`\int_{|z| < 1} \operatorname{Re}(g \, \bar{\partial}\xi) = 0` for adjoint
  solutions $`g` and $`\xi` with boundary values on the rotating line.

## Checks

* {forward}`TauCeti.integral_ball_im_conjWirtingerDeriv_eq_zero_of_eq_zpow_neg_two_mul_conj`: for
  $`k = -2` the adjoint solutions are the real multiples of the constant $`-I`
  ({name}`TauCeti.unitDiscAdjointKernel_neg_two`), and the resulting orthogonality is
  $`\int \operatorname{Im}(\bar{\partial}\xi) = 0`.
* {forward}`TauCeti.exists_mem_unitDiscCauchyRiemannKernel_integral_ball_re_mul_ne_zero`: the
  unshifted condition {forward_lean (ns := TauCeti)}`g ∈ unitDiscCauchyRiemannKernel k` is not the
  dual one. For $`k = 0`, $`g = 1` and $`\xi z = \operatorname{Re} z`, real on the circle with
  $`\bar{\partial}\xi = \frac{1}{2}`, the pairing is $`\pi / 2`
  ({forward}`TauCeti.integral_ball_re_conjWirtingerDeriv_ofReal_re`).

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C (the duality (C.1.3)).
-/

public section

namespace TauCeti

open Complex Metric MeasureTheory Set Filter Topology
open scoped ComplexConjugate Real

variable {ξ : ℂ → ℂ}

/-! ### Orthogonality of the adjoint solutions to the image of $`\bar{\partial}` -/

/-- *Adjoint solutions are orthogonal to the image of $`\bar{\partial}`.* Let {lean}`ξ` be real
$`C^1` near the closed unit disc with boundary values on the rotating line $`w^{k / 2} \mathbb{R}`,
that is $`\xi(w) = w^k \cdot \operatorname{conj}(\xi(w))` for $`\|w\| = 1`, and let {lean}`u`
restrict on the closed disc to an adjoint solution of index {lean}`k`. Then
$`\int_{|z| < 1} \operatorname{Re}(u \, \bar{\partial}\xi) \, dA = 0`. This is one direction of the
duality (C.1.3) of McDuff–Salamon on the disc model: the form
$`\operatorname{conj}(u) \, d(\operatorname{conj}(z))` is $`L^2`-orthogonal to
$`\bar{\partial}\xi \, d(\operatorname{conj}(z))`. -/
theorem integral_ball_re_mul_conjWirtingerDeriv_eq_zero_of_mem_unitDiscAdjointKernel {k : ℤ}
    {u : ℂ → ℂ} (hu : (closedBall (0 : ℂ) 1).domRestrict u ∈ unitDiscAdjointKernel k)
    (hξ : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 ξ z)
    (hb : ∀ w ∈ sphere (0 : ℂ) 1, ξ w = w ^ k * conj (ξ w)) :
    ∫ z in ball (0 : ℂ) 1, (u z * conjWirtingerDeriv ξ z 1).re = 0 := by
  obtain ⟨u', hu', hbu', hres⟩ := mem_unitDiscAdjointKernel_iff.1 hu
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, u z = u' z := fun z hz ↦
    (congrFun hres ⟨z, hz⟩).symm
  have hu'c : ContinuousOn u' (closedBall 0 1) := by
    simpa [closure_ball (0 : ℂ) one_ne_zero] using hu'.continuousOn
  have hFi := integrableOn_ball_smul_conjWirtingerDeriv hu'c hξ
  have hG := integral_ball_smul_conjWirtingerDeriv_eq_circleIntegral_of_diffContOnCl one_pos hu' hξ
  simp only [smul_eq_mul] at hFi hG
  have hre := integral_re hFi
  simp only [RCLike.re_to_complex] at hre
  rw [setIntegral_congr_fun measurableSet_ball fun z hz ↦ by
      rw [heq z (ball_subset_closedBall hz)],
    hre, hG, ← integral_neg_pi_pi_eq_circleIntegral, ← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  -- Pointwise on the circle the integrand is purely imaginary.
  have hpt (θ : ℝ) : (2 * I)⁻¹ * (circleMap 0 1 θ * I * (u' (circleMap 0 1 θ) *
      ξ (circleMap 0 1 θ))) =
        ((2⁻¹ * (circleMap 0 1 θ * u' (circleMap 0 1 θ) * ξ (circleMap 0 1 θ)).im : ℝ) : ℂ) *
          I := by
    have hre := re_mul_mul_eq_zero_of_adjoint_boundary (hbu' (circleMap 0 1 θ) (by simp))
      (hb _ (by simp))
    set x := circleMap 0 1 θ * u' (circleMap 0 1 θ) * ξ (circleMap 0 1 θ) with hx
    have hx' : x = (x.im : ℂ) * I := by
      conv_lhs => rw [← re_add_im x, hre]
      simp
    have h2I : (2 * I)⁻¹ * (circleMap 0 1 θ * I * (u' (circleMap 0 1 θ) *
        ξ (circleMap 0 1 θ))) = 2⁻¹ * x := by
      rw [hx]
      field_simp
    rw [h2I]
    conv_lhs => rw [hx']
    push_cast
    ring
  simp_rw [hpt, intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
  simp

/-! ### Checks -/

/-- *Check: orthogonality for $`k = -2`.* For {lean}`ξ` real $`C^1` near the closed unit disc with
$`\xi(w) = w^{-2} \cdot \operatorname{conj}(\xi(w))` on the circle,
$`\int_{|z| < 1} \operatorname{Im}(\bar{\partial}\xi) \, dA = 0`: the pairing of
$`\bar{\partial}\xi` with the adjoint solution $`-I` of
{name}`TauCeti.unitDiscAdjointKernel_neg_two`. -/
theorem integral_ball_im_conjWirtingerDeriv_eq_zero_of_eq_zpow_neg_two_mul_conj
    (hξ : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 ξ z)
    (hb : ∀ w ∈ sphere (0 : ℂ) 1, ξ w = w ^ (-2 : ℤ) * conj (ξ w)) :
    ∫ z in ball (0 : ℂ) 1, (conjWirtingerDeriv ξ z 1).im = 0 := by
  have h := integral_ball_re_mul_conjWirtingerDeriv_eq_zero_of_mem_unitDiscAdjointKernel
    (u := fun _ ↦ -I)
    (by rw [unitDiscAdjointKernel_neg_two]; exact Submodule.mem_span_singleton_self _) hξ hb
  simpa using h

/-- The integral over the unit disc of $`\bar{\partial}` of $`\xi z = \operatorname{Re} z`: since
$`\bar{\partial}(\operatorname{Re} z) = \frac{1}{2}`, it is half the area $`\pi`. -/
theorem integral_ball_re_conjWirtingerDeriv_ofReal_re :
    ∫ z in ball (0 : ℂ) 1, (conjWirtingerDeriv (fun z : ℂ ↦ (z.re : ℂ)) z 1).re = π / 2 := by
  have h (z : ℂ) : conjWirtingerDeriv (fun z : ℂ ↦ (z.re : ℂ)) z 1 = 2⁻¹ := by
    have hL : (fun z : ℂ ↦ (z.re : ℂ)) = ⇑(ofRealCLM.comp reCLM : ℂ →L[ℝ] ℂ) := by
      funext z
      simp
    rw [conjWirtingerDeriv_apply, hL, (ofRealCLM.comp reCLM).fderiv]
    simp
  simp only [h, setIntegral_const]
  simp [Measure.real]
  ring

/-- *Check: the unshifted condition is not the dual one.* The plausible dual condition
{forward_lean}`g ∈ unitDiscCauchyRiemannKernel k`, without the shift $`k \mapsto -k - 2`, does not
make the pairing vanish: for $`k = 0`, the real constant $`g = 1` is a solution,
$`\xi z = \operatorname{Re} z` is real on the circle, and
$`\int_{|z| < 1} \operatorname{Re}(g \, \bar{\partial}\xi) \, dA = \pi / 2 \ne 0`. -/
theorem exists_mem_unitDiscCauchyRiemannKernel_integral_ball_re_mul_ne_zero :
    ∃ u ξ : ℂ → ℂ, (closedBall (0 : ℂ) 1).domRestrict u ∈ unitDiscCauchyRiemannKernel 0 ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 1 ξ z) ∧
      (∀ w ∈ sphere (0 : ℂ) 1, ξ w = w ^ (0 : ℤ) * conj (ξ w)) ∧
      ∫ z in ball (0 : ℂ) 1, (u z * conjWirtingerDeriv ξ z 1).re ≠ 0 := by
  refine ⟨fun _ ↦ 1, fun z ↦ (z.re : ℂ), mem_unitDiscCauchyRiemannKernel_iff.2
    ⟨fun _ ↦ 1, diffContOnCl_const, fun w _ ↦ by simp, rfl⟩,
    fun z _ ↦ (ofRealCLM.comp reCLM).contDiff.contDiffAt, fun w _ ↦ by simp, ?_⟩
  simp only [one_mul, integral_ball_re_conjWirtingerDeriv_ofReal_re]
  positivity

end TauCeti
