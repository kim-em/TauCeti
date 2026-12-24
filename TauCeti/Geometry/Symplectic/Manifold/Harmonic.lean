/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
import scripts.DocRoles

set_option doc.verso true

/-!
# Harmonic functions on compact almost complex surfaces are constant

Let $`(C, j)` be a surface with a smooth almost complex structure, oriented so that every frame
$`(e, j e)` is positive. A real function $`\tau` on $`C` is harmonic when its _conjugate
differential_ $`d\tau \circ j` is closed. For instance, if $`\sigma + i \tau` is holomorphic, then
$`d\tau(j e) = d\sigma(e)`, so $`d\tau \circ j = d\sigma` is closed. Here $`\sigma` may take values
in a circle, so that $`d\sigma` is a closed one-form which need not be exact; this is the case of a
holomorphic map to the cylinder $`(\mathbb{R} / \mathbb{Z}) \times \mathbb{R}`.

On a compact boundaryless surface, a $`C^1` function whose conjugate differential is a closed smooth
one-form is locally constant
({forward}`TauCeti.SmoothAlmostComplexStructure.mvfderiv_eq_zero_of_isClosed`). Write
$`\beta = d\tau \circ j` for the closed conjugate differential. By the Leibniz rule,

$`d(\tau \beta)(e, j e) = d\tau(e) \beta(j e) - d\tau(j e) \beta(e) = -(d\tau(e)^2 + d\tau(j e)^2)`,

since $`\beta(j e) = d\tau(j(j e)) = -d\tau(e)` and $`\beta(e) = d\tau(j e)`. So $`-d(\tau \beta)`
is a nonnegative top form, positive wherever $`d\tau \ne 0`, and Stokes' theorem gives
$`\int_C d(\tau \beta) = 0`. Hence $`d\tau = 0` everywhere. No integrable complex coordinates on
$`C` are used, and $`\tau` need only be $`C^1`.

The positivity step,
{name}`TauCeti.SmoothAlmostComplexStructure.integralTopForm_pos_of_forall_nonneg`, turns the sign of
$`-d(\tau \beta)` on the frames $`(e, j e)` into the sign of its integral.

## Main results

* {forward}`TauCeti.SmoothAlmostComplexStructure.mvfderiv_eq_zero_of_isClosed`: a $`C^1` function on
  a compact boundaryless surface whose conjugate differential $`d\tau \circ j` is a closed smooth
  one-form has zero differential.

## References

* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  Sections 9 and 19 (harmonic functions and the conjugate differential $`* d\tau`).
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (energy of holomorphic curves and Stokes'
  theorem).
-/

public section

noncomputable section

open Module
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothAlmostComplexStructure

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C] (j : SmoothAlmostComplexStructure I C) {o : Manifold.Orientation I C (Fin 2)}

/-- *Harmonic functions on compact surfaces are constant.* Let {lean}`C` be a compact boundaryless
surface with an almost complex structure {lean}`j`, oriented so that the frames $`(e, j e)` are
positive, and let {lean}`τ` be a $`C^1` function whose conjugate differential $`d\tau \circ j` is a
closed smooth one-form {lean}`β`. Then {lean}`τ` has zero differential at every point. -/
theorem mvfderiv_eq_zero_of_isClosed [T2Space C] [CompactSpace C] [BoundarylessManifold I C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    {τ : C → ℝ} (hτ : ContMDiff I 𝓘(ℝ) 1 τ) {β : SmoothForm I C ℝ 1} (hβ : β.IsClosed)
    (hτβ : ∀ c e, mvfderiv I τ c (j c e) = β.val c ![e]) (c : C) : mvfderiv I τ c = 0 := by
  -- The one-form `α = τ β`, and the top form `η = -dα`.
  set α : RoughForm I C ℝ 1 := fun c ↦ τ c • β.val c
  have hα : IsSmoothForm I 1 α := (β.isSmoothForm.of_le (by simp)).fun_smul hτ
  set η : RoughForm I C ℝ 2 := (-1 : ℝ) • mextDeriv α
  -- On a frame `(e, j e)`, `η` is the energy density `dτ(e)² + dτ(j e)²`.
  have hη (c : C) (e : TangentSpace I c) :
      η c ![e, j c e] = mvfderiv I τ c e ^ 2 + mvfderiv I τ c (j c e) ^ 2 := by
    have hβ' : mextDeriv β.val c ![e, j c e] = 0 := by
      rw [(SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero β).1 hβ c]
      rfl
    have hβj : β.val c ![j c e] = -mvfderiv I τ c e := by
      rw [← hτβ, apply_apply, map_neg]
    simp only [η, Pi.smul_apply, _root_.smul_apply, smul_eq_mul]
    rw [mextDeriv_fun_smul_apply (hτ.mdifferentiableAt one_ne_zero)
      ((β.isSmoothForm.contMDiff c).mdifferentiableAt (by simp)), hβ', hβj, ← hτβ]
    ring
  -- By Stokes' theorem, `∫_C η = 0`.
  have hint : integralTopForm o η = 0 := by
    rw [integralTopForm_smul, integralTopForm_mextDeriv_eq_zero o hα
      (isClosed_tsupport _).isCompact, mul_zero]
  by_contra hne
  obtain ⟨e, he⟩ : ∃ e, mvfderiv I τ c e ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  -- `η` is positive on the frame `(e, j e)`.
  refine (j.integralTopForm_pos_of_forall_nonneg ho (hα.continuous_mextDeriv.smul (-1))
    (isClosed_tsupport _).isCompact (fun c' e' ↦ (hη c' e').symm ▸ by positivity)
    (e₀ := e) (by rw [hη]; positivity)).ne' hint

end SmoothAlmostComplexStructure

end TauCeti
