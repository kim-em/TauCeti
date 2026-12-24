/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
public import Mathlib.Topology.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import scripts.DocRoles

set_option doc.verso true

/-!
# Line integrals are bounded by the length of the curve

Fix a Riemannian metric on a manifold $`M`, so that every tangent space carries a norm. A $`1`-form
$`\varphi` with values in a normed space $`F` is bounded by $`C` when
$`\|\varphi_x(v)\| \le C \|v\|` for every tangent vector $`v` at every point $`x`, in the Riemannian
norm; the least such $`C` is the uniform ($`C^0`) norm of $`\varphi`. The line integral
$`\int_\gamma \varphi` of such a form along a curve $`\gamma` is bounded by $`C` times the
Riemannian length $`\operatorname{pathELength}(I, \gamma, a, b)` of $`\gamma` on $`[a, b]`:

$`\|\int_{\gamma} \varphi\| \le C L(\gamma)`

({forward}`TauCeti.enorm_pathIntegral_le_mul_pathELength`). No regularity of $`\gamma` or $`\varphi`
is needed: when the integrand is not integrable the integral is $`0`, and when $`\gamma` is not
differentiable its velocity is $`0` in both integrands. For a curve that is $`C^1` on $`[a, b]` the
length is finite ({name}`ContMDiffOn.pathELength_eq_ofReal_integral_norm_curveVelocityWithin`),
which gives the real-valued form {forward}`TauCeti.norm_pathIntegral_le_mul_toReal_pathELength`.

These bounds make integration along a fixed curve of finite length (for instance one that is
$`C^1` on $`[a, b]`) a bounded linear functional for the uniform norm of forms. They underlie the
uniform estimates for the periods of closed forms in
{module -checked}`TauCeti.Geometry.Manifold.DeRham.FiniteDimensional.Estimate`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 11, section _Line Integrals_.
-/

public section

open Bundle MeasureTheory Set
open scoped ENNReal NNReal Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- *Line integrals are bounded by length.* If a $`1`-form {lean}`φ` satisfies
$`\|\varphi_x(v)\| \le C \|v\|` for every tangent vector $`v`, in the Riemannian norm, then its line
integral along any curve {lean}`γ` over $`[a, b]` is at most {lean}`C` times the Riemannian length
of {lean}`γ` on $`[a, b]`. -/
theorem enorm_pathIntegral_le_mul_pathELength {φ : RoughForm I M F 1} {C : ℝ≥0}
    (hφ : ∀ x (v : TangentSpace I x), ‖φ x ![v]‖ ≤ C * ‖v‖) (γ : ℝ → M) {a b : ℝ}
    (hab : a ≤ b) :
    ‖pathIntegral φ γ a b‖ₑ ≤ C * Manifold.pathELength I γ a b := by
  rw [pathIntegral_def, intervalIntegral.integral_of_le hab,
    Manifold.pathELength_eq_setLIntegral_enorm_curveVelocity_Icc, ← restrict_Ioc_eq_restrict_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  -- The integrand is the form on the velocity `γ'(t)`, bounded by `C ‖γ'(t)‖`.
  simpa [← ofReal_norm, ENNReal.ofReal_mul, Matrix.vec_single_eq_const] using
    ENNReal.ofReal_le_ofReal (hφ _ _)

/-- *Line integrals along $`C^1` curves are bounded by length.* If a $`1`-form {lean}`φ` satisfies
$`\|\varphi_x(v)\| \le C \|v\|` for every tangent vector $`v`, in the Riemannian norm, and {lean}`γ`
is $`C^1` on $`[a, b]`, then $`\|\int_{\gamma} \varphi\| \le C L`, where $`L` is the (finite)
Riemannian length of {lean}`γ` on $`[a, b]`. -/
theorem norm_pathIntegral_le_mul_toReal_pathELength [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {φ : RoughForm I M F 1}
    {C : ℝ≥0} (hφ : ∀ x (v : TangentSpace I x), ‖φ x ![v]‖ ≤ C * ‖v‖) {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b)) (hab : a ≤ b) :
    ‖pathIntegral φ γ a b‖ ≤ C * (Manifold.pathELength I γ a b).toReal := by
  have hfin : Manifold.pathELength I γ a b ≠ ∞ := by
    rw [hγ.pathELength_eq_ofReal_integral_norm_curveVelocityWithin subset_rfl]
    exact ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin)
    (enorm_pathIntegral_le_mul_pathELength hφ γ hab)

end TauCeti
