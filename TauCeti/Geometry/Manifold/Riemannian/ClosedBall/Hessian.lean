/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ClosedBall.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.SecondDerivative
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hessian on the closed unit ball

The inclusion of the closed unit ball of a real inner product space $`E` of dimension $`n`, with its
Euclidean metric {name}`TauCeti.closedBallEuclideanMetric`, into $`E` with its flat metric is a
local Riemannian isometry ({name}`TauCeti.isLocalRiemannianIsometry_subtypeVal_closedBall`): it is
analytic, its differential is invertible at every point, including the points of the boundary
sphere, and the metric of the ball is induced by it. The naturality of the Levi-Civita connection
under local Riemannian isometries holds at boundary points as well, so the Hessian of the
restriction $`f \circ \iota` of a function $`f : E \to \mathbb{R}`, $`C^2` at $`x`, is the second
Fréchet derivative of $`f` at every point of the closed ball, boundary included:

$`\operatorname{Hess}(f \circ \iota)(u, w) = D^2 f(x)(d\iota\, u, d\iota\, w)`.

In particular $`\operatorname{Hess}(1 - |x|^2) = -2 g`
({forward}`TauCeti.hessian_one_sub_norm_sq_closedBall`), and for the second boundary defining
function $`\rho' = (2 + \langle a, x \rangle)(1 - |x|^2)`,
$`\operatorname{Hess} \rho' = (2 + \langle a, x \rangle) \operatorname{Hess} \rho` on vectors $`u`
with $`d\iota\, u` orthogonal to $`x`; at a boundary point these are exactly the vectors tangent to
the boundary sphere. For $`\|a\| \le 1` both Hessians are negative on every nonzero such vector, so
the two defining functions $`\rho` and $`\rho'` give the same sign there.

## Main statements

* {forward}`TauCeti.hessian_comp_subtypeVal_closedBall`: the Hessian of $`f \circ \iota` on the
  closed unit ball is the second Fréchet derivative of $`f`.
* {forward}`TauCeti.hessian_one_sub_norm_sq_closedBall`: the Hessian of $`1 - |x|^2` is $`-2` times
  the Euclidean metric, so it is negative on every nonzero vector
  ({forward}`TauCeti.hessian_one_sub_norm_sq_closedBall_apply_self_neg`).
* {forward}`TauCeti.hessian_two_add_inner_mul_one_sub_norm_sq_closedBall`: the Hessian of
  $`(2 + \langle a, x \rangle)(1 - |x|^2)`, with its restriction to vectors orthogonal to $`x`
  ({forward}`TauCeti.hessian_two_add_inner_mul_one_sub_norm_sq_closedBall_of_inner_eq_zero`) and its
  sign there for $`\|a\| \le 1`
  ({forward}`TauCeti.hessian_two_add_inner_mul_one_sub_norm_sq_closedBall_apply_self_neg`).

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (induced metrics on submanifolds).
-/

public section

open Bundle Metric Module TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace Gradient

noncomputable section

namespace TauCeti

variable {n : ℕ} [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (finrank ℝ E = n)]

/-- *The Hessian on the closed unit ball.* For a function $`f : E \to \mathbb{R}`, $`C^2` at a point
{lean}`x` of the closed unit ball, the Hessian of its restriction $`f \circ \iota` for the Euclidean
metric is the second Fréchet derivative of {lean}`f` at {lean}`x`, evaluated on the images of the
tangent vectors under the differential of the inclusion. This holds at the points of the boundary
sphere as well. -/
theorem hessian_comp_subtypeVal_closedBall {f : E → ℝ} {x : closedBall (0 : E) 1}
    (hf : ContDiffAt ℝ 2 f x) (u w : TangentSpace (𝓡∂ n) x) :
    hessian (𝓡∂ n) (f ∘ Subtype.val) x u w =
      fderiv ℝ (fderiv ℝ f) x
        (mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u)
        (mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x w) := by
  have : FiniteDimensional ℝ E :=
    Module.finite_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = n)]; exact NeZero.pos n)
  have hgrad : DifferentiableAt ℝ (∇ f) x :=
    (hf.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [isLocalRiemannianIsometry_subtypeVal_closedBall.hessian_comp
    (contMDiffAt_iff_contDiffAt.2 hf), hessian_eq_iteratedFDeriv_model_space hgrad,
    iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val, NormedSpace.fromTangentSpace_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]

/-- On the closed unit ball, the Hessian of $`1 - |x|^2` is $`-2` times the Euclidean metric, at
every point including the points of the boundary sphere. -/
theorem hessian_one_sub_norm_sq_closedBall (x : closedBall (0 : E) 1)
    (u w : TangentSpace (𝓡∂ n) x) :
    hessian (𝓡∂ n) (fun y : closedBall (0 : E) 1 ↦ 1 - ‖(y : E)‖ ^ 2) x u w = -2 * ⟪u, w⟫ := by
  have h := hessian_comp_subtypeVal_closedBall (f := fun y : E ↦ 1 - ‖y‖ ^ 2)
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt (x := (x : E))) u w
  rw [Function.comp_def] at h
  rw [h, fderiv_fderiv_one_sub_norm_sq_apply, inner_tangentSpace_closedBall, neg_mul]

/-- On the closed unit ball, the Hessian of $`1 - |x|^2` is negative on every nonzero tangent
vector, at every point including the points of the boundary sphere. -/
theorem hessian_one_sub_norm_sq_closedBall_apply_self_neg (x : closedBall (0 : E) 1)
    {u : TangentSpace (𝓡∂ n) x} (hu0 : u ≠ 0) :
    hessian (𝓡∂ n) (fun y : closedBall (0 : E) 1 ↦ 1 - ‖(y : E)‖ ^ 2) x u u < 0 := by
  rw [hessian_one_sub_norm_sq_closedBall, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hu0
  nlinarith

/-- On the closed unit ball, the Hessian of $`(2 + \langle a, x \rangle)(1 - |x|^2)` at {lean}`x` is
$`-2 (2 + \langle a, x \rangle) g(u, w) - 2 (\langle a, d\iota\, u \rangle \langle x, d\iota\, w \rangle + \langle a, d\iota\, w \rangle \langle x, d\iota\, u \rangle)`,
at every point including the points of the boundary sphere. -/
theorem hessian_two_add_inner_mul_one_sub_norm_sq_closedBall (a : E)
    (x : closedBall (0 : E) 1) (u w : TangentSpace (𝓡∂ n) x) :
    hessian (𝓡∂ n) (fun y : closedBall (0 : E) 1 ↦ (2 + ⟪a, (y : E)⟫) * (1 - ‖(y : E)‖ ^ 2)) x u w =
      -2 * (2 + ⟪a, (x : E)⟫) * ⟪u, w⟫ -
        2 * (⟪a, mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u⟫ *
            ⟪(x : E), mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x w⟫ +
          ⟪a, mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x w⟫ *
            ⟪(x : E), mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u⟫) := by
  have hl : ContDiff ℝ 2 (fun y : E ↦ 2 + ⟪a, y⟫) :=
    contDiff_const.add (contDiff_const.inner ℝ contDiff_id)
  have hq : ContDiff ℝ 2 (fun y : E ↦ 1 - ‖y‖ ^ 2) := contDiff_const.sub (contDiff_norm_sq ℝ)
  have h := hessian_comp_subtypeVal_closedBall (f := fun y : E ↦ (2 + ⟪a, y⟫) * (1 - ‖y‖ ^ 2))
    ((hl.mul hq).contDiffAt (x := (x : E))) u w
  rw [Function.comp_def] at h
  rw [h, fderiv_fderiv_fun_mul_apply hl.contDiffAt hq.contDiffAt, inner_tangentSpace_closedBall]
  set v₁ := mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u
  set v₂ := mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x w
  -- The derivatives of the two factors.
  have hdl : fderiv ℝ (fun y : E ↦ 2 + ⟪a, y⟫) = fun _ ↦ innerSL ℝ a := by
    funext y
    rw [fderiv_const_add]
    exact (innerSL ℝ a).fderiv
  have hdq (y : E) : fderiv ℝ (fun y : E ↦ 1 - ‖y‖ ^ 2) y = -(2 • innerSL ℝ y) := by
    rw [fderiv_const_sub, fderiv_norm_sq_apply]
  rw [hdl, fderiv_fun_const, fderiv_fderiv_one_sub_norm_sq_apply, hdq]
  simp only [zero_apply, innerSL_apply_apply, neg_apply, smul_apply,
    nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-- On vectors {lean}`u`, {lean}`w` with $`d\iota\, u`, $`d\iota\, w` orthogonal to {lean}`x`
($`\langle x, d\iota\, u \rangle = \langle x, d\iota\, w \rangle = 0`; at a boundary point these are
exactly the vectors tangent to the boundary sphere), the Hessian of the defining function
$`\rho' = (2 + \langle a, x \rangle) \rho`, $`\rho = 1 - |x|^2`, is
$`(2 + \langle a, x \rangle) \operatorname{Hess} \rho(u, w) = -2 (2 + \langle a, x \rangle) g(u, w)`.
-/
theorem hessian_two_add_inner_mul_one_sub_norm_sq_closedBall_of_inner_eq_zero (a : E)
    (x : closedBall (0 : E) 1) {u w : TangentSpace (𝓡∂ n) x}
    (hu : ⟪(x : E), mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u⟫ = 0)
    (hw : ⟪(x : E), mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x w⟫ = 0) :
    hessian (𝓡∂ n) (fun y : closedBall (0 : E) 1 ↦ (2 + ⟪a, (y : E)⟫) * (1 - ‖(y : E)‖ ^ 2)) x u w =
      (2 + ⟪a, (x : E)⟫) *
        hessian (𝓡∂ n) (fun y : closedBall (0 : E) 1 ↦ 1 - ‖(y : E)‖ ^ 2) x u w := by
  rw [hessian_two_add_inner_mul_one_sub_norm_sq_closedBall, hessian_one_sub_norm_sq_closedBall,
    hu, hw]
  ring

/-- For $`\|a\| \le 1`, the Hessian of the defining function
$`\rho' = (2 + \langle a, x \rangle)(1 - |x|^2)` of the closed unit ball is negative on every
nonzero vector {lean}`u` with $`d\iota\, u` orthogonal to {lean}`x`; at a boundary point these are
exactly the nonzero vectors tangent to the boundary sphere. Together with
{name}`TauCeti.hessian_one_sub_norm_sq_closedBall_apply_self_neg`, the Hessians of $`\rho'` and of
$`\rho = 1 - |x|^2` have the same (negative) sign on these vectors. -/
theorem hessian_two_add_inner_mul_one_sub_norm_sq_closedBall_apply_self_neg {a : E}
    (ha : ‖a‖ ≤ 1) (x : closedBall (0 : E) 1) {u : TangentSpace (𝓡∂ n) x} (hu0 : u ≠ 0)
    (hu : ⟪(x : E), mvfderiv (𝓡∂ n) (Subtype.val : closedBall (0 : E) 1 → E) x u⟫ = 0) :
    hessian (𝓡∂ n)
      (fun y : closedBall (0 : E) 1 ↦ (2 + ⟪a, (y : E)⟫) * (1 - ‖(y : E)‖ ^ 2)) x u u < 0 := by
  rw [hessian_two_add_inner_mul_one_sub_norm_sq_closedBall_of_inner_eq_zero a x hu hu]
  have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.property
  have h₁ := abs_real_inner_le_norm a (x : E)
  have h₂ : ‖a‖ * ‖(x : E)‖ ≤ 1 := by nlinarith [norm_nonneg a, norm_nonneg (x : E)]
  have h₃ := neg_abs_le ⟪a, (x : E)⟫
  exact mul_neg_of_pos_of_neg (by linarith)
    (hessian_one_sub_norm_sq_closedBall_apply_self_neg x hu0)

end TauCeti
