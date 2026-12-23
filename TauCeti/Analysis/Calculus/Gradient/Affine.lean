/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Analysis.Calculus.Gradient
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradients under translations and scalings of the variable

For a scalar function $`f` on a Hilbert space, composing with a translation of the variable
translates the gradient, and composing with the scaling $`y \mapsto c \cdot y` scales the gradient
by $`\operatorname{conj}(c)` and evaluates it at $`c \cdot x`. These are the gradient forms of
Mathlib's {name}`fderiv_comp_add_right`, {name}`fderiv_comp_sub` and {name}`fderiv_comp_smul`, and
like them they need no differentiability hypothesis: both sides vanish where $`f` is not
differentiable.

Together with the homogeneity {name}`TauCeti.gradient_const_smul` they give the gradient of a
rescaled function $`y \mapsto c f (a \cdot (y - b))`, the form in which a problem instance is moved
to a prescribed starting point and scale.

## Main statements

* {forward}`TauCeti.gradient_comp_add_right`: $`\nabla (y \mapsto f(y + a))(x) = \nabla f(x + a)`.
* {forward}`TauCeti.gradient_comp_sub`: $`\nabla (y \mapsto f(y - a))(x) = \nabla f(x - a)`.
* {forward}`TauCeti.gradient_comp_smul`:
  $`\nabla (y \mapsto f(c \cdot y))(x) = \operatorname{conj}(c) \cdot \nabla f(c \cdot x)`.
* {forward}`TauCeti.gradient_mul_comp_smul_sub`:
  $`\nabla (y \mapsto c \, f(a \cdot (y - b)))(x) = (\operatorname{conj}(c) \operatorname{conj}(a)) \cdot \nabla f(a \cdot (x - b))`.
* {forward}`LipschitzWith.gradient_sq_mul_comp_inv_smul_sub`: over $`\mathbb{R}`, the rescaling
  $`y \mapsto s^2 \varphi(s^{-1} (y - x_0))` keeps the Lipschitz constant of the gradient.
-/

public section

open InnerProductSpace
open scoped ComplexConjugate Gradient NNReal

namespace TauCeti

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

/-- Translating the variable translates the gradient: {lean}`∇ (fun y ↦ f (y + a)) x = ∇ f (x + a)`.
No differentiability hypothesis is needed. -/
theorem gradient_comp_add_right (f : F → 𝕜) (a x : F) :
    ∇ (fun y ↦ f (y + a)) x = ∇ f (x + a) := by
  rw [gradient, gradient, fderiv_comp_add_right]

/-- Translating the variable translates the gradient: {lean}`∇ (fun y ↦ f (y - a)) x = ∇ f (x - a)`.
No differentiability hypothesis is needed. -/
theorem gradient_comp_sub (f : F → 𝕜) (a x : F) :
    ∇ (fun y ↦ f (y - a)) x = ∇ f (x - a) := by
  rw [gradient, gradient, fderiv_comp_sub]

/-- Scaling the variable by {lean}`c` scales the gradient by {lean}`conj c`:
{lean}`∇ (fun y ↦ f (c • y)) x = conj c • ∇ f (c • x)`. Over $`\mathbb{R}` the conjugation is the
identity. No differentiability hypothesis is needed. -/
theorem gradient_comp_smul (c : 𝕜) (f : F → 𝕜) (x : F) :
    ∇ (fun y ↦ f (c • y)) x = conj c • ∇ f (c • x) := by
  apply (toDual 𝕜 F).injective
  rw [toDual_gradient, fderiv_comp_smul, map_smulₛₗ, toDual_gradient, RCLike.conj_conj]

/-- *The gradient of a rescaled function.* The gradient of $`y \mapsto c f (a \cdot (y - b))` at
{lean}`x` is {lean}`(conj c * conj a) • ∇ f (a • (x - b))`. Over $`\mathbb{R}` the conjugations are
the identity. No differentiability hypothesis is needed. -/
theorem gradient_mul_comp_smul_sub (c a : 𝕜) (f : F → 𝕜) (b x : F) :
    ∇ (fun y ↦ c * f (a • (y - b))) x = (conj c * conj a) • ∇ f (a • (x - b)) := by
  have h : (fun y ↦ c * f (a • (y - b))) = c • fun y ↦ f (a • (y - b)) := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul]
  rw [h, gradient_const_smul, gradient_comp_sub (fun z ↦ f (a • z)), gradient_comp_smul,
    smul_smul]

/-- *Rescaling keeps the Lipschitz constant of the gradient.* If $`\nabla \varphi` is
{lean}`L`-Lipschitz, so is the gradient of $`y \mapsto s^2 \varphi(s^{-1} (y - x_0))`, for every
{lean}`s` and {lean}`x₀`. -/
theorem _root_.LipschitzWith.gradient_sq_mul_comp_inv_smul_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L (∇ φ)) (s : ℝ) (x₀ : E) :
    LipschitzWith L (∇ fun y ↦ s ^ 2 * φ (s⁻¹ • (y - x₀))) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  simp only [gradient_mul_comp_smul_sub, conj_trivial, sq, mul_self_mul_inv]
  rw [dist_smul₀, Real.norm_eq_abs]
  calc |s| * dist (∇ φ (s⁻¹ • (y - x₀))) (∇ φ (s⁻¹ • (y' - x₀))) ≤
        |s| * (L * dist (s⁻¹ • (y - x₀)) (s⁻¹ • (y' - x₀))) := by
        gcongr
        exact hφ.dist_le_mul _ _
    _ = |s * s⁻¹| * (L * dist y y') := by
        rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_mul]
        ring
    _ ≤ L * dist y y' := by
        rcases eq_or_ne s 0 with rfl | hs
        · simp [mul_nonneg L.coe_nonneg dist_nonneg]
        · rw [mul_inv_cancel₀ hs, abs_one, one_mul]

end TauCeti
