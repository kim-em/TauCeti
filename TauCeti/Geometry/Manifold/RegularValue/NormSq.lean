/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular values of the squared norm

On a real inner product space every nonzero value of $`x \mapsto \|x\|^2` is regular
({forward}`TauCeti.isRegularValue_norm_sq`): the derivative at $`x` is
$`v \mapsto 2 \langle x, v \rangle`, which is onto as soon as $`x \ne 0`. The same holds for every
nonzero value of $`x \mapsto -\|x\|^2` ({forward}`TauCeti.isRegularValue_neg_norm_sq`), whose
derivative is the negated one, and for every nonzero value of the squared distance
$`x \mapsto \|x - c\|^2` to a point $`c` ({forward}`TauCeti.isRegularValue_norm_sub_sq`), which is
the squared norm composed with a translation. More generally, for any continuous linear $`A`, every
nonzero value of the quadratic form $`x \mapsto \langle A(x), x \rangle` is regular
({forward}`ContinuousLinearMap.isRegularValue_inner_apply_self`): on the level
$`\langle A(x), x \rangle = c \ne 0`, the derivative
$`v \mapsto \langle A(v), x \rangle + \langle A(x), v \rangle` takes the value $`2 c` at $`x`, so it
is onto. For a subspace $`K` with orthogonal projection $`P`, the map $`x \mapsto \|P(x)\|^2` is the
quadratic form $`x \mapsto \langle P(x), x \rangle`
({name}`Submodule.norm_sq_starProjection_eq_inner`), so every nonzero value of it is regular
({forward}`Submodule.isRegularValue_norm_sq_starProjection`).
-/

public section

open scoped ContDiff Manifold RealInnerProductSpace

section Quadric

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form $`x \mapsto \langle A(x), x \rangle` is smooth. -/
theorem ContinuousLinearMap.contMDiff_inner_apply_self (A : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ⟪A x, x⟫) :=
  (A.contDiff.inner ℝ contDiff_id).contMDiff

/-- Every nonzero value {lean}`c` of the quadratic form $`x \mapsto \langle A(x), x \rangle` is a
regular value: on the level, the derivative
$`v \mapsto \langle A(v), x \rangle + \langle A(x), v \rangle` takes the value $`2 c \ne 0` at
{lean}`x`, so it is a nonzero linear functional and hence onto. -/
theorem ContinuousLinearMap.isRegularValue_inner_apply_self (A : E →L[ℝ] E) {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ⟪A x, x⟫) c := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  rw [isRegularPoint_iff_surjective_fderiv,
    (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x) : HasFDerivAt (fun y ↦ ⟪A y, y⟫) _ x).fderiv]
  refine LinearMap.surjective_of_ne_zero (f := (_ : E →L[ℝ] ℝ).toLinearMap) fun h ↦ hc ?_
  have := LinearMap.congr_fun h x
  simp [fderivInnerCLM_apply, hx] at this
  linarith

end Quadric

namespace Submodule

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K : Submodule ℝ E)
  [K.HasOrthogonalProjection]

/-- The squared norm of the orthogonal projection onto {lean}`K` is smooth. -/
theorem contMDiff_norm_sq_starProjection :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp K.starProjection.contDiff).contMDiff

/-- Every nonzero value of $`x \mapsto \|P(x)\|^2` is a regular value:
$`\|P(x)\|^2 = \langle P(x), x \rangle` is the quadratic form of $`P`, whose nonzero values are
regular. -/
theorem isRegularValue_norm_sq_starProjection {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖K.starProjection x‖ ^ (2 : ℕ)) c := by
  rw [funext K.norm_sq_starProjection_eq_inner]
  exact K.starProjection.isRegularValue_inner_apply_self hc

end Submodule

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Every nonzero value of the squared norm on a real inner product space is a regular value:
the derivative $`v \mapsto 2 \langle x, v \rangle` at a point $`x \ne 0` is onto. -/
theorem isRegularValue_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x‖ ^ 2) c := by
  simpa [Submodule.starProjection_top] using
    (⊤ : Submodule ℝ E).isRegularValue_norm_sq_starProjection hc

/-- The squared distance to {lean}`c` is smooth. -/
theorem contMDiff_norm_sub_sq (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ ‖x - c‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff

/-- Every nonzero value of the squared distance to {lean}`c` is a regular value: it is the squared
norm composed with the translation $`x \mapsto x - c`, whose derivative is the identity. -/
theorem isRegularValue_norm_sub_sq (c : E) {a : ℝ} (ha : a ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ ‖x - c‖ ^ (2 : ℕ)) a :=
  (isRegularValue_norm_sq ha).comp (g := fun x : E ↦ x - c)
    fun x _ ↦ isRegularPoint_sub_const c x

/-- The negated squared norm is smooth on the flat space. -/
theorem contMDiff_neg_norm_sq_model_space {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) k fun x : E ↦ -‖x‖ ^ 2 :=
  (contDiff_norm_sq ℝ).neg.contMDiff

/-- Every nonzero value of the negated squared norm on a real inner product space is a regular
value: its derivative at a point is the negation of that of the squared norm, which is onto at
every point of the level $`\|x\|^2 = -c`. -/
theorem isRegularValue_neg_norm_sq {c : ℝ} (hc : c ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x‖ ^ 2) c :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sq (neg_ne_zero.2 hc))

/-- The negated squared distance to {lean}`c` is smooth. -/
theorem contMDiff_neg_norm_sub_sq (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) :=
  ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.contMDiff

/-- Every nonzero value of the negated squared distance to {lean}`c` is a regular value. -/
theorem isRegularValue_neg_norm_sub_sq (c : E) {a : ℝ} (ha : a ≠ 0) :
    IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) (fun x : E ↦ -‖x - c‖ ^ (2 : ℕ)) a :=
  isRegularValue_neg_iff.2 (isRegularValue_norm_sub_sq c (neg_ne_zero.2 ha))

end TauCeti
