/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Analysis.InnerProductSpace.OrthogonalSpanSingleton
public import TauCeti.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.InnerProductSpace.RankOne
import scripts.DocRoles

set_option doc.verso true

/-!
# The derivative of the projection onto a moving line

Let $`E` be a real inner product space. On the nonzero vectors, the orthogonal projection $`P(v)`,
the {name}`Submodule.starProjection` of $`\mathbb{R} \cdot v`, onto the line spanned by $`v` is
differentiable ({forward}`TauCeti.hasFDerivAt_starProjection_span_singleton`). Its derivative in the
direction $`w` is

$`P'(v)\, w = \|v\|^{-2} (\langle v, \cdot \rangle a + \langle a, \cdot \rangle v)`, where $`a` is
the {name}`Submodule.starProjection` of $`w` onto $`(\mathbb{R} \cdot v)^\perp`

({forward}`TauCeti.starProjectionSpanSingletonFDeriv`): only the part $`a` of $`w` orthogonal to
$`v` moves the line, and moving $`v` along itself does not move it
({forward}`TauCeti.starProjectionSpanSingletonFDeriv_apply_self`). Since $`a \bot v`, the operator
norm of $`P'(v)\, w` is exactly $`\|a\| / \|v\|`
({forward}`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply`), so $`\|P'(v)\| \le \|v\|^{-1}`:
the line turns at most at the rate $`\|v'\| / \|v\|`. The projection onto the orthogonal hyperplane
$`(\mathbb{R} \cdot v)^\perp` has derivative $`-P'(v)`
({forward}`TauCeti.hasFDerivAt_starProjection_orthogonal_span_singleton`).

Along a curve $`\gamma` with $`\gamma(s) \ne 0`, the projection $`\Pi(s)`, the
{name}`Submodule.starProjection` of $`\mathbb{R} \cdot \gamma(s)`, has derivative
$`P'(\gamma s) (\gamma' s)` ({forward}`HasDerivAt.starProjection_span_singleton`), which sends
$`\gamma s` to the part of $`\gamma' s` orthogonal to $`\gamma s`
({forward}`TauCeti.starProjectionSpanSingletonFDeriv_apply_apply_self`), and the projection
$`\Pi \xi` of a moving vector has derivative $`\Pi' \xi + \Pi \xi'`
({forward}`HasDerivAt.starProjection_span_singleton_apply`). Such moving projections split a space
of sections along a nowhere-vanishing section, as the longitudinal projection along the velocity of
a trajectory does.

## Main definitions

* {forward}`TauCeti.starProjectionSpanSingletonFDeriv` $`v`: the derivative at $`v` of
  $`u \mapsto \operatorname{starProjection}(\mathbb{R} \cdot u)`.

## Main results

* {forward}`TauCeti.hasFDerivAt_starProjection_span_singleton`: the projection onto
  $`\mathbb{R} \cdot u` is differentiable at every $`v \ne 0`, and smooth there
  ({forward}`TauCeti.contDiffAt_starProjection_span_singleton`,
  {forward}`ContDiff.starProjection_span_singleton`).
* {forward}`TauCeti.hasFDerivAt_starProjection_orthogonal_span_singleton`: so is the projection onto
  $`(\mathbb{R} \cdot u)^\perp`.
* {forward}`HasDerivAt.starProjection_span_singleton`,
  {forward}`HasDerivAt.starProjection_span_singleton_apply`: the derivative of the projection onto a
  moving line along a curve, and the product rule for the projection of a moving vector.
* {forward}`TauCeti.norm_starProjectionSpanSingletonFDeriv_apply`: $`\|P'(v) w\| = \|a\| / \|v\|`
  for the part $`a` of $`w` orthogonal to $`v`.

## Implementation notes

Over $`\mathbb{R}` the conjugation {lean}`starRingEnd ℝ` is the identity by definition, so the
sesquilinear $`\operatorname{innerSL}(\mathbb{R})` is also a bilinear map $`E \to E \to \mathbb{R}`,
continuous and $`\mathbb{R}`-linear in each argument; the derivative is computed from that reading
through {name}`HasFDerivAt.clm_comp`. Over $`\mathbb{C}` the projection onto $`\mathbb{C} \cdot v`
is only real differentiable in $`v`, which is why the statements are over $`\mathbb{R}`.
-/

public section

noncomputable section

open InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace TauCeti

/-- *The derivative of the projection onto the line $`\mathbb{R} \cdot v`* in the direction $`w`:
$`\xi \mapsto \|v\|^{-2} (\langle v, \xi \rangle a + \langle a, \xi \rangle v)`, where $`a` is the
part of $`w` orthogonal to {lean}`v`. It is the derivative of
{lean}`fun u : E ↦ (ℝ ∙ u).starProjection` at every $`v \ne 0`
({forward}`TauCeti.hasFDerivAt_starProjection_span_singleton`), and it is zero at $`v = 0`
({forward}`TauCeti.starProjectionSpanSingletonFDeriv_zero`). -/
def starProjectionSpanSingletonFDeriv (v : E) : E →L[ℝ] E →L[ℝ] E :=
  (‖v‖ ^ 2)⁻¹ • (((rankOne ℝ).flip v + rankOne ℝ v).comp (ℝ ∙ v)ᗮ.starProjection)

/-- The value of {name}`TauCeti.starProjectionSpanSingletonFDeriv`: the derivative of the projection
onto $`\mathbb{R} \cdot v` in the direction {lean}`w` is
$`\|v\|^{-2} (a \otimes v^* + v \otimes a^*)` for the part $`a` of {lean}`w` orthogonal to
{lean}`v`. -/
theorem starProjectionSpanSingletonFDeriv_apply (v w : E) :
    starProjectionSpanSingletonFDeriv v w = (‖v‖ ^ 2)⁻¹ •
      (rankOne ℝ ((ℝ ∙ v)ᗮ.starProjection w) v + rankOne ℝ v ((ℝ ∙ v)ᗮ.starProjection w)) :=
  (rfl)

/-- The derivative of the projection onto $`\mathbb{R} \cdot v` evaluated on a vector {lean}`ξ`:
$`\|v\|^{-2} (\langle v, \xi \rangle a + \langle a, \xi \rangle v)` for the part $`a` of {lean}`w`
orthogonal to {lean}`v`. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_apply_apply (v w ξ : E) :
    starProjectionSpanSingletonFDeriv v w ξ = (‖v‖ ^ 2)⁻¹ •
      (⟪v, ξ⟫ • (ℝ ∙ v)ᗮ.starProjection w + ⟪(ℝ ∙ v)ᗮ.starProjection w, ξ⟫ • v) :=
  (rfl)

/-- *The moving line turns in the orthogonal direction*: for $`v \ne 0`, the derivative of the
projection onto $`\mathbb{R} \cdot v` in the direction {lean}`w` sends {lean}`v` to the part of
{lean}`w` orthogonal to {lean}`v`. -/
theorem starProjectionSpanSingletonFDeriv_apply_apply_self {v : E} (hv : v ≠ 0) (w : E) :
    starProjectionSpanSingletonFDeriv v w v = (ℝ ∙ v)ᗮ.starProjection w := by
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp [smul_smul, hv']

/-- *Moving {lean}`v` along its own line does not move the line*: the derivative of the projection
onto $`\mathbb{R} \cdot v` in the direction {lean}`v` vanishes. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_apply_self (v : E) :
    starProjectionSpanSingletonFDeriv v v = 0 := by
  simp [starProjectionSpanSingletonFDeriv_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self v)]

/-- {name}`starProjectionSpanSingletonFDeriv` vanishes at $`v = 0`. This is a junk value: unless
{lean}`E` is trivial, the projection the map sending $`u` to the {name}`Submodule.starProjection` of
$`\mathbb{R} \cdot u` is discontinuous, so not differentiable, at $`u = 0`. -/
@[simp]
theorem starProjectionSpanSingletonFDeriv_zero :
    starProjectionSpanSingletonFDeriv (0 : E) = 0 := by
  ext w ξ
  simp

/-- *The norm of the derivative of the projection onto a moving line*: the derivative in the
direction {lean}`w` has operator norm $`\|a\| / \|v\|`, where $`a` is the part of {lean}`w`
orthogonal to {lean}`v`. -/
theorem norm_starProjectionSpanSingletonFDeriv_apply (v w : E) :
    ‖starProjectionSpanSingletonFDeriv v w‖ = ‖(ℝ ∙ v)ᗮ.starProjection w‖ / ‖v‖ := by
  rw [starProjectionSpanSingletonFDeriv_apply]
  exact norm_inv_norm_sq_smul_rankOne_add_rankOne
    (inner_starProjection_orthogonal_singleton_eq_zero (𝕜 := ℝ) v w)

/-- The derivative of the projection onto $`\mathbb{R} \cdot v` in the direction {lean}`w` has norm
at most $`\|w\| / \|v\|`. -/
theorem norm_starProjectionSpanSingletonFDeriv_apply_le (v w : E) :
    ‖starProjectionSpanSingletonFDeriv v w‖ ≤ ‖w‖ / ‖v‖ := by
  rw [norm_starProjectionSpanSingletonFDeriv_apply]
  gcongr
  exact (ℝ ∙ v)ᗮ.norm_starProjection_apply_le w

/-- The derivative of the projection onto $`\mathbb{R} \cdot v` has operator norm at most
{lean}`‖v‖⁻¹`. -/
theorem norm_starProjectionSpanSingletonFDeriv_le (v : E) :
    ‖starProjectionSpanSingletonFDeriv v‖ ≤ ‖v‖⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 (norm_nonneg v)) fun w ↦ by
    simpa [div_eq_inv_mul] using norm_starProjectionSpanSingletonFDeriv_apply_le v w

/-- The projection onto $`\mathbb{R} \cdot u` as the operator
$`\|u\|^{-2} \langle u, \cdot \rangle u`, read through the real-bilinear
$`\operatorname{innerSL}(\mathbb{R})`. -/
private theorem starProjection_span_singleton_eq_smul_comp :
    (fun u : E ↦ (ℝ ∙ u).starProjection) = fun u ↦ (‖u‖ ^ 2)⁻¹ •
      (ContinuousLinearMap.toSpanSingleton ℝ u).comp (innerSL ℝ u) := by
  funext u
  rw [Submodule.starProjection_span_singleton_eq_inv_norm_sq_smul_rankOne, rankOne_def']
  -- `innerSL ℝ u` read as a real-linear functional, see the implementation notes.
  rfl

/-- *The projection onto the line $`\mathbb{R} \cdot u` is differentiable in $`u \ne 0`*, with
derivative {name}`TauCeti.starProjectionSpanSingletonFDeriv`. -/
theorem hasFDerivAt_starProjection_span_singleton {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E ↦ (ℝ ∙ u).starProjection) (starProjectionSpanSingletonFDeriv v) v := by
  have hF := starProjection_span_singleton_eq_smul_comp (E := E)
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hinv : HasFDerivAt (fun u : E ↦ (‖u‖ ^ 2)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-((‖v‖ ^ 2) ^ 2)⁻¹)).comp
        (2 • innerSL ℝ v)) v :=
    (hasFDerivAt_inv hv2).comp v (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hspan : HasFDerivAt (fun u : E ↦ ContinuousLinearMap.toSpanSingleton ℝ u)
      (ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).toContinuousLinearMap v :=
    (ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).hasFDerivAt
  have hinner : HasFDerivAt (fun u : E ↦ innerSL ℝ u) (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) v :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt
  rw [hF]
  convert hinv.smul (hspan.clm_comp hinner) using 1
  ext w ξ
  -- `innerSL_apply_apply` for the real-bilinear reading of `innerSL ℝ`.
  have hinner_apply (a b : E) : (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) a b = ⟪a, b⟫ := rfl
  simp [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
    inner_sub_left, real_inner_smul_left, hinner_apply]
  module

/-- *The projection onto the line $`\mathbb{R} \cdot u` is smooth in $`u \ne 0`.* -/
theorem contDiffAt_starProjection_span_singleton {n : WithTop ℕ∞} {v : E} (hv : v ≠ 0) :
    ContDiffAt ℝ n (fun u : E ↦ (ℝ ∙ u).starProjection) v := by
  rw [starProjection_span_singleton_eq_smul_comp]
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  exact ((contDiff_norm_sq ℝ).contDiffAt.inv hv2).smul
    ((ContinuousLinearMap.toSpanSingletonCLE : E ≃L[ℝ] ℝ →L[ℝ] E).contDiff.contDiffAt.clm_comp
      (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).contDiff.contDiffAt)

/-- *The projection onto the hyperplane $`(\mathbb{R} \cdot u)^\perp` is differentiable in
$`u \ne 0`*, with derivative the negative of that of the projection onto $`\mathbb{R} \cdot u`. -/
theorem hasFDerivAt_starProjection_orthogonal_span_singleton {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun u : E ↦ (ℝ ∙ u)ᗮ.starProjection)
      (-starProjectionSpanSingletonFDeriv v) v := by
  rw [funext fun u : E ↦ Submodule.starProjection_orthogonal (ℝ ∙ u)]
  have h := (hasFDerivAt_const (ContinuousLinearMap.id ℝ E) v).sub
    (hasFDerivAt_starProjection_span_singleton hv)
  rwa [zero_sub] at h

end TauCeti

/-- *The projection onto a moving line is smooth*: if {lean}`γ` is $`C^n` and never vanishes, then
{lean}`fun t ↦ (ℝ ∙ γ t).starProjection` is $`C^n`. -/
theorem ContDiff.starProjection_span_singleton {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : WithTop ℕ∞} {γ : F → E} (hγ : ContDiff ℝ n γ) (h0 : ∀ t, γ t ≠ 0) :
    ContDiff ℝ n fun t ↦ (ℝ ∙ γ t).starProjection :=
  contDiff_iff_contDiffAt.2 fun t ↦
    (TauCeti.contDiffAt_starProjection_span_singleton (h0 t)).comp t hγ.contDiffAt

/-- *The derivative of the projection onto a moving line, within a set*: if {lean}`γ` has derivative
{lean}`γ'` within {lean}`s` at {lean}`t` and {lean}`γ t ≠ 0`, then
{lean}`fun r ↦ (ℝ ∙ γ r).starProjection` has derivative
{lean}`TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ'` within {lean}`s` at {lean}`t`. -/
theorem HasDerivWithinAt.starProjection_span_singleton {γ : ℝ → E} {γ' : E} {s : Set ℝ} {t : ℝ}
    (hγ : HasDerivWithinAt γ γ' s t) (ht : γ t ≠ 0) :
    HasDerivWithinAt (fun r ↦ (ℝ ∙ γ r).starProjection)
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ') s t :=
  (TauCeti.hasFDerivAt_starProjection_span_singleton ht).comp_hasDerivWithinAt t hγ

/-- *The derivative of the projection onto a moving line*: if {lean}`γ` has derivative {lean}`γ'` at
{lean}`t` and {lean}`γ t ≠ 0`, then {lean}`fun r ↦ (ℝ ∙ γ r).starProjection` has derivative
{lean}`TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ'` at {lean}`t`. -/
theorem HasDerivAt.starProjection_span_singleton {γ : ℝ → E} {γ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (ht : γ t ≠ 0) :
    HasDerivAt (fun r ↦ (ℝ ∙ γ r).starProjection)
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ') t :=
  (TauCeti.hasFDerivAt_starProjection_span_singleton ht).comp_hasDerivAt t hγ

/-- *The product rule for the projection of a moving vector onto a moving line, within a set*:
$`\nabla (\Pi \xi) = \Pi' \xi + \Pi \nabla\xi` for $`\Pi =`
{lean}`fun r ↦ (ℝ ∙ γ r).starProjection`. -/
theorem HasDerivWithinAt.starProjection_span_singleton_apply {γ ξ : ℝ → E} {γ' ξ' : E}
    {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ γ' s t) (ht : γ t ≠ 0)
    (hξ : HasDerivWithinAt ξ ξ' s t) :
    HasDerivWithinAt (fun r ↦ (ℝ ∙ γ r).starProjection (ξ r))
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ' (ξ t) +
        (ℝ ∙ γ t).starProjection ξ') s t :=
  HasDerivWithinAt.clm_apply (hγ.starProjection_span_singleton ht) hξ

/-- *The product rule for the projection of a moving vector onto a moving line*:
$`\nabla (\Pi \xi) = \Pi' \xi + \Pi \nabla\xi` for $`\Pi =`
{lean}`fun r ↦ (ℝ ∙ γ r).starProjection`. -/
theorem HasDerivAt.starProjection_span_singleton_apply {γ ξ : ℝ → E} {γ' ξ' : E} {t : ℝ}
    (hγ : HasDerivAt γ γ' t) (ht : γ t ≠ 0) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun r ↦ (ℝ ∙ γ r).starProjection (ξ r))
      (TauCeti.starProjectionSpanSingletonFDeriv (γ t) γ' (ξ t) +
        (ℝ ∙ γ t).starProjection ξ') t :=
  HasDerivAt.clm_apply (hγ.starProjection_span_singleton ht) hξ
