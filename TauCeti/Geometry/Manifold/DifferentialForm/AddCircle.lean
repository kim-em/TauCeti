/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle.Cover
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import scripts.DocRoles

set_option doc.verso true

/-!
# The time form of the circle {name}`AddCircle` $`p`

For a positive real $`p`, the circle $`\operatorname{AddCircle}(p) = \mathbb{R} / p\mathbb{Z}`
carries a canonical one-form $`dt_p`, the time form {forward}`AddCircle.timeForm` $`p`. It is the
unique one-form whose pullback along the quotient map
$`q_p : \mathbb{R} \to \operatorname{AddCircle}(p)` is the differential $`dt` of the coordinate of
$`\mathbb{R}`. It descends from $`dt` because $`dt` is invariant under the translations
$`t \mapsto t + k p` by which $`\mathbb{R}` covers the circle.

The charts of {name}`AddCircle` $`p` are local real lifts
({name}`AddCircle.coe_apply_of_mem_atlas`), so its tangent spaces are read as $`\mathbb{R}` through
lifts, and $`dt_p` sends each tangent vector to itself. In every chart its coordinate expression is
constant, so it is a smooth one-form. As a section of the cotangent bundle it is the constant
section {lean}`id : ℝ →L[ℝ] ℝ`. On the source of any local real lift $`c`, $`dt_p` is the
differential of $`c`. It is closed, since the circle is one-dimensional, and it vanishes nowhere.

The time form is invariant under the translations of the circle. Multiplication by an integer $`k`
pulls it back to $`k \cdot dt_p`, the rescaling
$`\operatorname{AddCircle}(p) \simeq \operatorname{AddCircle}(q)` pulls $`dt_q` back to
$`(p^{-1} \cdot q) \cdot dt_p`, and the covering map
$`\operatorname{AddCircle}(p) \to \operatorname{AddCircle}(q)` for a multiple $`p` of $`q` pulls
$`dt_q` back to $`dt_p`. Its integral along the curve $`t \mapsto q_p t` from $`a` to $`b` is
$`b - a`; one circuit $`0 \le t \le p` of the circle has integral $`p`.

On the cylinder $`\operatorname{AddCircle}(p) \times \mathbb{R}`, the wedge of the pulled-back time
form and the real coordinate form evaluates as the determinant in the real tangent coordinates.

## Main definitions

* {forward}`AddCircle.timeForm` $`p`: the time form $`dt_p` of {name}`AddCircle` $`p`, a smooth real
  one-form.

## Main results

* {forward}`AddCircle.mpullback_coe_timeForm`: the pullback of $`dt_p` along $`q_p` is $`dt`.
* {forward}`AddCircle.mpullback_coe_injective`, {forward}`AddCircle.eq_timeForm_iff`: a form on
  {name}`AddCircle` $`p` is determined by its pullback along $`q_p`, so $`dt_p` is the only form
  pulling back to $`dt`.
* {forward}`AddCircle.mpullback_prodMap_coe_apply`: pulling a form on
  $`\operatorname{AddCircle}(p) \times \operatorname{AddCircle}(q)` back along the quotient map
  $`\mathbb{R} \times \mathbb{R} \to \operatorname{AddCircle}(p) \times \operatorname{AddCircle}(q)`
  does not change its values.
* {forward}`AddCircle.timeForm_apply_eq_mextDeriv_of_coe_apply`: on the source of a local real lift
  $`c`, $`dt_p` is the differential of $`c`.
* {forward}`AddCircle.isClosed_timeForm`, {forward}`AddCircle.timeForm_apply_ne_zero`: $`dt_p` is
  closed and nowhere vanishing; in particular it is not zero
  ({forward}`AddCircle.timeForm_ne_zero`).
* {forward}`AddCircle.mpullback_add_right_timeForm`, {forward}`AddCircle.mpullback_zsmul_timeForm`,
  {forward}`AddCircle.mpullback_diffeomorphAddCircle_timeForm`,
  {forward}`AddCircle.mpullback_coverMap_timeForm`: the pullbacks of the time form along
  translations, integer multiplications, rescalings and covering maps.
* {forward}`AddCircle.pathIntegral_timeForm_coe`: the integral of $`dt_p` along $`q_p` from $`a` to
  $`b` is $`b - a`.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 11 (covectors on the circle and line integrals).
-/

public section

noncomputable section

open Set Filter TauCeti
open scoped Manifold Topology ContDiff

namespace AddCircle

variable (p : ℝ) [Fact (0 < p)]

/-- The constant family of identity covectors on {lean}`AddCircle p` is a smooth one-form: in every
chart its coordinate expression is constant. -/
private theorem isSmoothForm_timeForm :
    IsSmoothForm 𝓘(ℝ) ∞ (fun x : AddCircle p ↦ ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace 𝓘(ℝ) x) ℝ (0 : Fin 1) (ContinuousLinearMap.id ℝ ℝ)) := by
  refine IsSmoothForm.of_contDiffWithinAt_inChartAt_self fun x ↦ ?_
  have hx := mem_extChartAt_target (I := 𝓘(ℝ)) x
  refine (contDiffWithinAt_const (c := ContinuousAlternatingMap.ofSubsingleton ℝ ℝ ℝ (0 : Fin 1)
    (ContinuousLinearMap.id ℝ ℝ))).congr_of_eventuallyEq_of_mem ?_ (by simp)
  filter_upwards [nhdsWithin_le_nhds
    ((isOpen_extChartAt_target (I := 𝓘(ℝ)) x).mem_nhds hx)] with z hz
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [RoughForm.inChartAt_apply, modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
    mfderiv_extChartAt_symm x hz]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- The time form $`dt_p` of the circle {lean}`AddCircle p`: the smooth one-form sending each
tangent vector, read in $`\mathbb{R}` through the local real lifts that are the charts of
{lean}`AddCircle p`, to itself. It is the unique form pulling back to $`dt` along the quotient map
{lean}`ℝ → AddCircle p` ({forward}`AddCircle.eq_timeForm_iff`). -/
def timeForm : SmoothForm 𝓘(ℝ) (AddCircle p) ℝ 1 :=
  ⟨fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace 𝓘(ℝ) x) ℝ 0
    (ContinuousLinearMap.id ℝ ℝ), (isSmoothForm_timeForm p).mem_smoothBundleForms⟩

/-- The time form sends a tangent vector of {lean}`AddCircle p` to itself. -/
@[simp]
theorem timeForm_apply (x : AddCircle p) (v : Fin 1 → TangentSpace 𝓘(ℝ) x) :
    (timeForm p).val x v = v 0 :=
  (rfl)

/-- On the circle cylinder, the wedge of the angular time form and the real coordinate form
evaluates as the determinant of the two tangent vectors. -/
theorem eval₂_wedge_timeForm_realLineCoordForm (y : AddCircle p × ℝ)
    (v w : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) y) :
    SmoothBundleForm.eval₂
      (SmoothForm.wedge (SmoothForm.mpullback Prod.fst contMDiff_fst (timeForm p))
        (SmoothForm.mpullback Prod.snd contMDiff_snd SmoothForm.realLineCoordForm)) y v w =
      v.1 * w.2 - w.1 * v.2 := by
  simp only [SmoothForm.eval₂_wedge_one_one, SmoothForm.mpullback_fst_apply,
    SmoothForm.mpullback_snd_apply, timeForm_apply, SmoothForm.realLineCoordForm_apply,
    Manifold.tangentSpaceProdEquiv_apply, Matrix.cons_val_zero]

/-- As a section of the cotangent bundle, the time form is the constant section {name}`id`. -/
@[simp]
theorem degreeOneEquiv_timeForm (x : AddCircle p) :
    SmoothForm.degreeOneEquiv (timeForm p) x = ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [SmoothForm.degreeOneEquiv_apply_apply, timeForm_apply]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- The time form vanishes nowhere. -/
theorem timeForm_apply_ne_zero (x : AddCircle p) : (timeForm p).val x ≠ 0 := fun h ↦ by
  -- The time form sends the tangent vector `1` to `1` (`AddCircle.timeForm_apply`).
  have h₁ : (1 : ℝ) = 0 := DFunLike.congr_fun h fun _ ↦ (1 : ℝ)
  exact one_ne_zero h₁

/-- The time form is not the zero form. -/
theorem timeForm_ne_zero : timeForm p ≠ 0 := fun h ↦
  timeForm_apply_ne_zero p 0 (by simp [h])

/-- The time form is closed: on the one-dimensional circle every two-form vanishes. -/
theorem isClosed_timeForm : (timeForm p).IsClosed :=
  SmoothForm.isClosed_of_finrank_le (by simp) _

/-! ### Pullback to the real line -/

/-- The time form pulls back along the quotient map {lean}`ℝ → AddCircle p` to the differential
$`dt` of the coordinate of $`\mathbb{R}`. -/
theorem mpullback_coe_timeForm :
    mpullback 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) (timeForm p).val =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ) id) := by
  funext t
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply, timeForm_apply, mfderiv_coe, mextDeriv_ofFunction_id_apply]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- A form on {lean}`AddCircle p` is determined by its pullback along the quotient map
{lean}`ℝ → AddCircle p`: the quotient map is surjective with derivative the identity. -/
theorem mpullback_coe_injective {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} :
    Function.Injective (mpullback 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) :
      RoughForm 𝓘(ℝ) (AddCircle p) F k → RoughForm 𝓘(ℝ) ℝ F k) := by
  intro α β h
  funext x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have h₁ (w : Fin k → TangentSpace 𝓘(ℝ) t) :
      mpullback 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) α t w =
        mpullback 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) β t w :=
    DFunLike.congr_fun (congrFun h t) w
  simp only [mpullback_apply, mfderiv_coe] at h₁
  -- The identity of `ℝ` fixes the tangent vectors of `AddCircle p`, which are real numbers.
  exact h₁ v

variable {p} in
/-- Pulling a form on the torus {lean}`AddCircle p × AddCircle q` back along the quotient map
{lean}`ℝ × ℝ → AddCircle p × AddCircle q` leaves its values unchanged, since the quotient map has
derivative the identity. -/
theorem mpullback_prodMap_coe_apply {q : ℝ} [Fact (0 < q)] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {k : ℕ} (β : RoughForm (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle p × AddCircle q) F k)
    (z : ℝ × ℝ) (v : Fin k → TangentSpace 𝓘(ℝ, ℝ × ℝ) z) :
    mpullback 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
        (Prod.map ((↑) : ℝ → AddCircle p) ((↑) : ℝ → AddCircle q)) β z v =
      β ((z.1 : AddCircle p), (z.2 : AddCircle q)) v := by
  rw [mpullback_apply, mfderiv_prodMap_coe, Prod.map_apply]
  -- The identity derivative fixes each tangent vector; the tangent spaces of `ℝ × ℝ` and of the
  -- torus are type synonyms of `ℝ × ℝ`, so the module structure is named explicitly.
  exact congrArg (β _) (funext fun i ↦ ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := ℝ × ℝ) _)

variable {p} in
/-- The time form is the unique one-form on {lean}`AddCircle p` pulling back to $`dt` along the
quotient map {lean}`ℝ → AddCircle p`. -/
theorem eq_timeForm_iff {α : RoughForm 𝓘(ℝ) (AddCircle p) ℝ 1} :
    α = (timeForm p).val ↔
      mpullback 𝓘(ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle p) α =
        mextDeriv (RoughForm.ofFunction 𝓘(ℝ) id) := by
  refine ⟨fun h ↦ h ▸ mpullback_coe_timeForm p, fun h ↦ mpullback_coe_injective p ?_⟩
  rw [h, mpullback_coe_timeForm]

variable {p} in
/-- On the source of a local real lift {lean}`c` of {lean}`AddCircle p`, the time form is the
differential of {lean}`c`. -/
theorem timeForm_apply_eq_mextDeriv_of_coe_apply {c : OpenPartialHomeomorph (AddCircle p) ℝ}
    (hc : ∀ x ∈ c.source, (c x : AddCircle p) = x) {x : AddCircle p} (hx : x ∈ c.source) :
    (timeForm p).val x = mextDeriv (RoughForm.ofFunction 𝓘(ℝ) c) x := by
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [timeForm_apply, mextDeriv_ofFunction, mvfderiv, mfderiv_of_coe_apply hc hx,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-! ### Pullback along maps of circles -/

/-- The time form is invariant under the translations of {lean}`AddCircle p`. -/
@[simp]
theorem mpullback_add_right_timeForm (a : AddCircle p) :
    mpullback 𝓘(ℝ) 𝓘(ℝ) (· + a) (timeForm p).val = (timeForm p).val := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [mpullback_apply, mfderiv_add_right, timeForm_apply]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- Multiplication by an integer {lean}`k` pulls the time form back to $`k \cdot dt_p`. -/
@[simp]
theorem mpullback_zsmul_timeForm (k : ℤ) :
    mpullback 𝓘(ℝ) 𝓘(ℝ) (fun y : AddCircle p ↦ k • y) (timeForm p).val = k • (timeForm p).val := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [mpullback_apply, mfderiv_zsmul, timeForm_apply, Pi.smul_apply,
    FunLike.coe_smul]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-- The rescaling {lean}`AddCircle p ≃ AddCircle q` pulls the time form of {lean}`AddCircle q` back
to $`(p^{-1} \cdot q) \cdot dt_p`. -/
@[simp]
theorem mpullback_diffeomorphAddCircle_timeForm (q : ℝ) [Fact (0 < q)] (n : ℕ∞ω) :
    mpullback 𝓘(ℝ) 𝓘(ℝ) (diffeomorphAddCircle p q n) (timeForm q).val =
      (p⁻¹ * q) • (timeForm p).val := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [mpullback_apply, mfderiv_diffeomorphAddCircle, timeForm_apply, Pi.smul_apply,
    FunLike.coe_smul]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

variable {p} in
/-- For a period {lean}`p` that is an integer multiple of {lean}`q`, the covering map
{lean}`AddCircle p → AddCircle q` pulls the time form of {lean}`AddCircle q` back to the time form
of {lean}`AddCircle p`. -/
@[simp]
theorem mpullback_coverMap_timeForm {q : ℝ} [Fact (0 < q)] (h : p ∈ AddSubgroup.zmultiples q) :
    mpullback 𝓘(ℝ) 𝓘(ℝ) (coverMap h) (timeForm q).val = (timeForm p).val := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  simp only [mpullback_apply, mfderiv_coverMap, timeForm_apply]
  -- Tangent vectors of `AddCircle p` are real numbers, on which the identity of `ℝ` acts.
  rfl

/-! ### Integration along the circle -/

/-- The integral of the time form along the curve {lean}`fun (t : ℝ) ↦ (t : AddCircle p)` from
{lean}`a` to {lean}`b` is $`b - a`. In particular one circuit $`0 \le t \le p` of the circle has
integral {lean}`p`. -/
@[simp]
theorem pathIntegral_timeForm_coe (a b : ℝ) :
    pathIntegral (timeForm p).val ((↑) : ℝ → AddCircle p) a b = b - a := by
  simp only [pathIntegral_def, Manifold.curveVelocity_apply, mfderiv_coe]
  -- The velocity `1` of the curve is a real number, sent to itself by the identity of `ℝ`.
  exact (intervalIntegral.integral_const (1 : ℝ)).trans (by simp)

end AddCircle
