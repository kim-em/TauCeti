/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Pullback
public import TauCeti.Geometry.Manifold.DifferentialForm.Torus
public import TauCeti.Geometry.Manifold.Instances.CircleFamily.Torus
import scripts.DocRoles

set_option doc.verso true

/-!
# The angle forms and the time forms of a smooth family of tori

For finitely many positive period functions $`p i : B \to \mathbb{R}_{>0}` on a smooth manifold
$`B`, the family {forward_lean}`TauCeti.TorusFamily p` has the torus
$`\prod_{i} \operatorname{AddCircle}(p_i(b))` as its fiber over $`b`. This file puts on it, for each
factor $`i`, the two one-forms that extend the coordinate time forms $`dt_i` of the individual tori
({name}`TauCeti.torusTimeForm`) across the family. Each is the pullback, along the $`i`-th
coordinate $`(b, x) \mapsto (b, x i)` to the family of circles of $`p_i`
({name}`TauCeti.TorusFamily.coord`), of the corresponding form of that family of circles.

* The *angle form* $`\beta_i` ({forward}`TauCeti.TorusFamily.angleForm`) is the pullback of the
  angle form of the family of circles of $`p_i`, the differential of the $`i`-th normalized angle.
  It is defined and closed for all period functions, smooth or not, and restricts on the torus over
  $`b` to $`(p i b)^{-1} \cdot dt_i`.
* The *time form* $`\eta_i = p_i \cdot \beta_i` ({forward}`TauCeti.TorusFamily.timeForm`), for a
  smooth period function $`p_i`, is the pullback of the time form of the family of circles of
  $`p_i`. It restricts on the torus over $`b` to its coordinate time form $`dt_i`, and its exterior
  derivative is $`d(p_i \circ \operatorname{base}) \wedge \beta_i`. It is not closed in general.

Both forms are natural. Base change along a smooth map $`f : B' \to B` pulls back the forms of $`p`
to those of the periods $`p i \circ f`; in particular, along the inclusion of an open subset, the
forms of $`p` restrict to those of the family over that subset. The fiberwise rescaling from the
periods $`p` to the periods $`q` keeps the normalized angles, so it pulls the angle form $`\beta_i`
of $`q` back to that of $`p`, and the time form $`\eta_i` of $`q` back to $`(q_i / p_i)` times the
time form $`\eta_i` of $`p`.

For smooth period functions, the forms are computed on the real cover
$`Q(b, t) = (b, ([t j]_{p j b})_j)` of the family ({name}`TauCeti.TorusFamily.representative`), the
covering map from $`B \times (\iota \to \mathbb{R})`: $`Q^* \beta_i = d(t_i / p_i)` and
$`Q^* \eta_i = dt_i - (t_i / p_i) \cdot dp_i`, where $`p_i` stands for $`(b, t) \mapsto p i b`.
Every form pulled back along $`Q` is invariant under the deck translations
$`t \mapsto t + (k_j \, p_j(b))_j`; for $`Q^* \eta_i` the term $`k_i dp_i` coming from the
translated coordinate is cancelled by the change of $`t_i / p_i`.

## Main definitions

* {forward}`TauCeti.TorusFamily.angleForm` applied to $`p`, $`IB` and $`i`: the angle form
  $`\beta_i`.
* {forward}`TauCeti.TorusFamily.timeForm` applied to $`p`, $`IB`, $`i` and $`hp`: the time form
  $`\eta_i = p_i \cdot \beta_i`.

## Main results

* {forward}`TauCeti.TorusFamily.angleForm_apply`: the angle form is the differential of the $`i`-th
  normalized angle.
* {forward}`TauCeti.TorusFamily.isClosed_angleForm`,
  {forward}`TauCeti.TorusFamily.mpullback_mk_angleForm`: the angle form is closed and restricts to
  $`(p i b)^{-1} \cdot dt_i` on the torus over $`b`.
* {forward}`TauCeti.TorusFamily.timeForm_apply`,
  {forward}`TauCeti.TorusFamily.mpullback_mk_timeForm`: the time form is the angle form rescaled by
  the $`i`-th period, and restricts to $`dt_i` on the torus over $`b`.
* {forward}`TauCeti.TorusFamily.mextDeriv_timeForm`:
  $`d\eta_i = d(p_i \circ \operatorname{base}) \wedge \beta_i`.
* {forward}`TauCeti.TorusFamily.mpullback_comap_angleForm`,
  {forward}`TauCeti.TorusFamily.mpullback_comap_timeForm`: compatibility with base change.
* {forward}`TauCeti.TorusFamily.mpullback_rescale_angleForm`,
  {forward}`TauCeti.TorusFamily.mpullback_rescale_timeForm`: compatibility with the fiberwise
  rescalings.
* {forward}`TauCeti.TorusFamily.mpullback_representative_angleForm`,
  {forward}`TauCeti.TorusFamily.mpullback_representative_timeForm`: on the real cover,
  $`Q^* \beta_i = d(t_i / p_i)` and $`Q^* \eta_i = dt_i - (t_i / p_i) \cdot dp_i`.
* {forward}`TauCeti.TorusFamily.mpullback_deck_mpullback_representative`: forms pulled back to the
  real cover are invariant under the deck translations.

## References

* V. I. Arnold, _Mathematical Methods of Classical Mechanics_, second edition, Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (the angle variables of a family of invariant tori).
-/

public section

noncomputable section

open scoped Manifold ContDiff

namespace TauCeti

namespace TorusFamily

variable {B ι : Type*} [Fintype ι] (p : ι → B → PositivePeriod) {EB HB : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- Pull a form on the family of circles of {lean}`p i` back to the torus over {lean}`b`, through
the {lean}`i`-th coordinate, as the pullback along the {lean}`i`-th factor of its restriction to the
circle over {lean}`b`. -/
private theorem mpullback_mk_mpullback_coord (i : ι) (b : B)
    (φ : SmoothForm (IB.prod 𝓘(ℝ)) (CircleFamily.Pullback (p i)) ℝ 1) :
    SmoothForm.mpullback (mk b) (contMDiff_mk p IB ∞ b)
        (SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i) φ) =
      SmoothForm.mpullback (fun x ↦ x i) contMDiff_apply
        (SmoothForm.mpullback (CircleFamily.Pullback.mk b)
          (CircleFamily.Pullback.contMDiff_mk (p i) IB ∞ b) φ) :=
  -- On the torus over `b`, the `i`-th coordinate is the `i`-th factor followed by the inclusion
  -- of the circle over `b`.
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (funext (coord_mk p i b)) φ

/-! ### The angle forms -/

/-- The angle form $`\beta_i` of the family of tori: the pullback along the {lean}`i`-th coordinate
of the angle form of the family of circles of {lean}`p i`, the differential of the {lean}`i`-th
normalized angle. -/
def angleForm (i : ι) :
    SmoothForm (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (TorusFamily p) ℝ 1 :=
  SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i)
    (CircleFamily.Pullback.angleForm (p i) IB)

/-- The angle form $`\beta_i` is the pullback along the {lean}`i`-th coordinate of the angle form of
the family of circles of {lean}`p i`. -/
@[simp]
theorem mpullback_coord_angleForm (i : ι) :
    SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i)
      (CircleFamily.Pullback.angleForm (p i) IB) = angleForm p IB i :=
  (rfl)

/-- The angle form $`\beta_i` is the differential of the {lean}`i`-th normalized angle, read in the
real tangent lines of the unit-period circle. -/
@[simp]
theorem angleForm_apply (i : ι) (z : TorusFamily p)
    (v : Fin 1 → TangentSpace (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) z) :
    (angleForm p IB i).val z v =
      mfderiv (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) 𝓘(ℝ)
        (fun z ↦ (normalization p IB ∞ z).2 i) z (v 0) := by
  have hg := ((contMDiff_snd.comp (CircleFamily.Pullback.normalization (p i) IB ∞).contMDiff)
    (coord p i z)).mdifferentiableAt (by simp)
  have hc := (contMDiff_coord p IB ∞ i z).mdifferentiableAt (by simp)
  have h : (Prod.snd ∘ CircleFamily.Pullback.normalization (p i) IB ∞) ∘ coord p i =
      fun z ↦ (normalization p IB ∞ z).2 i :=
    funext fun z ↦ by simp
  rw [angleForm, SmoothForm.mpullback_apply, CircleFamily.Pullback.angleForm_apply, ← h]
  exact (mfderiv_comp_apply z hg hc (v 0)).symm

/-- The angle forms are closed. -/
theorem isClosed_angleForm (i : ι) : (angleForm p IB i).IsClosed :=
  (CircleFamily.Pullback.isClosed_angleForm (p i) IB).mpullback _ _

/-- On the torus over {lean}`b`, the angle form $`\beta_i` restricts to $`(p i b)^{-1} \cdot dt_i`.
-/
@[simp]
theorem mpullback_mk_angleForm (i : ι) (b : B) :
    SmoothForm.mpullback (mk b) (contMDiff_mk p IB ∞ b) (angleForm p IB i) =
      (p i b : ℝ)⁻¹ • torusTimeForm (fun j ↦ (p j b : ℝ)) i := by
  rw [angleForm, mpullback_mk_mpullback_coord, CircleFamily.Pullback.mpullback_mk_angleForm,
    map_smul, torusTimeForm_def]

/-! ### The time forms -/

/-- The time form $`\eta_i = p_i \cdot \beta_i` of the family of tori, for a smooth period function
{lean}`p i`: the pullback along the {lean}`i`-th coordinate of the time form of the family of
circles of {lean}`p i`. It restricts to the coordinate time form $`dt_i` on the torus over each
$`b`. -/
def timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) :
    SmoothForm (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (TorusFamily p) ℝ 1 :=
  SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i)
    (CircleFamily.Pullback.timeForm (p i) IB hp)

/-- The time form $`\eta_i` is the pullback along the {lean}`i`-th coordinate of the time form of
the family of circles of {lean}`p i`. -/
@[simp]
theorem mpullback_coord_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) :
    SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i)
      (CircleFamily.Pullback.timeForm (p i) IB hp) = timeForm p IB i hp :=
  (rfl)

/-- The time form $`\eta_i` is the angle form $`\beta_i` rescaled by the {lean}`i`-th period at the
base point. -/
@[simp]
theorem timeForm_apply (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) (z : TorusFamily p)
    (v : Fin 1 → TangentSpace (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) z) :
    (timeForm p IB i hp).val z v = p i z.base * (angleForm p IB i).val z v := by
  rw [timeForm, angleForm, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply,
    CircleFamily.Pullback.timeForm_apply, base_coord]

/-- On the torus over {lean}`b`, the time form $`\eta_i` restricts to the coordinate time form
$`dt_i`. -/
@[simp]
theorem mpullback_mk_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) (b : B) :
    SmoothForm.mpullback (mk b) (contMDiff_mk p IB ∞ b) (timeForm p IB i hp) =
      torusTimeForm (fun j ↦ (p j b : ℝ)) i := by
  rw [timeForm, mpullback_mk_mpullback_coord, CircleFamily.Pullback.mpullback_mk_timeForm,
    torusTimeForm_def]

/-- The exterior derivative of the time form $`\eta_i` is
$`d(p_i \circ \operatorname{base}) \wedge \beta_i`. -/
theorem mextDeriv_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) :
    mextDeriv (timeForm p IB i hp).val =
      RoughForm.wedge
        (mextDeriv (RoughForm.ofFunction (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          fun z : TorusFamily p ↦ (p i z.base : ℝ)))
        (angleForm p IB i).val := by
  have hc := contMDiff_coord p IB ∞ i
  have hg : ContMDiff (IB.prod 𝓘(ℝ)) 𝓘(ℝ, ℝ) ∞
      fun z : CircleFamily.Pullback (p i) ↦ (p i z.base : ℝ) :=
    (contMDiff_subtypeVal.comp hp).comp (CircleFamily.Pullback.contMDiff_base (p i) IB ∞)
  have hcomp : (fun z : CircleFamily.Pullback (p i) ↦ (p i z.base : ℝ)) ∘ coord p i =
      fun z ↦ (p i z.base : ℝ) :=
    funext fun z ↦ by simp
  rw [timeForm, ← mextDerivₗ_apply, SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback,
    mextDerivₗ_apply, CircleFamily.Pullback.mextDeriv_timeForm, mpullback_wedge,
    mpullback_mextDeriv_ofFunction (hc.mdifferentiable (by simp)) (hg.mdifferentiable (by simp)),
    hcomp, ← SmoothForm.coe_mpullback _ hc, mpullback_coord_angleForm]

/-! ### Base change -/

section BaseChange

variable {B' : Type*} (f : B' → B) {EB' HB' : Type*} [NormedAddCommGroup EB']
  [NormedSpace ℝ EB'] [TopologicalSpace HB'] {IB' : ModelWithCorners ℝ EB' HB'}
  [TopologicalSpace B'] [ChartedSpace HB' B'] [IsManifold IB' ∞ B']

/-- Pull a form on the family of circles of {lean}`p i` back through the {lean}`i`-th coordinate and
then along base change, as the pullback through the {lean}`i`-th coordinate of its base change. -/
private theorem mpullback_comap_mpullback_coord (hf : ContMDiff IB' IB ∞ f) (i : ι)
    (φ : SmoothForm (IB.prod 𝓘(ℝ)) (CircleFamily.Pullback (p i)) ℝ 1) :
    SmoothForm.mpullback (comap p f) (contMDiff_comap p f IB hf)
        (SmoothForm.mpullback (coord p i) (contMDiff_coord p IB ∞ i) φ) =
      SmoothForm.mpullback (coord (fun i ↦ p i ∘ f) i) (contMDiff_coord _ IB' ∞ i)
        (SmoothForm.mpullback (CircleFamily.Pullback.comap (p i) f)
          (CircleFamily.Pullback.contMDiff_comap (p i) f IB hf) φ) :=
  SmoothForm.mpullback_mpullback_of_comp_eq _ _ _ _ (funext (coord_comap p f i)) φ

/-- Base change along a smooth map {lean}`f` pulls the angle form $`\beta_i` of the family of
{lean}`p` back to the angle form $`\beta_i` of the family of the periods {lean}`p i ∘ f`. -/
@[simp]
theorem mpullback_comap_angleForm (hf : ContMDiff IB' IB ∞ f) (i : ι) :
    SmoothForm.mpullback (comap p f) (contMDiff_comap p f IB hf) (angleForm p IB i) =
      angleForm (fun i ↦ p i ∘ f) IB' i := by
  rw [angleForm, mpullback_comap_mpullback_coord p IB f hf,
    CircleFamily.Pullback.mpullback_comap_angleForm (p i) IB f hf, angleForm]

/-- Base change along a smooth map {lean}`f` pulls the time form $`\eta_i` of the family of
{lean}`p` back to the time form $`\eta_i` of the family of the periods {lean}`p i ∘ f`. -/
@[simp]
theorem mpullback_comap_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i))
    (hf : ContMDiff IB' IB ∞ f) :
    SmoothForm.mpullback (comap p f) (contMDiff_comap p f IB hf) (timeForm p IB i hp) =
      timeForm (fun i ↦ p i ∘ f) IB' i (hp.comp hf) := by
  rw [timeForm, mpullback_comap_mpullback_coord p IB f hf,
    CircleFamily.Pullback.mpullback_comap_timeForm (p i) IB f hp hf, timeForm]

end BaseChange

/-! ### Fiberwise rescaling -/

variable (q : ι → B → PositivePeriod)

/-- The fiberwise rescaling from the periods {lean}`p` to the periods {lean}`q` keeps the normalized
angles, so it pulls the angle form $`\beta_i` of {lean}`q` back to the angle form $`\beta_i` of
{lean}`p`. -/
@[simp]
theorem mpullback_rescale_angleForm (i : ι) :
    SmoothForm.mpullback (rescale p IB q ∞) (rescale p IB q ∞).contMDiff (angleForm q IB i) =
      angleForm p IB i := by
  rw [angleForm, angleForm, SmoothForm.mpullback_mpullback_of_comp_eq (rescale p IB q ∞).contMDiff
    (contMDiff_coord q IB ∞ i) (contMDiff_coord p IB ∞ i)
    (CircleFamily.Pullback.rescale (p i) IB (q i) ∞).contMDiff
    (funext (coord_rescale p IB q ∞ i)), CircleFamily.Pullback.mpullback_rescale_angleForm]

/-- The fiberwise rescaling from the periods {lean}`p` to the periods {lean}`q` pulls the time form
$`\eta_i` of {lean}`q` back to $`(q_i / p_i)` times the time form $`\eta_i` of {lean}`p`. -/
theorem mpullback_rescale_timeForm (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i))
    (hq : ContMDiff IB 𝓘(ℝ) ∞ (q i)) :
    (SmoothForm.mpullback (rescale p IB q ∞) (rescale p IB q ∞).contMDiff
        (timeForm q IB i hq)).val =
      fun z ↦ ((q i z.base : ℝ) / p i z.base) • (timeForm p IB i hp).val z := by
  refine funext fun z ↦ ContinuousAlternatingMap.ext fun v ↦ ?_
  have h := DFunLike.congr_fun
    (congrFun (congrArg Subtype.val (mpullback_rescale_angleForm p IB q i)) z) v
  rw [SmoothForm.mpullback_apply] at h
  rw [SmoothForm.mpullback_apply, timeForm_apply, base_rescale, h,
    _root_.smul_apply, timeForm_apply, smul_eq_mul]
  field_simp [(p i z.base).property.ne']

/-! ### The real cover -/

section RealCover

variable {p IB} (hp : ∀ j, ContMDiff IB 𝓘(ℝ) ∞ (p j))

omit [IsManifold IB ∞ B] in
include hp in
/-- The normalized time $`t_i / p_i(b)` of a real point $`(b, t)` is smooth: it is the {lean}`i`-th
time coordinate of the real normalization. -/
private theorem contMDiff_normalizedTime (i : ι) :
    ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ℝ) ∞ fun z : B × (ι → ℝ) ↦ z.2 i / (p i z.1 : ℝ) := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contMDiff.comp
    contMDiff_snd).comp (realNormalization p IB hp).contMDiff
  simpa only [Function.comp_def, realNormalization_apply, ContinuousLinearMap.proj_apply] using h

include hp in
/-- On the real cover $`Q(b, t) = (b, ([t j]_{p j b})_j)`, the angle form $`\beta_i` is the
differential of the normalized time $`t_i / p_i(b)`. -/
theorem mpullback_representative_angleForm (i : ι) :
    mpullback (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) (angleForm p IB i).val =
      mextDeriv (RoughForm.ofFunction (IB.prod 𝓘(ℝ, ι → ℝ))
        fun z : B × (ι → ℝ) ↦ z.2 i / (p i z.1 : ℝ)) := by
  have hcomp : (fun z ↦ (normalization p IB ∞ z).2 i) ∘ representative p =
      ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ fun z : B × (ι → ℝ) ↦ z.2 i / (p i z.1 : ℝ) :=
    funext fun z ↦ by simp only [Function.comp_apply, normalization_representative]
  funext z
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hQ := (contMDiff_representative p IB hp z).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) 𝓘(ℝ)
      (fun z ↦ (normalization p IB ∞ z).2 i) (representative p z) :=
    (((contMDiff_apply (i := i)).comp contMDiff_snd).comp (normalization p IB ∞).contMDiff
      _).mdifferentiableAt (by simp)
  have hh := (contMDiff_normalizedTime hp i z).mdifferentiableAt (by simp)
  have hc := ((AddCircle.contMDiff_coe 1 ∞) (z.2 i / (p i z.1 : ℝ))).mdifferentiableAt (by simp)
  rw [mpullback_apply, angleForm_apply, ← mfderiv_comp_apply z hg hQ, hcomp,
    mfderiv_comp_apply z hc hh, AddCircle.mfderiv_coe, mextDeriv_ofFunction,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  -- The derivative of `ℝ → AddCircle 1` is the identity of `ℝ`, whose source is the tangent space
  -- of the circle only up to definitional unfolding, so `ContinuousLinearMap.id_apply` does not
  -- rewrite here.
  rfl

include hp in
/-- On the real cover $`Q(b, t) = (b, ([t j]_{p j b})_j)`, the time form $`\eta_i` is
$`dt_i - (t i / p i b) \cdot d(p i \circ pr_1)`: the product rule for
$`t(i) = p(i, b) \cdot (t(i) / p(i, b))`. -/
theorem mpullback_representative_timeForm (i : ι) :
    mpullback (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) (timeForm p IB i (hp i)).val =
      mextDeriv (RoughForm.ofFunction (IB.prod 𝓘(ℝ, ι → ℝ)) fun z : B × (ι → ℝ) ↦ z.2 i) -
        fun z ↦ (z.2 i / (p i z.1 : ℝ)) •
          mextDeriv (RoughForm.ofFunction (IB.prod 𝓘(ℝ, ι → ℝ))
            fun z : B × (ι → ℝ) ↦ (p i z.1 : ℝ)) z := by
  have hper : ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ℝ) ∞ fun z : B × (ι → ℝ) ↦ (p i z.1 : ℝ) :=
    (contMDiff_subtypeVal.comp (hp i)).comp contMDiff_fst
  have ht : (fun z : B × (ι → ℝ) ↦ (p i z.1 : ℝ)) * (fun z ↦ z.2 i / (p i z.1 : ℝ)) =
      fun z ↦ z.2 i :=
    funext fun z ↦ by simp [mul_div_cancel₀ _ (p i z.1).property.ne']
  funext z
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  have hv := DFunLike.congr_fun (congrFun (mpullback_representative_angleForm hp i) z) v
  rw [mpullback_apply] at hv
  rw [mpullback_apply, timeForm_apply, hv, base_representative, Pi.sub_apply, ← ht,
    mextDeriv_ofFunction_mul ((hper z).mdifferentiableAt (by simp))
      ((contMDiff_normalizedTime hp i z).mdifferentiableAt (by simp))]
  simp

omit [IsManifold IB ∞ B] in
include hp in
/-- Every form pulled back to the real cover $`Q(b, t) = (b, ([t j]_{p j b})_j)` is invariant under
the deck translations $`(b, t) \mapsto (b, t + (k_j \, p_j(b))_j)`, which fix $`Q`. For the time
forms this is the invariance of
$`Q^* \eta_i = dt_i - (t_i / p_i(b)) \cdot d(p_i \circ \operatorname{pr}_1)`. -/
theorem mpullback_deck_mpullback_representative {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {l : ℕ} (k : ι → ℤ)
    (φ : RoughForm (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) (TorusFamily p) F l) :
    mpullback (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ))
        (fun z : B × (ι → ℝ) ↦ (z.1, z.2 + fun j ↦ k j * (p j z.1 : ℝ)))
        (mpullback (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
          (representative p) φ) =
      mpullback (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (representative p) φ := by
  have hdeck : ContMDiff (IB.prod 𝓘(ℝ, ι → ℝ)) (IB.prod 𝓘(ℝ, ι → ℝ)) ∞
      fun z : B × (ι → ℝ) ↦ (z.1, z.2 + fun j ↦ k j * (p j z.1 : ℝ)) :=
    contMDiff_fst.prodMk (contMDiff_snd.add (contMDiff_pi_module_iff.2 fun j ↦
      contMDiff_const.mul ((contMDiff_subtypeVal.comp (hp j)).comp contMDiff_fst)))
  have hcomp : representative p ∘
      (fun z : B × (ι → ℝ) ↦ (z.1, z.2 + fun j ↦ k j * (p j z.1 : ℝ))) = representative p :=
    funext fun z ↦ representative_add_intCast_mul p z.1 z.2 k
  rw [← mpullback_comp (hdeck.mdifferentiable (by simp))
    ((contMDiff_representative p IB hp).mdifferentiable (by simp)), hcomp]

end RealCover

end TorusFamily

end TauCeti
