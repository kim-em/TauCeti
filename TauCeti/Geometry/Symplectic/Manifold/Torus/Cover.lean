/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Integration.Pullback
public import TauCeti.Geometry.Manifold.Degree.Global
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.AddCircle
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Orientation
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic

import TauCeti.Geometry.Manifold.MFDeriv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pseudoholomorphic maps from compact surfaces onto a torus

Let $`(C, j)` be a compact boundaryless surface with a smooth almost complex structure, oriented so
that every frame $`(e, j(e))` is positive, and let
$`v : C \to T = \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth map that is
pseudoholomorphic for the standard structure
$`a \partial_s + b \partial_t \mapsto -b \partial_s + a \partial_t` of the torus
({name}`TauCeti.SmoothAlmostComplexStructure.addCircleProd`). If the differential of $`v` is nonzero
somewhere, then $`v` is onto ({forward}`TauCeti.surjective_of_isPseudoholomorphicAt_addCircleProd`).
When $`C` is connected this holds whenever $`v` is not constant, but a map that is constant on each
component of a disconnected $`C` need not be onto.

The proof compares two computations of the area $`\int_C v^*(ds \land dt)`. Write
$`\operatorname{dv}(e) = (a, b)` in the real coordinates of the two circles. The Cauchy–Riemann
equation gives $`\operatorname{dv}(j(e)) = (-b, a)`, so

$`(v^*(ds \land dt))(e, j(e)) = a^2 + b^2`

({forward}`TauCeti.eval₂_mpullback_wedge_timeForm_of_isPseudoholomorphicAt`). The pulled back area
form is therefore nonnegative on positive frames and positive where $`dv \ne 0`, and the area of
$`v` is positive as soon as $`dv` is nonzero somewhere
({forward}`TauCeti.integralTopForm_mpullback_wedge_timeForm_pos`). On the other hand the pullback of
a top form along a map that is not onto has integral zero
({name}`TauCeti.integralTopForm_mpullback_eq_zero_of_not_surjective`). No integrable complex
coordinates on $`C` are used, and $`v` may have critical points.

The same area computation measures how many times $`v` covers the torus. When $`C` is modelled on
the plane $`\mathbb{R} \times \mathbb{R}`, like the torus, $`v` has a mapping degree, and the degree
formula gives $`\int_C v^*(ds \land dt) = \deg(v) \cdot p q`
({forward}`TauCeti.integralTopForm_mpullback_wedge_timeForm_eq_degree_mul`), so $`\deg(v) > 0`
whenever $`dv \ne 0` somewhere
({forward}`TauCeti.degree_pos_of_isPseudoholomorphicAt_addCircleProd`). The torus is oriented by its
complex frames
({name}`TauCeti.SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_addCircleProd`),
so $`v` preserves orientation at every point where $`dv \ne 0`, and every regular value has exactly
$`\deg(v)` preimages ({forward}`TauCeti.degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd`). An
injective $`v` has degree one
({forward}`TauCeti.degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective`). When $`dv`
is injective everywhere, every value is regular, so $`v` has $`\deg(v)` sheets over every point of
the torus
({forward}`TauCeti.degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv`),
and it is injective exactly when its degree is one
({forward}`TauCeti.injective_iff_degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv`).

This is the covering statement for the lift of a pseudoholomorphic horizontal curve with nonzero
differential somewhere in a symplectic suspension to the orbit torus over its closed orbit: such a
lift is onto, so the curve fills the whole orbit torus.

## Main results

* {forward}`TauCeti.eval₂_mpullback_wedge_timeForm_of_isPseudoholomorphicAt`: the pulled back area
  form on a complex frame $`(e, j(e))` is $`|\operatorname{dv}(e)|^2`.
* {forward}`TauCeti.integralTopForm_mpullback_wedge_timeForm_pos`: a pseudoholomorphic map with
  nonzero differential somewhere has positive area.
* {forward}`TauCeti.surjective_of_isPseudoholomorphicAt_addCircleProd`: a pseudoholomorphic map from
  a compact surface to the torus with nonzero differential somewhere is onto.
* {forward}`TauCeti.integralTopForm_mpullback_wedge_timeForm_eq_degree_mul`: the area of a map to
  the torus is its degree times the area $`p q` of the torus.
* {forward}`TauCeti.degree_pos_of_isPseudoholomorphicAt_addCircleProd`: such a map has positive
  degree.
* {forward}`TauCeti.degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd`: its degree is the
  number of preimages of each regular value.
* {forward}`TauCeti.degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective`: an injective
  one has degree one.
* {forward}`TauCeti.degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv`,
  {forward}`TauCeti.injective_iff_degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv`:
  a pseudoholomorphic immersion into the torus has $`\deg(v)` sheets, and is injective exactly when
  $`\deg(v) = 1`.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 2.2 (energy and area of holomorphic curves).
* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, Springer, 1981,
  Theorem 2.7 (nonconstant holomorphic maps of compact Riemann surfaces are onto).
-/

public section

noncomputable section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E H C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace C] [ChartedSpace H C]
  [IsManifold I ∞ C] {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
  {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] {v : C → AddCircle p × AddCircle q}

omit [FiniteDimensional ℝ E] in
/-- On a complex frame $`(e, j(e))`, the pullback of the area form $`ds \land dt` of the torus along
a pseudoholomorphic map {lean}`v` is $`a^2 + b^2`, where $`\operatorname{dv}(e) = (a, b)` in the
real coordinates of the two circles. -/
theorem eval₂_mpullback_wedge_timeForm_of_isPseudoholomorphicAt
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v) {c : C}
    (hhol : IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    (e : TangentSpace I c) :
    SmoothBundleForm.eval₂ (SmoothForm.mpullback v hv (SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)))) c e (j c e) =
      (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c e).1 ^ 2 + (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c e).2 ^ 2 := by
  rw [SmoothForm.eval₂_mpullback, hhol.mfderiv_apply_commute,
    SmoothAlmostComplexStructure.addCircleProd_apply]
  exact (AddCircle.eval₂_wedge_timeForm p q (v c) _ _).trans (by dsimp only; ring)

/-- *A pseudoholomorphic map to the torus with nonzero differential has positive area.* Let
{lean}`C` be a compact surface with an almost complex structure {lean}`j`, oriented so that the
frames $`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus, with nonzero differential somewhere. Then
$`\int_C v^*(ds \land dt) > 0`. -/
theorem integralTopForm_mpullback_wedge_timeForm_pos [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    {c₀ : C} (hne : mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ ≠ 0) :
    0 < integralTopForm o (SmoothForm.mpullback v hv (SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)))).val := by
  set η := SmoothForm.mpullback v hv (SmoothForm.wedge
    (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
    (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)))
  -- On a frame `(e, j e)`, `η` is `|dv e|²`.
  have hη (c : C) (e : TangentSpace I c) :
      η.val c ![e, j c e] = (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c e).1 ^ 2 +
        (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c e).2 ^ 2 :=
    (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans
      (eval₂_mpullback_wedge_timeForm_of_isPseudoholomorphicAt hv (hhol c) e)
  obtain ⟨e, he⟩ : ∃ e, mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ e ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  refine j.integralTopForm_pos_of_forall_nonneg ho (η.isSmoothForm.of_le (by simp))
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _))
    (fun c e' ↦ (hη c e').symm ▸ by positivity) (e₀ := e) ?_
  rw [hη]
  have h : (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ e).1 ≠ 0 ∨
      (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ e).2 ≠ 0 := by
    by_contra! h
    exact he (Prod.ext h.1 h.2)
  rcases h with h | h <;> positivity

/-- *Pseudoholomorphic maps to the torus with nonzero differential are onto.* Let {lean}`C` be a
compact boundaryless surface with an almost complex structure {lean}`j`, oriented so that the frames
$`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus. If the differential of {lean}`v` is nonzero somewhere,
then {lean}`v` is onto. -/
theorem surjective_of_isPseudoholomorphicAt_addCircleProd [BoundarylessManifold I C] [T2Space C]
    [CompactSpace C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    {c₀ : C} (hne : mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ ≠ 0) : Function.Surjective v :=
  surjective_of_integralTopForm_mpullback_ne_zero o
    ((AddCircle.orientation p).prod (AddCircle.orientation q)) hv hv.continuous.isProperMap
    (by rw [compactlySupportedForms_eq_top]; trivial)
    (integralTopForm_mpullback_wedge_timeForm_pos ho hv hhol hne).ne'

end TauCeti

/-! ### The covering degree -/

namespace TauCeti

variable {H C : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (ℝ × ℝ) H} [TopologicalSpace C]
  [ChartedSpace H C] [IsManifold I ∞ C] [BoundarylessManifold I C] [T2Space C] [CompactSpace C]
  {j : SmoothAlmostComplexStructure I C} {o : Manifold.Orientation I C (Fin 2)}
  {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)] {v : C → AddCircle p × AddCircle q}

/-- *The area of a map to a torus is a multiple of the area of the torus.* For a smooth map
{lean}`v` from a compact oriented boundaryless surface to {lean}`AddCircle p × AddCircle q`,
oriented as the product of the positive orientations of the circles,
$`\int_C v^*(ds \land dt) = \deg(v) \cdot p q`. -/
theorem integralTopForm_mpullback_wedge_timeForm_eq_degree_mul
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v) :
    integralTopForm o (SmoothForm.mpullback v hv (SmoothForm.wedge
        (SmoothForm.mpullback Prod.fst contMDiff_fst (AddCircle.timeForm p))
        (SmoothForm.mpullback Prod.snd contMDiff_snd (AddCircle.timeForm q)))).val =
      degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v * (p * q) := by
  rw [SmoothForm.coe_mpullback, integralTopForm_mpullback_eq_degree_mul o _ hv
    hv.continuous.isProperMap (SmoothForm.isSmoothForm _)
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (Set.subset_univ _)),
    AddCircle.integralTopForm_wedge_timeForm]

/-- *Nonconstant pseudoholomorphic maps to a torus have positive degree.* Let {lean}`C` be a compact
boundaryless surface with an almost complex structure {lean}`j`, oriented so that the frames
$`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus. If the differential of {lean}`v` is nonzero somewhere,
then {lean}`v` has positive degree: its area $`\deg(v) \cdot p q` is positive. -/
theorem degree_pos_of_isPseudoholomorphicAt_addCircleProd
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    {c₀ : C} (hne : mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ ≠ 0) :
    0 < degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v := by
  have h := integralTopForm_mpullback_wedge_timeForm_pos ho hv hhol hne
  rw [integralTopForm_mpullback_wedge_timeForm_eq_degree_mul hv] at h
  exact_mod_cast pos_of_mul_pos_left h (mul_pos Fact.out Fact.out).le

/-- *The degree of a pseudoholomorphic map to a torus counts preimages.* Let {lean}`C` be a compact
boundaryless surface with an almost complex structure {lean}`j`, oriented so that the frames
$`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus. Then the degree of {lean}`v` is the number of preimages
of every regular value: {lean}`v` preserves orientation wherever its differential is nonzero. -/
theorem degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    {y : AddCircle p × AddCircle q} (hy : IsRegularValue I (𝓘(ℝ).prod 𝓘(ℝ)) v y) :
    degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v = (v ⁻¹' {y}).ncard := by
  rw [degree_eq_degreeAtRegularValue o _ hv hv.continuous.isProperMap hy]
  exact degreeAtRegularValue_eq_ncard_of_isPseudoholomorphicAt ho
    (SmoothAlmostComplexStructure.orientation_eq_orientationAt_of_apply_one_eq_addCircleProd p q)
    hhol hy

/-- *Injective pseudoholomorphic maps onto a torus have degree one.* Let {lean}`C` be a compact
boundaryless surface with an almost complex structure {lean}`j`, oriented so that the frames
$`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be an injective smooth
pseudoholomorphic map for the standard structure of the torus, with nonzero differential somewhere.
Then {lean}`v` has degree one: its degree is positive and counts the preimages of a regular value,
of which there is at most one. -/
theorem degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    {c₀ : C} (hne : mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c₀ ≠ 0) (hinj : Function.Injective v) :
    degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v = 1 := by
  obtain ⟨y, hy⟩ := (dense_isRegularValue rfl (hv.mdifferentiable (by simp))).nonempty
  have hpos := degree_pos_of_isPseudoholomorphicAt_addCircleProd ho hv hhol hne
  have hs : (v ⁻¹' {y}).Subsingleton := fun _ ha _ hb ↦ hinj (ha.trans hb.symm)
  have hle : (v ⁻¹' {y}).ncard ≤ 1 := (Set.ncard_le_one hs.finite).2 hs
  rw [degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd ho hv hhol hy] at hpos ⊢
  omega

/-- *A pseudoholomorphic immersion into a torus has $`\deg(v)` sheets.* Let {lean}`C` be a compact
boundaryless surface with an almost complex structure {lean}`j`, oriented so that the frames
$`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus with injective differential at every point. Then every
point of the torus is a regular value, so it has exactly $`\deg(v)` preimages. -/
theorem degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    (hinj : ∀ c, Function.Injective (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c))
    (y : AddCircle p × AddCircle q) :
    degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v = (v ⁻¹' {y}).ncard :=
  degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd ho hv hhol <|
    isRegularValue_iff.2 fun c _ ↦ (isRegularPoint_iff_injective_mfderiv rfl).2 (hinj c)

/-- *A pseudoholomorphic immersion into a torus is injective exactly when it has degree one.* Let
{lean}`C` be a nonempty compact boundaryless surface with an almost complex structure {lean}`j`,
oriented so that the frames $`(e, j(e))` are positive, and let
$`v : C \to \mathbb{R} / p\mathbb{Z} \times \mathbb{R} / q\mathbb{Z}` be a smooth pseudoholomorphic
map for the standard structure of the torus with injective differential at every point. Then
{lean}`v` is injective if and only if $`\deg(v) = 1`: every point of the torus has $`\deg(v)`
preimages. -/
theorem injective_iff_degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv
    [Nonempty C]
    (ho : ∀ c (b : Basis (Fin 2) ℝ (TangentSpace I c)), b 1 = j c (b 0) →
      b.orientation = o.orientationAt c)
    (hv : ContMDiff I (𝓘(ℝ).prod 𝓘(ℝ)) ∞ v)
    (hhol : ∀ c, IsPseudoholomorphicAt j (SmoothAlmostComplexStructure.addCircleProd p q) v c)
    (hinj : ∀ c, Function.Injective (mfderiv I (𝓘(ℝ).prod 𝓘(ℝ)) v c)) :
    Function.Injective v ↔
      degree o ((AddCircle.orientation p).prod (AddCircle.orientation q)) v = 1 := by
  refine ⟨degree_eq_one_of_isPseudoholomorphicAt_addCircleProd_of_injective ho hv hhol
    (mfderiv_ne_zero_of_injective (hinj (Classical.arbitrary C))), fun hdeg a b hab ↦ ?_⟩
  have hcard :=
    degree_eq_ncard_of_isPseudoholomorphicAt_addCircleProd_of_injective_mfderiv ho hv hhol hinj
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.1 (by exact_mod_cast (hcard (v b)).symm.trans hdeg)
  have ha : a ∈ v ⁻¹' {v b} := hab
  have hb : b ∈ v ⁻¹' {v b} := rfl
  rw [hc] at ha hb
  exact ha.trans hb.symm

end TauCeti
