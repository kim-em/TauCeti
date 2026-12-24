/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.CircleFamily.Torus
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# Time forms on open subsets of families of circles and tori

An open subset $`U` of the family of positive-period circles {name}`TauCeti.CircleFamily`, or of a
family of tori {forward_lean}`TauCeti.TorusFamily p`, is a manifold with the charts restricted from
the family, and the angle and time forms restrict to $`U` by pullback along the inclusion. Let $`A`
be the inclusion {forward_lean}`TauCeti.CircleFamily.mk p` of the circle of period $`p` into the
family of circles, a base change {forward_lean}`TauCeti.TorusFamily.comap p f` or a fibrewise
rescaling {forward}`TauCeti.TorusFamily.rescale` applied to $`p`, $`IB`, $`q` and $`\infty` of a
family of tori, and $`F : U \to V` its restriction to open subsets, that is
{forward_lean}`Subtype.val ∘ F = A ∘ Subtype.val`, which exists for every open
$`U \subseteq A^{-1}(V)`. Then $`F` pulls the restricted forms back as $`A` pulls back the forms
({name}`TauCeti.mpullback_mpullback_subtype_val_of_comp_eq`,
{name}`TauCeti.SmoothForm.mpullback_mpullback_subtype_val_of_comp_eq`). No open subset needs to be a
product of an open subset of the base and an open subset of the fibre. The corresponding results for
circles and tori are in {module -checked}`TauCeti.Geometry.Manifold.DifferentialForm.Torus.Opens`,
and the orientation laws of the family of circles on open subsets are in
{module -checked}`TauCeti.Geometry.Manifold.Orientation.CircleFamily.Opens`.

## Main results

* {forward}`TauCeti.CircleFamily.mpullback_mpullback_subtype_val_timeForm_of_comp_eq_mk`,
  {forward}`TauCeti.CircleFamily.mpullback_mpullback_subtype_val_angleForm_of_comp_eq_mk`:
  restricted inclusions of the circles into the family of circles.
* {forward}`TauCeti.TorusFamily.mpullback_mpullback_subtype_val_timeForm_of_comp_eq_comap`,
  {forward}`TauCeti.TorusFamily.mpullback_mpullback_subtype_val_timeForm_of_comp_eq_rescale`:
  restricted base changes and fibrewise rescalings of families of tori.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 14 (restriction of forms to open submanifolds).
-/

public section

noncomputable section

open TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

namespace CircleFamily

/-- A restriction $`F : U \to V` of the inclusion {lean}`mk p` of the circle of period {lean}`p`
into the family to open subsets, such as its restriction to the open preimage $`U = (mk p)^{-1}(V)`,
pulls the restriction of the time form $`\eta` back to the restriction of the time form $`dt_p`. -/
theorem mpullback_mpullback_subtype_val_timeForm_of_comp_eq_mk (p : PositivePeriod)
    {U : Opens (AddCircle (p : ℝ))} {V : Opens CircleFamily} {F : U → V}
    (hF : Subtype.val ∘ F = mk p ∘ Subtype.val) :
    mpullback 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) F (mpullback _ _ Subtype.val timeForm.val) =
      mpullback 𝓘(ℝ) 𝓘(ℝ) Subtype.val (AddCircle.timeForm (p : ℝ)).val :=
  SmoothForm.mpullback_mpullback_subtype_val_of_comp_eq hF (mpullback_mk_timeForm p)

/-- A restriction $`F : U \to V` of the inclusion {lean}`mk p` of the circle of period {lean}`p`
into the family to open subsets pulls the restriction of the angle form $`\beta` back to the
restriction of $`p^{-1} \cdot dt_p`. -/
theorem mpullback_mpullback_subtype_val_angleForm_of_comp_eq_mk (p : PositivePeriod)
    {U : Opens (AddCircle (p : ℝ))} {V : Opens CircleFamily} {F : U → V}
    (hF : Subtype.val ∘ F = mk p ∘ Subtype.val) :
    mpullback 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) F (mpullback _ _ Subtype.val angleForm.val) =
      mpullback 𝓘(ℝ) 𝓘(ℝ) Subtype.val ((p : ℝ)⁻¹ • AddCircle.timeForm (p : ℝ)).val :=
  SmoothForm.mpullback_mpullback_subtype_val_of_comp_eq hF (mpullback_mk_angleForm p)

end CircleFamily

namespace TorusFamily

variable {B ι : Type*} [Fintype ι] (p : ι → B → PositivePeriod) {EB HB : Type*}
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB] (IB : ModelWithCorners ℝ EB HB)
  [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]

/-- A restriction $`F : U \to V` of the base change of a family of tori along a smooth map {lean}`f`
to open subsets pulls the restriction of the time form $`\eta_i` of the family of {lean}`p` back to
the restriction of the time form $`\eta_i` of the family of the periods {lean}`p i ∘ f`. -/
theorem mpullback_mpullback_subtype_val_timeForm_of_comp_eq_comap {B' : Type*} (f : B' → B)
    {EB' HB' : Type*} [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
    {IB' : ModelWithCorners ℝ EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
    [IsManifold IB' ∞ B'] (hf : ContMDiff IB' IB ∞ f) (i : ι) (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i))
    {U : Opens (TorusFamily fun i ↦ p i ∘ f)} {V : Opens (TorusFamily p)} {F : U → V}
    (hF : Subtype.val ∘ F = comap p f ∘ Subtype.val) :
    mpullback (IB'.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) F
        (mpullback _ _ Subtype.val (timeForm p IB i hp).val) =
      mpullback _ _ Subtype.val (timeForm (fun i ↦ p i ∘ f) IB' i (hp.comp hf)).val :=
  SmoothForm.mpullback_mpullback_subtype_val_of_comp_eq hF
    (mpullback_comap_timeForm p IB f i hp hf)

/-- A restriction $`F : U \to V` of the fibrewise rescaling of a family of tori from the periods
{lean}`p` to the periods {lean}`q` to open subsets pulls the restriction of the time form $`\eta_i`
of {lean}`q` back to $`q(i) / p(i)` times the restriction of the time form $`\eta_i` of {lean}`p`.
-/
theorem mpullback_mpullback_subtype_val_timeForm_of_comp_eq_rescale (q : ι → B → PositivePeriod)
    (i : ι)
    (hp : ContMDiff IB 𝓘(ℝ) ∞ (p i)) (hq : ContMDiff IB 𝓘(ℝ) ∞ (q i))
    {U : Opens (TorusFamily p)} {V : Opens (TorusFamily q)} {F : U → V}
    (hF : Subtype.val ∘ F = rescale p IB q ∞ ∘ Subtype.val) :
    mpullback (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)))
        (IB.prod (ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ))) F
        (mpullback _ _ Subtype.val (timeForm q IB i hq).val) =
      fun z : U ↦ ((q i (z : TorusFamily p).base : ℝ) / p i (z : TorusFamily p).base) •
        mpullback _ _ Subtype.val (timeForm p IB i hp).val z := by
  rw [mpullback_mpullback_subtype_val_of_comp_eq hF,
    ← SmoothForm.coe_mpullback _ (rescale p IB q ∞).contMDiff,
    mpullback_rescale_timeForm p IB q i hp hq]
  funext z
  rw [mpullback_subtype_val_apply, mpullback_subtype_val_apply]
  -- The tangent spaces of `U` and of the family at `z` are the same model space.
  rfl

end TorusFamily

end TauCeti
