/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Addition.Cover
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points
import TauCeti.AlgebraicGeometry.EllipticCurve.Projective.AdditionLaw.Equation
import scripts.DocRoles

set_option doc.verso true

/-!
# The Bosma–Lenstra addition morphisms on the chart cover

Let $`W` be a Weierstrass curve over a commutative ring $`R`, let $`E = \operatorname{projModel}(W)`
be its projective model and let $`S = \operatorname{Spec} R`. The pieces of the Bosma–Lenstra chart
cover {name}`WeierstrassCurve.additionCover` of $`E \times_S E` are the spectra of the localizations
of $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)` away from the six
coordinates $`\operatorname{chartPairLaw}(W, i, j, k)` of the two addition laws
$`\operatorname{addXYZ}(P, Q)` (for $`k = \operatorname{inl}(\_)`) and
$`\operatorname{dblAddXYZ}(P, Q)` (for $`k = \operatorname{inr}(\_)`) at the universal points $`P`
and $`Q` of $`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`. On such a piece,
the law selected by $`k` is a solution of the projective Weierstrass equation
({name}`WeierstrassCurve.Projective.Equation.addXYZ`,
{name}`WeierstrassCurve.Projective.Equation.dblAddXYZ`) with a unit coordinate, so it gives a point
of $`E` ({name}`WeierstrassCurve.projModelPoint`). This file defines the addition morphisms on the
pieces of the cover as these points, and shows that they lie over $`S`. No ellipticity is needed.

## Main definitions

* {forward}`WeierstrassCurve.additionOnPiece` applied to $`W`, $`i`, $`j`, $`k`: the morphism
  to {name}`WeierstrassCurve.projModel` of $`W` from the spectrum ({name}`AlgebraicGeometry.Spec`)
  of the localization ({name}`Localization.Away`) away from
  {name}`WeierstrassCurve.chartPairLaw` applied to $`W`, $`i`, $`j`, $`k`, given by the addition
  law selected by $`k`.

## Main results

* {forward}`WeierstrassCurve.additionOnPiece_inl` and
  {forward}`WeierstrassCurve.additionOnPiece_inr`: on the piece indexed by $`\operatorname{inl}(k)`
  (resp. $`\operatorname{inr}(k)`), the addition morphism is the point
  {name (full := WeierstrassCurve.projModelPoint)}`projModelPoint` with homogeneous coordinates
  $`\operatorname{addXYZ}(P, Q)` (resp. $`\operatorname{dblAddXYZ}(P, Q)`), read on the chart
  $`D_+(X_k)`.
* {forward}`WeierstrassCurve.equation_chartPairLaw_comp_inl` and
  {forward}`WeierstrassCurve.equation_chartPairLaw_comp_inr`: the two laws at the universal points
  of a product of two charts are solutions of the Weierstrass equation.
* {forward}`WeierstrassCurve.exists_SpecMap_additionOnPiece`: for a homomorphism $`\varphi` out of
  the ring of a piece of the cover, the composite of $`\operatorname{Spec} \varphi` with the
  addition morphism on that piece is the point whose homogeneous coordinates are the image under
  $`\varphi` of the law.
* {forward}`WeierstrassCurve.additionOnPiece_projModelOver`: the addition morphisms lie over
  $`\operatorname{Spec} R`.

## References

* W. Bosma and H. W. Lenstra, Jr., _Complete systems of two addition laws for elliptic curves_,
  J. Number Theory 53 (1995), 229–240.

## Provenance

Adapted from AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[c3415f32a313e19ace43e05479aeaa0d56ca287a][AINTLIB-c3415f3], directory
[projects/ModularCurves/ModularCurves/EllipticCurve/](https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve):
* from [AdditionChartAway.lean][AdditionChartAway]: awayTriple, the lemma that awayTriple solves the
  Weierstrass equation, addOnZPieceHom and addOnYPieceHom, within
  {forward (full := WeierstrassCurve.additionOnPiece)}`additionOnPiece`;
* from [AdditionChartMor.lean][AdditionChartMor]: addOnZPieceMor, addOnYPieceMor, the lemma that
  addOnZPieceMor lies over the base and the lemma that addOnYPieceMor lies over the base, as
  {forward (full := WeierstrassCurve.additionOnPiece)}`additionOnPiece` and
  {forward (full := WeierstrassCurve.additionOnPiece_projModelOver)}`additionOnPiece_projModelOver`.

Here the two laws are indexed together by {lean}`Fin 3 ⊕ Fin 3`, as in
{name (full := WeierstrassCurve.chartPairLaw)}`chartPairLaw`. The morphism on a piece is the point
{name}`WeierstrassCurve.projModelPoint` of the law, which evaluates the homogeneous coordinate ring,
in place of the source's chart homomorphism chartHomOfTriple (file
[AdditionChartHom.lean][AdditionChartHom]) out of a dehomogenised chart ring. The laws solve the
equation over every ring, so the source's hypotheses that $`R` is a Jacobson ring, that the product
of two charts is a domain and that the discriminant is a unit are dropped.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-c3415f3]: https://github.com/CBirkbeck/AINTLIB/tree/c3415f32a313e19ace43e05479aeaa0d56ca287a
[AdditionChartAway]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartAway.lean
[AdditionChartMor]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartMor.lean
[AdditionChartHom]: https://github.com/CBirkbeck/AINTLIB/blob/c3415f32a313e19ace43e05479aeaa0d56ca287a/projects/ModularCurves/ModularCurves/EllipticCurve/AdditionChartHom.lean
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- The law $`\operatorname{addXYZ}(P, Q)` at the universal points $`P` and $`Q` of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`, that is
{lean}`chartPairLaw W i j ∘ Sum.inl`, is a solution of the Weierstrass equation over that ring. -/
theorem equation_chartPairLaw_comp_inl (i j : Fin 3) :
    (W.toProjective.baseChange _).Equation (W.chartPairLaw i j ∘ Sum.inl) := by
  simpa only [Function.comp_def, chartPairLaw_inl] using
    Projective.Equation.addXYZ ((W.toProjective.equation_chartPoint i).baseChange _)
      ((W.toProjective.equation_chartPoint j).baseChange _)

/-- The law $`\operatorname{dblAddXYZ}(P, Q)` at the universal points $`P` and $`Q` of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`, that is
{lean}`chartPairLaw W i j ∘ Sum.inr`, is a solution of the Weierstrass equation over that ring. -/
theorem equation_chartPairLaw_comp_inr (i j : Fin 3) :
    (W.toProjective.baseChange _).Equation (W.chartPairLaw i j ∘ Sum.inr) := by
  simpa only [Function.comp_def, chartPairLaw_inr] using
    Projective.Equation.dblAddXYZ ((W.toProjective.equation_chartPoint i).baseChange _)
      ((W.toProjective.equation_chartPoint j).baseChange _)

/-- The *Bosma–Lenstra addition morphism* on a piece of the chart cover
$`\operatorname{additionCover}(W)` of $`E \times_S E`, for $`E = \operatorname{projModel}(W)` and
$`S = \operatorname{Spec} R`. Let $`P` and $`Q` be the universal points of
$`\operatorname{ChartRing}(i) \otimes_R \operatorname{ChartRing}(j)`. For
$`k = \operatorname{inl}(m)` (resp. $`k = \operatorname{inr}(m)`), the coordinate of index $`m` of
the law $`\operatorname{addXYZ}(P, Q)` (resp. $`\operatorname{dblAddXYZ}(P, Q)`) is
{lean}`chartPairLaw W i j k`, a unit in the localization away from it, and
{lean}`additionOnPiece W i j k` is the point of $`E` with homogeneous coordinates the image of that
law, read on the chart $`D_+(X_m)` ({forward}`additionOnPiece_inl`, {forward}`additionOnPiece_inr`).
It lies over $`S` ({forward}`additionOnPiece_projModelOver`). -/
noncomputable def additionOnPiece (i j : Fin 3) : (k : Fin 3 ⊕ Fin 3) →
    Spec (.of (Localization.Away (W.chartPairLaw i j k))) ⟶ W.projModel
  -- the law, a solution over `ChartRing i ⊗[R] ChartRing j`, is mapped to the localization
  | .inl k => W.projModelPoint _
      ((W.equation_chartPairLaw_comp_inl i j).baseChange (IsScalarTower.toAlgHom R _ _))
      (IsLocalization.Away.algebraMap_isUnit (W.chartPairLaw i j (.inl k)))
  | .inr k => W.projModelPoint _
      ((W.equation_chartPairLaw_comp_inr i j).baseChange (IsScalarTower.toAlgHom R _ _))
      (IsLocalization.Away.algebraMap_isUnit (W.chartPairLaw i j (.inr k)))

/-- On the piece of $`\operatorname{additionCover}(W)` indexed by $`\operatorname{inl}(k)`, the
addition morphism is the point of {lean}`projModel W` whose homogeneous coordinates are the image of
the law $`\operatorname{addXYZ}(P, Q)` at the universal points $`P` and $`Q`, that is of
{lean}`chartPairLaw W i j ∘ Sum.inl`, read on the chart $`D_+(X_k)`. -/
@[simp]
theorem additionOnPiece_inl (i j k : Fin 3) : W.additionOnPiece i j (.inl k) =
    W.projModelPoint (algebraMap R _) (P := algebraMap _ _ ∘ W.chartPairLaw i j ∘ Sum.inl)
      ((W.equation_chartPairLaw_comp_inl i j).baseChange (IsScalarTower.toAlgHom R _ _))
      (IsLocalization.Away.algebraMap_isUnit (W.chartPairLaw i j (.inl k))) :=
  (rfl)

/-- On the piece of $`\operatorname{additionCover}(W)` indexed by $`\operatorname{inr}(k)`, the
addition morphism is the point of {lean}`projModel W` whose homogeneous coordinates are the image of
the law $`\operatorname{dblAddXYZ}(P, Q)` at the universal points $`P` and $`Q`, that is of
{lean}`chartPairLaw W i j ∘ Sum.inr`, read on the chart $`D_+(X_k)`. -/
@[simp]
theorem additionOnPiece_inr (i j k : Fin 3) : W.additionOnPiece i j (.inr k) =
    W.projModelPoint (algebraMap R _) (P := algebraMap _ _ ∘ W.chartPairLaw i j ∘ Sum.inr)
      ((W.equation_chartPairLaw_comp_inr i j).baseChange (IsScalarTower.toAlgHom R _ _))
      (IsLocalization.Away.algebraMap_isUnit (W.chartPairLaw i j (.inr k))) :=
  (rfl)

/-- Let {lean}`φ` be a homomorphism to {lean}`A` from
{lean}`Localization.Away (chartPairLaw W i j k)`, the ring of the piece of the chart cover indexed
by $`(i, j, k)`. The image under {lean}`φ` of the law selected by {lean}`k` at the universal points,
{name (full := WeierstrassCurve.Projective.addXYZ)}`addXYZ` for $`k = \operatorname{inl}(m)` and
{name (full := WeierstrassCurve.Projective.dblAddXYZ)}`dblAddXYZ` for $`k = \operatorname{inr}(m)`,
is a solution of the Weierstrass equation over {lean}`A` whose coordinate of index $`m` is a unit,
and the composite of $`\operatorname{Spec} \varphi` with the addition morphism on the piece is the
point of {lean}`projModel W` with these homogeneous coordinates, read on the chart $`D_+(X_m)`. -/
theorem exists_SpecMap_additionOnPiece {A : CommRingCat.{u}} {i j : Fin 3}
    (k : Fin 3 ⊕ Fin 3) (φ : CommRingCat.of (Localization.Away (W.chartPairLaw i j k)) ⟶ A) :
    ∃ hP hm, Spec.map φ ≫ W.additionOnPiece i j k =
      W.projModelPoint (CommRingCat.ofHom (algebraMap R _) ≫ φ).hom (i := k.elim id id)
        (P := fun m ↦ (CommRingCat.ofHom (algebraMap
          (W.toProjective.ChartRing i ⊗[R] W.toProjective.ChartRing j) _) ≫ φ).hom
            (W.chartPairLaw i j (k.map (fun _ ↦ m) (fun _ ↦ m)))) hP hm := by
  -- along `φ`, a point of `projModel W` over the localization is the point of the images
  have key {P : Fin 3 → Localization.Away (W.chartPairLaw i j k)} {hP} {m : Fin 3}
      (hm : IsUnit (P m)) : ∃ hP' hm', Spec.map φ ≫ W.projModelPoint (algebraMap R _) hP hm =
        W.projModelPoint (CommRingCat.ofHom (algebraMap R _) ≫ φ).hom (P := φ.hom ∘ P) hP' hm' :=
    ⟨_, _, SpecMap_projModelPoint φ.hom hm⟩
  cases k
  · rw [additionOnPiece_inl]
    exact key _
  · rw [additionOnPiece_inr]
    exact key _

/-- The addition morphism on each piece of $`\operatorname{additionCover}(W)` lies over
$`\operatorname{Spec} R`: its composite with the structure morphism of {lean}`projModel W` is
{name}`Spec` of the structure map {lean}`R → Localization.Away (chartPairLaw W i j k)`. -/
@[reassoc (attr := simp)]
theorem additionOnPiece_projModelOver (i j : Fin 3) (k : Fin 3 ⊕ Fin 3) :
    W.additionOnPiece i j k ≫ W.projModelOver =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (W.chartPairLaw i j k)))) := by
  cases k <;> exact W.projModelPoint_projModelOver ..

end WeierstrassCurve
