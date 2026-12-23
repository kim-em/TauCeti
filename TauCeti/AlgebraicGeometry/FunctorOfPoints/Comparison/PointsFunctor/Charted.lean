/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.RestrictScalars
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.EtaleChart

import TauCeti.RingTheory.MvPolynomial.Localization.AwayProdX.Etale
import scripts.DocRoles

set_option doc.verso true

/-!
# Charted schemes

Let $`R` be a commutative ring and $`k` a commutative $`R`-algebra. A scheme $`Y` over
$`\operatorname{Spec} R` has points with values in every commutative $`k`-algebra $`A`: the
morphisms $`\operatorname{Spec} A \longrightarrow Y` over $`\operatorname{Spec} R`, where $`A` is
regarded as an $`R`-algebra through $`k`. These points form a presheaf on the affine site of $`k`,
the functor of points of $`Y` on $`k`-algebras
({forward_lean}`(TauCeti.CommAlgCat.algPointsFunctor R k).obj Y`).
It is the points functor {name}`TauCeti.CommAlgCat.pointsFunctor` of $`R` precomposed with
restriction of scalars from $`k`-algebras to $`R`-algebras; for $`k = R` the two agree
({forward}`TauCeti.CommAlgCat.algPointsFunctorSelfIso`).

The scheme $`Y` is _charted over $`k`_ ({forward}`TauCeti.FunctorOfPoints.IsCharted` of $`Y` and
$`k`) if this presheaf has a charting subfunctor
({name}`TauCeti.FunctorOfPoints.IsChartingSubfunctor`): a subfunctor that is Zariski-locally
everything and whose free abelian functor lies in every closed class that contains the free functors
on the charts étale over a torus. Charted schemes stand in for smooth schemes; no further property
of smoothness is used. For a Noetherian ring $`k`, a quasi-compact separated $`k`-scheme that is
smooth of some relative dimension over $`k` is charted over $`k`; that comparison is not treated
here.

## Main definitions

* {forward}`TauCeti.CommAlgCat.algPointsFunctor` of $`R` and $`k`: the functor of points on
  commutative $`k`-algebras of schemes over $`\operatorname{Spec} R`.
* {forward}`TauCeti.FunctorOfPoints.IsCharted` of $`Y` and $`k`: the scheme $`Y` over
  $`\operatorname{Spec} R` is charted over the $`R`-algebra $`k`.

## Main results

* {forward}`TauCeti.CommAlgCat.algPointsFunctorSelfIso`: for $`k = R` the functor of points on
  $`R`-algebras is {name}`TauCeti.CommAlgCat.pointsFunctor` of $`R`.
* {forward}`TauCeti.FunctorOfPoints.isCharted_algSpec`: an affine scheme $`\operatorname{Spec} A`
  over $`R` is charted over $`R` when $`A` is étale over a torus; for instance the torus itself
  ({forward}`TauCeti.FunctorOfPoints.isCharted_algSpec_away_prod_X`).

## References

* grh-lean, https://github.com/lsernau/grh-lean (revision [72fead1][grhlean-72fead1]), files
  [src/Lib/Cohomology/Etale/Basic.lean][Basic] (declaration the source's functor of algebra-valued
  points) and
  [src/Lib/General/Geometry/EtaleCharts.lean](https://github.com/lsernau/grh-lean/blob/72fead1/src/Lib/General/Geometry/EtaleCharts.lean)
  (declaration the source's class of charted varieties); Apache 2.0, Copyright 2026 Anthropic, PBC.
  There the points take values in a fixed universe; here they are those of
  {name}`TauCeti.CommAlgCat.pointsFunctor`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Basic]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Cohomology/Etale/Basic.lean
-/

public section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace TauCeti

namespace CommAlgCat

variable (R k : Type u) [CommRing R] [CommRing k] [Algebra R k]

/-- *Points of a scheme over {lean}`R` with values in {lean}`k`-algebras.* A scheme $`Y` over
$`\operatorname{Spec} R` is sent to the presheaf on the affine site of {lean}`k` whose value at a
commutative {lean}`k`-algebra $`A` is the type of morphisms
$`\operatorname{Spec} A \longrightarrow Y` over $`\operatorname{Spec} R`, for $`A` regarded as an
{lean}`R`-algebra through {lean}`k`.

The body is exposed so that the points of $`Y` can be computed as morphisms into $`Y`. -/
@[expose] noncomputable def algPointsFunctor :
    Over (Spec (CommRingCat.of R)) ⥤ ((_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ ⥤ Type u) :=
  pointsFunctor R ⋙ (Functor.whiskeringLeft _ _ _).obj
    (_root_.CommAlgCat.restrictScalars (algebraMap R k)).op.op

variable {R k}

/-- The {lean}`A`-valued points of {lean}`Y` are the morphisms
$`\operatorname{Spec} A \longrightarrow Y` over $`\operatorname{Spec} R`, for {lean}`A` regarded as
an {lean}`R`-algebra through {lean}`k`. -/
@[simp]
theorem algPointsFunctor_obj_obj (Y : Over (Spec (CommRingCat.of R)))
    (A : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ) :
    ((algPointsFunctor R k).obj Y).obj A =
      ((algSpec (CommRingCat.of R)).obj
        (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :=
  (rfl)

/-- Changing the value algebra along {lean}`φ` restricts a point along the corresponding morphism of
affine schemes, with {lean}`φ` regarded as a morphism of {lean}`R`-algebras. -/
@[simp]
theorem algPointsFunctor_obj_map_apply (Y : Over (Spec (CommRingCat.of R)))
    {A B : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ} (φ : A ⟶ B)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctor R k).obj Y).map φ x =
      (algSpec (CommRingCat.of R)).map
        ((_root_.CommAlgCat.restrictScalars (algebraMap R k)).map φ.unop.unop).op ≫ x :=
  (rfl)

/-- A morphism of schemes over {lean}`R` acts on points with values in {lean}`k`-algebras by
composition. -/
@[simp]
theorem algPointsFunctor_map_app_apply {Y Z : Over (Spec (CommRingCat.of R))} (f : Y ⟶ Z)
    (A : (_root_.CommAlgCat.{u} k)ᵒᵖᵒᵖ)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R k) A.unop.unop)) ⟶ Y) :
    ((algPointsFunctor R k).map f).app A x = x ≫ f :=
  (rfl)

variable (R) in
/-- For $`k = R` the points on {lean}`R`-algebras are those of
{lean}`TauCeti.CommAlgCat.pointsFunctor R`: restricting scalars along
{lean}`(algebraMap R R : R → R) = id` changes no algebra up to isomorphism. -/
noncomputable def algPointsFunctorSelfIso : algPointsFunctor R R ≅ pointsFunctor R :=
  NatIso.ofComponents (fun Y ↦ Functor.isoWhiskerRight
      (NatIso.op (NatIso.op ((algebraMap R R).commAlgCatRestrictScalarsId
        (Algebra.algebraMap_self (R := R))))).symm ((pointsFunctor R).obj Y) ≪≫
      Functor.leftUnitor _) fun _ ↦ by ext; rfl

/-- The comparison {name}`TauCeti.CommAlgCat.algPointsFunctorSelfIso` restricts a point along the
identification of an {lean}`R`-algebra with its restriction of scalars along {lean}`algebraMap R R`.
-/
@[simp]
theorem algPointsFunctorSelfIso_hom_app_app_apply (Y : Over (Spec (CommRingCat.of R)))
    (A : (_root_.CommAlgCat.{u} R)ᵒᵖᵒᵖ)
    (x : (algSpec (CommRingCat.of R)).obj
      (op (_root_.CommAlgCat.restrictScalarsObj (algebraMap R R) A.unop.unop)) ⟶ Y) :
    (((algPointsFunctorSelfIso R).hom.app Y).app A x) =
      (algSpec (CommRingCat.of R)).map (((algebraMap R R).commAlgCatRestrictScalarsId
        (Algebra.algebraMap_self (R := R))).inv.app A.unop.unop).op ≫ x :=
  (rfl)

/-- The inverse of {name}`TauCeti.CommAlgCat.algPointsFunctorSelfIso` restricts a point along the
identification of the restriction of scalars of an {lean}`R`-algebra along {lean}`algebraMap R R`
with the algebra itself. -/
@[simp]
theorem algPointsFunctorSelfIso_inv_app_app_apply (Y : Over (Spec (CommRingCat.of R)))
    (A : (_root_.CommAlgCat.{u} R)ᵒᵖᵒᵖ) (x : (algSpec (CommRingCat.of R)).obj A.unop ⟶ Y) :
    (((algPointsFunctorSelfIso R).inv.app Y).app A x) =
      (algSpec (CommRingCat.of R)).map (((algebraMap R R).commAlgCatRestrictScalarsId
        (Algebra.algebraMap_self (R := R))).hom.app A.unop.unop).op ≫ x :=
  (rfl)

end CommAlgCat

namespace FunctorOfPoints

/-- The scheme {lean}`Y` over $`\operatorname{Spec} R` is _charted_ over the {lean}`R`-algebra
{lean}`k` if its functor of points on commutative {lean}`k`-algebras has a charting subfunctor. -/
@[mk_iff]
class IsCharted {R : Type u} [CommRing R] (Y : Over (Spec (CommRingCat.of R))) (k : Type u)
    [CommRing k] [Algebra R k] : Prop where
  /-- The functor of points of {lean}`Y` on {lean}`k`-algebras has a charting subfunctor. -/
  exists_isChartingSubfunctor :
    ∃ V : Subfunctor ((CommAlgCat.algPointsFunctor R k).obj Y), IsChartingSubfunctor V

/-- An affine scheme $`\operatorname{Spec} A` over $`\operatorname{Spec} R` whose algebra {lean}`A`
is étale over a torus, through coordinates $`x_1, \ldots, x_d` that are units of {lean}`A`, is
charted over {lean}`R`: the identification of its points with the maps out of {lean}`A` is an étale
chart whose locus is everything. -/
theorem isCharted_algSpec {R : Type u} [CommRing R] (A : _root_.CommAlgCat.{u} R) {d : ℕ}
    (x : Fin d → A) (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Etale)
    (hu : ∀ i, IsUnit (x i)) : IsCharted ((algSpec (CommRingCat.of R)).obj (op A)) R := by
  let e := (CommAlgCat.algPointsFunctorSelfIso R).app ((algSpec (CommRingCat.of R)).obj (op A)) ≪≫
    (CommAlgCat.pointsFunctorAlgSpecIso R).app (op A)
  exact ⟨⊤, ((EtaleChart.ofEtale A x hx).map e.inv (.of_isIso _)).isChartingSubfunctor_top hu
    (EtaleChart.locus_map_eq_top _ _ _ (EtaleChart.locus_ofEtale A x hx))⟩

/-- The torus $`\operatorname{Spec} R[X_1, \ldots, X_d][1/(X_1 \cdots X_d)]` of dimension {lean}`d`
over {lean}`R` is charted over {lean}`R`. -/
theorem isCharted_algSpec_away_prod_X (R : Type u) [CommRing R] (d : ℕ) :
    IsCharted ((algSpec (CommRingCat.of R)).obj (op (_root_.CommAlgCat.of R
      (Localization.Away (∏ i, MvPolynomial.X i : MvPolynomial (Fin d) R))))) R :=
  isCharted_algSpec _ _ (MvPolynomial.etale_aeval_algebraMap_X_away_prod_X R d)
    (MvPolynomial.isUnit_algebraMap_X_away_prod_X R d)

end FunctorOfPoints

end TauCeti
