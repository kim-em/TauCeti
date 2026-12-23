/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Rigidity.Basic
import TauCeti.AlgebraicGeometry.Descent.GeometricFibers
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf
import TauCeti.AlgebraicGeometry.RationalPoint.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import scripts.DocRoles

set_option doc.verso true

/-!
# The relative rigidity lemma over an arbitrary base scheme

Let $`S` be an arbitrary scheme and let $`X`, $`Y`, $`Z` be schemes over $`S` such that:
* $`X \longrightarrow S` is proper and geometrically integral, and satisfies
  $`(X \longrightarrow S)_* \mathcal{O}_X = \mathcal{O}_S` (it suffices to require
  $`\Gamma(S, V) \cong \Gamma(X, (X \longrightarrow S)^{-1}(V))` on affine opens $`V` of $`S`);
* $`Y \longrightarrow S` is flat and geometrically integral;
* $`Z \longrightarrow S` is separated.

Suppose $`f : X \times_S Y \longrightarrow Z` is a morphism over $`S` whose restriction to one slice
$`X \times_S \{y_0\}` along a section $`y_0` of $`Y \longrightarrow S` is a constant section $`z_0`
of $`Z \longrightarrow S`. The *relative rigidity lemma* asserts that $`f` factors uniquely through
the second projection $`\operatorname{pr}_2 : X \times_S Y \longrightarrow Y` as a morphism over
$`S` ({forward}`TauCeti.AlgebraicGeometry.existsUnique_snd_comp_eq_of_flat`). No section of
$`X \longrightarrow S`, no reducedness of $`S`, and no Noetherian hypothesis are required. When
$`X \longrightarrow S` also admits a section $`x_0`, the descended morphism is
$`y \mapsto f(x_0, y)`, so $`f(x, y) = f(x_0, y)`
({forward}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp_of_flat`).

The proof combines contraction descent ({name}`AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap`)
with the rigidity lemma over algebraically closed fields
({name}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp_of_isIntegral`):
1. Because $`X \longrightarrow S` is proper and surjective
   ({name (full := AlgebraicGeometry.GeometricallyIntegral)}`GeometricallyIntegral` implies
   {name (full := AlgebraicGeometry.Surjective)}`Surjective`) and $`Y \longrightarrow S` is flat,
   flat base change for $`(X \longrightarrow S)_* \mathcal{O}_X = \mathcal{O}_S`
   ({name}`TauCeti.AlgebraicGeometry.isIso_app_pullback_snd_of_flat`) shows that the second
   projection $`c : X \times_S Y \longrightarrow Y` is universally closed, surjective, and satisfies
   $`c_* \mathcal{O}_{X \times_S Y} = \mathcal{O}_Y`.
2. By {name}`AlgebraicGeometry.Scheme.Hom.factorsThrough_iff_forall_isAlgClosed_subsingleton_range`,
   to descend $`f` uniquely along $`c` it suffices to show that for every algebraically closed field
   $`K` and every $`K`-valued point $`y : \operatorname{Spec} K \longrightarrow Y`, the restriction
   of $`f` to the geometric fibre of $`c` over $`y` has at most one image point
   ({forward (full := TauCeti.AlgebraicGeometry.factorsThrough_snd_left_of_isProper)}`factorsThrough_snd_left_of_isProper`,
   which needs neither flatness of $`Y \longrightarrow S` nor
   $`(X \longrightarrow S)_* \mathcal{O}_X = \mathcal{O}_S`).
3. Base-changing $`X`, $`Y`, $`Z`, and $`f` to $`\operatorname{Spec} K` along the composite of $`y`
   with $`Y \longrightarrow S` produces a proper geometrically integral scheme $`X_K` over the
   algebraically closed field $`K` (which has a $`K`-rational point by Hilbert's Nullstellensatz)
   and an integral product $`X_K \times_K Y_K`. Applying
   {name (full := TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp_of_isIntegral)}`eq_snd_comp_lift_comp_of_isIntegral`
   over $`\operatorname{Spec} K` shows that $`f_K` factors through $`Y_K`, so its restriction to the
   fibre over $`y` factors through the one-point scheme $`\operatorname{Spec} K`.

Over a field $`K`, flatness of $`Y` and
$`(X \longrightarrow \operatorname{Spec} K)_* \mathcal{O}_X = \mathcal{O}_{\operatorname{Spec} K}`
hold automatically, yielding the section-free specialization
{forward}`TauCeti.AlgebraicGeometry.existsUnique_snd_comp_eq` as well as
{forward}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp`.

## Main results

* {forward}`TauCeti.AlgebraicGeometry.factorsThrough_snd_left_of_isProper`: set-theoretic constancy
  of $`f` along the fibres of $`X \times_S Y \longrightarrow Y` (without flatness or structure-sheaf
  hypotheses).
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_snd_comp_eq_of_flat`: the relative rigidity lemma
  over an arbitrary scheme $`S`, without requiring a section of $`X \longrightarrow S`.
* {forward}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp_of_flat`: the explicit factorization
  $`f = \operatorname{snd}(X, Y) \gg \operatorname{lift}(\operatorname{toUnit}(Y) \gg x_0, \mathbb{1}_Y) \gg f`
  when $`X \longrightarrow S` has a section $`x_0`.
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_fst_comp_eq_of_flat` and
  {forward}`TauCeti.AlgebraicGeometry.eq_fst_comp_lift_comp_of_flat`: the symmetric statements
  factoring through the first projection $`X \times_S Y \longrightarrow X`.
* {forward}`TauCeti.AlgebraicGeometry.existsUnique_snd_comp_eq` and
  {forward}`TauCeti.AlgebraicGeometry.eq_snd_comp_lift_comp`: the section-free and pointed rigidity
  lemmas over an arbitrary field $`K`.

## References

* [The Stacks Project, Tag 0BF6](https://stacks.math.columbia.edu/tag/0BF6).
* D. Mumford, J. Fogarty, F. Kirwan, _Geometric Invariant Theory_, Proposition 6.1.
* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Section 8.1, Lemma 2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

section Relative

variable {S : Scheme.{u}}

/-- Let {lean}`X`, {lean}`Y`, {lean}`Z` be schemes over {lean}`S`, with {lean}`X` proper and
geometrically integral over {lean}`S`, {lean}`Y` geometrically integral over {lean}`S`, and
{lean}`Z` separated over {lean}`S`. If $`f : X \times_S Y \longrightarrow Z` collapses the slice
over a section {lean}`y₀` of {lean}`Y` to a section {lean}`z₀` of {lean}`Z`, the underlying map of
{lean}`f` is constant on the fibres of the second projection. This uses only the geometric fibres
over {lean}`S`.
-/
theorem factorsThrough_snd_left_of_isProper {X Y Z : Over S}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (y₀ : 𝟙_ (Over S) ⟶ Y) (z₀ : 𝟙_ (Over S) ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    Function.FactorsThrough f.left (snd X Y).left := by
  rw [Scheme.Hom.factorsThrough_iff_forall_isAlgClosed_subsingleton_range, Over.snd_left]
  intro K _ _ y
  let F : Over S ⥤ Over (Spec (.of K)) := Over.pullback (y ≫ Y.hom)
  have : IsProper (F.obj X).hom := by dsimp [F]; infer_instance
  have : GeometricallyIntegral (F.obj X).hom := by dsimp [F]; infer_instance
  have : IsIntegral (F.obj X).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (F.obj X).hom
  have : LocallyOfFiniteType (F.obj X).hom := by dsimp [F]; infer_instance
  have : JacobsonSpace (F.obj X).left := LocallyOfFiniteType.jacobsonSpace (F.obj X).hom
  have : GeometricallyIntegral (F.obj Y).hom := by dsimp [F]; infer_instance
  have : IsIntegral (F.obj Y).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (F.obj Y).hom
  have : Finite (irreducibleComponents (F.obj Y).left) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  -- The single irreducible component of the base lets us test reducedness on the generic fibre.
  have : IsIntegral (F.obj X ⊗ F.obj Y).left := by
    let p := pullback.snd (F.obj X).hom (F.obj Y).hom
    exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨GeometricallyIrreducible.irreducibleSpace p p.isOpenMap,
        GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents p⟩
  have : IsSeparated (F.obj Z).hom := by dsimp [F]; infer_instance
  obtain ⟨pt, -, hpt⟩ := nonempty_inter_closedPoints (X := (F.obj X).left) Set.univ_nonempty
    isOpen_univ.isLocallyClosed
  let x₀ : 𝟙_ (Over (Spec (.of K))) ⟶ F.obj X :=
    TauCeti.RationalPoint.pointOfClosedPoint pt hpt
  have H := eq_snd_comp_lift_comp_of_isIntegral
    (Functor.LaxMonoidal.μ F X Y ≫ F.map f) x₀
    (Functor.LaxMonoidal.ε F ≫ F.map y₀) (Functor.LaxMonoidal.ε F ≫ F.map z₀) (by
      rw [← Category.assoc, ← F.map_id, Functor.Monoidal.toUnit_ε_assoc, ← F.map_comp,
        Functor.Monoidal.lift_μ, ← F.map_comp, hf, F.map_comp,
        Functor.Monoidal.toUnit_ε_assoc])
  obtain ⟨h, hfactor⟩ := Over.exists_pullback_snd_comp_eq_of_pullback f y H
  rw [hfactor]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  simp only [Scheme.Hom.comp_apply,
    Subsingleton.elim (pullback.snd (pullback.snd X.hom Y.hom) y a)
      (pullback.snd (pullback.snd X.hom Y.hom) y b)]

/-- *The relative rigidity lemma.* Let {lean}`X`, {lean}`Y`, {lean}`Z` be schemes over an arbitrary
base scheme {lean}`S`, with {lean}`X` proper and geometrically integral over {lean}`S` satisfying
$`(X \longrightarrow S)_* \mathcal{O}_X = \mathcal{O}_S`, {lean}`Y` flat, geometrically integral
over {lean}`S`, and {lean}`Z` separated over {lean}`S`. If $`f : X \times_S Y \longrightarrow Z`
collapses the slice $`X \times_S \{y_0\}` along a section {lean}`y₀` of {lean}`Y` to a section
{lean}`z₀` of {lean}`Z`, then {lean}`f` factors uniquely through the second projection
$`X \times_S Y \longrightarrow Y` in {lean}`Over S`. No section of $`X \longrightarrow S` is
required. -/
theorem existsUnique_snd_comp_eq_of_flat {X Y Z : Over S}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    [Flat Y.hom] [GeometricallyIntegral Y.hom] [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (y₀ : 𝟙_ (Over S) ⟶ Y) (z₀ : 𝟙_ (Over S) ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    ∃! g : Y ⟶ Z, snd X Y ≫ g = f := by
  let c : (X ⊗ Y).left ⟶ Y.left := (snd X Y).left
  have hc_eq : c = pullback.snd X.hom Y.hom := Over.snd_left
  have : UniversallyClosed c := by rw [hc_eq]; infer_instance
  have : Surjective c := by rw [hc_eq]; infer_instance
  have hq : Topology.IsQuotientMap c := c.isClosedMap.isQuotientMap c.continuous c.surjective
  have hc : ∀ U : Y.left.Opens, IsIso (c.app U) := fun U ↦ by
    rw [hc_eq]; exact isIso_app_pullback_snd_of_flat X.hom Y.hom hX U
  have hconst := factorsThrough_snd_left_of_isProper f y₀ z₀ hf
  refine ⟨Over.homMk (c.descOfIsQuotientMap hq hc f.left hconst)
      (c.descOfIsQuotientMap_comp_eq hq hc f.left hconst
        ((Over.w f).trans (Over.w (snd X Y)).symm)),
    Over.OverMorphism.ext (c.comp_descOfIsQuotientMap hq hc f.left hconst),
    fun g hg ↦ Over.OverMorphism.ext
      (c.eq_descOfIsQuotientMap hq hc f.left hconst (congrArg Over.Hom.left hg))⟩

/-- *The relative rigidity lemma with a section.* Under the hypotheses of
{name}`existsUnique_snd_comp_eq_of_flat`, if $`X \longrightarrow S` also has a section {lean}`x₀`,
then $`f(x, y) = f(x_0, y)`, that is, {lean}`f = snd X Y ≫ lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f`. -/
theorem eq_snd_comp_lift_comp_of_flat {X Y Z : Over S}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    (hX : ∀ V : S.affineOpens, IsIso (X.hom.app V))
    [Flat Y.hom] [GeometricallyIntegral Y.hom] [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (x₀ : 𝟙_ (Over S) ⟶ X) (y₀ : 𝟙_ (Over S) ⟶ Y) (z₀ : 𝟙_ (Over S) ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    f = snd X Y ≫ lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f := by
  obtain ⟨g, hg, -⟩ := existsUnique_snd_comp_eq_of_flat hX f y₀ z₀ hf
  have hgx₀ : g = lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f := by
    rw [← hg, lift_snd_assoc, Category.id_comp]
  rw [← hgx₀, hg]

/-- *The relative rigidity lemma, first projection.* Symmetric form of
{name}`existsUnique_snd_comp_eq_of_flat`: if {lean}`Y` is proper and geometrically integral over
{lean}`S` with $`(Y \longrightarrow S)_* \mathcal{O}_Y = \mathcal{O}_S`, {lean}`X` is flat and
geometrically integral over {lean}`S`, {lean}`Z` is separated over {lean}`S`, and
$`f : X \times_S Y \longrightarrow Z` collapses $`\{x_0\} \times_S Y` to {lean}`z₀`, then {lean}`f`
factors uniquely through {lean}`fst X Y`. -/
theorem existsUnique_fst_comp_eq_of_flat {X Y Z : Over S}
    [Flat X.hom] [GeometricallyIntegral X.hom]
    [IsProper Y.hom] [GeometricallyIntegral Y.hom]
    (hY : ∀ V : S.affineOpens, IsIso (Y.hom.app V)) [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (x₀ : 𝟙_ (Over S) ⟶ X) (z₀ : 𝟙_ (Over S) ⟶ Z)
    (hf : lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f = toUnit Y ≫ z₀) :
    ∃! g : X ⟶ Z, fst X Y ≫ g = f := by
  have hf' : lift (𝟙 Y) (toUnit Y ≫ x₀) ≫ (β_ Y X).hom ≫ f = toUnit Y ≫ z₀ := by
    rw [← Category.assoc, ← hf]
    congr 1
    ext1 <;> simp
  obtain ⟨g, hg, huniq⟩ := existsUnique_snd_comp_eq_of_flat hY ((β_ Y X).hom ≫ f) x₀ z₀ hf'
  refine ⟨g, ?_, fun g' hg' ↦ huniq g' ?_⟩
  · dsimp only
    rw [← cancel_epi (β_ Y X).hom, ← Category.assoc, braiding_hom_fst, hg]
  · rw [← hg', ← Category.assoc, braiding_hom_fst]

/-- *The relative rigidity lemma with a section, first projection.* Symmetric form of
{name}`eq_snd_comp_lift_comp_of_flat`. -/
theorem eq_fst_comp_lift_comp_of_flat {X Y Z : Over S}
    [Flat X.hom] [GeometricallyIntegral X.hom]
    [IsProper Y.hom] [GeometricallyIntegral Y.hom]
    (hY : ∀ V : S.affineOpens, IsIso (Y.hom.app V)) [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (x₀ : 𝟙_ (Over S) ⟶ X) (y₀ : 𝟙_ (Over S) ⟶ Y) (z₀ : 𝟙_ (Over S) ⟶ Z)
    (hf : lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f = toUnit Y ≫ z₀) :
    f = fst X Y ≫ lift (𝟙 X) (toUnit X ≫ y₀) ≫ f := by
  obtain ⟨g, hg, -⟩ := existsUnique_fst_comp_eq_of_flat hY f x₀ z₀ hf
  have hgy₀ : g = lift (𝟙 X) (toUnit X ≫ y₀) ≫ f := by
    rw [← hg, lift_fst_assoc, Category.id_comp]
  rw [← hgy₀, hg]

end Relative

section Field

variable {K : Type u} [Field K]

/-- *The section-free rigidity lemma over a field.* Let {lean}`X` be proper and geometrically
integral over {lean}`K`, let {lean}`Y` be geometrically integral over {lean}`K`, and let {lean}`Z`
be separated over {lean}`K`. If $`f : X \times_K Y \longrightarrow Z` collapses the fibre over a
rational point {lean}`y₀` to a rational point {lean}`z₀`, then {lean}`f` factors uniquely through
{lean}`snd X Y`, even if {lean}`X` has no rational point. -/
theorem existsUnique_snd_comp_eq {X Y Z : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (y₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Y) (z₀ : 𝟙_ (Over (Spec (.of K))) ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    ∃! g : Y ⟶ Z, snd X Y ≫ g = f :=
  existsUnique_snd_comp_eq_of_flat
    (fun V ↦ X.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) f y₀ z₀ hf

/-- *The rigidity lemma over a field.* Let {lean}`X` be proper and geometrically integral over
{lean}`K`, let {lean}`Y` be geometrically integral over {lean}`K`, and let {lean}`Z` be separated
over {lean}`K`. If $`f : X \times_K Y \longrightarrow Z` collapses the fibre over a rational point
{lean}`y₀` to a rational point {lean}`z₀`, then $`f(x, y) = f(x_0, y)` for any rational point
{lean}`x₀` of {lean}`X`. -/
theorem eq_snd_comp_lift_comp {X Y Z : Over (Spec (.of K))}
    [IsProper X.hom] [GeometricallyIntegral X.hom]
    [GeometricallyIntegral Y.hom] [IsSeparated Z.hom]
    (f : X ⊗ Y ⟶ Z) (x₀ : 𝟙_ _ ⟶ X) (y₀ : 𝟙_ _ ⟶ Y) (z₀ : 𝟙_ _ ⟶ Z)
    (hf : lift (𝟙 X) (toUnit X ≫ y₀) ≫ f = toUnit X ≫ z₀) :
    f = snd X Y ≫ lift (toUnit Y ≫ x₀) (𝟙 Y) ≫ f :=
  eq_snd_comp_lift_comp_of_flat
    (fun V ↦ X.hom.isIso_app_of_universallyClosed_of_geometricallyIntegral V) f x₀ y₀ z₀ hf

end Field

end AlgebraicGeometry

end TauCeti
