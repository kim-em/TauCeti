/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of morphisms along contractions

Let $`c : X \longrightarrow Y` be a morphism of locally ringed spaces, for instance of schemes,
which is a topological quotient map and for which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an
isomorphism, that is, every $`\Gamma(Y, U) \longrightarrow \Gamma(X, c^{-1} U)` is an isomorphism. A
proper surjective morphism of schemes with $`c_* \mathcal{O}_X = \mathcal{O}_Y`, such as the
contraction of rational tails and bridges of a nodal curve, or the contraction of an exceptional
curve on a surface, is of this kind: a closed surjective continuous map is a quotient map.

This file shows that such a $`c` is a categorical quotient for maps which are constant on its
fibres: a morphism $`h : X \longrightarrow Z` to an arbitrary scheme $`Z` whose underlying map is
constant on the fibres of $`c` factors uniquely through $`c`. The construction uses nothing about
schemes, so it is carried out for locally ringed spaces in
{module}`TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Descent`
({name}`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`), and the scheme versions here
are deduced from it; in particular no separatedness of $`Z` is needed. A morphism
$`X \longrightarrow Z` over a base $`S` which is constant on every geometric fibre of $`c` is
constant on its set-theoretic fibres, since each geometric fibre surjects onto the corresponding
fibre, so it descends to a morphism $`Y \longrightarrow Z` over $`S`.

The construction is compatible with any commutative square, in particular with base change: if
$`c' : X' \longrightarrow Y'` has the same two properties and $`u \gg c = c' \gg v`, then the
descent of $`u \gg h` along $`c'` is $`v` followed by the descent of $`h` along $`c`.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap`: the morphism $`Y \longrightarrow Z`
  of schemes induced by a morphism $`X \longrightarrow Z` which is constant on the fibres of $`c`.

## Main results

* {forward}`AlgebraicGeometry.Scheme.Hom.comp_descOfIsQuotientMap`: the descended morphism factors
  $`h`.
* {forward}`AlgebraicGeometry.Scheme.Hom.eq_descOfIsQuotientMap`: it is the only such factorization.
* {forward}`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isQuotientMap`: the universal
  property.
* {forward}`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_universallyClosed`: the universal
  property for a universally closed surjective $`c`, for instance a proper surjective one.
* {forward}`AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap_comp_eq`: descent preserves morphisms
  over a base $`S`.
* {forward}`AlgebraicGeometry.Scheme.Hom.descOfIsQuotientMap_of_commSq`: compatibility with
  commutative squares, and so with base change.

For two contractions identifying the same fibers, the targets are uniquely isomorphic over the
source. See
{forward (full := AlgebraicGeometry.Scheme.Hom.isoOfIsQuotientMap)}`Scheme.Hom.isoOfIsQuotientMap`,
{forward (full := AlgebraicGeometry.Scheme.Hom.existsUnique_iso_of_isQuotientMap)}`Scheme.Hom.existsUnique_iso_of_isQuotientMap`
and
{forward (full := AlgebraicGeometry.Scheme.Hom.existsUnique_iso_of_universallyClosed)}`Scheme.Hom.existsUnique_iso_of_universallyClosed`.

## References

* The Stacks Project, Tag 0E7B (contractions of nodal curves) and Tag 0E8A (the stabilization of
  a family of nodal curves, where morphisms are descended along such contractions).
-/

public section

open CategoryTheory Opposite Topology TopologicalSpace

namespace AlgebraicGeometry

universe u

namespace Scheme.Hom

variable {X Y Z : Scheme.{u}}

section Desc

variable (c : X ⟶ Y) (hq : IsQuotientMap c) (hc : ∀ U, IsIso (c.app U)) (h : X ⟶ Z)
  (hh : Function.FactorsThrough h c)

/-- *Descent along a contraction.* Let $`c : X \longrightarrow Y` be a topological quotient map for
which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism. A morphism
$`h : X \longrightarrow Z` whose underlying map is constant on the fibres of {lean}`c` induces the
morphism $`Y \longrightarrow Z` through which it factors
({forward}`AlgebraicGeometry.Scheme.Hom.comp_descOfIsQuotientMap`). This is the descent of {lean}`h`
as a morphism of locally ringed spaces
({name}`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`). -/
noncomputable def descOfIsQuotientMap : Y ⟶ Z :=
  ⟨c.toLRSHom.descOfIsQuotientMap hq (fun U ↦ hc U.unop) h.toLRSHom hh⟩

/-- The morphism descended along {lean}`c` factors the original morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsQuotientMap : c ≫ c.descOfIsQuotientMap hq hc h hh = h :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.comp_descOfIsQuotientMap ..)

/-- On points, the morphism descended along {lean}`c` sends {lean}`c x` to {lean}`h x`. -/
@[simp]
theorem descOfIsQuotientMap_apply (x : X) : c.descOfIsQuotientMap hq hc h hh (c x) = h x := by
  rw [← Scheme.Hom.comp_apply, comp_descOfIsQuotientMap]

/-- The morphism descended along {lean}`c` is the only morphism through which {lean}`h` factors. -/
theorem eq_descOfIsQuotientMap {g : Y ⟶ Z} (hg : c ≫ g = h) :
    g = c.descOfIsQuotientMap hq hc h hh :=
  Scheme.Hom.ext' (LocallyRingedSpace.Hom.eq_descOfIsQuotientMap _ _ _ _ _ congr(($hg).toLRSHom))

/-- Descending a morphism already expressed as a composite through {lean}`c` recovers that morphism.
-/
@[simp]
theorem descOfIsQuotientMap_comp (g : Y ⟶ Z) (hh' : Function.FactorsThrough (c ≫ g) c) :
    c.descOfIsQuotientMap hq hc (c ≫ g) hh' = g :=
  (eq_descOfIsQuotientMap c hq hc (c ≫ g) hh' rfl).symm

include hq hc hh in
/-- *The universal property of a contraction.* If $`c : X \longrightarrow Y` is a topological
quotient map for which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism, then every morphism
of schemes $`h : X \longrightarrow Z` whose underlying map is constant on the fibres of {lean}`c`
factors uniquely through {lean}`c`. -/
theorem existsUnique_comp_eq_of_isQuotientMap : ∃! g : Y ⟶ Z, c ≫ g = h :=
  ⟨c.descOfIsQuotientMap hq hc h hh, comp_descOfIsQuotientMap c hq hc h hh,
    fun _ ↦ eq_descOfIsQuotientMap c hq hc h hh⟩

include hc hh in
/-- *The universal property of a contraction*, for a universally closed surjective morphism, such as
a proper surjective one, for which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism. -/
theorem existsUnique_comp_eq_of_universallyClosed [UniversallyClosed c] [Surjective c] :
    ∃! g : Y ⟶ Z, c ≫ g = h :=
  existsUnique_comp_eq_of_isQuotientMap c
    (c.isClosedMap.isQuotientMap c.continuous c.surjective) hc h hh

/-- Descent along {lean}`c` preserves morphisms over a base: if {lean}`h` lies over {lean}`S`
through $`Z \longrightarrow S` and {lean}`c` lies over {lean}`S` through $`Y \longrightarrow S`,
then so does the descended morphism. -/
@[reassoc]
theorem descOfIsQuotientMap_comp_eq {S : Scheme.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (e : h ≫ q = c ≫ p) : c.descOfIsQuotientMap hq hc h hh ≫ q = p :=
  Scheme.Hom.ext' <|
    LocallyRingedSpace.Hom.descOfIsQuotientMap_comp_eq _ _ _ _ _ congr(($e).toLRSHom)

include hh in
/-- Given a commutative square $`u \gg c = c' \gg v`, if {lean}`h` is constant on the fibres of
{lean}`c`, then $`u \gg h` is constant on the fibres of {lean}`c'`. -/
theorem factorsThrough_comp_of_commSq {X' Y' : Scheme.{u}} {c' : X' ⟶ Y'} {u : X' ⟶ X}
    {v : Y' ⟶ Y} (sq : CommSq u c' c v) : Function.FactorsThrough (u ≫ h) c' :=
  LocallyRingedSpace.Hom.factorsThrough_comp_of_commSq c.toLRSHom h.toLRSHom hh
    ⟨congr(($sq.w).toLRSHom)⟩

/-- *Descent commutes with base change.* Given a commutative square $`u \gg c = c' \gg v` in which
{lean}`c'` is also a topological quotient map that is an isomorphism on sections, for instance the
base change of {lean}`c` along {lean}`v` when these properties hold universally, the descent of
$`u \gg h` along {lean}`c'` is {lean}`v` followed by the descent of {lean}`h` along {lean}`c`. -/
theorem descOfIsQuotientMap_of_commSq {X' Y' : Scheme.{u}} {c' : X' ⟶ Y'} {u : X' ⟶ X}
    {v : Y' ⟶ Y} (sq : CommSq u c' c v) (hq' : IsQuotientMap c') (hc' : ∀ U, IsIso (c'.app U)) :
    c'.descOfIsQuotientMap hq' hc' (u ≫ h) (factorsThrough_comp_of_commSq c h hh sq) =
      v ≫ c.descOfIsQuotientMap hq hc h hh :=
  (eq_descOfIsQuotientMap c' hq' hc' (u ≫ h) _ (by
    rw [← Category.assoc, ← sq.w, Category.assoc, comp_descOfIsQuotientMap])).symm

end Desc

section Iso

variable {Y₁ Y₂ : Scheme.{u}} (c₁ : X ⟶ Y₁) (c₂ : X ⟶ Y₂)
  (hq₁ : IsQuotientMap c₁) (hq₂ : IsQuotientMap c₂)
  (hc₁ : ∀ U, IsIso (c₁.app U)) (hc₂ : ∀ U, IsIso (c₂.app U))
  (hfib : ∀ x y : X, c₁ x = c₁ y ↔ c₂ x = c₂ y)

/-- *Uniqueness of contractions.* Two topological quotient maps from {lean}`X` that induce
isomorphisms on sections and have the same set-theoretic fibres have canonically isomorphic
targets. -/
noncomputable def isoOfIsQuotientMap : Y₁ ≅ Y₂ where
  hom := c₁.descOfIsQuotientMap hq₁ hc₁ c₂ fun _ _ h ↦ (hfib _ _).mp h
  inv := c₂.descOfIsQuotientMap hq₂ hc₂ c₁ fun _ _ h ↦ (hfib _ _).mpr h
  hom_inv_id := by
    apply descOfIsQuotientMap_comp_eq
    rw [comp_descOfIsQuotientMap c₂ hq₂ hc₂ c₁ (fun _ _ h ↦ (hfib _ _).mpr h), Category.comp_id]
  inv_hom_id := by
    apply descOfIsQuotientMap_comp_eq
    rw [comp_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ (fun _ _ h ↦ (hfib _ _).mp h), Category.comp_id]

/-- The canonical isomorphism between two contraction targets identifies the contractions. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsQuotientMap_hom :
    c₁ ≫ (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom = c₂ :=
  comp_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ _

/-- The inverse of the canonical isomorphism between two contraction targets identifies the
contractions in reverse. -/
@[reassoc (attr := simp)]
theorem comp_isoOfIsQuotientMap_inv :
    c₂ ≫ (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).inv = c₁ :=
  comp_descOfIsQuotientMap c₂ hq₂ hc₂ c₁ _

/-- On points, the canonical isomorphism sends {lean}`c₁ x` to {lean}`c₂ x`. -/
@[simp]
theorem isoOfIsQuotientMap_hom_apply (x : X) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom (c₁ x) = c₂ x :=
  descOfIsQuotientMap_apply c₁ hq₁ hc₁ c₂ _ x

/-- On points, the inverse of the canonical isomorphism sends {lean}`c₂ x` to {lean}`c₁ x`. -/
@[simp]
theorem isoOfIsQuotientMap_inv_apply (x : X) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).inv (c₂ x) = c₁ x :=
  descOfIsQuotientMap_apply c₂ hq₂ hc₂ c₁ _ x

/-- Any morphism $`Y_1 \longrightarrow Y_2` identifying {lean}`c₁` with {lean}`c₂` equals the
canonical isomorphism. -/
theorem eq_isoOfIsQuotientMap_hom {g : Y₁ ⟶ Y₂} (hg : c₁ ≫ g = c₂) :
    g = (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom :=
  eq_descOfIsQuotientMap c₁ hq₁ hc₁ c₂ _ hg

/-- If {lean}`c₁` and {lean}`c₂` both lie over a base scheme {lean}`S`, the canonical isomorphism
lies over {lean}`S`. -/
@[reassoc]
theorem isoOfIsQuotientMap_hom_comp_eq {S : Scheme.{u}} {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S}
    (e : c₂ ≫ p₂ = c₁ ≫ p₁) :
    (isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib).hom ≫ p₂ = p₁ :=
  descOfIsQuotientMap_comp_eq c₁ hq₁ hc₁ c₂ _ e

include hq₁ hq₂ hc₁ hc₂ hfib in
/-- *Universal uniqueness of contractions.* Two topological quotient maps from {lean}`X` inducing
isomorphisms on sections with the same set-theoretic fibres have targets unique up to unique
isomorphism. -/
theorem existsUnique_iso_of_isQuotientMap : ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ :=
  ⟨isoOfIsQuotientMap c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib,
    comp_isoOfIsQuotientMap_hom c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib,
    fun _ h ↦ Iso.ext (eq_isoOfIsQuotientMap_hom c₁ c₂ hq₁ hq₂ hc₁ hc₂ hfib h)⟩

include hc₁ hc₂ hfib in
/-- *Universal uniqueness of contractions*, for universally closed surjective morphisms such as
proper surjective contractions. -/
theorem existsUnique_iso_of_universallyClosed [UniversallyClosed c₁] [Surjective c₁]
    [UniversallyClosed c₂] [Surjective c₂] : ∃! e : Y₁ ≅ Y₂, c₁ ≫ e.hom = c₂ :=
  existsUnique_iso_of_isQuotientMap c₁ c₂
    (c₁.isClosedMap.isQuotientMap c₁.continuous c₁.surjective)
    (c₂.isClosedMap.isQuotientMap c₂.continuous c₂.surjective) hc₁ hc₂ hfib

end Iso

end Scheme.Hom

end AlgebraicGeometry
