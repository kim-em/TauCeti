/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.Basic
import TauCeti.Geometry.RingedSpace.PresheafedSpace.Basic
import TauCeti.CategoryTheory.Thin
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of morphisms of locally ringed spaces along contractions

Let $`c : X \longrightarrow Y` be a morphism of locally ringed spaces which is a topological
quotient map and for which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism, that is, every
$`\Gamma(Y, U) \longrightarrow \Gamma(X, c^{-1} U)` is an isomorphism. Then $`c` is a categorical
quotient for maps which are constant on its fibres: a morphism $`h : X \longrightarrow Z` to an
arbitrary locally ringed space $`Z` whose underlying map is constant on the fibres of $`c` factors
uniquely through $`c`.

The underlying continuous map of the descended morphism $`g : Y \longrightarrow Z` is the map
induced by the quotient map $`c`. On sections over an open $`W \subseteq Z`, it is the composite
$`\Gamma(Z, W) \longrightarrow \Gamma(X, h^{-1} W) \longrightarrow \Gamma(X, c^{-1} g^{-1} W) \cong \Gamma(Y, g^{-1} W)`,
using $`c^{-1} g^{-1} W \subseteq h^{-1} W` and the inverse of $`c` on sections. The composite
$`c \gg g` is then $`h` as a morphism of presheafed spaces. Every point of $`Y` is $`c(x)` for some
$`x`, and the stalk map of $`h` at $`x` is the stalk map of $`g` at $`c(x)` followed by that of $`c`
at $`x`, so the stalk maps of $`g` are local because those of $`h` are. Uniqueness holds because
$`c` is surjective and injective on sections, hence an epimorphism.

The construction is compatible with any commutative square, in particular with base change: if
$`c' : X' \longrightarrow Y'` has the same two properties and $`u \gg c = c' \gg v`, then the
descent of $`u \gg h` along $`c'` is $`v` followed by the descent of $`h` along $`c`. The scheme
versions of these results, which apply to contractions of curves, are in
{module -checked}`TauCeti.AlgebraicGeometry.Descent.Contraction`.

## Main definitions

* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap`: the morphism
  $`Y \longrightarrow Z` of locally ringed spaces induced by a morphism $`X \longrightarrow Z` which
  is constant on the fibres of $`c`.

## Main results

* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfIsQuotientMap`: the descended
  morphism factors $`h`.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.eq_descOfIsQuotientMap`: it is the only such
  factorization.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.existsUnique_comp_eq_of_isQuotientMap`: the
  universal property.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap_comp_eq`: descent preserves
  morphisms over a base $`S`.
* {forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.descOfIsQuotientMap_of_commSq`: compatibility
  with commutative squares, and so with base change.

## References

* The Stacks Project, Tag 0E7B (contractions of nodal curves) and Tag 0E8A (the stabilization of
  a family of nodal curves, where morphisms are descended along such contractions).
-/

public section

open CategoryTheory Opposite Topology TopologicalSpace

universe u

namespace AlgebraicGeometry.LocallyRingedSpace.Hom

variable {X Y Z : LocallyRingedSpace.{u}}

section Desc

variable (c : X ⟶ Y) (hq : IsQuotientMap c.base) (hc : ∀ U, IsIso (c.c.app U)) (h : X ⟶ Z)
  (hh : Function.FactorsThrough h.base c.base)

/-- The continuous map $`Y \to Z` induced by {lean}`h` along the quotient map {lean}`c`. -/
private noncomputable def descBase : Y.toTopCat ⟶ Z.toTopCat :=
  TopCat.ofHom (hq.lift h.base.hom hh)

private theorem comp_descBase : c.base ≫ descBase c hq h hh = h.base := by
  ext x
  exact congr($(hq.lift_comp h.base.hom hh) x)

private theorem preimage_descBase_le (W : Opens Z) :
    (Opens.map c.base).obj ((Opens.map (descBase c hq h hh)).obj W) ≤ (Opens.map h.base).obj W := by
  intro x hx
  simpa [← comp_descBase c hq h hh] using hx

/-- The descended morphism as a morphism of presheafed spaces: on sections over $`W` it maps
$`\Gamma(Z, W)` to $`\Gamma(X, c^{-1} g^{-1} W)` by {lean}`h`, and then back to
$`\Gamma(Y, g^{-1} W)` by the inverse of {lean}`c`. -/
private noncomputable def descPsh : Y.toPresheafedSpace ⟶ Z.toPresheafedSpace where
  base := descBase c hq h hh
  c :=
    { app W := (h.c.app W ≫ X.presheaf.map (homOfLE (preimage_descBase_le c hq h hh W.unop)).op) ≫
        inv (c.c.app (op ((Opens.map (descBase c hq h hh)).obj W.unop)))
      naturality W W' i := by
        rw [← cancel_mono (c.c.app _)]
        simp [← Functor.map_comp]
        congr 2 }

/-- On sections over {lean}`W`, the composite $`c \gg g` is the restriction of {lean}`h` from
$`h^{-1} W` to $`c^{-1} g^{-1} W`, since the inverse of {lean}`c` on sections cancels against
{lean}`c`. -/
private theorem comp_descPsh_c_app (W : Opens Z) :
    (c.toHom ≫ descPsh c hq hc h hh).c.app (op W) =
      h.c.app (op W) ≫ X.presheaf.map (homOfLE (preimage_descBase_le c hq h hh W)).op := by
  rw [PresheafedSpace.comp_c_app]
  simp [descPsh]

private theorem comp_descPsh : c.toHom ≫ descPsh c hq hc h hh = h.toHom := by
  refine PresheafedSpace.ext_of_app (comp_descBase c hq h hh) fun W ↦ ?_
  rw [comp_descPsh_c_app]
  exact Functor.comp_map_comp_map_eq_self _ _ _

private theorem isLocalHom_stalkMap_descPsh (y : Y) :
    IsLocalHom ((descPsh c hq hc h hh).stalkMap y).hom := by
  obtain ⟨x, hx⟩ := hq.surjective y
  exact LocallyRingedSpace.isLocalHom_stalkMap_of_comp_eq c (descPsh c hq hc h hh) h
    (comp_descPsh c hq hc h hh) hx

/-- *Descent along a contraction.* Let $`c : X \longrightarrow Y` be a topological quotient map for
which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism. A morphism
$`h : X \longrightarrow Z` of locally ringed spaces whose underlying map is constant on the fibres
of {lean}`c` induces the morphism $`Y \longrightarrow Z` through which it factors
({forward}`AlgebraicGeometry.LocallyRingedSpace.Hom.comp_descOfIsQuotientMap`). -/
noncomputable def descOfIsQuotientMap : Y ⟶ Z :=
  ⟨descPsh c hq hc h hh, isLocalHom_stalkMap_descPsh c hq hc h hh⟩

/-- The morphism descended along {lean}`c` factors the original morphism. -/
@[reassoc (attr := simp)]
theorem comp_descOfIsQuotientMap : c ≫ c.descOfIsQuotientMap hq hc h hh = h :=
  LocallyRingedSpace.Hom.ext' (comp_descPsh c hq hc h hh)

/-- On points, the morphism descended along {lean}`c` sends $`c(x)` to {lean}`h.base x`. -/
@[simp]
theorem descOfIsQuotientMap_base_apply (x : X) :
    (c.descOfIsQuotientMap hq hc h hh).base (c.base x) = h.base x := by
  rw [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, comp_descOfIsQuotientMap]

/-- The morphism descended along {lean}`c` is the only morphism through which {lean}`h` factors. -/
theorem eq_descOfIsQuotientMap {g : Y ⟶ Z} (hg : c ≫ g = h) :
    g = c.descOfIsQuotientMap hq hc h hh := by
  have := epi_of_base_surjective_of_c_app_mono c hq.surjective fun U ↦ (hc U).mono_of_iso
  rw [← cancel_epi c, hg, comp_descOfIsQuotientMap]

/-- Descending a morphism already expressed as a composite through {lean}`c` recovers that morphism.
-/
@[simp]
theorem descOfIsQuotientMap_comp (g : Y ⟶ Z) (hh' : Function.FactorsThrough (c ≫ g).base c.base) :
    c.descOfIsQuotientMap hq hc (c ≫ g) hh' = g :=
  (eq_descOfIsQuotientMap c hq hc (c ≫ g) hh' rfl).symm

include hq hc hh in
/-- *The universal property of a contraction.* If $`c : X \longrightarrow Y` is a topological
quotient map for which $`\mathcal{O}_Y \to c_* \mathcal{O}_X` is an isomorphism, then every morphism
of locally ringed spaces $`h : X \longrightarrow Z` whose underlying map is constant on the fibres
of {lean}`c` factors uniquely through {lean}`c`. -/
theorem existsUnique_comp_eq_of_isQuotientMap : ∃! g : Y ⟶ Z, c ≫ g = h :=
  ⟨c.descOfIsQuotientMap hq hc h hh, comp_descOfIsQuotientMap c hq hc h hh,
    fun _ ↦ eq_descOfIsQuotientMap c hq hc h hh⟩

/-- Descent along {lean}`c` preserves morphisms over a base: if {lean}`h` lies over {lean}`S`
through $`Z \longrightarrow S` and {lean}`c` lies over {lean}`S` through $`Y \longrightarrow S`,
then so does the descended morphism. -/
@[reassoc]
theorem descOfIsQuotientMap_comp_eq {S : LocallyRingedSpace.{u}} {p : Y ⟶ S} {q : Z ⟶ S}
    (e : h ≫ q = c ≫ p) : c.descOfIsQuotientMap hq hc h hh ≫ q = p := by
  have := epi_of_base_surjective_of_c_app_mono c hq.surjective fun U ↦ (hc U).mono_of_iso
  rw [← cancel_epi c, comp_descOfIsQuotientMap_assoc, e]

include hh in
/-- Given a commutative square $`u \gg c = c' \gg v`, if {lean}`h` is constant on the fibres of
{lean}`c`, then $`u \gg h` is constant on the fibres of {lean}`c'`. -/
theorem factorsThrough_comp_of_commSq {X' Y' : LocallyRingedSpace.{u}} {c' : X' ⟶ Y'}
    {u : X' ⟶ X} {v : Y' ⟶ Y} (sq : CommSq u c' c v) :
    Function.FactorsThrough (u ≫ h).base c'.base := fun a b e ↦ by
  simp only [LocallyRingedSpace.comp_base, ConcreteCategory.comp_apply]
  refine hh ?_
  simpa only [← ConcreteCategory.comp_apply, ← LocallyRingedSpace.comp_base, sq.w]
    using congr(v.base $e)

/-- *Descent commutes with base change.* Given a commutative square $`u \gg c = c' \gg v` in which
{lean}`c'` is also a topological quotient map that is an isomorphism on sections, the descent of
$`u \gg h` along {lean}`c'` is {lean}`v` followed by the descent of {lean}`h` along {lean}`c`. -/
theorem descOfIsQuotientMap_of_commSq {X' Y' : LocallyRingedSpace.{u}} {c' : X' ⟶ Y'}
    {u : X' ⟶ X} {v : Y' ⟶ Y} (sq : CommSq u c' c v) (hq' : IsQuotientMap c'.base)
    (hc' : ∀ U, IsIso (c'.c.app U)) :
    c'.descOfIsQuotientMap hq' hc' (u ≫ h) (factorsThrough_comp_of_commSq c h hh sq) =
      v ≫ c.descOfIsQuotientMap hq hc h hh :=
  (eq_descOfIsQuotientMap c' hq' hc' (u ≫ h) _ (by
    rw [← Category.assoc, ← sq.w, Category.assoc, comp_descOfIsQuotientMap])).symm

end Desc

end AlgebraicGeometry.LocallyRingedSpace.Hom
