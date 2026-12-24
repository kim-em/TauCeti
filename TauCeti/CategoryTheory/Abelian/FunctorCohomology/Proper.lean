/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
import TauCeti.RingTheory.Valuation.ValuationSubring
import scripts.DocRoles

set_option doc.verso true

/-!
# Functors on rings that are proper over a ring

Let $`Z : \operatorname{CommRingCat} \longrightarrow \operatorname{Type}` be a functor on
commutative rings with a map $`s : Z \longrightarrow h_D` to the functor
$`h_D = \operatorname{Hom}(D, -)` corepresented by a ring $`D`, so that every point $`z \in Z(C)`
has a _structure map_ $`s(z) : D \longrightarrow C`. Then $`Z` is _proper over $`D`_
({forward}`CategoryTheory.Functor.IsProperOver`) if

* its diagonal is closed ({name}`CategoryTheory.Functor.IsSeparated` for the rings themselves): for
  all $`x, y \in Z(C)` there is an ideal $`I` of $`C` such that a ring map
  $`f : C \longrightarrow C'` makes the images of $`x` and $`y` in $`Z(C')` agree exactly when
  $`I \subseteq \ker f`; and
* it satisfies the valuative criterion with one universal point: there are a ring $`T` and a point
  $`a \in Z(T)` such that for every algebraically closed field $`K`, every valuation subring $`O` of
  $`K` and every point $`z \in Z(K)` whose structure map sends $`D` into $`O`, some ring map
  $`T \longrightarrow O` carries $`a` to $`z`, read in $`Z(K)` through the inclusion
  $`O \subseteq K`.

The conditions are modelled on the functor of points of a scheme proper over
$`\operatorname{Spec} D`, whose separatedness gives the closed diagonal; as universal point one can
take the point with values in the product of the rings of a finite affine open cover, the valuative
criterion of properness supplying the factorisation through $`O`. That example is not proved here.
No finiteness condition is imposed.

## Main results

* {forward}`CategoryTheory.Functor.isProperOver_uliftCoyoneda_of_isIntegral`: for an integral ring
  map $`D \longrightarrow B`, the functor corepresented by $`B` is proper over $`D`, with the
  identity of $`B` as its universal point, because valuation rings are integrally closed.
* {forward}`CategoryTheory.Functor.IsProperOver.of_comp`: a functor proper over $`E` through a map
  $`E \longrightarrow D` is proper over $`D`.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Theorem II.4.7 (the valuative
  criterion of properness).
* grh-lean, https://github.com/lsernau/grh-lean, file
  [src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean)
  (declaration the source's IsProperOver, in the namespace New.Variety); Apache 2.0, Copyright 2026
  Anthropic, PBC. The definition follows the description of this declaration.
* https://github.com/TauCetiProject/TauCeti/pull/46737 (Dharmavati213): the definition, statements
  and proofs of this file are taken from its
  {module}`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper`.
-/

public section

open CategoryTheory Opposite

universe w u

namespace CategoryTheory.Functor

/-- A functor {lean}`Z` on commutative rings with a map $`s : Z \longrightarrow h_D` to the functor
corepresented by {lean}`D` is _proper over {lean}`D`_ if (i) its diagonal is closed: for all
$`x, y \in Z(C)` there is an ideal $`I` of $`C` such that $`f : C \longrightarrow C'` makes
$`Z(f)(x) = Z(f)(y)` exactly when $`I \subseteq \ker f`; and (ii) it satisfies a valuative criterion
with one universal point: there are a ring $`T` and $`a \in Z(T)` such that for every algebraically
closed field $`K`, every valuation subring $`O` of $`K` and every $`z \in Z(K)` whose structure map
$`s(z) : D \longrightarrow K` sends {lean}`D` into $`O`, some ring map $`g : T \longrightarrow O`
carries $`a` to $`z`, read in $`Z(K)` through the inclusion $`O \subseteq K`. -/
structure IsProperOver (Z : CommRingCat.{u} ⥤ Type (max w u)) {D : CommRingCat.{u}}
    (s : Z ⟶ uliftCoyoneda.{w}.obj (op D)) : Prop where
  /-- The diagonal of {lean}`Z` is closed. -/
  isSeparated : Z.IsSeparated (𝟭 CommRingCat.{u})
  /-- The valuative criterion with one universal point $`a \in Z(T)`. -/
  exists_universal_valuative_lift : ∃ (T : CommRingCat.{u}) (a : Z.obj T),
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (O : ValuationSubring K)
      (z : Z.obj (CommRingCat.of K)),
        (∀ d : D, (ULift.down (s.app _ z) : D ⟶ CommRingCat.of K) d ∈ O) →
        ∃ g : T ⟶ CommRingCat.of O, Z.map (g ≫ CommRingCat.ofHom O.subtype) a = z

namespace IsProperOver

variable {Z : CommRingCat.{u} ⥤ Type (max w u)} {D E : CommRingCat.{u}}
  {s : Z ⟶ uliftCoyoneda.{w}.obj (op D)}

/-- A functor proper over {lean}`E` through a ring map $`\varphi : E \longrightarrow D` is proper
over {lean}`D`: a structure map sending {lean}`D` into a valuation ring sends {lean}`E` into it as
well. -/
lemma of_comp (φ : E ⟶ D) (h : Z.IsProperOver (s ≫ uliftCoyoneda.{w}.map φ.op)) :
    Z.IsProperOver s where
  isSeparated := h.isSeparated
  exists_universal_valuative_lift := by
    obtain ⟨T, a, ha⟩ := h.exists_universal_valuative_lift
    exact ⟨T, a, fun K _ _ O z hz ↦ ha K O z fun e ↦ hz (φ e)⟩

end IsProperOver

/-- If $`\varphi : D \longrightarrow B` is an integral ring map, the functor corepresented by
{lean}`B`, with the map to $`h_D` induced by {lean}`φ`, is proper over {lean}`D`. Its universal
point is the identity of {lean}`B`: a ring map $`\psi : B \longrightarrow K` to a field sending
{lean}`D` into a valuation subring $`O` sends all of {lean}`B` into $`O`, since the elements of
{lean}`B` are integral over {lean}`D` and $`O` is integrally closed in $`K`. -/
theorem isProperOver_uliftCoyoneda_of_isIntegral {D B : CommRingCat.{u}} (φ : D ⟶ B)
    (hφ : φ.hom.IsIntegral) :
    (uliftCoyoneda.{w}.obj (op B)).IsProperOver (uliftCoyoneda.{w}.map φ.op) where
  isSeparated :=
    ((CorepresentableBy.equivUliftCoyonedaIso _ B).symm (Iso.refl _)).isSeparated
  exists_universal_valuative_lift := by
    refine ⟨B, ⟨𝟙 B⟩, fun K _ _ O z hz ↦ ?_⟩
    obtain ⟨ψ : B ⟶ CommRingCat.of K⟩ := z
    have hB (b : B) : ψ b ∈ O := by
      -- With this algebra structure `IsIntegral D (ψ b)` unfolds to
      -- `(ψ.hom.comp φ.hom).IsIntegralElem (ψ b)` (`RingHom.algebraMap_toAlgebra`).
      let alg := (ψ.hom.comp φ.hom).toAlgebra
      exact ValuationSubring.isIntegral_iff_forall_algebraMap_mem.1 ((hφ b).map ψ.hom) O
        fun d ↦ by simpa [alg, RingHom.algebraMap_toAlgebra] using hz d
    exact ⟨CommRingCat.ofHom (ψ.hom.codRestrict O hB),
      ULift.ext (CommRingCat.hom_ext (RingHom.ext fun b ↦ by simp))⟩

end CategoryTheory.Functor
