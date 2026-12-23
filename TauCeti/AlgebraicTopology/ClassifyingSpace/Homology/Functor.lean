/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import scripts.DocRoles

set_option doc.verso true

/-!
# The singular homology of classifying spaces is naturally group homology

Let $`k` be a commutative ring and $`V` a $`k`-module. The singular homology $`H_n(BG; V)` of
Milnor's classifying space is a functor of the group $`G`: compose the classifying-space functor
{name}`TauCeti.classifyingSpaceFunctor` to based spaces, the underlying space of a based space, and
Mathlib's $`n`-th singular homology functor with coefficients in $`V`. Group homology $`H_n(G, V)`
with trivial coefficients is a functor of $`G` through Mathlib's change-of-group maps
({name}`TauCeti.groupHomology.trivialFunctor`). The isomorphisms
{name}`TauCeti.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial` form a natural isomorphism
between these functors on {name}`GrpCat`
({forward}`TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`); naturality is
{name}`MonoidHom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality`.

## Main definitions

* {forward}`TauCeti.classifyingSpaceSingularHomologyNatIsoGroupHomology`: the natural isomorphism
  $`H_n(B-; V) \cong H_n(-, V)` of functors from {name}`GrpCat` to {name}`ModuleCat` $`k`.

## References

* K. S. Brown, _Cohomology of Groups_, GTM 87, Springer, 1982, Section II.4.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

/-- *The singular homology of the classifying space is naturally group homology.* The isomorphisms
$`H_n(BG; V) \cong H_n(G, V)` of {name}`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`
form a natural isomorphism, as functors of $`G` in {name}`GrpCat`, from the singular homology of
Milnor's classifying space with coefficients in {lean}`V` to group homology with trivial
coefficients {lean}`V`. -/
def classifyingSpaceSingularHomologyNatIsoGroupHomology
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) :
    classifyingSpaceFunctor ⋙ BasedTopologicalSpace.toTopPair ⋙ TopPair.proj₁ ⋙
        (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k V) ≅
      groupHomology.trivialFunctor k V n :=
  NatIso.ofComponents (fun G ↦ classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n)
    -- The exposed functors send `φ` to the map induced by `TopCat.ofHom φ.hom.classifyingSpaceMap`
    -- and to `groupHomology.map φ.hom (𝟙 _) n`, the two sides of the naturality square.
    fun φ ↦ φ.hom.classifyingSpaceSingularHomologyIsoGroupHomologyTrivial_hom_naturality k V n

/-- The components of the natural isomorphism are
{name}`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_hom_app
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k V n).hom.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).hom :=
  (rfl)

/-- The inverse components of the natural isomorphism are the inverses of
{name}`classifyingSpaceSingularHomologyIsoGroupHomologyTrivial`. -/
@[simp]
theorem classifyingSpaceSingularHomologyNatIsoGroupHomology_inv_app
    (k : Type u) [CommRing k] (V : Type u) [AddCommGroup V] [Module k V] (n : ℕ) (G : GrpCat.{u}) :
    (classifyingSpaceSingularHomologyNatIsoGroupHomology k V n).inv.app G =
      (classifyingSpaceSingularHomologyIsoGroupHomologyTrivial k V G n).inv :=
  (rfl)

end TauCeti
