/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.OneHypercoverDense
public import TauCeti.CategoryTheory.Sites.CofinalSmallCovers
import scripts.DocRoles

set_option doc.verso true

/-!
# Small covers by a cover-dense subsite

Mathlib's comparison lemma for a dense subsite $`G \colon C \to D` (a functor), in the form
{name}`CategoryTheory.Functor.isEquivalence_of_isOneHypercoverDense`, makes restriction along $`G`
an equivalence of categories of sheaves with values in a category with $`w`-small limits, such as
{forward_lean}`Type w`, once $`G` is $`1`-hypercover dense for $`w`. For a fully faithful $`G` into
a category with pullbacks, Mathlib's
{name}`CategoryTheory.Functor.IsOneHypercoverDense.of_hasPullbacks` reduces this to every object of
$`D` having a $`w`-small covering family by objects in the image of $`G`.

For large sites, such as schemes over a base, the covering families provided by cover-density
are indexed by large types. If $`K` has cofinal $`w`-small covers, they can be refined to $`w`-small
ones: the members of a cofinal $`w`-small family that factor through the image of $`G` already
cover.

## Main declarations

* {forward}`CategoryTheory.Functor.IsCoverDense.exists_ofArrows_mem`: every object of $`D` has a
  $`w`-small covering family by objects in the image of $`G`.
* {forward}`CategoryTheory.Functor.isOneHypercoverDense_of_hasCofinalSmallCovers`: a fully faithful
  dense subsite of a site with pullbacks and cofinal $`w`-small covers is $`1`-hypercover dense for
  $`w`.
-/

public section

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (G : C ⥤ D)
  (J : GrothendieckTopology C) (K : GrothendieckTopology D)

/-- If {lean}`K` has cofinal $`w`-small covers and {lean}`G` is cover-dense, every object {lean}`X`
of {lean}`D` has a $`w`-small covering family of morphisms
{lean}`∀ {ι : Type w} (U : ι → C) (i : ι), G.obj (U i) ⟶ X`: the members of a cofinal $`w`-small
family that factor through the image of {lean}`G` cover {lean}`X`. -/
theorem IsCoverDense.exists_ofArrows_mem [K.HasCofinalSmallCovers.{w}] [G.IsCoverDense K]
    (X : D) : ∃ (ι : Type w) (U : ι → C) (f : ∀ i, G.obj (U i) ⟶ X),
      Sieve.ofArrows _ f ∈ K X := by
  obtain ⟨ι, Y, f, h⟩ := GrothendieckTopology.HasCofinalSmallCovers.exists_ofArrows_mem.{w}
    (J := K) X
  let ι' := { i // Sieve.coverByImage G X (f i) }
  let s (i : ι') : Presieve.CoverByImageStructure G (f i) := i.property.some
  refine ⟨ι', fun i ↦ (s i).obj, fun i ↦ (s i).map,
    K.superset_covering ?_ (h _ (G.is_cover_of_isCoverDense K X))⟩
  rintro _ _ ⟨_, a, _, ⟨i⟩, rfl⟩
  rw [← (s i).fac, ← Category.assoc]
  exact (Sieve.ofArrows _ _).downward_closed (Sieve.ofArrows_mk _ _ i) _

/-- *Dense subsites with cofinal small covers are $`1`-hypercover dense.* If {lean}`G` is fully
faithful and makes {lean}`C` a dense subsite of {lean}`D`, {lean}`D` has pullbacks and {lean}`K` has
cofinal $`w`-small covers, then {lean}`G` is $`1`-hypercover dense for $`w`. Mathlib's
{name}`CategoryTheory.Functor.isEquivalence_of_isOneHypercoverDense` then makes restriction along
{lean}`G` an equivalence for sheaves with values in {lean}`Type w`. -/
theorem isOneHypercoverDense_of_hasCofinalSmallCovers [G.IsDenseSubsite J K] [HasPullbacks D]
    [G.Full] [G.Faithful] [K.HasCofinalSmallCovers.{w}] : G.IsOneHypercoverDense.{w} J K :=
  have := IsDenseSubsite.isCoverDense J K G
  .of_hasPullbacks (IsCoverDense.exists_ofArrows_mem.{w} G K)

end CategoryTheory.Functor
