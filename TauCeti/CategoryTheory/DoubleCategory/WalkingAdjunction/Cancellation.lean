/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.WalkingAdjunction.Duality
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Precomp
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Postcomp.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import scripts.DocRoles

set_option doc.verso true

/-!
# Cancelling whiskering in the mixed walking-adjunction hom-categories

Postcomposition with $`g` is faithful on the mixed hom-category from
{forward_lean (ns := TauCeti.WalkingAdjunction)}`plus` to
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus`. Thus equations between mixed cells can be
checked after appending $`g`, in the endomorphism category at
{forward_lean (ns := TauCeti.WalkingAdjunction)}`plus`. This lets comparisons with finite-ordinal
models reduce their mixed-cell inverse laws to equations between endocells.

Every path from {forward_lean (ns := TauCeti.WalkingAdjunction)}`plus` to
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus` ends in $`f`, so it lies in the object image
of postcomposition with $`f`. The adjunction triangle splits the counit at each such path.
Faithfulness then follows from Mathlib's criterion for a right adjoint with epimorphic counit
components. The splitting is only componentwise; no natural splitting of the counit is asserted.

Exchanging the objects and reversing cells transfers this cancellation to the other mixed
hom-category: postcomposition with $`f` is faithful from
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus` to
{forward_lean (ns := TauCeti.WalkingAdjunction)}`plus`. Thus either mixed hom-category maps
faithfully to the endomorphism category at its source by appending the other generating arrow. These
two cancellation results detect the cell equations in comparisons with the bottom- and
top-preserving simplex models, respectively.

Prepending $`f` detects equality of cells from
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus` to
{forward_lean (ns := TauCeti.WalkingAdjunction)}`plus`, and prepending $`g` detects equality of
cells from {forward_lean (ns := TauCeti.WalkingAdjunction)}`plus` to
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus`. Every mixed path starting at
{forward_lean (ns := TauCeti.WalkingAdjunction)}`minus` begins with $`g`, while every mixed path
starting at {forward_lean (ns := TauCeti.WalkingAdjunction)}`plus` begins with $`f`. The
precomposition adjunction therefore has componentwise split counit and unit, respectively, giving
faithfulness of these functors.

## References

* S. Schanuel and R. Street, _The free adjunction_, Cahiers de Topologie et
  Géométrie Différentielle Catégoriques *27* (1986), 81–83.
* E. Riehl and D. Verity, *Homotopy coherent adjunctions and the formal theory
  of monads*, Advances in Mathematics *286* (2016), §3.3.
-/

public section

namespace TauCeti.WalkingAdjunction

open CategoryTheory Bicategory

/-- The hom-category counit splits at every mixed path, since that path ends in
the left adjoint {name}`f`. -/
instance (p : plus ⟶ minus) :
    IsSplitEpi ((adjunction.postcomp plus).counit.app p) := by
  obtain ⟨q, rfl⟩ := postcomp_f_obj_bijective.surjective p
  exact IsSplitEpi.mk' {
    section_ := (postcomp plus f).map ((adjunction.postcomp plus).unit.app q)
    id := (adjunction.postcomp plus).left_triangle_components q }

/-- Appending {name}`g` detects equality of cells between paths from {name}`plus` to {name}`minus`.
Use the standard {name}`Functor.map_injective` API to cancel this whiskering. -/
instance : (postcomp plus g).Faithful :=
  (adjunction.postcomp plus).faithful_R_of_epi_counit_app

/-- Appending {name}`f` detects equality of cells between paths from {name}`minus` to {name}`plus`.
Cell reversal reduces this to cancellation of {name}`g` in the other mixed hom-category. -/
instance : (postcomp minus f).Faithful where
  map_injective {p q} {α β} h := by
    -- Expose the postcomposition object wrappers before reversing the cells.
    erw [postcomp_map, postcomp_map] at h
    have hdual := congrArg dualCell h
    simp only [dualCell_whiskerRight, cancel_epi, cancel_mono] at hdual
    rw [swapPath_f] at hdual
    have hcell : dualCell α = dualCell β :=
      (postcomp plus g).map_injective (by
        -- Match the named functor maps to their whiskering formulas.
        erw [postcomp_map, postcomp_map]
        exact hdual)
    apply (dualHom minus plus).map_injective
    simp only [dualHom_map, hcell]

/-- The counit of the precomposition adjunction splits on every path from
{name}`minus` to {name}`plus`, since each such path starts with {name}`g`. -/
instance (p : minus ⟶ plus) :
    IsSplitEpi ((adjunction.precomp plus).counit.app p) := by
  -- Here g is the singleton path Path.nil.cons Arrow.g, and 1-cell composition
  -- is Path.comp, so the factorization replaces p by g ≫ q in the triangle identity.
  obtain ⟨q, rfl⟩ := WalkingAdjunctionQuiver.Arrow.exists_comp_eq .g p
  exact IsSplitEpi.mk' {
    section_ := (precomp plus g).map ((adjunction.precomp plus).unit.app q)
    id := (adjunction.precomp plus).left_triangle_components q }

/-- Prepending {name}`f` detects equality of cells from {name}`minus` to {name}`plus`.
Use {name}`Functor.map_injective` to cancel this left whiskering. -/
instance : (precomp plus f).Faithful :=
  (adjunction.precomp plus).faithful_R_of_epi_counit_app

/-- The unit of the precomposition adjunction splits on every path from
{name}`plus` to {name}`minus`, since each such path starts with {name}`f`. -/
instance (p : plus ⟶ minus) :
    IsSplitMono ((adjunction.precomp minus).unit.app p) := by
  -- Here f is the singleton path Path.nil.cons Arrow.f, and 1-cell composition
  -- is Path.comp, so the factorization replaces p by f ≫ q in the triangle identity.
  obtain ⟨q, rfl⟩ := WalkingAdjunctionQuiver.Arrow.exists_comp_eq .f p
  exact IsSplitMono.mk' {
    retraction := (precomp minus f).map ((adjunction.precomp minus).counit.app q)
    id := (adjunction.precomp minus).right_triangle_components q }

/-- Prepending {name}`g` detects equality of cells from {name}`plus` to {name}`minus`.
Use {name}`Functor.map_injective` to cancel this left whiskering. -/
instance : (precomp minus g).Faithful :=
  (adjunction.precomp minus).faithful_L_of_mono_unit_app

end TauCeti.WalkingAdjunction
