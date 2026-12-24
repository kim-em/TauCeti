/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# The second isomorphism theorem for subobjects

For subobjects $`S` and $`T` of an object $`A` of an abelian category, the inclusion of $`S` into
$`S \sqcup T` followed by the projection onto $`(S \sqcup T) / T` is an epimorphism with kernel
$`S \sqcap T`, so it identifies $`S / (S \sqcap T)` with $`(S \sqcup T) / T`. This is the
categorical form of the second isomorphism theorem (compare
{name (scope := "Mathlib.LinearAlgebra.Isomorphisms")}`LinearMap.quotientInfEquivSupQuotient` for
submodules). It is used to compare the quotients cut out by two subobjects, for instance to show
that the classes in a Grothendieck group of $`S \sqcup T` and $`S \sqcap T` add up to those of $`S`
and $`T`.

## Main definitions

* {forward}`CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup`: the isomorphism
  $`S / (S \sqcap T) \cong (S \sqcup T) / T`, induced by the inclusion of $`S` into $`S \sqcup T`
  ({forward}`CategoryTheory.Subobject.π_cokernelOfLEInfIsoCokernelOfLESup_hom`).

## Main results

* {forward}`CategoryTheory.Subobject.kernelSubobject_ofLE_sup_comp_π` and the instance
  {forward}`CategoryTheory.Subobject.epi_ofLE_sup_comp_π`: the map
  $`S \longrightarrow (S \sqcup T) / T` has kernel $`S \sqcap T` and is an epimorphism.
-/

public section

open CategoryTheory Limits TauCeti

universe v u

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C] {A : C} (S T : Subobject A)

/-- The kernel of the inclusion of {lean}`S` into $`S \sqcup T` followed by the projection onto
$`(S \sqcup T) / T` is $`S \sqcap T`, seen inside {lean}`S`. -/
lemma kernelSubobject_ofLE_sup_comp_π :
    kernelSubobject (ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right)) =
      (pullback S.arrow).obj (S ⊓ T) := by
  have hS : (pullback S.arrow).obj S = ⊤ := by simpa using pullback_self S.arrow
  calc _ = (pullback (ofLE S (S ⊔ T) le_sup_left)).obj
          (kernelSubobject (cokernel.π (ofLE T (S ⊔ T) le_sup_right))) :=
        (pullback_kernelSubobject _ _).symm
    -- The kernel of the projection onto `(S ⊔ T) / T` is `T`, seen inside `S ⊔ T`.
    _ = (pullback (ofLE S (S ⊔ T) le_sup_left)).obj ((pullback (S ⊔ T).arrow).obj T) := by
        rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, pullback_arrow_of_le]
    _ = (pullback S.arrow).obj T := by rw [← pullback_comp, ofLE_arrow]
    _ = (pullback S.arrow).obj (S ⊓ T) := by simp [inf_pullback, hS]

/-- The inclusion of {lean}`S` into $`S \sqcup T` followed by the projection onto
$`(S \sqcup T) / T` is an epimorphism: the preimage of its image contains both {lean}`S` and
{lean}`T`. -/
instance epi_ofLE_sup_comp_π :
    Epi (ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right)) := by
  let P := SubquotientPresentation.quotient T (S ⊔ T) le_sup_right
  rw [← imageSubobject_eq_top_iff_epi, ← P.preimage_eq_Z_iff]
  refine le_antisymm (P.preimage_le_Z _) (sup_le (le_of_factors ?_) (P.B_le_preimage _))
  rw [← ofLE_arrow (le_sup_left : S ≤ S ⊔ T)]
  refine (P.factors_preimage_iff _ _).2 ?_
  rw [SubquotientPresentation.π_quotient]
  exact (imageSubobject_le_iff_factors _ _).1 le_rfl

/-- *The second isomorphism theorem.* For subobjects {lean}`S` and {lean}`T`, the quotient
$`S / (S \sqcap T)` is isomorphic to $`(S \sqcup T) / T`, through the map induced by the inclusion
of {lean}`S` into $`S \sqcup T`. -/
noncomputable def cokernelOfLEInfIsoCokernelOfLESup :
    cokernel (ofLE (S ⊓ T) S _root_.inf_le_left) ≅ cokernel (ofLE T (S ⊔ T) le_sup_right) :=
  (SubquotientPresentation.ofEpi _root_.inf_le_left _ (kernelSubobject_ofLE_sup_comp_π S T)).iso

/-- The isomorphism {name}`CategoryTheory.Subobject.cokernelOfLEInfIsoCokernelOfLESup` is induced by
the inclusion of {lean}`S` into $`S \sqcup T`. -/
@[reassoc (attr := simp)]
lemma π_cokernelOfLEInfIsoCokernelOfLESup_hom :
    cokernel.π (ofLE (S ⊓ T) S _root_.inf_le_left) ≫ (cokernelOfLEInfIsoCokernelOfLESup S T).hom =
      ofLE S (S ⊔ T) le_sup_left ≫ cokernel.π (ofLE T (S ⊔ T) le_sup_right) :=
  (SubquotientPresentation.cokernel_π_iso_hom _).trans
    (SubquotientPresentation.π_ofEpi _root_.inf_le_left _ (kernelSubobject_ofLE_sup_comp_π S T))

end CategoryTheory.Subobject
