/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Subobject.FactorThru
public import Mathlib.SetTheory.Cardinal.HasCardinalLT
import scripts.DocRoles

set_option doc.verso true

/-!
# Subobjects of homological complexes

A subobject of a homological complex $`K` in a category with finite limits is determined by its
terms: two subobjects $`A` and $`B` of $`K` whose terms {name}`HomologicalComplex.X` of $`A` at $`i`
and {name}`HomologicalComplex.X` of $`B` at $`i` are the same subobjects of
{name}`HomologicalComplex.X` of $`K` at $`i` for every $`i` are equal
({forward}`HomologicalComplex.subobjectMk_f_injective`). Consequently, the subobjects of
$`K` are at most as numerous as the families of subobjects of its terms
({forward}`HomologicalComplex.hasCardinalLT_subobject`). This bounds the size of complexes, for
instance in transfinite constructions with complexes over a Grothendieck abelian category.

A morphism of complexes $`g : K \longrightarrow L` factors through a subobject $`S` of $`L` exactly
when it does degreewise, that is, when each component {name}`HomologicalComplex.Hom.f` of $`g` at
$`n` factors through {name}`HomologicalComplex.Hom.f` of {name}`CategoryTheory.Subobject.arrow` of
$`S` at $`n` ({forward}`CategoryTheory.Subobject.factors_iff_forall_exists_comp_arrow_f_eq`).
-/

public section

universe w

open CategoryTheory Limits

namespace HomologicalComplex

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteLimits C] {c : ComplexShape ι}
  (K : HomologicalComplex C c)

/-- A subobject $`A` of a homological complex {lean}`K` is determined by the subobjects of the terms
{name}`HomologicalComplex.X` of $`K` at $`i` given by its terms {name}`HomologicalComplex.X` of $`A`
at $`i`. -/
lemma subobjectMk_f_injective :
    Function.Injective (fun (A : Subobject K) (i : ι) ↦ Subobject.mk (A.arrow.f i)) := by
  intro A B h
  let e (i : ι) := Subobject.isoOfMkEqMk _ _ (congrFun h i)
  have he (i : ι) : (e i).hom ≫ B.arrow.f i = A.arrow.f i :=
    Subobject.ofMkLEMk_comp (congrFun h i).le
  let φ : (A : HomologicalComplex C c) ≅ B := Hom.isoOfComponents e fun i j _ ↦ by
    rw [← cancel_mono (B.arrow.f j), Category.assoc, Category.assoc, ← B.arrow.comm,
      reassoc_of% (he i), he j, A.arrow.comm]
  rw [← Subobject.mk_arrow A, ← Subobject.mk_arrow B]
  exact Subobject.mk_eq_mk_of_comm _ _ φ (by ext i; exact he i)

/-- If the families of subobjects of the terms of {lean}`K` are fewer than {lean}`κ`, so are the
subobjects of {lean}`K`. -/
lemma hasCardinalLT_subobject {κ : Cardinal.{w}} (h : HasCardinalLT (∀ i, Subobject (K.X i)) κ) :
    HasCardinalLT (Subobject K) κ :=
  h.of_injective _ K.subobjectMk_f_injective

end HomologicalComplex

namespace CategoryTheory.Subobject

variable {C ι : Type*} [Category* C] [HasZeroMorphisms C] [HasFiniteLimits C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- A morphism of complexes factors through a subcomplex exactly when each of its components
factors through the corresponding component of the inclusion. -/
theorem factors_iff_forall_exists_comp_arrow_f_eq (S : Subobject L) (g : K ⟶ L) :
    S.Factors g ↔
      ∀ n, ∃ l : K.X n ⟶ (S : HomologicalComplex C c).X n, l ≫ S.arrow.f n = g.f n := by
  refine ⟨fun hS n ↦ ⟨(S.factorThru g hS).f n, ?_⟩, fun h ↦ ?_⟩
  · rw [← HomologicalComplex.comp_f, factorThru_arrow]
  choose l hl using h
  -- The degreewise lifts commute with the differentials since each `S.arrow.f j` is a mono.
  let lift : K ⟶ (S : HomologicalComplex C c) :=
    { f := l
      comm' := fun i j _ ↦ by
        rw [← cancel_mono (S.arrow.f j)]
        simp [reassoc_of% hl, hl, ← HomologicalComplex.Hom.comm] }
  have e : lift ≫ S.arrow = g := HomologicalComplex.hom_ext _ _ hl
  exact e ▸ factors_comp_arrow lift

end CategoryTheory.Subobject
