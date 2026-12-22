/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift
import scripts.DocRoles

set_option doc.verso true

/-!
# The heart of the canonical t-structure on the derived category

Let $`C` be an abelian category. For the canonical t-structure {name}`DerivedCategory.TStructure.t`
on the derived category $`D(C)`, the heart consists of the objects with cohomology concentrated in
degree $`0`, and the functor $`\operatorname{singleFunctor}(C, 0) \colon C \to D(C)` identifies $`C`
with it ({cite "bbd-1982"}[BBD], 1.3.6, Exemple). Under this identification, the $`t`-cohomology
functors $`H^n_t \colon D(C) \to \operatorname{heart}` of the canonical t-structure
({name (full := CategoryTheory.Triangulated.TStructure.homologyZero)}`TStructure.homologyZero` and
its shifts) become the usual cohomology functors {name}`DerivedCategory.homologyFunctor` at $`C` and
degree $`n`, a functor $`D(C) \to C`.

This is the comparison which lets results about the cohomology functors of an abstract
t-structure (long exact sequences, detection of bounds) specialise to ordinary cohomology of
complexes.

Through {forward}`DerivedCategory.instHeartT`, the results proved for an arbitrary heart $`H` of a
t-structure apply to $`C` itself. For instance,
{name (full := CategoryTheory.Triangulated.TStructure.shortExact_iff_exists_distTriang)}`TStructure.shortExact_iff_exists_distTriang`
says that a short complex $`A \longrightarrow B \longrightarrow D` of $`C` is short exact exactly
when the two maps, after applying $`\operatorname{singleFunctor}(C, 0)`, extend to a distinguished
triangle of $`D(C)`.

The heart class {name (full := CategoryTheory.Triangulated.TStructure.Heart)}`TStructure.Heart`, the
canonical t-structure {name}`DerivedCategory.TStructure.t` and the description of the objects of
$`D(C)` that are both $`\ge 0` and $`\le 0`
({name}`DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE`), on which
{forward (full := DerivedCategory.instHeartT)}`instHeartT` rests, are Joël Riou's, in Mathlib.

## Main definitions and results

* {forward}`DerivedCategory.truncGETruncLTIsoHomologyFunctorCompSingleFunctor`: the composite
  truncation $`\tau_{\ge q} \tau_{<q+1}` is $`H^q` placed in degree $`q`, as a natural isomorphism
  bundling {name}`DerivedCategory.truncGETruncLTIsoSingleFunctor`.
* {forward}`DerivedCategory.instHeartT`: $`C` is a heart of the canonical t-structure, with
  inclusion $`\operatorname{singleFunctor}(C, 0)`.
* {forward}`DerivedCategory.heartEquivalence`: the equivalence
  $`C \simeq \operatorname{FullSubcategory}(\operatorname{heart}(t))`, whose inverse is $`H^0`
  restricted to the heart.
* {forward}`DerivedCategory.homologyFunctorZeroCompHeartEquivalenceFunctorIso`: $`H^0 X`, placed in
  the heart, is the zeroth $`t`-cohomology $`t`'s
  {name}`CategoryTheory.Triangulated.TStructure.homologyZero` applied (obj) to $`X`, naturally in
  $`X`.
* {forward}`DerivedCategory.homologyFunctorCompHeartEquivalenceFunctorIso` and
  {forward}`DerivedCategory.homologyZeroShiftCompHeartEquivalenceInverseIso`: the same in every
  degree $`n`, comparing $`\operatorname{homologyFunctor}(C, n)` with the heart-valued cohomology
  $`t`'s {name}`CategoryTheory.Triangulated.TStructure.homologyZero` shifted by $`n`.

## References

* {cite "bbd-1982"}[Beilinson, Bernstein, Deligne, Gabber, _Faisceaux pervers_], 1.3.6
-/

public section

open CategoryTheory Limits Triangulated DerivedCategory

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open DerivedCategory.TStructure

/-- The composite truncation $`\tau_{\ge q} \tau_{<q+1}` is the cohomology $`H^q` placed in degree
{lean}`q`, naturally: the components are {name}`truncGETruncLTIsoSingleFunctor`. -/
noncomputable def truncGETruncLTIsoHomologyFunctorCompSingleFunctor (q : ℤ) :
    t.truncLT (q + 1) ⋙ t.truncGE q ≅ homologyFunctor C q ⋙ singleFunctor C q :=
  NatIso.ofComponents (fun X ↦ truncGETruncLTIsoSingleFunctor X q)
    fun f ↦ truncGETruncLTIsoSingleFunctor_hom_naturality f q

@[simp]
lemma truncGETruncLTIsoHomologyFunctorCompSingleFunctor_hom_app (q : ℤ) (X : DerivedCategory C) :
    (truncGETruncLTIsoHomologyFunctorCompSingleFunctor q).hom.app X =
      (truncGETruncLTIsoSingleFunctor X q).hom :=
  (rfl)

@[simp]
lemma truncGETruncLTIsoHomologyFunctorCompSingleFunctor_inv_app (q : ℤ) (X : DerivedCategory C) :
    (truncGETruncLTIsoHomologyFunctorCompSingleFunctor q).inv.app X =
      (truncGETruncLTIsoSingleFunctor X q).inv :=
  (rfl)

/-- The abelian category {lean}`C` is a heart of the canonical t-structure on $`D(C)`, with
inclusion {lean}`singleFunctor C 0` ({cite "bbd-1982"}[BBD], 1.3.6, Exemple). -/
noncomputable instance instHeartT : (t : TStructure (DerivedCategory C)).Heart C where
  ι := singleFunctor C 0
  essImage_eq_heart := by
    ext X
    constructor
    · rintro ⟨A, ⟨e⟩⟩
      exact t.heart.prop_of_iso e ((t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩)
    · intro hX
      obtain ⟨_, _⟩ := (t.mem_heart_iff X).1 hX
      obtain ⟨A, ⟨e⟩⟩ := X.exists_iso_singleFunctor_obj_of_isGE_of_isLE 0
      exact ⟨A, ⟨e.symm⟩⟩

@[simp]
lemma ιHeart_eq_singleFunctor : t.ιHeart (H := C) = singleFunctor C 0 := rfl

/-- An object of {lean}`C` placed in degree $`0` lies in the heart of the canonical t-structure.
This is {name}`TStructure.ιHeart_obj_mem` for {name}`instHeartT`, stated with
{lean}`singleFunctor C 0` so that {tactic}`simp` can use it. -/
@[simp]
lemma singleFunctor_obj_mem_heart (A : C) : t.heart ((singleFunctor C 0).obj A) :=
  t.ιHeart_obj_mem (H := C) A

/-- The essential image of {lean}`singleFunctor C 0` is the heart of the canonical t-structure. This
is {name}`TStructure.essImage_ιHeart` for {name}`instHeartT`, stated with {lean}`singleFunctor C 0`
so that {tactic}`simp` can use it after {name}`ιHeart_eq_singleFunctor`. -/
@[simp]
lemma essImage_singleFunctor_zero : (singleFunctor C 0).essImage = t.heart :=
  t.essImage_ιHeart C

/-- The heart of the canonical t-structure on $`D(C)` is equivalent to {lean}`C`
({cite "bbd-1982"}[BBD], 1.3.6, Exemple). The functor places an object in degree $`0` and the
inverse takes $`H^0` of an object of the heart. The unit is the inverse of
{lean}`singleFunctorCompHomologyFunctorIso C 0`, and the counit maps $`H^0(Y)` placed in degree $`0`
to an object $`Y` of the heart by the inverse of {name}`isoSingleFunctorHomology`. -/
@[expose, simps! functor inverse counitIso_hom_app_hom counitIso_inv_app_hom]
noncomputable def heartEquivalence :
    C ≌ (t : TStructure (DerivedCategory C)).heart.FullSubcategory where
  functor := t.heart.lift (singleFunctor C 0) singleFunctor_obj_mem_heart
  inverse := t.heart.ι ⋙ homologyFunctor C 0
  unitIso := (singleFunctorCompHomologyFunctorIso C 0).symm
  counitIso := Iso.symm <| (t.heart.fullyFaithfulι.whiskeringRight _).preimageIso
      (NatIso.ofComponents (F := t.heart.ι)
          (G := t.heart.ι ⋙ homologyFunctor C 0 ⋙ singleFunctor C 0)
        (fun Y ↦
          have := ((t.mem_heart_iff Y.obj).1 Y.property).1
          have := ((t.mem_heart_iff Y.obj).1 Y.property).2
          isoSingleFunctorHomology Y.obj 0)
        fun {Y Y'} f ↦ by
          obtain ⟨_, _⟩ := (t.mem_heart_iff Y.obj).1 Y.property
          obtain ⟨_, _⟩ := (t.mem_heart_iff Y'.obj).1 Y'.property
          exact isoSingleFunctorHomology_hom_naturality f.hom)
  functor_unitIso_comp A := by
    ext
    simp only [Iso.symm_hom, Functor.FullyFaithful.preimageIso_inv,
      Functor.FullyFaithful.whiskeringRight_preimage_app, NatIso.ofComponents_inv_app,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
      ObjectProperty.lift_obj_obj, ObjectProperty.lift_map, ObjectProperty.homMk_hom]
    dsimp only [Functor.comp_obj, ObjectProperty.ι_obj, ObjectProperty.lift_obj_obj]
    rw [Iso.comp_inv_eq, Category.id_comp]
    apply hom_ext_of_isLE
    rw [← cancel_mono ((singleFunctorCompHomologyFunctorIso C 0).hom.app _),
      homologyFunctor_map_isoSingleFunctorHomology_hom]
    simpa using (singleFunctorCompHomologyFunctorIso C 0).hom.naturality
      ((singleFunctorCompHomologyFunctorIso C 0).inv.app A)

@[simp]
lemma heartEquivalence_unitIso_hom_app (A : C) :
    heartEquivalence.unitIso.hom.app A = (singleFunctorCompHomologyFunctorIso C 0).inv.app A :=
  (rfl)

@[simp]
lemma heartEquivalence_unitIso_inv_app (A : C) :
    heartEquivalence.unitIso.inv.app A = (singleFunctorCompHomologyFunctorIso C 0).hom.app A :=
  (rfl)

/-- The functor of {name}`heartEquivalence` is additive; its inverse then is too, by
{name}`Equivalence.inverse_additive`. -/
instance : (heartEquivalence (C := C)).functor.Additive :=
  inferInstanceAs (t.heart.lift (singleFunctor C 0) singleFunctor_obj_mem_heart).Additive

/-- The cohomology $`H^0 X`, placed in the heart, is the zeroth {name}`t`-cohomology of $`X` for the
canonical t-structure, naturally in $`X`. Its underlying components are given by
{forward}`homologyFunctorZeroCompHeartEquivalenceFunctorIso_hom_app_hom` and
{forward}`homologyFunctorZeroCompHeartEquivalenceFunctorIso_inv_app_hom`. -/
noncomputable def homologyFunctorZeroCompHeartEquivalenceFunctorIso :
    homologyFunctor C 0 ⋙ (heartEquivalence (C := C)).functor ≅ t.homologyZero :=
  let e :
      homologyFunctor C 0 ⋙ heartEquivalence.functor ⋙ t.heart.ι ≅ t.homologyZero ⋙ t.heart.ι :=
    (truncGETruncLTIsoHomologyFunctorCompSingleFunctor 0).symm ≪≫
      (t.truncGELEIsoTruncGELT 0 0 (0 + 1) rfl).symm ≪≫ t.homologyZeroCompHeartιIso.symm
  (t.heart.fullyFaithfulι.whiskeringRight _).preimageIso e

@[simp]
lemma homologyFunctorZeroCompHeartEquivalenceFunctorIso_hom_app_hom (X : DerivedCategory C) :
    (homologyFunctorZeroCompHeartEquivalenceFunctorIso.hom.app X).hom =
      (truncGETruncLTIsoSingleFunctor X 0).inv ≫
        (t.truncGELEIsoTruncGELT 0 0 (0 + 1) rfl).inv.app X ≫
          t.homologyZeroCompHeartιIso.inv.app X := by
  simp only [homologyFunctorZeroCompHeartEquivalenceFunctorIso,
    Functor.FullyFaithful.preimageIso_hom,
    Functor.FullyFaithful.whiskeringRight_preimage_app, ObjectProperty.homMk_hom]
  -- The goal is now the component of the composite `e` at `X`. Its first factor has source
  -- `homologyFunctor C 0 ⋙ singleFunctor C 0`, which is `homologyFunctor C 0 ⋙
  -- heartEquivalence.functor ⋙ t.heart.ι` only after unfolding `heartEquivalence`, so
  -- `Iso.trans_hom` cannot match. We rewrite the first factor as a component of the (unexposed)
  -- bundled isomorphism, after which both sides are the same composite by `rfl`.
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_inv_app]
  rfl

@[simp]
lemma homologyFunctorZeroCompHeartEquivalenceFunctorIso_inv_app_hom (X : DerivedCategory C) :
    (homologyFunctorZeroCompHeartEquivalenceFunctorIso.inv.app X).hom =
      t.homologyZeroCompHeartιIso.hom.app X ≫
        (t.truncGELEIsoTruncGELT 0 0 (0 + 1) rfl).hom.app X ≫
          (truncGETruncLTIsoSingleFunctor X 0).hom := by
  simp only [homologyFunctorZeroCompHeartEquivalenceFunctorIso,
    Functor.FullyFaithful.preimageIso_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, ObjectProperty.homMk_hom]
  -- As for `homologyFunctorZeroCompHeartEquivalenceFunctorIso_hom_app_hom`; the inverse of the
  -- composite isomorphism composes its factors with the opposite bracketing.
  rw [← truncGETruncLTIsoHomologyFunctorCompSingleFunctor_hom_app, ← Category.assoc]
  rfl

/-- For the canonical t-structure, the heart-valued {name}`t`-cohomology in degree {lean}`n`
corresponds to the cohomology functor {lean}`homologyFunctor C n` under {name}`heartEquivalence`. -/
noncomputable def homologyFunctorCompHeartEquivalenceFunctorIso (n : ℤ) :
    homologyFunctor C n ⋙ (heartEquivalence (C := C)).functor ≅ t.homologyZero.shift n :=
  Functor.isoWhiskerRight ((homologyFunctor C 0).isoShift n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ homologyFunctorZeroCompHeartEquivalenceFunctorIso ≪≫
    t.homologyZero.isoShift n

@[simp]
lemma homologyFunctorCompHeartEquivalenceFunctorIso_hom_app (n : ℤ) (X : DerivedCategory C) :
    (homologyFunctorCompHeartEquivalenceFunctorIso n).hom.app X =
      heartEquivalence.functor.map (((homologyFunctor C 0).isoShift n).inv.app X) ≫
        homologyFunctorZeroCompHeartEquivalenceFunctorIso.hom.app (X⟦n⟧) ≫
          (t.homologyZero.isoShift n).hom.app X := by
  simp [homologyFunctorCompHeartEquivalenceFunctorIso]

@[simp]
lemma homologyFunctorCompHeartEquivalenceFunctorIso_inv_app (n : ℤ) (X : DerivedCategory C) :
    (homologyFunctorCompHeartEquivalenceFunctorIso n).inv.app X =
      (t.homologyZero.isoShift n).inv.app X ≫
        homologyFunctorZeroCompHeartEquivalenceFunctorIso.inv.app (X⟦n⟧) ≫
          heartEquivalence.functor.map (((homologyFunctor C 0).isoShift n).hom.app X) := by
  simp [homologyFunctorCompHeartEquivalenceFunctorIso]

/-- For the canonical t-structure, $`H^0` of the {name}`t`-cohomology object in degree {lean}`n` is
the cohomology in degree {lean}`n`. -/
noncomputable def homologyZeroShiftCompHeartEquivalenceInverseIso (n : ℤ) :
    t.homologyZero.shift n ⋙ (heartEquivalence (C := C)).inverse ≅ homologyFunctor C n :=
  Iso.compInverseIso (homologyFunctorCompHeartEquivalenceFunctorIso n).symm

@[simp]
lemma homologyZeroShiftCompHeartEquivalenceInverseIso_hom_app (n : ℤ) (X : DerivedCategory C) :
    (homologyZeroShiftCompHeartEquivalenceInverseIso n).hom.app X =
      heartEquivalence.inverse.map ((homologyFunctorCompHeartEquivalenceFunctorIso n).inv.app X) ≫
        heartEquivalence.unitIso.inv.app ((homologyFunctor C n).obj X) := by
  simp only [homologyZeroShiftCompHeartEquivalenceInverseIso, Iso.compInverseIso_hom_app,
    Iso.symm_hom]

@[simp]
lemma homologyZeroShiftCompHeartEquivalenceInverseIso_inv_app (n : ℤ) (X : DerivedCategory C) :
    (homologyZeroShiftCompHeartEquivalenceInverseIso n).inv.app X =
      heartEquivalence.unitIso.hom.app ((homologyFunctor C n).obj X) ≫
        heartEquivalence.inverse.map
          ((homologyFunctorCompHeartEquivalenceFunctorIso n).hom.app X) := by
  simp only [homologyZeroShiftCompHeartEquivalenceInverseIso, Iso.compInverseIso_inv_app,
    Iso.symm_inv]

end DerivedCategory
