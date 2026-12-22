/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Finiteness.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The carrier of a biproduct in {name}`ModuleCat`

For an additive functor $`F` to modules, an element of $`F(\bigoplus f)` is the sum of the images of
its components, so $`F` has finitely generated value on a finite biproduct of objects with finitely
generated values.

A finite biproduct in {name}`ModuleCat` $`A` is the dependent function type $`\forall i,\ P(i)`,
through its biproduct projections (Mathlib's {name}`ModuleCat.biproductIsoPi` records this for index
types in {lean}`Type`). Over a finite index type the external direct sum $`\bigoplus i, P i` is the
same module ({name}`DirectSum.linearEquivFunOnFintype`), so a finite biproduct, indexed by a finite
type in any universe, is also the external direct sum of the carriers of its summands. This file
records that identification, together with the two lemmas that characterise it: its components are
the biproduct projections, and it sends a biproduct inclusion to the corresponding direct-sum
inclusion.

This is the transport along which results about {name}`DirectSum` decompositions of a module — the
Krull-Schmidt theorem among them — can be read as results about biproducts in {name}`ModuleCat`
$`A`.

For a binary biproduct, Mathlib's {name}`ModuleCat.biprodIsoProd` identifies $`M \boxplus N` with
the product module $`M \times N`; this file also records that it reads off the two biproduct
projections and carries the biproduct inclusions to {name}`LinearMap.inl` and {name}`LinearMap.inr`.
A finite biproduct of finitely generated modules over an arbitrary ring is finitely generated
({forward}`ModuleCat.finite_biproduct`), and so is each summand of a finitely generated biproduct
({forward}`ModuleCat.finite_of_finite_biproduct`).

## Main definitions

* {forward}`TauCeti.biproductDirectSumEquiv`: the carrier of a finite biproduct in {name}`ModuleCat`
  $`A` is the external direct sum of the carriers of the summands.

## Main results

* {forward}`CategoryTheory.Functor.sum_map_ι_map_π_apply`: for an additive functor $`F` to modules,
  an element of $`F(\bigoplus f)` is the sum of the images of its components.
* {forward}`CategoryTheory.Functor.finite_obj_biproduct`: such a functor has finitely generated
  value on a finite biproduct of objects with finitely generated values.
* {forward}`CategoryTheory.Functor.map_biproductDesc_map_ι_apply`: for a functor to modules,
  {name}`CategoryTheory.Limits.biproduct.desc` $`g` after the $`j`-th inclusion acts on values as
  $`g(j)`.

* {forward}`TauCeti.component_biproductDirectSumEquiv`: its $`i`-th component is the $`i`-th
  biproduct projection.
* {forward}`TauCeti.biproductDirectSumEquiv_ι`: it carries the $`i`-th biproduct inclusion to the
  $`i`-th direct-sum inclusion.
* {forward}`ModuleCat.biprodIsoProd_hom_apply`: the coordinates of {name}`ModuleCat.biprodIsoProd`
  are the biproduct projections.
* {forward}`ModuleCat.inl_comp_biprodIsoProd_hom`, {forward}`ModuleCat.inr_comp_biprodIsoProd_hom`:
  under {name}`ModuleCat.biprodIsoProd`, the binary biproduct inclusions are {name}`LinearMap.inl`
  and {name}`LinearMap.inr`.
* {forward}`ModuleCat.biprod_lift_comp_biprodIsoProd_hom`,
  {forward}`ModuleCat.biprodIsoProd_hom_comp_ofHom_coprod`: under {name}`ModuleCat.biprodIsoProd`,
  {name}`CategoryTheory.Limits.biprod.lift` $`f` $`g` and {name}`CategoryTheory.Limits.biprod.desc`
  $`f` $`g` are the pair map {name}`LinearMap.prod` and the sum map {name}`LinearMap.coprod` of the
  underlying linear maps ({name}`ModuleCat.Hom.hom`) of $`f` and $`g`.
* {forward}`ModuleCat.finite_biproduct`: a finite biproduct of finitely generated modules is
  finitely generated.
* {forward}`ModuleCat.finite_of_finite_biproduct`: the summands of a finitely generated biproduct
  are finitely generated.

* {forward}`ModuleCat.biprod_inl_fst_apply`, {forward}`ModuleCat.biprod_inr_fst_apply`,
  {forward}`ModuleCat.biprod_inl_snd_apply`, {forward}`ModuleCat.biprod_inr_snd_apply` and
  {forward}`ModuleCat.biprod_inl_fst_add_inr_snd_apply`: the binary biproduct projections and
  inclusions on elements.
-/

public section

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] {R : Type*} [Ring R] (F : C ⥤ ModuleCat R)
  [F.Additive]

/-- For an additive functor to modules, an element of the value on a finite biproduct is the sum
of the images of its components. -/
theorem sum_map_ι_map_π_apply {ι : Type*} [Fintype ι] (f : ι → C) [HasBiproduct f]
    (v : F.obj (⨁ f)) :
    ∑ j, (F.map (biproduct.ι f j)).hom ((F.map (biproduct.π f j)).hom v) = v := by
  have := congrArg (fun φ ↦ (F.map φ).hom v) (biproduct.total (f := f))
  simp only [F.map_sum, F.map_comp, F.map_id, ModuleCat.hom_sum, ModuleCat.hom_comp,
    ModuleCat.hom_id, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at this
  exact this

/-- An additive functor to modules has finitely generated value on a finite biproduct of objects
with finitely generated values. -/
instance finite_obj_biproduct {ι : Type*} [Finite ι] (f : ι → C) [HasBiproduct f]
    [∀ j, Module.Finite R (F.obj (f j))] : Module.Finite R (F.obj (⨁ f)) := by
  have := Fintype.ofFinite ι
  refine Module.Finite.of_surjective
    (∑ j, (F.map (biproduct.ι f j)).hom ∘ₗ LinearMap.proj (R := R) j) fun v ↦ ?_
  refine ⟨fun j ↦ (F.map (biproduct.π f j)).hom v, ?_⟩
  simpa using F.sum_map_ι_map_π_apply f v

end CategoryTheory.Functor

namespace CategoryTheory.Functor

open CategoryTheory.Limits

variable {C : Type*} [Category* C] {R : Type*} [Ring R] (F : C ⥤ ModuleCat R)

/-- For a functor to modules, a morphism out of a biproduct, applied after the {lean}`j`-th
inclusion on values, acts as its {lean}`j`-th component. -/
@[simp]
theorem map_biproductDesc_map_ι_apply [HasZeroMorphisms C] {ι : Type*} {f : ι → C}
    [HasBiproduct f] {Y : C} (g : ∀ j, f j ⟶ Y) (j : ι) (v : F.obj (f j)) :
    (F.map (biproduct.desc g)).hom ((F.map (biproduct.ι f j)).hom v) = (F.map (g j)).hom v := by
  rw [← ModuleCat.comp_apply, ← F.map_comp, biproduct.ι_desc]

end CategoryTheory.Functor

namespace TauCeti

open CategoryTheory CategoryTheory.Limits DirectSum

universe u v

variable {A : Type u} [Ring A] {ι : Type*} [Finite ι] (P : ι → ModuleCat.{v} A)

/-- *The carrier of a finite biproduct in {lean}`ModuleCat A` is the external direct sum of the
carriers of the summands.* -/
noncomputable def biproductDirectSumEquiv :
    (biproduct P : ModuleCat.{v} A) ≃ₗ[A] ⨁ i, (P i : Type v) := by
  -- An element is sent to the family of its biproduct projections, and a family is reassembled
  -- as the sum of the biproduct inclusions of its members.
  letI := Fintype.ofFinite ι
  refine (LinearEquiv.ofLinearMap (LinearMap.pi fun i ↦ (biproduct.π P i).hom)
      (∑ i, (biproduct.ι P i).hom ∘ₗ LinearMap.proj i) ?_ ?_ :
        (biproduct P : ModuleCat.{v} A) ≃ₗ[A] ∀ i, (P i : Type v)).trans
    (DirectSum.linearEquivFunOnFintype A ι fun i ↦ (P i : Type v)).symm
  · refine LinearMap.ext fun x ↦ funext fun j ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      simp [← ModuleCat.comp_apply, biproduct.ι_π_ne _ hij]) (by simp)]
    simp [← ModuleCat.comp_apply]
  · exact LinearMap.ext fun x ↦ by simpa using (𝟭 (ModuleCat.{v} A)).sum_map_ι_map_π_apply P x

/-- The {lean}`i`-th component of {name}`TauCeti.biproductDirectSumEquiv` is the {lean}`i`-th
biproduct projection. -/
@[simp]
theorem component_biproductDirectSumEquiv (x : (biproduct P : ModuleCat.{v} A)) (i : ι) :
    DirectSum.component A ι (fun i ↦ (P i : Type v)) i (biproductDirectSumEquiv P x) =
      (biproduct.π P i).hom x := by
  -- Applying `DirectSum.linearEquivFunOnFintype` undoes the last step of the construction, which
  -- leaves the family of biproduct projections of `x`.
  let _ := Fintype.ofFinite ι
  have hfun : DirectSum.linearEquivFunOnFintype A ι (fun j ↦ (P j : Type v))
      (biproductDirectSumEquiv P x) = fun j ↦ (biproduct.π P j).hom x := by
    rw [biproductDirectSumEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
      LinearEquiv.coe_ofLinearMap]
    exact funext fun j ↦ LinearMap.pi_apply _ x j
  rw [← DirectSum.apply_eq_component, ← congr_fun hfun i, DirectSum.linearEquivFunOnFintype_apply]

/-- {name}`TauCeti.biproductDirectSumEquiv` carries the {lean}`i`-th biproduct inclusion to the
{lean}`i`-th direct-sum inclusion. -/
@[simp]
theorem biproductDirectSumEquiv_ι [DecidableEq ι] (i : ι) (y : (P i : Type v)) :
    biproductDirectSumEquiv P ((biproduct.ι P i).hom y) =
      DirectSum.lof A ι (fun i ↦ (P i : Type v)) i y := by
  -- Both sides are determined by their components, which `biproduct.ι_π` computes.
  refine DirectSum.ext_component A fun j ↦ ?_
  rw [component_biproductDirectSumEquiv, DirectSum.component.of, ← ModuleCat.comp_apply,
    biproduct.ι_π]
  rcases eq_or_ne i j with h | h
  · subst h
    simp
  · simp [h]

end TauCeti

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R] (M N : ModuleCat.{v} R)

/-- The identification of the biproduct with the product module has the two biproduct
projections as its coordinates. -/
@[simp]
theorem biprodIsoProd_hom_apply (x : ↑(M ⊞ N)) :
    (biprodIsoProd M N).hom x = ((biprod.fst : M ⊞ N ⟶ M) x, (biprod.snd : M ⊞ N ⟶ N) x) := by
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso (biprodIsoProd M N).inv).2 x
  ext <;> simp [← ConcreteCategory.comp_apply]

/-- The first biproduct inclusion followed by the identification of the biproduct with the product
module is the first inclusion {name}`LinearMap.inl` into the product. -/
@[reassoc (attr := simp)]
theorem inl_comp_biprodIsoProd_hom :
    biprod.inl ≫ (biprodIsoProd M N).hom = ofHom (LinearMap.inl R M N) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

/-- The second biproduct inclusion followed by the identification of the biproduct with the
product module is the second inclusion {name}`LinearMap.inr` into the product. -/
@[reassoc (attr := simp)]
theorem inr_comp_biprodIsoProd_hom :
    biprod.inr ≫ (biprodIsoProd M N).hom = ofHom (LinearMap.inr R M N) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

variable {M N} in
/-- The map {lean}`biprod.lift f g` into a biproduct, followed by the identification of the
biproduct with the product module, is the pair map {lean}`f.hom.prod g.hom`. -/
theorem biprod_lift_comp_biprodIsoProd_hom {X : ModuleCat.{v} R} (f : X ⟶ M) (g : X ⟶ N) :
    biprod.lift f g ≫ (biprodIsoProd M N).hom = ofHom (f.hom.prod g.hom) := by
  rw [← Iso.eq_comp_inv]
  apply biprod.hom_ext <;> ext x <;> simp

variable {M N} in
/-- The identification of the biproduct with the product module, followed by the sum map
{lean}`f.hom.coprod g.hom`, is the map {lean}`biprod.desc f g` out of the biproduct. -/
theorem biprodIsoProd_hom_comp_ofHom_coprod {Z : ModuleCat.{v} R} (f : M ⟶ Z) (g : N ⟶ Z) :
    (biprodIsoProd M N).hom ≫ ofHom (f.hom.coprod g.hom) = biprod.desc f g := by
  apply biprod.hom_ext' <;> ext x <;> simp

variable {M N}

@[simp]
theorem biprod_inl_fst_apply (x : M) :
    (biprod.fst : M ⊞ N ⟶ M) ((biprod.inl : M ⟶ M ⊞ N) x) = x := by
  rw [← ConcreteCategory.comp_apply, biprod.inl_fst, id_apply]

@[simp]
theorem biprod_inr_fst_apply (y : N) :
    (biprod.fst : M ⊞ N ⟶ M) ((biprod.inr : N ⟶ M ⊞ N) y) = 0 := by
  simp [← ConcreteCategory.comp_apply]

@[simp]
theorem biprod_inl_snd_apply (x : M) :
    (biprod.snd : M ⊞ N ⟶ N) ((biprod.inl : M ⟶ M ⊞ N) x) = 0 := by
  simp [← ConcreteCategory.comp_apply]

@[simp]
theorem biprod_inr_snd_apply (y : N) :
    (biprod.snd : M ⊞ N ⟶ N) ((biprod.inr : N ⟶ M ⊞ N) y) = y := by
  rw [← ConcreteCategory.comp_apply, biprod.inr_snd, id_apply]

/-- An element of a binary biproduct is the sum of the inclusions of its two components. -/
theorem biprod_inl_fst_add_inr_snd_apply (x : ↑(M ⊞ N)) :
    (biprod.inl : M ⟶ M ⊞ N) ((biprod.fst : M ⊞ N ⟶ M) x) +
      (biprod.inr : N ⟶ M ⊞ N) ((biprod.snd : M ⊞ N ⟶ N) x) = x := by
  simpa only [hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply, id_apply] using
    ConcreteCategory.congr_hom (biprod.total (X := M) (Y := N)) x

/-- A finite biproduct of finitely generated modules in {lean}`ModuleCat R` is finitely generated.
-/
theorem finite_biproduct {ι : Type*} [Finite ι] (V : ι → ModuleCat.{v} R)
    [∀ i, Module.Finite R (V i)] :
    Module.Finite R (⨁ V : ModuleCat.{v} R) :=
  have (i : ι) : Module.Finite R ((𝟭 (ModuleCat.{v} R)).obj (V i)) :=
    inferInstanceAs (Module.Finite R (V i))
  (𝟭 (ModuleCat.{v} R)).finite_obj_biproduct V

/-- A summand of a finitely generated biproduct in {lean}`ModuleCat R` is finitely generated: it is
the image of the projection onto it. -/
theorem finite_of_finite_biproduct {ι : Type*} (V : ι → ModuleCat.{v} R) [HasBiproduct V]
    [Module.Finite R (⨁ V : ModuleCat.{v} R)] (i : ι) : Module.Finite R (V i) :=
  Module.Finite.of_surjective (biproduct.π V i).hom fun x ↦
    ⟨(biproduct.ι V i).hom x, by rw [← ConcreteCategory.comp_apply, biproduct.ι_π_self, id_apply]⟩

/-- The {lean}`j`-th biproduct injection, followed by the comparison {lean}`biproductIsoPi f` with
the product module, is the inclusion {name}`LinearMap.single` of the {lean}`j`-th coordinate. -/
@[simp]
theorem ι_biproductIsoPi_hom {J : Type} [Finite J] [DecidableEq J] (f : J → ModuleCat.{v} R)
    (j : J) :
    biproduct.ι f j ≫ (biproductIsoPi f).hom = ofHom (LinearMap.single R (fun j ↦ f j) j) := by
  rw [← Iso.eq_comp_inv]
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, biproductIsoPi_inv_comp_π]
  by_cases h : i = j
  · subst i
    rw [biproduct.ι_π_self, ← ofHom_comp, LinearMap.proj_comp_single_same]
    rfl
  · rw [biproduct.ι_π_ne _ (Ne.symm h), ← ofHom_comp, LinearMap.proj_comp_single_ne _ _ _ _ h]
    rfl

end ModuleCat
