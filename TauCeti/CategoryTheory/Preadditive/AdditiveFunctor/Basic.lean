/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Preadditive.Mono

import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Closure properties and linear structures of additive functors

This file collects closure properties of additive functors inside functor categories, and the
linear structure on additive functors out of a linear category.

A biproduct $`\bigoplus P` of functors $`P(j) : C \to D` into a preadditive category acts on a
morphism $`a` as the sum over $`j` of the projection to $`P(j)`, the action of $`P(j)` on $`a`, and
the inclusion of $`P(j)` ({forward}`CategoryTheory.biproduct_functor_map_eq_sum`). So a finite
biproduct, and hence a finite coproduct, of additive functors is additive. A quotient of an additive
functor from $`C` to {name}`AddCommGrpCat` is additive, since every element of its values lifts to
the additive functor.

Kernels, cokernels and (co)limits in a functor category are computed pointwise, so a (co)limit
of additive functors is again additive. Hence the additive functors $`D \to A` into a preadditive
category $`A` contain zero and are closed under kernels, cokernels, and all limits and colimits
that exist in $`A`. They are also closed under every finite product that exists in $`D \to A`, since
such a product is a biproduct and the additive evaluation functors preserve it.
In particular, additive functors have filtered colimits when the target does.

Colimits of a shape $`J` are exact in $`D \to^{+} A` when they are exact in a target $`A` with
finite limits. For the ordinary functor category $`D \to A` this is Mathlib's instance in
{module}`Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory`, which is the pointwise
step. The inclusion $`(D \to^{+} A) \to (D \to A)` of the additive full subcategory is fully
faithful and preserves finite limits and colimits of shape $`J`, so Mathlib's
{name}`CategoryTheory.HasExactColimitsOfShape.domain_of_functor` transfers the result through it.
For filtered shapes this gives AB5 for $`D \to^{+} A` when $`A` satisfies AB5.

When $`D` is linear over a ring $`R`, so is the category $`D \to^{+} A` of additive functors into
any preadditive $`A`, with $`r \in R` acting on $`\varphi : F \longrightarrow G` by
$`\varphi \gg G(r \cdot 𝟙)` (\[Mitchell, §11\]). This structure is a definition, not an instance: at
$`R = \mathbb{Z}` it agrees with the canonical action of the abelian groups $`F \longrightarrow G`
only propositionally, and when $`A` is $`R`-linear the action through the target is different.

## Main definitions

* {forward}`CategoryTheory.Equivalence.additiveCongrLeft`: precomposition with the inverse of an
  additive equivalence induces an equivalence of additive functor categories.
* {forward}`CategoryTheory.AdditiveFunctor.smulEnd` $`(R, r, G) : G \longrightarrow G`: the action
  of $`r \in R` on an additive functor $`G` out of an $`R`-linear category.
* {forward}`CategoryTheory.AdditiveFunctor.sourceToCatCenter` $`R`, a ring homomorphism from $`R` to
  {name}`CategoryTheory.CatCenter` of $`D \to^{+} A`: this action as a ring homomorphism into the
  center.
* {forward}`CategoryTheory.AdditiveFunctor.sourceLinear` $`R`, a {name}`CategoryTheory.Linear` $`R`
  structure on $`D \to^{+} A`: the $`R`-linear structure induced by an $`R`-linear source, for a
  ring $`R`.

## Main results

* {forward}`CategoryTheory.biproduct_functor_map_eq_sum`: the action of a biproduct of functors on
  morphisms.
* {forward}`CategoryTheory.Functor.additive_biproduct`,
  {forward}`CategoryTheory.Functor.additive_sigma`: finite biproducts and finite coproducts of
  additive functors are additive.
* {forward}`CategoryTheory.Functor.additive_of_epi_app` and
  {forward}`CategoryTheory.Functor.additive_of_mono`: quotients of additive functors by pointwise
  epimorphisms, and subfunctors of additive functors, are additive;
  {forward}`CategoryTheory.Functor.additive_of_epi` is the case of an epimorphism of functors to
  abelian groups.
* {forward}`CategoryTheory.AdditiveFunctor.simple_obj_iff`: simplicity can be checked in the ambient
  functor category.
* {forward}`TauCeti.additiveFunctor_isClosedUnderLimitsOfShape`,
  {forward}`TauCeti.additiveFunctor_isClosedUnderColimitsOfShape`: additive functors are closed
  under the limits and colimits of the target, together with instances for zero, kernels, cokernels
  and all existing finite products.
* {forward}`CategoryTheory.AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd`: in
  {forward}`CategoryTheory.AdditiveFunctor.sourceLinear` $`R`, the scalar $`r` acts on
  $`\varphi : F \longrightarrow G` as $`\varphi \gg \operatorname{smulEnd}(R, r, G)`.
* {forward}`CategoryTheory.AdditiveFunctor.sourceLinear_smul_int`,
  {forward}`CategoryTheory.AdditiveFunctor.smulEnd_int`,
  {forward}`CategoryTheory.AdditiveFunctor.smulEnd_nat`: at $`\mathbb{Z}` and $`\mathbb{N}` the
  source action is the canonical multiple.

## References

* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), 1–161, §11.
-/

public section

universe v w w'

open CategoryTheory Limits ZeroObject

namespace CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [Preadditive D]

/-- A biproduct $`\bigoplus P` of functors acts on a morphism {lean}`a` as the sum, over the
summands, of the projection, the action of the summand on {lean}`a`, and the inclusion. -/
theorem biproduct_functor_map_eq_sum {J : Type*} [Fintype J] (P : J → C ⥤ D) [HasBiproduct P]
    {Z W : C} (a : Z ⟶ W) :
    (⨁ P).map a = ∑ j, (biproduct.π P j).app Z ≫ (P j).map a ≫ (biproduct.ι P j).app W := by
  calc (⨁ P).map a = (𝟙 (⨁ P) : ⨁ P ⟶ ⨁ P).app Z ≫ (⨁ P).map a := by simp
    _ = _ := by
      rw [← biproduct.total, NatTrans.app_sum, Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [NatTrans.comp_app, Category.assoc, (biproduct.ι P j).naturality]

namespace Functor

variable [Preadditive C]

/-- A finite biproduct of additive functors is additive. -/
instance additive_biproduct {J : Type*} [Finite J] (P : J → C ⥤ D) [HasBiproduct P]
    [∀ j, (P j).Additive] : (⨁ P).Additive where
  map_add {Z W a b} := by
    have := Fintype.ofFinite J
    simp only [biproduct_functor_map_eq_sum, Functor.map_add, Preadditive.add_comp,
      Preadditive.comp_add, Finset.sum_add_distrib]

/-- A finite coproduct of additive functors is additive. -/
instance additive_sigma {J : Type*} [Finite J] (P : J → C ⥤ D) [HasCoproduct P]
    [∀ j, (P j).Additive] : (∐ P).Additive :=
  have := Fintype.ofFinite J
  have := HasBiproduct.of_hasCoproduct P
  additive_of_iso (biproduct.isoCoproduct P)

/-- A subfunctor of an additive functor is additive. -/
theorem additive_of_mono {F G : C ⥤ D} [G.Additive]
    (i : F ⟶ G) [∀ Y, Mono (i.app Y)] : F.Additive where
  map_add {X Y f g} := by
    apply (cancel_mono (i.app Y)).mp
    simp only [Preadditive.add_comp, i.naturality, Functor.map_add, Preadditive.comp_add]

/-- A quotient of an additive functor by a pointwise epimorphism is additive. -/
theorem additive_of_epi_app {F G : C ⥤ D} [F.Additive]
    (q : F ⟶ G) [∀ X, Epi (q.app X)] : G.Additive where
  map_add {X Y f g} := by
    apply (cancel_epi (q.app X)).mp
    simp only [Preadditive.comp_add, ← q.naturality, Functor.map_add, Preadditive.add_comp]

/-- A quotient of an additive functor {lean}`C ⥤ AddCommGrpCat` by an epimorphism of functors is
additive: an epimorphism of functors to abelian groups is a pointwise epimorphism. -/
theorem additive_of_epi {F G : C ⥤ AddCommGrpCat.{v}} [F.Additive] (q : F ⟶ G) [Epi q] :
    G.Additive :=
  additive_of_epi_app q

end Functor

end CategoryTheory

namespace TauCeti

section Closure

variable {D : Type*} [Category* D] [Preadditive D] {A : Type*} [Category* A] [Preadditive A]

/-- A limit of additive functors is additive when evaluation at each object of {lean}`D` preserves
limits of shape {lean}`J`: then $`F(f + g)` is detected by its composites with the projections
of the pointwise limit. -/
theorem additiveFunctor_isClosedUnderLimitsOfShape_of_preserves (J : Type*) [Category* J]
    [∀ Y : D, PreservesLimitsOfShape J ((evaluation D A).obj Y)] :
    (additiveFunctor D A).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro F ⟨h⟩
    refine ⟨fun {X Y f g} ↦ ?_⟩
    refine (isLimitOfPreserves ((evaluation D A).obj Y) h.isLimit).hom_ext fun j ↦ ?_
    have : (h.diag.obj j).Additive := h.prop_diag_obj j
    have hn (u : X ⟶ Y) : F.map u ≫ (h.π.app j).app Y = (h.π.app j).app X ≫ (h.diag.obj j).map u :=
      (h.π.app j).naturality u
    simp only [Functor.mapCone_π_app, evaluation_obj_map, Preadditive.add_comp, hn,
      Functor.map_add, Preadditive.comp_add]

/-- A limit of additive functors is additive: limits in {lean}`D ⥤ A` are computed pointwise. -/
instance additiveFunctor_isClosedUnderLimitsOfShape (J : Type*) [Category* J]
    [HasLimitsOfShape J A] : (additiveFunctor D A).IsClosedUnderLimitsOfShape J :=
  additiveFunctor_isClosedUnderLimitsOfShape_of_preserves J

/-- A colimit of additive functors is additive: colimits in {lean}`D ⥤ A` are computed pointwise, so
$`F(f + g)` is detected by its composites with the injections of the pointwise colimit. -/
instance additiveFunctor_isClosedUnderColimitsOfShape (J : Type*) [Category* J]
    [HasColimitsOfShape J A] : (additiveFunctor D A).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro F ⟨h⟩
    refine ⟨fun {X Y f g} ↦ ?_⟩
    refine (isColimitOfPreserves ((evaluation D A).obj X) h.isColimit).hom_ext fun j ↦ ?_
    have : (h.diag.obj j).Additive := h.prop_diag_obj j
    have hn (u : X ⟶ Y) : (h.ι.app j).app X ≫ F.map u = (h.diag.obj j).map u ≫ (h.ι.app j).app Y :=
      ((h.ι.app j).naturality u).symm
    simp only [Functor.mapCocone_ι_app, evaluation_obj_map, Preadditive.comp_add, hn,
      Functor.map_add, Preadditive.add_comp]

/-- Finite limits of additive functors are additive when the target has finite limits. -/
instance [HasFiniteLimits A] : (additiveFunctor D A).IsClosedUnderFiniteLimits where

/-- Finite colimits of additive functors are additive when the target has finite colimits. -/
instance [HasFiniteColimits A] : (additiveFunctor D A).IsClosedUnderFiniteColimits where

/-- Additive functors have colimits of every size supported by the target category. -/
instance [HasColimitsOfSize.{w, w'} A] : HasColimitsOfSize.{w, w'} (D ⥤+ A) where
  has_colimits_of_shape _ _ := inferInstance

/-- Additive functors have filtered colimits of every size supported by the target category. -/
instance [HasFilteredColimitsOfSize.{w, w'} A] : HasFilteredColimitsOfSize.{w, w'} (D ⥤+ A) where
  HasColimitsOfShape _ _ _ := inferInstance

/-- Colimits of shape {lean}`J` of additive functors are exact if they are exact in a target with
finite limits. Mathlib's instance for the functor category {lean}`D ⥤ A`
({module}`Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory`) gives exactness
pointwise, and {name}`HasExactColimitsOfShape.domain_of_functor` transfers it through the inclusion
of the full subcategory of additive functors, which preserves finite limits and colimits of shape
{lean}`J`. -/
instance hasExactColimitsOfShape_additiveFunctor (J : Type*) [Category* J] [HasFiniteLimits A]
    [HasColimitsOfShape J A] [HasExactColimitsOfShape J A] :
    HasExactColimitsOfShape J (D ⥤+ A) :=
  HasExactColimitsOfShape.domain_of_functor J (additiveFunctor D A).ι

/-- Filtered colimits of additive functors are exact if they are exact in a target with finite
limits: apply {name}`hasExactColimitsOfShape_additiveFunctor` to each filtered shape. -/
noncomputable instance [HasFiniteLimits A] [HasFilteredColimitsOfSize.{w, w'} A]
    [AB5OfSize.{w, w'} A] : AB5OfSize.{w, w'} (D ⥤+ A) where
  ofShape J _ _ := hasExactColimitsOfShape_additiveFunctor J

/-- The zero functor is additive. -/
instance [HasZeroObject A] : (additiveFunctor D A).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, (inferInstance : (0 : D ⥤ A).Additive)⟩

/-- A kernel of a morphism of additive functors is additive. -/
instance [HasEqualizers A] : (additiveFunctor D A).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact (additiveFunctor D A).prop_of_isLimit hk (by rintro (_ | _) <;> assumption)

/-- A cokernel of a morphism of additive functors is additive. -/
instance [HasCoequalizers A] : (additiveFunctor D A).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact (additiveFunctor D A).prop_of_isColimit hk (by rintro (_ | _) <;> assumption)

/-- A finite product of additive functors is additive, whenever it exists in {lean}`D ⥤ A`. A finite
product in the preadditive category {lean}`D ⥤ A` is a biproduct, so the additive evaluation
functors preserve it, even when {lean}`A` lacks other finite products. -/
instance : (additiveFunctor D A).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape _ _ := additiveFunctor_isClosedUnderLimitsOfShape_of_preserves _

end Closure

end TauCeti

namespace CategoryTheory.AdditiveFunctor

section Simple

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasEqualizers D]

/-- The inclusion of additive functors into all functors preserves monomorphisms, because it
preserves kernels. -/
instance preservesMonomorphisms_forget : (forget C D).PreservesMonomorphisms :=
  have := (additiveFunctor C D).preservesKernels_ι
  Functor.preservesMonomorphisms_of_preservesKernels _

/-- Simplicity of an additive functor is equivalent to simplicity in the ambient functor category.
Every subfunctor of an additive functor is additive. -/
theorem simple_obj_iff (F : C ⥤+ D) : Simple F.obj ↔ Simple F := by
  constructor
  · intro hF
    have : Simple ((forget C D).obj F) := by simpa only [forget_obj] using hF
    exact (forget C D).simple_of_simple_obj F
  · intro hF
    refine ⟨fun {G} i _ ↦ ?_⟩
    have (Y : C) : Mono (i.app Y) := NatTrans.mono_app_of_hasEqualizers i Y
    let G' : C ⥤+ D := ⟨G, (additiveFunctor_iff G).mpr (Functor.additive_of_mono i)⟩
    let j : G' ⟶ F := ObjectProperty.homMk i
    have hmap : (forget C D).map j = i := by
      simp only [forget_map, j, ObjectProperty.homMk_hom]
    have : Mono j :=
      (forget C D).mono_of_mono_map (f := j) (by simpa only [hmap] using (inferInstance : Mono i))
    rw [← hmap, isIso_iff_of_reflects_iso j (forget C D), ne_eq, Functor.map_eq_zero_iff]
    exact Simple.mono_isIso_iff_nonzero j

end Simple

variable {D : Type*} [Category* D] [Preadditive D] {A : Type*} [Category* A] [Preadditive A]

section Semiring

variable (R : Type*) [Semiring R] [Linear R D]

/-- The action of $`r \in R` on an additive functor {lean}`G` out of an {lean}`R`-linear category:
the endomorphism of {lean}`G` whose component at $`X` is $`G(r \cdot 𝟙 X)`. -/
def smulEnd (r : R) (G : D ⥤+ A) : G ⟶ G :=
  ObjectProperty.homMk
    { app X := G.obj.map (r • 𝟙 X)
      naturality X Y f := by rw [← G.obj.map_comp, ← G.obj.map_comp, Linear.smul_comp,
        Linear.comp_smul, Category.id_comp, Category.comp_id] }

/-- The component of {lean}`smulEnd R r G` at {lean}`X` is $`G(r \cdot 𝟙 X)`. -/
@[simp]
theorem smulEnd_hom_app (r : R) (G : D ⥤+ A) (X : D) :
    (smulEnd R r G).hom.app X = G.obj.map (r • 𝟙 X) := by
  simp [smulEnd]

/-- The action of $`r \in R` commutes with every morphism of additive functors. -/
@[reassoc]
theorem comp_smulEnd (r : R) {F G : D ⥤+ A} (φ : F ⟶ G) :
    φ ≫ smulEnd R r G = smulEnd R r F ≫ φ := by
  ext X : 3
  exact (φ.hom.naturality _).symm

/-- The unit of {lean}`R` acts as the identity. -/
@[simp]
theorem smulEnd_one (G : D ⥤+ A) : smulEnd R 1 G = 𝟙 G := by
  ext X : 3
  simp

/-- The action of $`r \cdot s` is the action of {lean}`s` followed by the action of {lean}`r`. -/
theorem smulEnd_mul (r s : R) (G : D ⥤+ A) :
    smulEnd R (r * s) G = smulEnd R s G ≫ smulEnd R r G := by
  ext X : 3
  simp [← Functor.map_comp, mul_smul]

/-- The action is additive in the scalar. -/
theorem smulEnd_add (r s : R) (G : D ⥤+ A) :
    smulEnd R (r + s) G = smulEnd R r G + smulEnd R s G := by
  have h := (AdditiveFunctor.forget D A).map_add (f := smulEnd R r G) (g := smulEnd R s G)
  simp only [AdditiveFunctor.forget_map] at h
  ext X : 3
  simp [h, add_smul, Functor.map_add]

/-- The zero scalar acts as zero. -/
@[simp]
theorem smulEnd_zero (G : D ⥤+ A) : smulEnd R 0 G = 0 := by
  ext X : 3
  simp

/-- The action of an {lean}`R`-linear source on additive functors, as a ring homomorphism into the
center of {lean}`D ⥤+ A`: the central element attached to $`r` has component {name}`smulEnd` applied
to $`R`, $`r` and $`G` at $`G`. -/
def sourceToCatCenter : R →+* CatCenter (D ⥤+ A) where
  toFun r := .of { app G := smulEnd R r G, naturality _ _ φ := comp_smulEnd R r φ }
  map_one' := CatCenter.ext _ _ fun G ↦ smulEnd_one R G
  map_mul' r s := CatCenter.ext _ _ fun G ↦ smulEnd_mul R r s G
  map_zero' := CatCenter.ext _ _ fun G ↦ smulEnd_zero R G
  map_add' r s := CatCenter.ext _ _ fun G ↦ smulEnd_add R r s G

/-- The component of {name}`sourceToCatCenter` applied to {lean}`R` and {lean}`r` at {lean}`G` is
{lean}`smulEnd R r G`. -/
@[simp]
theorem sourceToCatCenter_app (r : R) (G : D ⥤+ A) :
    (sourceToCatCenter R r).app G = smulEnd R r G := by
  unfold sourceToCatCenter
  rfl

end Semiring

section Ring

variable (R : Type*) [Ring R] [Linear R D]

/-- The {lean}`R`-linear structure on {lean}`D ⥤+ A` coming from the {lean}`R`-linear source
{lean}`D`: $`r \in R` acts on $`\varphi : F \longrightarrow G` by
$`\varphi \gg \operatorname{smulEnd}(R, r, G)`, with components $`\varphi_X \gg G(r \cdot 𝟙 X)`
(\[Mitchell, §11\]). It is {name}`Linear.ofRingMorphism` applied to
$`\operatorname{sourceToCatCenter}(R)`.

It is a definition, not an instance, because {lean}`D ⥤+ A` may already carry other linear
structures. When {lean}`A` is {lean}`R`-linear, Mathlib's
{name (scope := "Mathlib.CategoryTheory.Linear.FunctorCategory")}`CategoryTheory.functorCategoryLinear`
and {name}`Linear.fullSubcategory` give the pointwise action through the target, which is a
different action on functors that are additive but not {lean}`R`-linear. At $`R = \mathbb{Z}`,
Mathlib's
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`preadditiveIntLinear` gives the
canonical action of the abelian groups $`F \longrightarrow G`; it agrees with this one only
propositionally ({forward}`sourceLinear_smul_int`), not definitionally. So activating
{forward}`CategoryTheory.AdditiveFunctor.sourceLinear` applied to {lean}`ℤ` as a local instance
creates a non-definitional diamond; for other rings a local instance is safe as long as {lean}`A` is
not {lean}`R`-linear. For {lean}`D ⥤+ AddCommGrpCat` the scoped instance of the module-category
development provides this structure. -/
@[instance_reducible]
def sourceLinear : Linear R (D ⥤+ A) :=
  Linear.ofRingMorphism (sourceToCatCenter R)

section

attribute [local instance] sourceLinear

/-- In {forward}`CategoryTheory.AdditiveFunctor.sourceLinear` $`R`, the scalar {lean}`r` acts on
$`\varphi : F \longrightarrow G` by composing with the action {lean}`smulEnd R r G` on the target.
-/
theorem sourceLinear_smul_eq_comp_smulEnd (r : R) {F G : D ⥤+ A} (φ : F ⟶ G) :
    r • φ = φ ≫ smulEnd R r G := by
  rw [← sourceToCatCenter_app]
  exact Linear.smulOfRingMorphism_smul_eq' (sourceToCatCenter R) r φ

/-- In {forward}`CategoryTheory.AdditiveFunctor.sourceLinear` $`R`, the components of
$`r \cdot \varphi` are $`\varphi_X \gg G(r \cdot 𝟙 X)`.
-/
@[simp]
theorem sourceLinear_smul_hom_app (r : R) {F G : D ⥤+ A} (φ : F ⟶ G) (X : D) :
    (r • φ).hom.app X = φ.hom.app X ≫ G.obj.map (r • 𝟙 X) := by
  simp [sourceLinear_smul_eq_comp_smulEnd]

end

end Ring

/-! ### Comparison with the canonical actions of $`\mathbb{N}` and $`\mathbb{Z}`

Every preadditive category is $`\mathbb{N}`- and $`\mathbb{Z}`-linear through
{name (full := CategoryTheory.Linear.preadditiveNatLinear)}`preadditiveNatLinear` and
{name (full := CategoryTheory.Linear.preadditiveIntLinear)}`preadditiveIntLinear`, so
{forward}`smulEnd` makes sense at $`R = \mathbb{N}` and $`R = \mathbb{Z}`, and
{forward}`sourceLinear` at $`R = \mathbb{Z}` (it needs a ring, so there is no source structure at
$`\mathbb{N}`). They agree there with the canonical multiples in the abelian groups of morphisms,
but only propositionally. -/

/-- At $`\mathbb{N}`, the action of {lean}`n` is the canonical multiple $`n \cdot 𝟙 G`. -/
theorem smulEnd_nat [Linear ℕ D] (n : ℕ) (G : D ⥤+ A) : smulEnd ℕ n G = n • 𝟙 G := by
  induction n with
  | zero => simp
  | succ n ih => rw [smulEnd_add, smulEnd_one, ih, succ_nsmul]

/-- At $`\mathbb{Z}`, the action of {lean}`n` is the canonical multiple $`n \cdot 𝟙 G`: there is
only one ring homomorphism from $`\mathbb{Z}` to the center, so {name}`sourceToCatCenter` applied to
{lean}`ℤ` is {lean}`Linear.toCatCenter ℤ`. -/
theorem smulEnd_int [Linear ℤ D] (n : ℤ) (G : D ⥤+ A) : smulEnd ℤ n G = n • 𝟙 G := by
  have h : (sourceToCatCenter ℤ n).app G = (Linear.toCatCenter ℤ (D ⥤+ A) n).app G := by
    rw [RingHom.ext_int (sourceToCatCenter ℤ) (Linear.toCatCenter ℤ (D ⥤+ A))]
  rw [sourceToCatCenter_app] at h
  exact h

/-- At $`\mathbb{Z}`, the scalar multiplication of
{forward}`CategoryTheory.AdditiveFunctor.sourceLinear` applied to {lean}`ℤ` is the canonical
$`\mathbb{Z}`-multiple in the abelian group $`F \longrightarrow G`. The two agree propositionally
but not definitionally. -/
theorem sourceLinear_smul_int [Linear ℤ D] (n : ℤ) {F G : D ⥤+ A} (φ : F ⟶ G) :
    ((sourceLinear ℤ).homModule F G).smul n φ = n • φ :=
  int_smul_eq_zsmul ((sourceLinear ℤ).homModule F G) n φ

end CategoryTheory.AdditiveFunctor

namespace CategoryTheory.Equivalence

variable {C : Type*} [Category* C] [Preadditive C] {D : Type*} [Category* D] [Preadditive D]
  {E : Type*} [Category* E] [Preadditive E] (e : C ≌ D) [e.functor.Additive]

/-- Precomposition with an additive equivalence {lean}`e : C ≌ D` induces an equivalence of additive
functor categories: a functor $`F` out of {lean}`C` goes to the composite of {lean}`e.inverse`
followed by $`F`. -/
@[expose] def additiveCongrLeft : (C ⥤+ E) ≌ (D ⥤+ E) :=
  letI : (additiveFunctor D E).IsClosedUnderIsomorphisms :=
    ⟨fun i h ↦ by
      have := (additiveFunctor_iff _).1 h
      exact Functor.additive_of_iso i⟩
  (e.congrLeft (E := E)).congrFullSubcategory <| by
    ext F
    refine ⟨fun (_ : (e.inverse ⋙ F).Additive) ↦ ?_, fun (_ : F.Additive) ↦ ?_⟩
    · exact Functor.additive_of_iso (e.funInvIdAssoc F)
    · exact (inferInstance : (e.inverse ⋙ F).Additive)

/-- The functor of {lean}`e.additiveCongrLeft (E := E)` precomposes an additive functor out of
{lean}`C` with {lean}`e.inverse`. -/
@[simp]
theorem additiveCongrLeft_functor_obj_obj (F : C ⥤+ E) :
    (e.additiveCongrLeft.functor.obj F).obj = e.inverse ⋙ F.obj :=
  rfl

/-- The functor of {lean}`e.additiveCongrLeft (E := E)` whiskers a natural transformation out of
{lean}`C` by {lean}`e.inverse`. -/
@[simp]
theorem additiveCongrLeft_functor_map_hom {F G : C ⥤+ E} (φ : F ⟶ G) :
    (e.additiveCongrLeft.functor.map φ).hom = Functor.whiskerLeft e.inverse φ.hom :=
  rfl

/-- Precomposition along an additive equivalence preserves addition of natural transformations. -/
instance : (e.additiveCongrLeft (E := E)).functor.Additive where
  map_add {_ _ f g} := by
    ext X
    rw [additiveCongrLeft_functor_map_hom, Functor.whiskerLeft_app]
    -- Addition in each full subcategory is inherited from natural transformations.
    change (f.hom + g.hom).app (e.inverse.obj X) =
      ((e.additiveCongrLeft.functor.map f).hom + (e.additiveCongrLeft.functor.map g).hom).app X
    rw [NatTrans.app_add, NatTrans.app_add]
    simp only [additiveCongrLeft_functor_map_hom, Functor.whiskerLeft_app]
    rfl

/-- The inverse of {lean}`e.additiveCongrLeft (E := E)` precomposes an additive functor out of
{lean}`D` with {lean}`e.functor`. -/
@[simp]
theorem additiveCongrLeft_inverse_obj_obj (F : D ⥤+ E) :
    (e.additiveCongrLeft.inverse.obj F).obj = e.functor ⋙ F.obj :=
  rfl

/-- The inverse of {lean}`e.additiveCongrLeft (E := E)` whiskers a natural transformation out of
{lean}`D` by {lean}`e.functor`. -/
@[simp]
theorem additiveCongrLeft_inverse_map_hom {F G : D ⥤+ E} (φ : F ⟶ G) :
    (e.additiveCongrLeft.inverse.map φ).hom = Functor.whiskerLeft e.functor φ.hom :=
  rfl

end CategoryTheory.Equivalence
