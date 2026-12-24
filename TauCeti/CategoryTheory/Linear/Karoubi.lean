/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.FunctorExtension
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Finiteness.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear structure on the idempotent completion

Mathlib equips the idempotent completion {name}`CategoryTheory.Idempotents.Karoubi` $`C` of a
preadditive category $`C` with its preadditive structure only. This file shows that an $`R`-linear
structure on $`C` also passes to {name}`CategoryTheory.Idempotents.Karoubi` $`C`: the scalar
multiple of a morphism $`f : P \longrightarrow Q` is the morphism whose underlying morphism is
$`r` times the underlying morphism of $`f`, which is again compatible with the idempotents of
$`P` and $`Q`.

The embedding $`\operatorname{toKaroubi}(C)` is then $`R`-linear, and so is the extension
$`\operatorname{functorExtension}_1(C, D)(F) : \operatorname{Karoubi}(C) \to \operatorname{Karoubi}(D)`
of an $`R`-linear functor $`F : C \to \operatorname{Karoubi}(D)`, and in particular the extension
$`\operatorname{functorExtension}_2(C, D)(F)` of an $`R`-linear functor $`F : C \to D`. When $`D` is
idempotent complete, so is the extension
$`\operatorname{functorExtension}(C, D)(F) : \operatorname{Karoubi}(C) \to D` of such a functor.

Together with the linear structure on $`\operatorname{Mat}_C`
({module -checked}`TauCeti.CategoryTheory.Linear.Mat`), this makes the additive and idempotent
envelope $`\operatorname{Karoubi}(\operatorname{Mat}_C)` of an $`R`-linear category $`R`-linear.

## Main results

* {forward}`CategoryTheory.Idempotents.Karoubi.smul_f`: the underlying morphism of a scalar
  multiple.
* {forward}`CategoryTheory.Idempotents.Karoubi.projectionLinearMap`: the surjective projection
  $`g \mapsto p_P \gg g \gg p_Q` of underlying morphisms onto morphisms of
  {name}`CategoryTheory.Idempotents.Karoubi` $`C`.
* The instance {name}`Module.Finite` over $`R` for the Hom modules $`P \longrightarrow Q` in
  {name}`CategoryTheory.Idempotents.Karoubi` $`C` when the Hom modules of $`C` are finite.
* The instance {name}`CategoryTheory.Linear` over $`R` on {name}`CategoryTheory.Idempotents.Karoubi`
  $`C`.
* The instance {name}`CategoryTheory.Functor.Linear` over $`R` for
  {name}`CategoryTheory.Idempotents.toKaroubi` $`C`.
* The instance {forward}`CategoryTheory.Idempotents.toKaroubiEquivalence_functor_linear`: the
  functor of {name}`CategoryTheory.Idempotents.toKaroubiEquivalence` $`D` is $`R`-linear for
  idempotent complete $`D`.
* The instances {name}`CategoryTheory.Functor.Linear` over $`R` for the image
  ({name}`Prefunctor.obj`) of $`F` under {name}`CategoryTheory.Idempotents.functorExtension₁` $`C`
  $`D`, {name}`CategoryTheory.Functor.Linear` over $`R` for the image ({name}`Prefunctor.obj`) of
  $`F` under {name}`CategoryTheory.Idempotents.functorExtension₂` $`C` $`D` and, for idempotent
  complete $`D`, {name}`CategoryTheory.Functor.Linear` over $`R` for the image
  ({name}`Prefunctor.obj`) of an $`R`-linear functor $`F` under
  {name}`CategoryTheory.Idempotents.functorExtension` $`C` $`D`.
-/

public section

namespace CategoryTheory.Idempotents

universe w v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  {R : Type w} [Semiring R] [Linear R C]

namespace Karoubi

/-- The scalar multiple of a morphism of {lean}`Karoubi C`: its underlying morphism is $`r` times
the underlying morphism of $`f`. -/
instance instSMulHom {P Q : Karoubi C} : SMul R (P ⟶ Q) where
  smul r f := ⟨r • f.f, by simp⟩

/-- The underlying morphism of a scalar multiple is the scalar multiple of the underlying
morphism. -/
@[simp]
theorem smul_f {P Q : Karoubi C} (r : R) (f : P ⟶ Q) : (r • f).f = r • f.f :=
  (rfl)

/-- The {lean}`R`-module of morphisms of {lean}`Karoubi C`, embedded in the {lean}`R`-module of
underlying morphisms by {name}`Karoubi.Hom.f`. -/
instance instModuleHom {P Q : Karoubi C} : Module R (P ⟶ Q) :=
  Function.Injective.module R (inclusionHom P Q) (fun _ _ h ↦ hom_ext _ _ h) fun _ _ ↦ rfl

/-- The {lean}`R`-linear projection $`g \mapsto p_P \gg g \gg p_Q` of the underlying morphisms onto
the morphisms of {lean}`Karoubi C`. It is surjective, since
{lean}`∀ f : P ⟶ Q, f.f = P.p ≫ f.f ≫ Q.p`. -/
def projectionLinearMap (P Q : Karoubi C) : (P.X ⟶ Q.X) →ₗ[R] (P ⟶ Q) where
  toFun g := ⟨P.p ≫ g ≫ Q.p, by simp [reassoc_of% P.idem, Q.idem]⟩
  map_add' _ _ := hom_ext _ _ (by simp)
  map_smul' _ _ := hom_ext _ _ (by simp)

@[simp]
theorem projectionLinearMap_apply_f {P Q : Karoubi C} (g : P.X ⟶ Q.X) :
    (projectionLinearMap (R := R) P Q g).f = P.p ≫ g ≫ Q.p :=
  (rfl)

/-- The projection undoes the inclusion: {lean}`P.p ≫ f.f ≫ Q.p = f.f`. -/
@[simp]
theorem projectionLinearMap_f {P Q : Karoubi C} (f : P ⟶ Q) :
    projectionLinearMap (R := R) P Q f.f = f :=
  hom_ext _ _ (by simp only [projectionLinearMap_apply_f, f.comm])

theorem projectionLinearMap_surjective (P Q : Karoubi C) :
    Function.Surjective (projectionLinearMap (R := R) P Q) :=
  fun f ↦ ⟨f.f, projectionLinearMap_f (R := R) f⟩

/-- The morphisms $`P \longrightarrow Q` of {lean}`Karoubi C` form a finitely generated
{lean}`R`-module when the morphisms {lean}`P.X ⟶ Q.X` of {lean}`C` do. -/
instance (P Q : Karoubi C) [Module.Finite R (P.X ⟶ Q.X)] : Module.Finite R (P ⟶ Q) :=
  Module.Finite.of_surjective _ (projectionLinearMap_surjective P Q)

end Karoubi

open Karoubi

/-- The idempotent completion of an {lean}`R`-linear category is {lean}`R`-linear. -/
instance instLinearKaroubi : Linear R (Karoubi C) where
  smul_comp _ _ _ r f g := by
    ext
    simp
  comp_smul _ _ _ f r g := by
    ext
    simp

/- Mathlib's group structure `Karoubi.instAddCommGroupHom` uses `nsmulRec` and `zsmulRec`, so at
`R = ℕ` and `R = ℤ` the instances above agree with Mathlib's canonical ones only propositionally.
Instance search never selects them there: the canonical `NSMul.toSMul`, `ZSMul.toSMul`,
`Linear.preadditiveNatLinear` and `Linear.preadditiveIntLinear` are found instead. -/
example {P Q : Karoubi C} : (inferInstance : SMul ℕ (P ⟶ Q)) = NSMul.toSMul := rfl
example {P Q : Karoubi C} : (inferInstance : SMul ℤ (P ⟶ Q)) = ZSMul.toSMul := rfl
example : (inferInstance : Linear ℕ (Karoubi C)) = Linear.preadditiveNatLinear := rfl
example : (inferInstance : Linear ℤ (Karoubi C)) = Linear.preadditiveIntLinear := rfl

/-- The embedding of {lean}`C` into its idempotent completion is {lean}`R`-linear. -/
instance instLinearToKaroubi : (toKaroubi C).Linear R where

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear R D]

/-- When {lean}`D` is idempotent complete, the functor {lean}`D ⥤ Karoubi D` of the equivalence
{lean}`toKaroubiEquivalence D` is {lean}`R`-linear, since it is {lean}`toKaroubi D`. -/
instance toKaroubiEquivalence_functor_linear [IsIdempotentComplete D] :
    (toKaroubiEquivalence D).functor.Linear R :=
  inferInstanceAs ((toKaroubi D).Linear R)

/-- The extension to {lean}`Karoubi C` of an {lean}`R`-linear functor {lean}`C ⥤ Karoubi D` is
{lean}`R`-linear. -/
instance (F : C ⥤ Karoubi D) [F.Linear R] : ((functorExtension₁ C D).obj F).Linear R where
  map_smul f r := by
    ext
    -- The extension applies `F.map` to underlying morphisms (`FunctorExtension₁.obj_map_f`), and
    -- scalars act on underlying morphisms (`Karoubi.smul_f`). Neither lemma rewrites here, since
    -- the types involved mention `(functorExtension₁ C D).obj F`, so the goal is closed up to
    -- these two definitional unfoldings.
    exact (congr_arg Hom.f (F.map_smul r f.f) :)

/-- The extension to the idempotent completions of an {lean}`R`-linear functor {lean}`C ⥤ D` is
{lean}`R`-linear. -/
instance (F : C ⥤ D) [F.Linear R] : ((functorExtension₂ C D).obj F).Linear R :=
  inferInstanceAs (((functorExtension₁ C D).obj (F ⋙ toKaroubi D)).Linear R)

/-- When {lean}`D` is idempotent complete, the extension
{lean}`(functorExtension C D).obj F : Karoubi C ⥤ D` of an {lean}`R`-linear functor
{lean}`F : C ⥤ D` is {lean}`R`-linear. -/
instance [IsIdempotentComplete D] (F : C ⥤ D) [F.Linear R] :
    ((functorExtension C D).obj F).Linear R :=
  inferInstanceAs (((functorExtension₂ C D).obj F ⋙ (toKaroubiEquivalence D).inverse).Linear R)

end CategoryTheory.Idempotents
