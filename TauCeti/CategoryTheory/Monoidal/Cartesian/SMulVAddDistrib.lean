/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive actions compatible with a scalar action

Let $`C` be a cartesian monoidal category, $`R` a monoid object of $`C`, $`E` an additive monoid
object and $`X` an object, where $`R` acts on $`E` and on $`X` and $`E` acts on $`X`. The morphisms
$`T \longrightarrow R`, $`T \longrightarrow E` and $`T \longrightarrow X` (the $`T`-valued points)
then act on each other (Mathlib's {name}`CategoryTheory.Hom.mulAction` and
{name}`CategoryTheory.Hom.addAction`). The action of $`E` on $`X` _distributes over the action of
$`R`_ ({forward}`TauCeti.CategoryTheory.SMulVAddDistribClass`) if
$`c \bullet (e +_v x) = c \bullet e +_v c \bullet x` for all points $`c`, $`e` and $`x` with values
in every object $`T`. This is the categorical analogue of Mathlib's {name}`SMulDistribClass`, with
the middle action additive.

Equivalently, the action morphism $`E \otimes X \longrightarrow X` is equivariant for the diagonal
action of $`R` on $`E \otimes X` ({forward}`TauCeti.CategoryTheory.smulVAddDistribClass_iff`). For
schemes over a base $`S`, that is $`C = \operatorname{Over}(S)`, with $`R = \mathbb{A}^1_S` acting
by contraction on a vector bundle $`E` and on a cone $`X`, an action of $`E` on $`X` with this
property is an action by a morphism of cones $`E \times_S X \longrightarrow X`; such cones with an
action of a vector bundle are the building blocks of the cone stacks of Behrend–Fantechi.

Distributive actions are stable under the two constructions used to produce them:
* restriction of the acting object along an $`R`-linear additive morphism
  $`f : E' \longrightarrow E`, so that $`E'` acts through $`f`
  ({forward}`TauCeti.CategoryTheory.SMulVAddDistribClass.scalarRestriction`);
* passage to an invariant subobject: if $`i : X' \longrightarrow X` is a monomorphism whose image is
  stable under the action of $`E`, then $`E` acts on $`X'`
  ({name}`TauCeti.CategoryTheory.AddModObj.ofMono`, in
  {module}`TauCeti.CategoryTheory.Monoidal.Mod.Basic`), and if $`i` is $`R`-equivariant the induced
  action distributes over the action of $`R` whenever the action on $`X` does
  ({forward}`TauCeti.CategoryTheory.SMulVAddDistribClass.of_mono`). The action of $`E` on itself by
  addition distributes over the action of $`R` exactly when $`R` acts on $`E` by additive maps
  ({forward}`TauCeti.CategoryTheory.smulVAddDistribClass_regular_iff`). For a distributive action,
  the orbit morphism $`e \mapsto e +_v x` of a global point $`x` fixed by $`R` is $`R`-equivariant
  ({forward}`TauCeti.CategoryTheory.SMulVAddDistribClass.isModHom_vadd`); for a cone this is the
  morphism of cones from the vector bundle to the cone given by the orbit of the vertex.

## References

* K. Behrend and B. Fantechi, _The intrinsic normal cone_, Invent. Math. 128 (1997), §1.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

open scoped MonObj AddMonObj

universe v u

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

section Defs

variable (R E X : C) [MonObj R] [AddMonObj E] [ModObj R E] [ModObj R X] [AddModObj E X]

/-- The action of the additive monoid object {lean}`E` on {lean}`X` *distributes over the action of
the monoid object {lean}`R`* on {lean}`E` and on {lean}`X` if
$`c \bullet (e +_v x) = c \bullet e +_v c \bullet x` for all points $`c`, $`e` and $`x` of
{lean}`R`, {lean}`E` and {lean}`X` with values in every object $`T`. Equivalently, the action
morphism $`E \otimes X \longrightarrow X` is {lean}`R`-equivariant for the diagonal action of
{lean}`R` on $`E \otimes X` ({forward}`smulVAddDistribClass_iff`). -/
class SMulVAddDistribClass : Prop where
  /-- The action of {lean}`R` distributes over the action of {lean}`E`. -/
  smul_vadd_distrib {T : C} (c : T ⟶ R) (e : T ⟶ E) (x : T ⟶ X) :
    c • (e +ᵥ x) = c • e +ᵥ c • x

export SMulVAddDistribClass (smul_vadd_distrib)

/-- *Distributivity as equivariance of the action morphism.* The action of {lean}`E` on {lean}`X`
distributes over the action of {lean}`R` if and only if the action morphism
$`E \otimes X \longrightarrow X` intertwines the diagonal action
$`(c, (e, x)) \mapsto (c \cdot e, c \cdot x)` of {lean}`R` on $`E \otimes X` with the action on
{lean}`X`. -/
theorem smulVAddDistribClass_iff :
    SMulVAddDistribClass R E X ↔
      R ◁ AddModObj.vadd (M := E) (X := X) ≫ ModObj.smul (M := R) (X := X) =
        lift (R ◁ fst E X ≫ ModObj.smul (M := R) (X := E))
          (R ◁ snd E X ≫ ModObj.smul (M := R) (X := X)) ≫ AddModObj.vadd (M := E) (X := X) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun c e x ↦ ?_⟩⟩
  · -- evaluate on the universal point: the whiskered morphisms are points of the products
    have e₁ : R ◁ AddModObj.vadd (M := E) (X := X) =
        lift (fst _ _) (snd _ _ ≫ AddModObj.vadd (M := E) (X := X)) := by
      ext <;> simp
    have e₂ : R ◁ fst E X = lift (fst _ _) (snd _ _ ≫ fst _ _) := by ext <;> simp
    have e₃ : R ◁ snd E X = lift (fst _ _) (snd _ _ ≫ snd _ _) := by ext <;> simp
    have := h.smul_vadd_distrib (fst R (E ⊗ X)) (snd R (E ⊗ X) ≫ fst E X)
      (snd R (E ⊗ X) ≫ snd E X)
    simp only [Hom.smul_def, Hom.vadd_def, lift_comp_fst_snd] at this
    rw [e₁, e₂, e₃]
    exact this
  · have := lift c (lift e x) ≫= h
    simpa [Hom.smul_def, Hom.vadd_def, lift_whiskerLeft_assoc, comp_lift_assoc] using this

variable {R E X}

/-- *Orbits of fixed points.* If the action of {lean}`E` on {lean}`X` distributes over the action of
{lean}`R` and the global point {lean}`x` of {lean}`X` is fixed by {lean}`R`, then the orbit morphism
$`E \longrightarrow X`, $`e \mapsto e +_v x`, is {lean}`R`-equivariant. -/
theorem SMulVAddDistribClass.isModHom_vadd [SMulVAddDistribClass R E X] (x : 𝟙_ C ⟶ X)
    (hx : ∀ ⦃T : C⦄ (c : T ⟶ R), c • (toUnit T ≫ x) = toUnit T ≫ x) :
    IsModHom R (𝟙 E +ᵥ (toUnit E ≫ x)) := by
  -- on points, `c • e ↦ c • e +ᵥ x = c • e +ᵥ c • x = c • (e +ᵥ x)`
  have key {T : C} (e : T ⟶ E) : e ≫ (𝟙 E +ᵥ (toUnit E ≫ x)) = e +ᵥ (toUnit T ≫ x) := by
    simp [Hom.vadd_def, comp_lift_assoc]
  refine (TauCeti.isModHom_iff_map_smul _).2 fun T c e ↦ ?_
  rw [key, key, smul_vadd_distrib, hx]

end Defs

section Regular

variable (R E : C) [MonObj R] [AddMonObj E] [ModObj R E]

attribute [local instance] AddModObj.regular in
/-- *Translation on a module.* The action of an additive monoid object {lean}`E` on itself by
addition distributes over an action of {lean}`R` on {lean}`E` exactly when {lean}`R` acts by
additive maps: $`c \cdot (e + e') = c \cdot e + c \cdot e'` for all points. -/
theorem smulVAddDistribClass_regular_iff :
    SMulVAddDistribClass R E E ↔
      ∀ ⦃T : C⦄ (c : T ⟶ R) (e e' : T ⟶ E), c • (e + e') = c • e + c • e' :=
  ⟨fun h _ c e e' ↦ h.smul_vadd_distrib c e e', fun h ↦ ⟨fun c e e' ↦ h c e e'⟩⟩

end Regular

section Restriction

variable {R E E' X : C} [MonObj R] [AddMonObj E] [AddMonObj E'] [ModObj R E] [ModObj R E']
  [ModObj R X] [AddModObj E X]

/-- A point of {lean}`E'` acts through $`f : E' \longrightarrow E` when {lean}`E'` acts on {lean}`X`
by restriction along {lean}`f`. -/
@[simp]
theorem vadd_scalarRestriction (f : E' ⟶ E) [IsAddMonHom f] {T : C} (e : T ⟶ E') (x : T ⟶ X) :
    letI := AddMod.scalarRestriction f X
    e +ᵥ x = (e ≫ f) +ᵥ x := by
  simp [Hom.vadd_def, AddMod.scalarRestriction_vadd, lift_whiskerRight_assoc]

/-- *Restriction along a linear morphism.* If the action of {lean}`E` on {lean}`X` distributes over
the action of {lean}`R`, so does the action of {lean}`E'` on {lean}`X` through an additive,
{lean}`R`-equivariant morphism $`f : E' \longrightarrow E`. -/
theorem SMulVAddDistribClass.scalarRestriction [SMulVAddDistribClass R E X] (f : E' ⟶ E)
    [IsAddMonHom f] [IsModHom R f] :
    letI := AddMod.scalarRestriction f X
    SMulVAddDistribClass R E' X :=
  letI := AddMod.scalarRestriction f X
  ⟨fun c e x ↦ by
    rw [vadd_scalarRestriction, vadd_scalarRestriction, smul_vadd_distrib, IsModHom.map_smul]⟩

end Restriction

section Subobject

variable {R E X X' : C} [MonObj R] [AddMonObj E] [ModObj R E] [ModObj R X] [ModObj R X']
  [AddModObj E X] [AddModObj E X']

/-- *Invariant subobjects.* If the action of {lean}`E` on {lean}`X` distributes over the action of
{lean}`R`, and $`i : X' \longrightarrow X` is a monomorphism that is equivariant for the actions of
both {lean}`R` and {lean}`E`, then the action of {lean}`E` on {lean}`X'` distributes over the action
of {lean}`R`. -/
theorem SMulVAddDistribClass.of_mono [SMulVAddDistribClass R E X] (i : X' ⟶ X) [Mono i]
    [IsModHom R i] [IsAddModHom E i] : SMulVAddDistribClass R E X' :=
  ⟨fun c e x ↦ by
    rw [← cancel_mono i, IsModHom.map_smul, IsAddModHom.map_vadd, IsAddModHom.map_vadd,
      IsModHom.map_smul, smul_vadd_distrib]⟩

end Subobject

end TauCeti.CategoryTheory
