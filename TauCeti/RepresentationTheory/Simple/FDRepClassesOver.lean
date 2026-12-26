/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.LiesOver
public import TauCeti.RepresentationTheory.Simple.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The isomorphism classes of the simple representations lying over a constituent

Fix a homomorphism $`\varphi` from $`N` to $`H` and an $`N`-representation $`V`. The simple objects
of $`\operatorname{FDRep}(k, H)` lying over $`V` along $`\varphi` ({name}`FDRep.LiesOver`) span a
full subcategory, and this file names its skeleton: the isomorphism classes of those
representations, written $`\operatorname{Irr}(H \mid V)` in the literature.

The type needs no new device. {name}`TauCeti.SimpleFDRepClasses` is already the skeleton of the full
subcategory of simple objects of $`\operatorname{FDRep}(k, H)`; here the cutting property is the
conjunction of simplicity with {name}`FDRep.LiesOver`, so the same constructions of
{module}`TauCeti.RepresentationTheory.Simple.Basic` and {module}`TauCeti.CategoryTheory.Skeletal`
apply verbatim. The classes come with the constructor
{forward (full := TauCeti.SimpleFDRepClassesOver.mk)}`mk`, the comparison
{forward (full := TauCeti.SimpleFDRepClassesOver.mk_eq_mk_iff)}`mk_eq_mk_iff`, the eliminator
{forward (full := TauCeti.SimpleFDRepClassesOver.ind)}`ind`, the lift
{forward (full := TauCeti.SimpleFDRepClassesOver.lift)}`lift` of an isomorphism-invariant function,
and the injection
{forward (full := TauCeti.SimpleFDRepClassesOver.toSimpleFDRepClasses)}`toSimpleFDRepClasses` that
forgets the constituent.

## Main definitions

* {forward}`TauCeti.simpleLiesOver`: being a simple representation lying over a fixed constituent,
  as a property of objects of {forward_lean (ns := TauCeti)}`FDRep k H`.
* {forward}`TauCeti.SimpleFDRepClassesOver`: the isomorphism classes of those representations,
  $`\operatorname{Irr}(H \mid V)`.

## Main statements

* {forward}`TauCeti.SimpleFDRepClassesOver.mk_eq_mk_iff`: two representations lying over $`V` have
  the same class exactly when they are isomorphic.
* {forward}`TauCeti.SimpleFDRepClassesOver.toSimpleFDRepClasses_injective`: the classes over $`V`
  inject into all simple-object classes, so no information is lost by remembering the constituent.
-/

public section

open CategoryTheory

attribute [local instance] isIsomorphicSetoid

universe u v w

namespace TauCeti

section Classes

variable {k : Type u} {N : Type v} {H : Type w} [Field k] [Group N] [Group H]

/-- Being a *simple representation lying over {lean}`V`* along {lean}`φ : N →* H`, as a property of
objects of {lean}`FDRep k H`: the property whose full subcategory has
$`\operatorname{Irr}(H \mid V)` as its skeleton.
-/
def simpleLiesOver (φ : N →* H) (V : FDRep k N) : ObjectProperty (FDRep k H) :=
  fun U => Simple U ∧ U.LiesOver φ V

variable {φ : N →* H} {V : FDRep k N}

/-- An object has the property {lean}`TauCeti.simpleLiesOver φ V` exactly when it is simple and lies
over {lean}`V` along {lean}`φ`. -/
@[simp]
theorem simpleLiesOver_iff (U : FDRep k H) :
    simpleLiesOver φ V U ↔ Simple U ∧ U.LiesOver φ V :=
  (Iff.rfl)

/-- *The isomorphism classes of the simple representations lying over a fixed constituent*, written
$`\operatorname{Irr}(H \mid V)` in the literature: the skeleton of the full subcategory of
{lean}`FDRep k H` they span. It is the indexing type of the Clifford correspondence
{name (scope := "TauCeti.RepresentationTheory.Induction.Clifford.Classes")}`FDRep.cliffordCorrespondence`.
-/
def SimpleFDRepClassesOver (φ : N →* H) (V : FDRep k N) : Type _ :=
  Skeleton (ObjectProperty.FullSubcategory (simpleLiesOver φ V))

namespace SimpleFDRepClassesOver

/-- The class of a simple representation lying over {lean}`V`. -/
def mk (U : FDRep k H) [hU : Simple U] (h : U.LiesOver φ V) : SimpleFDRepClassesOver φ V :=
  toSkeleton (⟨U, hU, h⟩ : ObjectProperty.FullSubcategory (simpleLiesOver φ V))

/-- Two simple representations lying over {lean}`V` have the same class exactly when they are
isomorphic. -/
@[simp]
theorem mk_eq_mk_iff (U U' : FDRep k H) [Simple U] [Simple U']
    (h : U.LiesOver φ V) (h' : U'.LiesOver φ V) : mk U h = mk U' h' ↔ Nonempty (U ≅ U') :=
  ObjectProperty.toSkeleton_eq_toSkeleton_iff_nonempty_iso (simpleLiesOver φ V) _ _

/-- To prove a property of every class over {lean}`V`, it suffices to prove it on the class of each
simple representation lying over {lean}`V`. -/
@[elab_as_elim]
theorem ind {motive : SimpleFDRepClassesOver φ V → Prop}
    (h : ∀ (U : FDRep k H) (hU : Simple U) (hlies : U.LiesOver φ V),
      motive (mk U (hU := hU) hlies))
    (c : SimpleFDRepClassesOver φ V) : motive c :=
  Quotient.ind (fun U ↦ h U.obj U.property.1 U.property.2) c

/-- Define a function on the classes over {lean}`V` from a function on simple representations lying
over {lean}`V` that is invariant under isomorphism. -/
noncomputable def lift {α : Sort*} (f : ∀ (U : FDRep k H) [Simple U], U.LiesOver φ V → α)
    (hf : ∀ (U U' : FDRep k H) [Simple U] [Simple U'] (h : U.LiesOver φ V)
      (h' : U'.LiesOver φ V), Nonempty (U ≅ U') → f U h = f U' h') :
    SimpleFDRepClassesOver φ V → α :=
  ObjectProperty.skeletonLift _ (fun U ↦ @f U.obj U.property.1 U.property.2)
    fun U U' e ↦ @hf U.obj U'.obj U.property.1 U'.property.1 U.property.2 U'.property.2 e

@[simp]
theorem lift_mk {α : Sort*} {f : ∀ (U : FDRep k H) [Simple U], U.LiesOver φ V → α} {hf}
    (U : FDRep k H) [Simple U] (h : U.LiesOver φ V) : lift f hf (mk U h) = f U h :=
  ObjectProperty.skeletonLift_toSkeleton _ _

/-- Forgetting the constituent: the class of a simple representation lying over {lean}`V`, read as a
class of simple representations. -/
noncomputable def toSimpleFDRepClasses :
    SimpleFDRepClassesOver φ V → SimpleFDRepClasses k H :=
  lift (fun U _ _ ↦ SimpleFDRepClasses.mk U)
    fun U U' _ _ _ _ e ↦ (SimpleFDRepClasses.mk_eq_mk_iff U U').mpr e

@[simp]
theorem toSimpleFDRepClasses_mk (U : FDRep k H) [Simple U] (h : U.LiesOver φ V) :
    toSimpleFDRepClasses (mk U h) = SimpleFDRepClasses.mk U :=
  lift_mk (f := fun U _ _ ↦ SimpleFDRepClasses.mk U) U h

/-- *Forgetting the constituent is injective*: the classes over {lean}`V` are a subfamily of all
simple-object classes, not a quotient of one. -/
theorem toSimpleFDRepClasses_injective :
    Function.Injective (toSimpleFDRepClasses (φ := φ) (V := V)) := by
  intro a
  induction a using ind with
  | _ U hU hlies =>
  intro b
  induction b using ind with
  | _ U' hU' hlies' =>
  intro hab
  rw [toSimpleFDRepClasses_mk, toSimpleFDRepClasses_mk, SimpleFDRepClasses.mk_eq_mk_iff] at hab
  exact (mk_eq_mk_iff U U' hlies hlies').mpr hab

end SimpleFDRepClassesOver

end Classes

end TauCeti
