/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.GroupTheory.GroupAction.Transitive
import scripts.DocRoles

set_option doc.verso true

/-!
# Transitive $`G`-sets

A $`G`-set, in the categorical sense of an object of the category {name}`Action` of $`G`-actions
on {lean}`Type _`, is _transitive_ when it is nonempty and $`G` acts transitively on its underlying
type. This file records that condition as an {name}`CategoryTheory.ObjectProperty`, shows it
is closed under isomorphisms, and names the resulting full subcategory.

The action referred to is the one {name}`Action.instMulAction` puts on the underlying type
{name}`CategoryTheory.ToType` applied to $`A`, so both conjuncts are read through that instance
rather than through the field {name}`Action.ρ` of $`A`; Mathlib's {name}`Action.ρ_apply_eq_smul`
converts between the two. Following Mathlib's convention, {name}`MulAction.IsPretransitive` allows
the empty set, so nonemptiness is a genuine extra condition and is imposed separately.

The property is named {forward}`TauCeti.isTransitiveAction` rather than being placed in a
{lit}`TauCeti.Action` namespace: {name}`Action` is a Mathlib type, and the script
scripts/lint-dot-notation.py rejects a Mathlib type's namespace nested inside
{lit}`namespace TauCeti`, because dot notation on that type then fails to elaborate.

## Main declarations

* {forward}`TauCeti.isTransitiveAction`: the property of being a transitive $`G`-set.
* {forward}`TauCeti.isTransitiveAction_iff`: its two conjuncts.
* {forward}`TauCeti.TransitiveAction`: transitive $`G`-sets as a full subcategory of all $`G`-sets,
  with {forward}`TauCeti.TransitiveAction.mk`, {forward}`TauCeti.TransitiveAction.forget`,
  {forward}`TauCeti.TransitiveAction.isTransitiveAction` and
  {forward}`TauCeti.TransitiveAction.fullyFaithfulForget`.
-/

public section

open CategoryTheory

universe u v

namespace TauCeti

variable (G : Type v) [Monoid G]

/-- A {lean}`G`-set is _transitive_ when {lean}`G` acts pretransitively on it and it is nonempty. -/
def isTransitiveAction : ObjectProperty (Action (Type u) G) :=
  fun A => MulAction.IsPretransitive G (ToType A) ∧ Nonempty (ToType A)

/-- Transitivity of a {lean}`G`-set is preserved by isomorphisms of {lean}`G`-sets: an isomorphism
is an equivariant bijection on underlying types. -/
instance : (isTransitiveAction G).IsClosedUnderIsomorphisms where
  of_iso {A B} e h :=
    ⟨h.1.of_surjective_map
        (f := (⟨ConcreteCategory.hom e.hom.hom, fun g x => by
          rw [id_eq, ← Action.ρ_apply_eq_smul A g x, ← Action.ρ_apply_eq_smul B g]
          simp only [← types_comp_apply, e.hom.comm]⟩ :
            MulActionHom (id : G → G) (ToType A) (ToType B)))
        ((Action.forget _ G).mapIso e).toEquiv.surjective,
      h.2.map (ConcreteCategory.hom e.hom.hom)⟩

variable {G}

/-- Membership in the transitivity property of {lean}`G`-sets. -/
@[simp]
theorem isTransitiveAction_iff (A : Action (Type u) G) :
    isTransitiveAction G A ↔ MulAction.IsPretransitive G (ToType A) ∧ Nonempty (ToType A) :=
  Iff.rfl

variable (G)

/-- Transitive {lean}`G`-sets, as a full subcategory of all {lean}`G`-sets. -/
abbrev TransitiveAction : Type _ :=
  (isTransitiveAction G).FullSubcategory

namespace TransitiveAction

/-- The fully faithful inclusion of transitive {lean}`G`-sets into all {lean}`G`-sets. -/
abbrev forget : TransitiveAction G ⥤ Action (Type u) G :=
  ObjectProperty.ι _

/-- The inclusion of transitive {lean}`G`-sets into all {lean}`G`-sets is fully faithful. -/
def fullyFaithfulForget : (forget G).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

variable {G}

/-- Construct a transitive {lean}`G`-set from a {lean}`G`-set and a proof of transitivity. -/
def mk (A : Action (Type u) G) (hA : isTransitiveAction G A) : TransitiveAction G :=
  ⟨A, hA⟩

/-- The underlying {lean}`G`-set of a transitive {lean}`G`-set is transitive. -/
theorem isTransitiveAction (A : TransitiveAction G) : TauCeti.isTransitiveAction G A.obj :=
  A.property

end TransitiveAction

end TauCeti
