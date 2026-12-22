/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.GroupAction.Hom
import scripts.DocRoles

set_option doc.verso true

/-!
# Trivial actions

A trivial action of $`G` on $`R`, $`g \cdot m = m` for all $`g` and $`m`, given as a hypothesis
rather than as an instance: this is how the trivial coefficient modules of group cohomology are
handled, where the action of $`G` on a ring of coefficients is a parameter and its triviality a
hypothesis
({name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Explicit")}`TauCeti.cohomFpAddEquivH1`).

When a construction demands an action as an instance and the ambient theory has none, the trivial
action of a monoid $`G` on a monoid $`M` by monoid endomorphisms is supplied by
{forward}`TauCeti.trivialMulDistribMulAction`, deliberately not an instance: it is installed locally
where it is needed, as in the theory of projective representations and for central extensions such
as $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`.

## Main results

* {forward}`TauCeti.smul_mul_smul_of_smul_eq_self`: for a trivial action on a multiplicative
  structure, multiplication is equivariant, $`g \cdot m \cdot g \cdot n = g \cdot (m \cdot n)`.
* {forward}`TauCeti.trivialMulDistribMulAction`: the trivial action of a monoid on a monoid by
  monoid endomorphisms, with {forward}`TauCeti.trivialMulDistribMulAction_smul`: under it every
  element is fixed.
* {forward}`MonoidHom.toTrivialMulDistribMulActionHom`: every monoid hom is equivariant for the
  trivial actions {forward}`TauCeti.trivialMulDistribMulAction`.
-/

public section

namespace TauCeti

variable {G : Type*} {R : Type*} [Mul R] [SMul G R]

/-- For a trivial action of {lean}`G` on a multiplicative structure, multiplication is equivariant.
-/
theorem smul_mul_smul_of_smul_eq_self (htriv : ∀ (g : G) (m : R), g • m = m) (g : G) (m n : R) :
    g • m * g • n = g • (m * n) := by
  simp only [htriv]

/-- *The trivial action of a monoid {lean}`G` on a monoid {lean}`M`*, $`g \cdot a = a`. Its scalar
multiplication is literally {lean}`fun _ a ↦ a`, so $`g \cdot a` unfolds to $`a` at instance
transparency. It is the action for which the extension built from a factor set is central, so it is
the one a projective representation's factor set is bundled over in
{name (scope := "TauCeti.RepresentationTheory.ProjectiveRepresentation.Extension")}`TauCeti.IsProjectiveRep.exists_factorSet_linearization`.
It is reducible and deliberately not an instance, since the theory of factor sets is stated for an
arbitrary action; it is only used to supply one where the ambient theory has none. -/
abbrev trivialMulDistribMulAction (G M : Type*) [Monoid G] [Monoid M] :
    MulDistribMulAction G M where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

section TrivialActionSmul

attribute [local instance] trivialMulDistribMulAction

/-- Under {name}`TauCeti.trivialMulDistribMulAction` every element is fixed. This is the triviality
hypothesis that
{name (scope := "TauCeti.RepresentationTheory.ProjectiveRepresentation.Extension")}`TauCeti.FactorSet.isFactorSet_curry`
and
{name (scope := "TauCeti.RepresentationTheory.ProjectiveRepresentation.Extension")}`TauCeti.IsFactorSet.toFactorSet`
take, and the one from which the reverse implication of
{name (scope := "TauCeti.GroupTheory.GroupExtension.Of.FactorSet")}`TauCeti.FactorSet.range_inl_le_center_iff`
derives centrality, supplied once so that their callers can name a constant rather than an inlined
proof. -/
@[simp]
theorem trivialMulDistribMulAction_smul {G M : Type*} [Monoid G] [Monoid M] (g : G) (a : M) :
    g • a = a :=
  rfl

end TrivialActionSmul

end TauCeti

namespace MonoidHom

open TauCeti

attribute [local instance] trivialMulDistribMulAction

variable (G : Type*) [Monoid G] {M N : Type*} [Monoid M] [Monoid N]

/-- A monoid hom {lean}`f : M →* N` as a {lean}`G`-equivariant hom for the trivial actions
{name}`TauCeti.trivialMulDistribMulAction` of {lean}`G` on {lean}`M` and on {lean}`N`, which fix
everything. -/
def toTrivialMulDistribMulActionHom (f : M →* N) : M →*[G] N :=
  { f with map_smul' _ _ := rfl }

@[simp]
theorem toTrivialMulDistribMulActionHom_apply (f : M →* N) (a : M) :
    f.toTrivialMulDistribMulActionHom G a = f a :=
  (rfl)

end MonoidHom
