/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
import TauCeti.Algebra.GroupAction.Equiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Forcing the discrete topology on a module

Galois cohomology takes its coefficients in a _discrete_ module on which a profinite group acts
with open point stabilizers. Many coefficient modules come with no topology of their own, and some
come with a different one that must not be used (the units of an algebraic closure of a $`p`-adic
field carry the $`p`-adic topology). This file supplies the wrapper that imposes the discrete
topology on a bare additive group $`M`:

```
TauCeti.ForcedDiscrete M := M,   with the topology ⊥.
```

{forward}`TauCeti.ForcedDiscrete` is a {lit}`def`, not an {lit}`abbrev`, so no topology instance
on $`M` is visible on {forward_lean (ns := TauCeti.ForcedDiscrete)}`ForcedDiscrete M`. The discrete
topology is therefore the only one in play, by construction rather than by one instance winning
against another.
The additive structure and an action of $`G` on $`M` are transferred.

For a topological group $`G`, the transferred action is continuous exactly when every point of $`M`
has an open stabilizer ({forward}`TauCeti.ForcedDiscrete.continuousSMul_iff`). So
{forward_lean (ns := TauCeti.ForcedDiscrete)}`ForcedDiscrete M` is a discrete $`G`-module in the
sense that continuous cohomology asks for, and the continuous cohomology of $`G` with coefficients
in {forward_lean (ns := TauCeti.ForcedDiscrete)}`ForcedDiscrete M` is the cohomology of $`G` acting
with open stabilizers on the bare group $`M`. All of the continuous-cohomology API stated for a
module with
{forward_lean (ns := TauCeti.ForcedDiscrete)}`∀ (G M : Type) [AddGroup M] [Monoid G] [DistribMulAction G M] [TopologicalSpace G] [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul G M], True`
applies to it unchanged: the explicit $`H^0`, $`H^1` and $`H^2`, the long exact sequence of a
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.ShortExact")}`TauCeti.ContCohomology.DiscreteShortExact`,
and, for compact $`G`, the comparison with the colimit over finite quotients
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.FiniteQuotient.AllDegreeColimit")}`TauCeti.ContCohomology.continuousFiniteQuotientColimit`.

A coefficient module whose action is not an instance on $`M` (for example the points of an elliptic
curve over a separable closure, where an instance would put the Galois action on the point type
itself) is a type synonym of {forward_lean (ns := TauCeti.ForcedDiscrete)}`ForcedDiscrete M`
carrying that action.

## Main definitions

* {forward}`TauCeti.ForcedDiscrete`: $`M` with the discrete topology imposed.
* {forward}`TauCeti.ForcedDiscrete.addEquiv`: the identification
  $`M \simeq_{+} \operatorname{ForcedDiscrete}(M)`.
* {forward}`TauCeti.ForcedDiscrete.addEquivSymmHom`: its equivariant inverse, for transporting
  invariants.

## Main results

* {forward}`TauCeti.ForcedDiscrete.continuousSMul_iff`: the action on
  {forward_lean (ns := TauCeti.ForcedDiscrete)}`ForcedDiscrete M` is continuous exactly when the
  point stabilizers of the action on $`M` are open.

## Implementation notes

Mathlib's {forward_lean}`WithDiscreteTopology M` (that is, {forward_lean}`WithTopology M ⊥`) also
puts the discrete topology on a copy of $`M`, but it is a one-field structure that transfers order
structure and no algebraic structure. A coefficient module needs the group structure and the action,
so this file uses a {lit}`def` synonym, as the other coefficient modules of the project do, and
transfers both with {name}`inferInstanceAs`.
-/

public section

namespace TauCeti

universe u

/-- *A type {lean}`M` with the discrete topology imposed.* It is a type synonym for {lean}`M`, so
the topology {lean}`(⊥ : TopologicalSpace (ForcedDiscrete M))` lives on it and no topology on
{lean}`M` itself is ever used. -/
@[expose] def ForcedDiscrete (M : Type u) : Type u := M

namespace ForcedDiscrete

variable (M : Type u)

instance : TopologicalSpace (ForcedDiscrete M) := ⊥

instance : DiscreteTopology (ForcedDiscrete M) := ⟨rfl⟩

instance [AddGroup M] : AddGroup (ForcedDiscrete M) := inferInstanceAs (AddGroup M)

instance [AddCommGroup M] : AddCommGroup (ForcedDiscrete M) := inferInstanceAs (AddCommGroup M)

variable [AddGroup M]

/-- The identification of {lean}`M` with {lean}`ForcedDiscrete M`. -/
@[expose] def addEquiv : M ≃+ ForcedDiscrete M := AddEquiv.refl M

section Monoid

variable {G : Type*} [Monoid G] [DistribMulAction G M]

instance : DistribMulAction G (ForcedDiscrete M) := inferInstanceAs (DistribMulAction G M)

variable {M} in
/-- The action of {lean}`G` on {lean}`ForcedDiscrete M` is the action on {lean}`M`. -/
@[simp]
theorem smul_addEquiv (g : G) (x : M) : g • addEquiv M x = addEquiv M (g • x) :=
  (rfl)

/-- The inverse of {name}`addEquiv` as an equivariant additive homomorphism. -/
def addEquivSymmHom : ForcedDiscrete M →+[G] M where
  toAddMonoidHom := (addEquiv M).symm.toAddMonoidHom
  map_smul' := (addEquiv M).symm_map_smul_of_map_smul fun g x ↦ (smul_addEquiv g x).symm

/-- The equivariant inverse acts by the inverse of {name}`addEquiv`. -/
@[simp]
theorem addEquivSymmHom_apply (x : ForcedDiscrete M) :
    addEquivSymmHom (G := G) M x = (addEquiv M).symm x := (rfl)

end Monoid

section Group

variable {G : Type*} [Group G] [DistribMulAction G M]

variable {M} in
/-- The stabilizer of a point of {lean}`ForcedDiscrete M` is the stabilizer of the point of
{lean}`M`. -/
@[simp]
theorem stabilizer_addEquiv (x : M) :
    MulAction.stabilizer G (addEquiv M x) = MulAction.stabilizer G x :=
  (rfl)

/-- *{lean}`ForcedDiscrete M` is a discrete {lean}`G`-module exactly when {lean}`G` acts on
{lean}`M` with open stabilizers.* -/
theorem continuousSMul_iff [TopologicalSpace G] [IsTopologicalGroup G] :
    ContinuousSMul G (ForcedDiscrete M) ↔
      ∀ x : M, IsOpen (MulAction.stabilizer G x : Set G) :=
  continuousSMul_iff_stabilizer_isOpen.trans (addEquiv M).forall_congr_right.symm

end Group

end ForcedDiscrete

end TauCeti
