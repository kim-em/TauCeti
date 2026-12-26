/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A submodule of a topological module is a topological module

A submodule carries the subspace topology. Of the three continuity classes that make that
topology a module topology, Mathlib supplies *two outright* and *one under extra hypotheses*:

* {name}`SMulMemClass.continuousSMul` gives the jointly continuous action $`A \times p \to p` on any
  {name}`SetLike` subobject, with no side conditions beyond the ambient {name}`ContinuousSMul` of
  $`A` on $`M`.
* the unnamed {name}`SetLike` instance {name}`instContinuousConstSMulSubtypeMem` of
  {module}`Mathlib.Topology.Algebra.Module.Basic` gives {name}`ContinuousConstSMul` of $`A` on
  $`p` for any subobject closed under the action, asking only {name}`ContinuousConstSMul` of
  $`A` on $`M` and no topology on the scalars.
* {name}`Submodule.isTopologicalAddGroup` gives {name}`ContinuousAdd` on $`p`, but only for a
  {forward_lean}`Ring A` acting on an {forward_lean}`AddCommGroup M` that is already a topological
  _group_.

The submodule continuity instance below fills the remaining gap: *{name}`ContinuousAdd` at the
generality of its own class*. An {name}`AddCommMonoid` ambient with {name}`ContinuousAdd` is outside
{name}`Submodule.isTopologicalAddGroup`'s hypotheses, and {name}`AddSubmonoid.continuousAdd`, which
is at the right generality, is not keyed on {name}`Submodule`.

## Main results

* {forward}`Submodule.continuousAdd`: addition on $`p` is continuous, asking only
  {name}`ContinuousAdd` of the ambient module rather than a topological group structure.
* {forward}`AddSubgroup.discreteTopology_toIntSubmodule`: the $`\mathbb{Z}`-submodule of a discrete
  additive subgroup is discrete, so that a discrete subgroup can be fed to the $`\mathbb{Z}`-lattice
  API.
* {forward}`Submodule.discreteTopology_toAddSubgroup`: conversely, the additive subgroup of a
  discrete submodule is discrete, so that the quotient group by a lattice carries the manifold
  structure of a quotient by a discrete subgroup.
* {forward}`Submodule.instDiscreteTopologyProd`: the product of two discrete submodules is discrete.
* {forward}`Submodule.prodContEquiv`: a product submodule is continuously linearly equivalent to
  the product of its submodules.
* {forward}`ContinuousLinearEquiv.comap_topologicalClosure`: the preimage of the closure of a
  submodule under a continuous linear equivalence is the closure of its preimage.
-/

public section

namespace Submodule

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [TopologicalSpace M] [Module A M]

/-- *Addition on a submodule is continuous.* Mathlib has this for an {name}`AddSubmonoid`, and for a
{name}`Submodule` only through {name}`Submodule.isTopologicalAddGroup`, which needs the ambient
module to be a topological group. A {name}`ContinuousAdd` ambient is enough. -/
instance continuousAdd [ContinuousAdd M] (p : Submodule A M) : ContinuousAdd p :=
  inferInstanceAs (ContinuousAdd p.toAddSubmonoid)

variable {N : Type*} [AddCommMonoid N] [TopologicalSpace N] [Module A N]

/-- The product submodule, with its subspace topology, is continuously linearly equivalent
to the product of the two submodules. -/
def prodContEquiv (p : Submodule A M) (q : Submodule A N) : p.prod q ≃L[A] p × q where
  __ := p.prodEquiv q
  continuous_toFun :=
    (continuous_subtypeVal.fst.subtype_mk _).prodMk (continuous_subtypeVal.snd.subtype_mk _)
  continuous_invFun :=
    ((continuous_fst.subtypeVal).prodMk (continuous_snd.subtypeVal)).subtype_mk _

/-- The first coordinate of the product-submodule comparison is the original first coordinate. -/
@[simp]
theorem coe_prodContEquiv_apply_fst (p : Submodule A M) (q : Submodule A N) (x : p.prod q) :
    ((p.prodContEquiv q x).1 : M) = (x : M × N).1 := (rfl)

/-- The second coordinate of the product-submodule comparison is the original second coordinate. -/
@[simp]
theorem coe_prodContEquiv_apply_snd (p : Submodule A M) (q : Submodule A N) (x : p.prod q) :
    ((p.prodContEquiv q x).2 : N) = (x : M × N).2 := (rfl)

/-- The inverse product-submodule comparison preserves the pair of underlying vectors. -/
@[simp]
theorem coe_prodContEquiv_symm_apply (p : Submodule A M) (q : Submodule A N) (x : p × q) :
    ((p.prodContEquiv q).symm x : M × N) = ((x.1 : M), (x.2 : N)) := (rfl)

end Submodule

/-- *The $`\mathbb{Z}`-submodule of a discrete additive subgroup is discrete*: the two carry the
same subspace topology. -/
instance AddSubgroup.discreteTopology_toIntSubmodule {M : Type*} [AddCommGroup M]
    [TopologicalSpace M] (H : AddSubgroup M) [DiscreteTopology H] :
    DiscreteTopology H.toIntSubmodule :=
  inferInstanceAs (DiscreteTopology H)

/-- *The additive subgroup of a discrete submodule is discrete*: the two carry the same
subspace topology. -/
instance Submodule.discreteTopology_toAddSubgroup {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [TopologicalSpace M] (p : Submodule R M) [DiscreteTopology p] :
    DiscreteTopology p.toAddSubgroup :=
  inferInstanceAs (DiscreteTopology p)

/-- The product of two discrete submodules is a discrete submodule of the product module. -/
instance Submodule.instDiscreteTopologyProd {R M M₂ : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [TopologicalSpace M] [AddCommMonoid M₂] [Module R M₂] [TopologicalSpace M₂]
    (p : Submodule R M) (q : Submodule R M₂) [DiscreteTopology p] [DiscreteTopology q] :
    DiscreteTopology (p.prod q) :=
  DiscreteTopology.of_continuous_injective (p.prodContEquiv q).continuous
    (p.prodContEquiv q).injective

namespace ContinuousLinearEquiv

variable {R R₂ M N : Type*} [Semiring R] [Semiring R₂] {σ : R →+* R₂} {σ' : R₂ →+* R}
  [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
  [AddCommMonoid M] [TopologicalSpace M] [Module R M] [ContinuousAdd M] [ContinuousConstSMul R M]
  [AddCommMonoid N] [TopologicalSpace N] [Module R₂ N] [ContinuousAdd N]
  [ContinuousConstSMul R₂ N]

/-- The preimage of the closure of a submodule under a continuous (semi)linear equivalence is the
closure of its preimage: the submodule form of {name}`Homeomorph.preimage_closure`. -/
theorem comap_topologicalClosure (e : M ≃SL[σ] N) (p : Submodule R₂ N) :
    p.topologicalClosure.comap (e : M →ₛₗ[σ] N) =
      (p.comap (e : M →ₛₗ[σ] N)).topologicalClosure :=
  SetLike.coe_injective (e.toHomeomorph.preimage_closure p)

end ContinuousLinearEquiv
