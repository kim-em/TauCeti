/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded.Basic
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Continuous
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous homomorphisms out of a compact coefficient module

Let $`X` be a topological representation of $`G` over $`\mathbb{Z}` whose underlying module $`P` is
compact, such as a profinite $`G`-module, and let $`A` be a discrete $`G`-module. The group
$`\operatorname{Hom}_{\mathrm{cts}}(P, A)` of continuous homomorphisms
{name}`TauCeti.ContinuousInternalHom` applied to $`G`, $`P` and $`A`, with the compact-open topology
and the conjugation action $`(g \cdot f)(x) = g \cdot f(g^{-1} \cdot x)`, is then discrete, so it
enters continuous cohomology as the discrete module
$`\operatorname{ofDiscreteModule}_{\mathbb{Z}, G}(\operatorname{Hom}_{\mathrm{cts}}(P, A))`. When
$`G` acts jointly continuously on $`P` and on $`A`, the conjugation action is jointly continuous as
well, so that module is smooth ({name}`TauCeti.ofDiscreteModule_isSmoothDiscrete`).

This file packages evaluation $`\operatorname{Hom}_{\mathrm{cts}}(P, A) \times P \to A` as a
coefficient pairing {forward}`TauCeti.ContinuousInternalHom.evalTopPairing`. It is jointly
continuous because $`\operatorname{Hom}_{\mathrm{cts}}(P, A)` is discrete and each $`f` is
continuous, so the Alexander–Whitney cup product of homogeneous cochains
({name}`TauCeti.TopPairing.cupCochain`, with its Leibniz rule) and the cup product
{name (scope := "TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology")}`TauCeti.TopPairing.cup`
of type $`H^j(G, \operatorname{Hom}_{\mathrm{cts}}(P, A)) \times H^i(G, P) \to H^{j+i}(G, A)` on
Mathlib's continuous cohomology apply to it; the opposite pairing ({name}`TauCeti.TopPairing.flip`)
puts the $`P`-valued cochains first. No finiteness of $`P` is needed. For infinite $`P` the
algebraic $`\operatorname{Hom}(P, A)` with the pointwise topology ({name}`TauCeti.PointwiseHom`)
could not take the place of $`\operatorname{Hom}_{\mathrm{cts}}(P, A)`, since that topology need not
be discrete.

The action of $`G` on $`P` is read off from the operators of $`X` ({name}`TopRep.distribMulAction`),
and {name}`TopRep.continuousConstSMul` records that each of them is continuous, as the conjugation
action requires.

## Main definitions

* {forward}`TauCeti.ContinuousInternalHom.evalTopPairing`: the evaluation pairing
  $`\operatorname{Hom}_{\mathrm{cts}}(P, A) \times X \to A` of topological representations.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Chapter I, §4, for
  cup products with an evaluation pairing, and Chapter II, §4, for
  $`\operatorname{Hom}_{\mathrm{cts}}(H^{ab}, A)`.
* J. S. Milne, _Arithmetic Duality Theorems_, 2nd ed., Notations and Conventions, for the
  continuous dual of a profinite abelian group.
-/

public section

open CategoryTheory

namespace TauCeti

namespace ContinuousInternalHom

attribute [local instance] TopRep.distribMulAction TopRep.continuousConstSMul

universe u

variable {G : Type u} [Group G] (X : TopRep.{u} ℤ G) [CompactSpace X.V]
  (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]

/-- *The evaluation pairing* $`\operatorname{Hom}_{\mathrm{cts}}(P, A) \times P \to A`,
$`(f, x) \mapsto f x`, for a compact representation {lean}`X` with underlying module $`P` and a
discrete {lean}`G`-module {lean}`A`, as a coefficient pairing of topological representations.
$`\operatorname{Hom}_{\mathrm{cts}}(P, A)` enters as a discrete module; the pairing is jointly
continuous because that module is discrete and each $`f` is continuous. -/
def evalTopPairing :
    TopPairing (ofDiscreteModule ℤ G (ContinuousInternalHom G X.V A)) X
      (ofDiscreteModule ℤ G A) where
  -- built with `LinearMap.mk₂` rather than `AddMonoidHom.toIntLinearMap₂`, because the
  -- `ℤ`-module structure of `X.V` is the one carried by `X`, which instance search does not find
  bil :=
    letI : Module ℤ X.V := X.hV2
    LinearMap.mk₂ ℤ (fun (f : ContinuousInternalHom G X.V A) (x : X.V) => f x)
      (fun f f' x => add_apply f f' x) (fun n f x => zsmul_apply n f x)
      (fun (f : ContinuousInternalHom G X.V A) x x' => map_add f x x')
      (fun n (f : ContinuousInternalHom G X.V A) x =>
        (congrArg f (int_smul_eq_zsmul X.hV2 n x)).trans (map_zsmul f n x))
  cont := continuous_prod_of_discrete_left.mpr fun (f : ContinuousInternalHom G X.V A) =>
    map_continuous f
  -- the operators of `ofDiscreteModule` and of `X` are the actions `g • ·`
  equivariant g (f : ContinuousInternalHom G X.V A) (x : X.V) :=
    smul_apply_smul g f x

variable {X A}

/-- The evaluation pairing evaluates. -/
@[simp]
theorem evalTopPairing_bil_apply (f : ContinuousInternalHom G X.V A) (x : X.V) :
    (evalTopPairing X A).bil f x = f x :=
  (rfl)

end ContinuousInternalHom

end TauCeti
