/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.GraphTwisted
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.DiagramAutomorphism
import scripts.DocRoles

set_option doc.verso true

/-!
# The root-datum graph automorphism of a graph-twisted index

The graph part of the Steinberg endomorphism of a graph-twisted finite group of Lie type is the
automorphism of the pinned Chevalley--Demazure group scheme which the isomorphism theorem for pinned
groups produces from an automorphism of its root datum. This file supplies that root-datum
automorphism for every {name}`TauCeti.GraphTwistedIndex`, by feeding the pinned diagram permutation
{name}`TauCeti.GraphTwistedIndex.diagramPerm` into
{name}`TauCeti.DynkinType.diagramAut`.

The two inputs are already pinned, and the only step taken here is to read one as the other. The
index supplies a permutation of the Bourbaki-numbered nodes together with the proof that it
preserves the Cartan matrix, and the root-datum construction consumes exactly a member of the
symmetry group {name}`TauCeti.DynkinType.diagramSymmetry` of that matrix. That reading is
{forward}`TauCeti.GraphTwistedIndex.diagramPerm_mem_diagramSymmetry`, and it is essentially the only
thing this file adds to the general construction: with it and the defining equation
{forward}`TauCeti.GraphTwistedIndex.datumGraphAut_def` in hand a consumer applies the
{name}`TauCeti.DynkinType` lemmas about {name (full := TauCeti.DynkinType.diagramAut)}`diagramAut`
directly, so none of them is restated here. The order relation of the resulting automorphism is the
image of {name}`TauCeti.GraphTwistedIndex.diagramPerm_pow_twistOrder`, so $`\gamma^2 = 1` on
$`{}^2A_n`, $`{}^2D_n` and $`{}^2E_6` and $`\gamma^3 = 1` on $`{}^3D_4` hold of the root datum
before any group scheme is built. On an untwisted family the permutation is the identity and so is
the automorphism. Nothing about a group scheme, its points, or a finite group is asserted.

## Main declarations

* {forward}`TauCeti.GraphTwistedIndex.diagramPerm_mem_diagramSymmetry`: the diagram permutation of
  an index is a symmetry of the Cartan matrix of its Dynkin type.
* {forward}`TauCeti.GraphTwistedIndex.datumGraphAut`: the resulting automorphism of the pinned
  simply connected root datum.
* {forward}`TauCeti.GraphTwistedIndex.datumGraphAut_def`: its defining equation, which is how a
  consumer reaches the general lemmas below.
* {forward}`TauCeti.GraphTwistedIndex.datumGraphAut_pow_twistOrder`: its order relation.
-/

public section

namespace TauCeti.GraphTwistedIndex

variable (d : GraphTwistedIndex)

/-- The diagram permutation of a graph-twisted index is a symmetry of the Cartan matrix of its
Dynkin type, which is the form in which {name}`TauCeti.DynkinType.diagramAut` consumes it. -/
theorem diagramPerm_mem_diagramSymmetry :
    d.diagramPerm ∈ d.val.dynkinType.diagramSymmetry :=
  DynkinType.mem_diagramSymmetry_iff.mpr d.cartanMatrix_diagramPerm

noncomputable section

/-- *The graph automorphism of the pinned simply connected root datum* attached to a graph-twisted
index: the automorphism realizing its pinned diagram permutation. It is the identity on an untwisted
family, where that permutation is the identity. -/
def datumGraphAut :
    (d.val.dynkinType.simplyConnectedRootDatum d.val.dynkinType_valid).Aut :=
  DynkinType.diagramAut d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry

/-- *The defining equation of the root-datum graph automorphism.* The body of {name}`datumGraphAut`
is not exposed, so this is what lets a consumer rewrite it into
{name}`TauCeti.DynkinType.diagramAut` and then apply the general lemmas about that construction at
$`\sigma` equal to {lean}`d.diagramPerm`. -/
theorem datumGraphAut_def : d.datumGraphAut =
    DynkinType.diagramAut d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry := by
  rw [datumGraphAut]

/-- *The order relation of the root-datum graph automorphism.* This is $`\gamma^2 = 1` for
$`{}^2A_n`, $`{}^2D_n` and $`{}^2E_6`, $`\gamma^3 = 1` for $`{}^3D_4`, and the trivial relation on
an untwisted family, all read off the twist order recorded by the index. -/
@[simp] theorem datumGraphAut_pow_twistOrder : d.datumGraphAut ^ d.twistOrder = 1 :=
  DynkinType.diagramAut_pow_eq_one d.val.dynkinType_valid d.diagramPerm_mem_diagramSymmetry
    d.diagramPerm_pow_twistOrder

end

end TauCeti.GraphTwistedIndex
