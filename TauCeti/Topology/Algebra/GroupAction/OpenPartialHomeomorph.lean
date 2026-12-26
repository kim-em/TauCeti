/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.GroupTheory.GroupAction.SubMulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Partial homeomorphisms that are equivariant on an invariant source

Let a group $`G` act on $`X` and $`Y`, and let $`\Phi` be an open partial homeomorphism from $`X` to
$`Y` whose source is $`G`-invariant, as for the equivariant normal forms of the slice theorem. This
file reads such a $`\Phi` through orbit spaces.

* The invariant source of $`\Phi` is an open $`G`-invariant subset of $`X`
  ({forward}`OpenPartialHomeomorph.sourceSubMulAction`). Together with
  {name (scope := "TauCeti.Topology.Algebra.GroupAction.Quotient")}`SubMulAction.isOpenEmbedding_orbitRelQuotientMap_inclusionOfLE_inf`,
  this identifies the part of the orbit space $`Z / G` of an invariant subset $`Z` that $`\Phi` sees
  with an open subset of $`Z / G`.
* On an invariant subset $`S` of its source on which $`\Phi` is equivariant, the restriction
  {name}`SubMulAction.restrictMulActionHom` of $`\Phi` is a topological embedding
  ({forward}`OpenPartialHomeomorph.isEmbedding_restrictMulActionHom`), so it descends to an
  embedding of orbit spaces
  ({name (scope := "TauCeti.Topology.Algebra.GroupAction.Quotient")}`MulActionHom.isEmbedding_orbitRelQuotientMap`).
-/

public section

open Topology

namespace OpenPartialHomeomorph

variable {G X Y : Type*} [SMul G X] [TopologicalSpace X] [TopologicalSpace Y]
  (Φ : OpenPartialHomeomorph X Y)

/-- The source of an open partial homeomorphism {lean}`Φ`, when it is {lean}`G`-invariant, as a
{lean}`G`-invariant subset of {lean}`X`. -/
def sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) : SubMulAction G X where
  carrier := Φ.source
  smul_mem' g _ hx := h g _ hx

@[simp]
theorem coe_sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) :
    (Φ.sourceSubMulAction h : Set X) = Φ.source :=
  (rfl)

@[simp]
theorem mem_sourceSubMulAction {h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source} {x : X} :
    x ∈ Φ.sourceSubMulAction h ↔ x ∈ Φ.source :=
  Iff.rfl

/-- The source of {lean}`Φ` is open, as an invariant subset of {lean}`X`. -/
theorem isOpen_sourceSubMulAction (h : ∀ g : G, ∀ x ∈ Φ.source, g • x ∈ Φ.source) :
    IsOpen (Φ.sourceSubMulAction h : Set X) :=
  Φ.open_source

/-- On an invariant subset {lean}`S` of its source on which it is equivariant, an open partial
homeomorphism restricts to an equivariant topological embedding {lean}`S →[G] Y`. -/
theorem isEmbedding_restrictMulActionHom [SMul G Y] {S : SubMulAction G X}
    (hS : (S : Set X) ⊆ Φ.source) (hΦ : ∀ g : G, ∀ x ∈ S, Φ (g • x) = g • Φ x) :
    IsEmbedding (S.restrictMulActionHom Φ hΦ) := by
  convert Φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hS) using 1
  ext x
  exact S.restrictMulActionHom_apply Φ hΦ x

end OpenPartialHomeomorph
