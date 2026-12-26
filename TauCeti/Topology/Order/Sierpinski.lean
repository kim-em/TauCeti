/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Order
import Mathlib.Topology.Order.UpperLowerSetTopology
import scripts.DocRoles

set_option doc.verso true

/-!
# Closed points and irreducibility of the Sierpiński space

Mathlib equips {lean}`Prop` with the Sierpiński topology ({name}`sierpinskiSpace`), in which
{lean}`({True} : Set Prop)` is open ({name}`isOpen_singleton_true`). This file records the
complementary closed-point and irreducibility properties of {lean}`Prop`:
{lean}`({False} : Set Prop)` is closed, {lean}`({True} : Set Prop)` is dense (hence not closed), and
{lean}`Prop` is an irreducible space (hence connected via
{name (scope := "Mathlib.Topology.Connected.Basic")}`IrreducibleSpace.connectedSpace`).

## Main results

* {forward}`TauCeti.isClosed_singleton_false`: {lean}`({False} : Set Prop)` is closed in
  {lean}`Prop`.
* {forward}`TauCeti.not_isClosed_singleton_true`: {lean}`({True} : Set Prop)` is not closed in
  {lean}`Prop`.
* {forward}`TauCeti.irreducibleSpace_prop`: {lean}`Prop` with the Sierpiński topology is an
  irreducible space.
-/

public section

open Set Topology

namespace TauCeti

/-- In the Sierpiński space {lean}`Prop`, the singleton {lean}`({False} : Set Prop)` is closed. -/
@[simp]
theorem isClosed_singleton_false : IsClosed ({False} : Set Prop) := by
  simpa using isOpen_singleton_true.isClosed_compl

/-- In the Sierpiński space {lean}`Prop`, the open singleton {lean}`({True} : Set Prop)` is not
closed. -/
@[simp]
theorem not_isClosed_singleton_true : ¬ IsClosed ({True} : Set Prop) := fun h ↦
  false_ne_true <| mem_singleton_iff.1 <| h.closure_eq ▸
    (Topology.IsUpperSet.closure_singleton (a := True)).symm ▸ (bot_le : False ≤ True)

/-- The Sierpiński space {lean}`Prop` is irreducible, since {lean}`({True} : Set Prop)` is dense
(and hence it is connected, via the instance
{name (scope := "Mathlib.Topology.Connected.Basic")}`IrreducibleSpace.connectedSpace`).
-/
instance irreducibleSpace_prop : IrreducibleSpace Prop where
  toNonempty := inferInstance
  isPreirreducible_univ := by simpa using (isPreirreducible_singleton (x := True)).closure

end TauCeti

end
