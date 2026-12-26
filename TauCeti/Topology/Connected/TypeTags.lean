/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Connectedness through the type tags

The topologies of {forward_lean}`Additive X` and {forward_lean}`Multiplicative X` are that of $`X`,
so they are preconnected or connected when $`X` is. These instances let a connected additive group,
such as a torus $`(\mathbb{R} / 2\pi\mathbb{Z})^\iota` or the line $`\mathbb{R}`, act through its
multiplicative copy in the Lie group results, which are stated for multiplicative groups. They
mirror Mathlib's {name}`CompactSpace` and
{name (scope := "Mathlib.Topology.Connected.TotallyDisconnected")}`TotallyDisconnectedSpace`
instances on the type tags.
-/

public section

namespace TauCeti

variable {X : Type*} [TopologicalSpace X]

instance [PreconnectedSpace X] : PreconnectedSpace (Additive X) := ‹PreconnectedSpace X›

instance [PreconnectedSpace X] : PreconnectedSpace (Multiplicative X) := ‹PreconnectedSpace X›

instance [ConnectedSpace X] : ConnectedSpace (Additive X) := ‹ConnectedSpace X›

instance [ConnectedSpace X] : ConnectedSpace (Multiplicative X) := ‹ConnectedSpace X›

end TauCeti
