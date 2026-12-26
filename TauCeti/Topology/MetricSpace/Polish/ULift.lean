/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Polish
import scripts.DocRoles

set_option doc.verso true

/-!
# Universe lifts of Polish spaces

{forward_lean}`ULift X` carries the topology induced by {name}`ULift.down`, a closed embedding onto
$`X`, so it is Polish whenever $`X` is. This moves a Polish space to a higher universe, as when a
statement quantifies over Polish spaces of one fixed universe.
-/

public section

universe u w

namespace ULift

/-- The universe lift of a Polish space is Polish. -/
instance polishSpace {X : Type u} [TopologicalSpace X] [PolishSpace X] :
    PolishSpace (ULift.{w} X) :=
  Topology.IsClosedEmbedding.uliftDown.polishSpace

end ULift
