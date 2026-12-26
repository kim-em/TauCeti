/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuous actions on universe lifts

$`M` acts on {forward_lean}`ULift X` through {name}`ULift.down` ({name}`ULift.smul_down`), and
{forward_lean}`ULift X` carries the topology induced by {name}`ULift.down`. So the action of $`M` on
{forward_lean}`ULift X` is jointly continuous whenever the action on $`X` is. Mathlib already lifts
the acting monoid ({name}`ContinuousSMul` for {forward_lean}`ULift M` acting on $`X`); this file
lifts the space acted on.
-/

public section

universe u v w

namespace ULift

variable {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]

/-- {lean}`M` acts jointly continuously on {lean}`ULift X` whenever it acts jointly continuously on
{lean}`X`. -/
@[to_additive /-- {lean}`M` acts jointly continuously by addition on {lean}`ULift X` whenever it
acts jointly continuously by addition on {lean}`X`. -/]
instance continuousSMul [SMul M X] [ContinuousSMul M X] : ContinuousSMul M (ULift.{w} X) :=
  -- `ULift.down` is an inducing map that carries the action on `ULift X` to the action on `X`.
  ⟨Topology.IsEmbedding.uliftDown.isInducing.continuous_iff.2 <| by
    simp only [Function.comp_def, ULift.smul_down]
    fun_prop⟩

end ULift
