/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Data.ZMod.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The trivial action of a monoid on {forward_lean}`ZMod n`

The trivial action $`g \cdot m = m` of a monoid $`F` on {forward_lean}`ZMod n`, as a
{name}`DistribMulAction`. Statements about cohomology with trivial
{forward_lean}`ZMod n`-coefficients (for instance $`H^1(G, \mathbb{F}_p)` and
$`H^2(G, \mathbb{F}_p)` of a profinite group $`G`) need an action of $`F` on {forward_lean}`ZMod n`
to form the coefficient module; when no action of $`F` appears in the conclusion, they install this
one locally, either by {tactic}`let := trivialZModAction n F` or by
{lit}`attribute [local instance] trivialZModAction`.

Since the action is trivial by definition, its triviality hypothesis
$`\forall g\, m,\ g \cdot m = m` is {lean}`fun _ _ ↦ rfl`, and for a topological monoid $`F` the
continuity of the action is the continuity of the second projection $`(g, m) \mapsto m`. For
$`n = 0` it is the trivial action on the integers.

## Main definitions

* {forward}`TauCeti.trivialZModAction`: the trivial action of a monoid on {forward_lean}`ZMod n`.
-/

public section

namespace TauCeti

/-- The trivial action $`g \cdot m = m` of a monoid {lean}`F` on {lean}`ZMod n`: the coefficient
action for cohomology with trivial {lean}`ZMod n`-coefficients. -/
abbrev trivialZModAction (n : ℕ) (F : Type*) [Monoid F] : DistribMulAction F (ZMod n) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

end TauCeti
