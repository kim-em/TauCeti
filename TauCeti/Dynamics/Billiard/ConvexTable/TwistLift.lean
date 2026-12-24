/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ClosedCylinder
public import TauCeti.Dynamics.TwistMap.TwistLift
import scripts.DocRoles

set_option doc.verso true

/-!
# The billiard map of a convex table is a twist map

Let $`\gamma` be a convex table of perimeter $`\mathcal{l}`, of class $`C^k` for some $`k \ge 1`,
and let $`F'`, defined as {name}`TauCeti.ConvexTable.closedBilliardLift` applied to $`T`, be its
billiard lift extended to the closed strip $`\mathbb{R} \times [0, \pi]`
({name}`TauCeti.ConvexTable.closedBilliardLift`). Then $`F'` is a positive twist lift with period
$`\mathcal{l}` ({forward}`TauCeti.ConvexTable.isTwistLift_closedBilliardLift`): it commutes with the
deck translation, is the identity on $`\delta = 0` and the deck translation on $`\delta = \pi`, and
its exit parameter $`s_1(s, \cdot)` is strictly increasing on $`[0, \pi]`. The statement is
topological and holds for every table of class $`C^1`.

The normalisation $`s < s_1 < s + \mathcal{l}` of the lift is the one for which the boundary maps
are the identity and the deck translation. The lift $`\tau_{\mathcal{l}}^{-1} \circ F'` is also a
twist lift, with boundary maps the inverse deck translation and the identity: it is
{forward}`TauCeti.ConvexTable.isTwistLift_closedBilliardLift` of $`T`, followed by
{name}`TauCeti.IsTwistLift.trans_stripDeck` at $`-1`
({name}`TauCeti.IsTwistLift.trans_stripDeck`).

## References

* A. Katok and B. Hasselblatt, _Introduction to the Modern Theory of Dynamical Systems_, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

open Set

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

/-- *The billiard map is a twist map.* The billiard lift of a convex table, extended to the
closed strip $`\mathbb{R} \times [0, \pi]`, is a positive twist lift with period {lean}`ℓ`. -/
theorem isTwistLift_closedBilliardLift : IsTwistLift ℓ T.closedBilliardLift where
  apply_add_period := T.closedBilliardLift_add_period
  snd_apply_of_eq_left p hp := by
    obtain ⟨s, δ⟩ := p
    obtain rfl : δ = ⟨0, le_rfl, Real.pi_pos.le⟩ := Subtype.ext hp
    simp
  snd_apply_of_eq_right p hp := by
    obtain ⟨s, δ⟩ := p
    obtain rfl : δ = ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ := Subtype.ext hp
    simp
  strictMono_fst_apply := T.strictMono_closedBilliardLift_fst

end ConvexTable

end TauCeti
