/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Weak
import scripts.DocRoles

set_option doc.verso true

/-!
# Values of the extended distance on the extended reals

Mathlib makes {name}`EReal` a weak extended metric space ({name}`instWeakEMetricSpaceEReal`), so
{name}`edist` on {name}`EReal`, with values in $`\mathbb{R}\ge0\infty`, is symmetric, vanishes
exactly on equal arguments and satisfies the triangle inequality ({name}`edist_comm`,
{name}`edist_eq_zero`, {name}`edist_triangle`). This file computes its values: it is $`|x - y|` on
real arguments and $`\top` when the arguments differ and one of them is $`\bot` or $`\top`, so
$`\bot` and $`\top` are isolated points. It is the coordinatewise distance from which the distances
between points of persistence diagrams are built.

## Main results

* {forward}`EReal.edist_coe_coe`: on real arguments the extended distance is $`|x - y|`.
* {forward}`EReal.edist_eq_top_iff`: the extended distance is infinite exactly between distinct
  arguments one of which is infinite.
-/

public section

noncomputable section

open scoped ENNReal

namespace EReal

/-- On real arguments the extended distance on {name}`EReal` is $`|x - y|`. -/
@[simp]
theorem edist_coe_coe (x y : ℝ) : edist (x : EReal) y = ENNReal.ofReal |x - y| := by
  rw [← Real.dist_eq, ← edist_dist]
  rfl

/-- $`\top` is at infinite distance from every real. -/
@[simp]
theorem edist_top_coe (x : ℝ) : edist (⊤ : EReal) x = ⊤ :=
  rfl

/-- Every real is at infinite distance from $`\top`. -/
@[simp]
theorem edist_coe_top (x : ℝ) : edist (x : EReal) ⊤ = ⊤ :=
  rfl

/-- $`\bot` is at infinite distance from every real. -/
@[simp]
theorem edist_bot_coe (x : ℝ) : edist (⊥ : EReal) x = ⊤ :=
  rfl

/-- Every real is at infinite distance from $`\bot`. -/
@[simp]
theorem edist_coe_bot (x : ℝ) : edist (x : EReal) ⊥ = ⊤ :=
  rfl

/-- $`\top` and $`\bot` are at infinite distance. -/
@[simp]
theorem edist_top_bot : edist (⊤ : EReal) ⊥ = ⊤ :=
  rfl

/-- $`\bot` and $`\top` are at infinite distance. -/
@[simp]
theorem edist_bot_top : edist (⊥ : EReal) ⊤ = ⊤ :=
  rfl

/-- The extended distance on {name}`EReal` is infinite exactly between distinct arguments one of
which is infinite. -/
theorem edist_eq_top_iff {a b : EReal} :
    edist a b = ⊤ ↔ a ≠ b ∧ (a = ⊤ ∨ a = ⊥ ∨ b = ⊤ ∨ b = ⊥) := by
  induction a using EReal.rec <;> induction b using EReal.rec <;> simp

end EReal
