/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import scripts.DocRoles

set_option doc.verso true

/-!
# Lipschitz pairings with a constant vector

If $`f` is $`K`-Lipschitz on a set $`s`, then its pairing $`x \mapsto \langle f(x), y \rangle` with
a constant vector $`y` is $`\|y\|_+ \cdot K`-Lipschitz on $`s`
({forward}`LipschitzOnWith.inner_const`), by the Cauchy–Schwarz inequality.
-/

public section

open scoped NNReal InnerProductSpace

variable {α 𝕜 E : Type*} [PseudoEMetricSpace α] [RCLike 𝕜] [SeminormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- The pairing $`x \mapsto \langle f(x), y \rangle` of a {lean}`K`-Lipschitz function on {lean}`s`
with a constant vector {lean}`y` is $`\|y\|_+ \cdot K`-Lipschitz on {lean}`s`. -/
theorem LipschitzOnWith.inner_const {f : α → E} {K : ℝ≥0} {s : Set α}
    (hf : LipschitzOnWith K f s) (y : E) :
    LipschitzOnWith (‖y‖₊ * K) (fun x => ⟪f x, y⟫_𝕜) s := by
  have hy : LipschitzWith ‖y‖₊ fun v : E => ⟪v, y⟫_𝕜 := LipschitzWith.of_dist_le_mul fun v w => by
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_left, coe_nnNorm, mul_comm]
    exact norm_inner_le_norm _ _
  exact hy.comp_lipschitzOnWith hf
