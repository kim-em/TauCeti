/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Topology.UnitInterval
import scripts.DocRoles

set_option doc.verso true

/-!
# The unit interval inside the nonnegative reals

Facts about {name}`unitInterval.toNNReal`, the inclusion of the unit interval into the
nonnegative reals: its values are at most one, it sends the reversal $`\sigma s` to $`1 - s`, and
clamping a real $`t` to the unit interval with {name}`Set.projIcc` and reading it back in
$`\mathbb{R}\ge0` gives $`\min(\operatorname{toNNReal}(t), 1)` (so {forward_lean}`min t 1` for
$`t : \mathbb{R}\ge0`). The lemma {forward}`unitInterval.coe_toNNReal_symm` computes the reversal
after coercion to $`\mathbb{R}\ge0\infty`. The nonnegative real formulas let paths parametrized by
the unit interval be reparametrized by a nonnegative time, as in
{module -checked}`TauCeti.Topology.PathSpace.Moore.Comparison.Basic`.
-/

public section

open scoped NNReal ENNReal
open Set

namespace unitInterval

/-- The inclusion of the unit interval into $`\mathbb{R}\ge0` takes values at most one. -/
@[simp]
theorem toNNReal_le_one (s : I) : toNNReal s ≤ 1 :=
  NNReal.coe_le_one.1 (le_one s)

/-- The inclusion of the unit interval into $`\mathbb{R}\ge0` sends the reversal {lean}`σ s` to
$`1 - s`. -/
theorem toNNReal_symm (s : I) : toNNReal (σ s) = 1 - toNNReal s :=
  eq_tsub_of_add_eq (toNNReal_symm_add_toNNReal s)

/-- The reversal {lean}`σ s`, read in $`\mathbb{R}\ge0\infty`, is
{lean}`ENNReal.ofReal (1 - (s : ℝ))`. Not a simp rule: keeping the coercion lets
{name}`ENNReal.toNNReal_coe` simplify Bernoulli atom masses. -/
theorem coe_toNNReal_symm (s : I) : (toNNReal (σ s) : ℝ≥0∞) = ENNReal.ofReal (1 - (s : ℝ)) := by
  rw [← ENNReal.ofReal_coe_nnreal, coe_toNNReal, coe_symm_eq]

/-- Clamping a real {lean}`t` to the unit interval, read back in $`\mathbb{R}\ge0`, is
{lean}`min t.toNNReal 1`. -/
@[simp]
theorem toNNReal_projIcc (t : ℝ) :
    toNNReal (projIcc 0 1 zero_le_one t) = min t.toNNReal 1 := by
  ext
  simp only [coe_toNNReal, coe_projIcc, NNReal.coe_min, Real.coe_toNNReal', NNReal.coe_one]
  grind

end unitInterval
