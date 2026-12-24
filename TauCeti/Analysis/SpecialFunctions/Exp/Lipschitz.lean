/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential of a Lipschitz function

On $`(-\infty, M]` the real exponential is $`\exp M`-Lipschitz ({name}`Real.abs_exp_sub_exp_le`).
Hence if $`f` is $`K`-Lipschitz on $`s` and bounded above by $`M` there, then $`\exp \circ f` is
$`\exp M \cdot K`-Lipschitz on $`s` ({forward}`LipschitzOnWith.rexp_of_le`).
-/

public section

open Real
open scoped NNReal

/-- *The exponential of a Lipschitz function.* If {lean}`f` is {lean}`K`-Lipschitz on {lean}`s` and
bounded above by {lean}`M` there, then $`\exp \circ f` is {lean}`exp M * K`-Lipschitz on {lean}`s`.
-/
theorem LipschitzOnWith.rexp_of_le {X : Type*} [PseudoMetricSpace X] {f : X → ℝ} {s : Set X}
    {K : ℝ≥0} {M : ℝ} (hf : LipschitzOnWith K f s) (hM : ∀ x ∈ s, f x ≤ M) :
    LipschitzOnWith ((exp M).toNNReal * K) (fun x => exp (f x)) s :=
  .of_dist_le_mul fun x hx z hz => by
    rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ (exp_pos M).le, mul_assoc]
    refine (abs_exp_sub_exp_le (hM x hx) (hM z hz)).trans ?_
    rw [← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (hf.dist_le_mul x hx z hz) (exp_pos M).le
