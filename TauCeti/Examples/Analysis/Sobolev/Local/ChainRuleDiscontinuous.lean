/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.FirstOrder.NormRpow
import scripts.DocRoles

set_option doc.verso true

/-!
# Check: the chain rule for $`W^{1,p}_{\mathrm{loc}}` needs a continuous inner map

On $`\mathbb{R}^2`, the function $`u(x) = |x|^{-1/4}` is unbounded near the origin. For
$`1 \le p < \infty` and an open set $`\Omega` containing the origin, $`u` is in
$`W^{1,p}_{\mathrm{loc}}(\Omega)` exactly when $`p < 8/5`
({forward}`TauCeti.Examples.memW1pLoc_norm_rpow_neg_one_div_four_iff`), while its square
$`u^2 = |x|^{-1/2}`, whose derivative has size $`|x|^{-3/2}`, is in
$`W^{1,p}_{\mathrm{loc}}(\Omega)` exactly when $`p < 4/3`
({forward}`TauCeti.Examples.memW1pLoc_sq_norm_rpow_neg_one_div_four_iff`). So for
$`4/3 \le p < 8/5`, for instance $`p = 3/2`, composition with the smooth map $`g(y) = y^2` does not
preserve $`W^{1,p}_{\mathrm{loc}}(\mathbb{R}^2)`
({forward}`TauCeti.Examples.memW1pLoc_and_not_memW1pLoc_sq_norm_rpow`): the chain rule
{name (scope := "TauCeti.Analysis.Sobolev.Local.FirstOrder.ChainRule")}`TauCeti.MemW1pLoc.contDiffOn_comp`
for $`C^1` outer maps without a bound on $`dg` needs the continuity of the inner map.
-/

public section

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace TauCeti.Examples

variable {p : ℝ≥0∞}

private theorem toReal_lt_iff (hp : p ≠ ∞) {a b : ℕ} (hb : b ≠ 0) :
    p.toReal < (a / b : ℝ) ↔ p < (a / b : ℝ≥0∞) := by
  rw [← ENNReal.toReal_lt_toReal hp (ENNReal.div_ne_top (by simp) (by simpa using hb)),
    ENNReal.toReal_div]
  simp

/-- $`|x|^{-1/4}` is in $`W^{1,p}_{\mathrm{loc}}` near the origin of $`\mathbb{R}^2` exactly when
$`p < 8/5`. -/
theorem memW1pLoc_norm_rpow_neg_one_div_four_iff (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    MemW1pLoc p Ω (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-1 / 4 : ℝ)) ↔ p < 8 / 5 := by
  rw [memW1pLoc_norm_rpow_iff hp1 hp h0 (by norm_num), finrank_euclideanSpace_fin]
  have := toReal_lt_iff hp (a := 8) (b := 5) (by norm_num)
  push_cast at this
  rw [← this]
  constructor <;> intro h <;> linarith

/-- $`(|x|^{-1/4})^2 = |x|^{-1/2}` is in $`W^{1,p}_{\mathrm{loc}}` near the origin of
$`\mathbb{R}^2` exactly when $`p < 4/3`. -/
theorem memW1pLoc_sq_norm_rpow_neg_one_div_four_iff (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω) :
    MemW1pLoc p Ω (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ (-1 / 4 : ℝ)) ^ 2) ↔
      p < 4 / 3 := by
  have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ (-1 / 4 : ℝ)) ^ 2) =
      fun x ↦ ‖x‖ ^ (-1 / 2 : ℝ) := by
    funext x
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg x)]
    norm_num
  rw [hsq, memW1pLoc_norm_rpow_iff hp1 hp h0 (by norm_num), finrank_euclideanSpace_fin]
  have := toReal_lt_iff hp (a := 4) (b := 3) (by norm_num)
  push_cast at this
  rw [← this]
  constructor <;> intro h <;> linarith

/-- *Check: squaring does not preserve $`W^{1,3/2}_{\mathrm{loc}}(\mathbb{R}^2)`.*
$`u(x) = |x|^{-1/4}` is in $`W^{1,3/2}_{\mathrm{loc}}(\mathbb{R}^2)`, but $`u^2` is not. -/
theorem memW1pLoc_and_not_memW1pLoc_sq_norm_rpow :
    MemW1pLoc (3 / 2) ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-1 / 4 : ℝ)) ∧
      ¬ MemW1pLoc (3 / 2) ⊤
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ (-1 / 4 : ℝ)) ^ 2) := by
  have hp1 : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
    norm_num
  have hp : (3 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (⊤ : Opens _) := trivial
  rw [memW1pLoc_norm_rpow_neg_one_div_four_iff hp1 hp h0,
    memW1pLoc_sq_norm_rpow_neg_one_div_four_iff hp1 hp h0, not_lt,
    ← ENNReal.toReal_lt_toReal hp (ENNReal.div_ne_top (by norm_num) (by norm_num)),
    ← ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by norm_num) (by norm_num)) hp]
  simp only [ENNReal.toReal_div]
  norm_num

end TauCeti.Examples
