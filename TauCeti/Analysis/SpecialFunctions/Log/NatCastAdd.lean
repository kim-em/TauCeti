/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Logarithmic cutoffs along the natural numbers

The logarithms $`\log (N + c)` of the shifted natural numbers are positive for a real shift
$`c > 1`, and tend to $`+\infty` for any real shift $`c`. The logarithms $`\log n` cut
$`(0, \infty)` into the steps $`(\log n, \log (n + 1))`, on each of which the step function
$`t \mapsto \lfloor\exp t\rfloor_+` is constant, equal to $`n`. At the cutoffs $`\log (N + 1)`, the
truncated Laplace integral of $`t \mapsto a \lfloor\exp t\rfloor_+` is therefore the partial sum of
the Dirichlet series of $`a` plus the corresponding partial sum of a step correction.

## Main results

* {forward}`Real.log_natCast_add_pos` — $`\log (N + c)` is positive for every shift $`c > 1`.
* {forward}`Real.tendsto_log_natCast_add_atTop` — $`\log (N + c)` tends to
  {name (full := Filter.atTop)}`atTop` as $`N \to \infty`.
* {forward}`Real.floor_exp_eq_of_mem_Ioo` — $`\lfloor\exp t\rfloor_+ = n` for
  $`t \in (\log n, \log (n + 1))`.
* {forward}`Real.log_natFloor_exp_mem_Icc` — for $`t \ge 0`, taking the natural floor before taking
  the logarithm of $`\exp t` loses at most $`\log 2`.
* {forward}`Real.log_natCast_lcm_le` — {forward_lean (ns := Real)}`log (lcm m n) ≤ log m + log n`.
-/

public section

namespace Real

open Filter Set

/-- For a real shift $`c > 1`, {lean}`log (N + c)` is positive for every natural number {lean}`N`.
-/
theorem log_natCast_add_pos {c : ℝ} (hc : 1 < c) (N : ℕ) : 0 < log (N + c) :=
  log_pos (by linarith [N.cast_nonneg (α := ℝ)])

/-- For any real shift {lean}`c`, $`\log (N + c)` tends to $`+\infty` as the natural number $`N`
does. -/
theorem tendsto_log_natCast_add_atTop (c : ℝ) :
    Tendsto (fun N : ℕ ↦ log (N + c)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- On the open step {lean}`(log n, log (n + 1))`, the floor of {lean}`exp t` is {lean}`n`. For
$`n = 0` the step is empty. -/
theorem floor_exp_eq_of_mem_Ioo {n : ℕ} {t : ℝ}
    (ht : t ∈ Ioo (log n) (log (n + 1))) : ⌊exp t⌋₊ = n := by
  rcases n.eq_zero_or_pos with rfl | hn'
  · simp at ht
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  have hlo : (n : ℝ) < exp t := by simpa [exp_log hn] using exp_lt_exp.mpr ht.1
  have hhi : exp t < n + 1 := by
    simpa [exp_log (by positivity : (0 : ℝ) < n + 1)] using exp_lt_exp.mpr ht.2
  exact (Nat.floor_eq_iff (exp_pos t).le).mpr ⟨hlo.le, hhi⟩

/-- The logarithm of $`\lfloor\exp t\rfloor_+` for $`t \ge 0` is between {lean}`t - log 2` and
{lean}`t`. -/
theorem log_natFloor_exp_mem_Icc {t : ℝ} (ht : 0 ≤ t) :
    log (⌊exp t⌋₊ : ℝ) ∈ Icc (t - log 2) t := by
  have hn : (1 : ℝ) ≤ (⌊exp t⌋₊ : ℕ) := Nat.one_le_cast.mpr (by simpa using ht)
  have hn' : 0 < (⌊exp t⌋₊ : ℝ) := zero_lt_one.trans_le hn
  have h : exp t ≤ 2 * (⌊exp t⌋₊ : ℕ) := (Nat.lt_floor_add_one (exp t)).le.trans (by linarith)
  have hlo := log_le_log (exp_pos t) h
  rw [log_exp, log_mul two_ne_zero hn'.ne'] at hlo
  exact ⟨by linarith, (log_le_log hn' (Nat.floor_le (exp_nonneg t))).trans_eq (log_exp t)⟩

/-- The logarithm of a least common multiple is at most the sum of the two logarithms. -/
theorem log_natCast_lcm_le (m n : ℕ) : log (m.lcm n : ℕ) ≤ log m + log n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa using log_natCast_nonneg n
  rcases eq_or_ne n 0 with rfl | hn
  · simpa using log_natCast_nonneg m
  rw [← log_mul (by positivity) (by positivity), ← Nat.cast_mul]
  exact log_le_log (by simpa using Nat.lcm_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
    (Nat.cast_le.mpr (Nat.le_of_dvd (by positivity) (Nat.lcm_dvd_mul m n)))

end Real
