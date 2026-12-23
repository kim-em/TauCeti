/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Log.NatCastAdd
import TauCeti.MeasureTheory.Integral.Exp.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Laplace integrals of exponential step functions

For a sequence $`a : \mathbb{N} \to \mathbb{C}`, this file collects elementary Laplace-integral and
boundedness properties of the exponential step function $`t \mapsto a \lfloor\exp t\rfloor_+`:

* on each step $`[\log n, \log (n + 1)]`, $`t \mapsto a(\lfloor\exp t\rfloor_+) \cdot \exp(-z t)` is
  interval integrable ({forward}`TauCeti.intervalIntegrable_floor_exp_mul_cexp_neg_mul`) and
  integrates to $`a(n) \cdot \int_{n}^{n+1} x^{-z-1}\,dx`
  ({forward}`TauCeti.intervalIntegral_floor_exp_mul_cexp_neg_mul`);
* on $`[0, \infty)`, $`t \mapsto a \lfloor\exp t\rfloor_+` is bounded by $`M` whenever $`a` is
  bounded by $`M` from $`n = 1` on ({forward}`TauCeti.norm_floor_exp_le`).
-/

public section

open MeasureTheory Set
open scoped Complex Interval

namespace TauCeti

/-- *The Laplace integral over one step.* For $`n \ne 0`, the step function
$`t \mapsto a \lfloor\exp t\rfloor_+` equals {lean}`a n` on $`(\log n, \log (n + 1))`, so its
Laplace integral over $`[\log n, \log (n + 1)]` is
{lean}`a n * ∫ x in (n : ℝ)..n + 1, (x : ℂ) ^ (-z - 1)`. -/
theorem intervalIntegral_floor_exp_mul_cexp_neg_mul (a : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    ∫ t in Real.log n..Real.log (n + 1), a ⌊Real.exp t⌋₊ * cexp (-z * t) =
      a n * ∫ x in (n : ℝ)..n + 1, (x : ℂ) ^ (-z - 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [intervalIntegral_ofReal_cpow_neg_sub_one hn' (by positivity),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le
    (Real.log_le_log hn' (by linarith)) fun t ht ↦ ?_
  rw [Real.floor_exp_eq_of_mem_Ioo ht]

/-- The step function $`t \mapsto a \lfloor\exp t\rfloor_+` times $`\exp(-z(t))` is interval
integrable on each step $`[\log n, \log (n + 1)]`, where for $`n \ne 0` it agrees with
$`a(n) \exp(-z t)` away from the endpoints (and for $`n = 0` the interval is degenerate). -/
theorem intervalIntegrable_floor_exp_mul_cexp_neg_mul (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ a ⌊Real.exp t⌋₊ * cexp (-z * t)) volume
      (Real.log n) (Real.log (n + 1)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  refine ((by fun_prop : Continuous fun t : ℝ ↦ a n * cexp (-z * t)).intervalIntegrable
    _ _).congr_uIoo fun t ht ↦ ?_
  rw [uIoo_of_le (Real.log_le_log hn' (by linarith))] at ht
  simp only [Real.floor_exp_eq_of_mem_Ioo ht]

/-- For $`0 \le t`, the step function $`t \mapsto a \lfloor\exp t\rfloor_+` only takes values
$`a(n)` with $`1 \le n`, so it is bounded by {lean}`M` when the coefficients are bounded by
{lean}`M` from $`n = 1` on. -/
theorem norm_floor_exp_le {a : ℕ → ℂ} {M : ℝ} (hbound : ∀ n, 1 ≤ n → ‖a n‖ ≤ M)
    {t : ℝ} (ht : t ∈ Ici 0) :
    ‖a ⌊Real.exp t⌋₊‖ ≤ M :=
  hbound _ (Nat.le_floor (by simpa using Real.one_le_exp (mem_Ici.mp ht)))

end TauCeti
