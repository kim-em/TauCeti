/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import TauCeti.NumberTheory.ArithmeticFunction.Single
import scripts.DocRoles

set_option doc.verso true

/-!
# The L-series of functions supported at one index

For $`m \ne 0`, the L-series of the function with value $`c` at $`m` and $`0` elsewhere, as
{forward_lean (ns := TauCeti.LSeries)}`(Pi.single m c : ℕ → ℂ)` or as the arithmetic function
{forward_lean (ns := ArithmeticFunction)}`(ArithmeticFunction.single m c : ArithmeticFunction ℂ)`,
is the single term $`c m^{-s}`. For $`m = 0` both L-series are $`0`, because an L-series does not
see the value at $`0`. In every case they converge absolutely everywhere. For $`m \ne 0`, Dirichlet
convolution with
{forward_lean (ns := ArithmeticFunction)}`(ArithmeticFunction.single m c : ArithmeticFunction ℂ)`
moves the values of an arithmetic function $`F` to the multiples of $`m`
({name}`ArithmeticFunction.single_mul_apply`), so the L-series of
{forward_lean (ns := ArithmeticFunction)}`(single m c * F : ArithmeticFunction ℂ)` is $`c m^{-s}`
times that of $`F`, whether or not the latter converges.

## Main results

* {forward}`TauCeti.LSeries.LSeries_pi_single`,
  {forward}`TauCeti.LSeries.LSeriesSummable_pi_single`: the L-series of
  {forward_lean (ns := TauCeti.LSeries)}`(Pi.single m c : ℕ → ℂ)` is $`c m^{-s}` for $`m \ne 0`, and
  it converges absolutely everywhere.
* {forward}`ArithmeticFunction.LSeries_single`,
  {forward}`ArithmeticFunction.LSeriesSummable_single`: the same for
  {forward_lean (ns := ArithmeticFunction)}`(ArithmeticFunction.single m c : ArithmeticFunction ℂ)`.
* {forward}`ArithmeticFunction.LSeries_single_mul`:
  $`L(\operatorname{single}(m, c) * F, s) = c m^{-s} L(F, s)` for $`m \ne 0`.

## References

* T. M. Apostol, _Introduction to analytic number theory_, Chapter 11, for Dirichlet series.
-/

public section

open scoped LSeries.notation

namespace TauCeti.LSeries

/-- The L-series of the function with value {lean}`c` at $`m \ne 0` and $`0` elsewhere is
$`c m^{-s}`. -/
theorem LSeries_pi_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries (Pi.single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_single m fun n hn ↦ by simp [LSeries.term_def, Pi.single_eq_of_ne hn],
    LSeries.term_of_ne_zero hm, Pi.single_eq_same, Complex.cpow_neg, div_eq_mul_inv]

/-- The L-series of a function supported at one index converges absolutely everywhere. -/
theorem LSeriesSummable_pi_single (m : ℕ) (c s : ℂ) : LSeriesSummable (Pi.single m c) s :=
  summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by
    simp [LSeries.term_def, Pi.single_eq_of_ne (Finset.notMem_singleton.mp hn)]

end TauCeti.LSeries

namespace ArithmeticFunction

/-- The L-series of {lean}`single m c` is $`c m^{-s}`, for $`m \ne 0`. -/
theorem LSeries_single {m : ℕ} (hm : m ≠ 0) (c s : ℂ) :
    LSeries ↗(single m c) s = c * (m : ℂ) ^ (-s) := by
  rw [← TauCeti.LSeries.LSeries_pi_single hm]
  exact LSeries_congr (fun hn ↦ by simp [single_apply, hn]) s

/-- The L-series of {lean}`single m c` converges absolutely everywhere. -/
theorem LSeriesSummable_single (m : ℕ) (c s : ℂ) : LSeriesSummable ↗(single m c) s :=
  (LSeriesSummable_congr s fun hn ↦ by simp [single_apply, hn]).mpr
    (TauCeti.LSeries.LSeriesSummable_pi_single m c s)

/-- *Convolution with a function supported at one index.* For $`m \ne 0`,
$`L(\operatorname{single}(m, c) * F, s) = c m^{-s} L(F, s)`. No convergence is assumed: the terms of
the series on the left are those of the series of {lean}`F`, multiplied by $`c m^{-s}` and moved to
the multiples of {lean}`m`. -/
theorem LSeries_single_mul {m : ℕ} (hm : m ≠ 0) (c : ℂ) (F : ArithmeticFunction ℂ) (s : ℂ) :
    LSeries ↗(single m c * F) s = c * (m : ℂ) ^ (-s) * LSeries ↗F s := by
  have hterm (k : ℕ) : LSeries.term ↗(single m c * F) s (m * k) =
      c * (m : ℂ) ^ (-s) * LSeries.term ↗F s k := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    rw [LSeries.term_of_ne_zero (mul_ne_zero hm hk), LSeries.term_of_ne_zero hk, single_mul_apply,
      ite_eq_left (dvd_mul_right m k), Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hm),
      Nat.cast_mul, Complex.natCast_mul_cpow, Complex.cpow_neg]
    ring
  rw [LSeries, LSeries, ← tsum_mul_left, ← (mul_right_injective₀ hm).tsum_eq fun n hn ↦ ?_]
  · exact tsum_congr hterm
  -- the terms vanish off the multiples of `m`
  by_contra h
  refine hn ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  rw [LSeries.term_of_ne_zero hn0, single_mul_apply,
    ite_eq_right fun ⟨k, hk⟩ ↦ h ⟨k, hk.symm⟩, zero_div]

end ArithmeticFunction
