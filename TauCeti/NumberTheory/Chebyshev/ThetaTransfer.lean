/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Unoffset
import scripts.DocRoles

set_option doc.verso true

/-!
# The exact remainder between $`\pi` and $`\operatorname{Li}`, and the transfer of $`\theta`-bounds

For real $`x > 1` the prime-counting function $`\pi(x) =` {name}`Nat.primeCounting`
$`\lfloor x \rfloor_+` and the offset logarithmic integral
$`\operatorname{Li}(x) = \int_2^x (\log t)^{-1}\,dt` ({name}`TauCeti.Real.logIntegral`) differ by an
exact expression in the error $`\theta(t) - t` of the Chebyshev function
{forward_lean}`θ = Chebyshev.theta`:

$`\pi(x) - \operatorname{Li}(x) = (\theta(x) - x) / \log x + \int_2^x (\theta(t) - t) / (t \log^2 t)\,dt + 2 / \log 2`.

It comes from subtracting the antiderivative identity
$`\operatorname{Li}(x) = x / \log x - 2 / \log 2 + \int_2^x ((\log t)^2)^{-1}\,dt`
({name}`TauCeti.Real.logIntegral_eq_div_log_sub_add`) from Mathlib's Abel-summation formula
$`\pi(x) = \theta(x) / \log x + \int_2^x \theta(t) / (t \log^2 t)\,dt`
({name}`Chebyshev.primeCounting_eq_theta_div_log_add_integral`). It is the rational counterpart of
the number-field identity
{name (scope := "TauCeti.NumberTheory.ArithmeticDirichletSeries.Transfer")}`TauCeti.primeCount_sub_mul_logIntegral_eq`
at density $`1`, stated directly for Mathlib's {name}`Nat.primeCounting` and
{name}`Chebyshev.theta`.

Every explicit bound for $`\theta` becomes an explicit bound for $`\pi` through this identity,
without repeating the partial summation. The integrals it produces are estimated by the comparisons
for the weight $`(t \log^2 t)^{-1}` in
{module}`TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic`: a bound
$`|\theta(t) - t| \le t \varepsilon(t)` turns $`\int (\theta(t) - t) / (t \log^2 t)\,dt` into
$`\int \varepsilon(t) / \log^2 t\,dt`, and constant bounds on the pieces of a partition turn it into
increments of $`x \mapsto \operatorname{Li}(x) - x / \log x`
({name}`TauCeti.Real.abs_integral_div_mul_log_sq_le_sum`).

## Main results

* {forward}`Chebyshev.primeCounting_eq_theta_div_log_add_integral'`: Mathlib's Abel-summation
  formula for $`\pi`, extended from $`x \ge 2` to every real $`x`.
* {forward}`Chebyshev.primeCounting_sub_logIntegral_eq`: the exact remainder identity above.
* {forward}`Chebyshev.primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq`: its
  difference form between two points $`x_0, x > 1`.
* {forward}`Chebyshev.primeCounting_sub_li_eq`,
  {forward}`Chebyshev.primeCounting_sub_li_sub_primeCounting_sub_li_eq`: the identity and its
  difference form for the unoffset logarithmic integral
  $`\operatorname{li} = \operatorname{Li} + \operatorname{li}(2)` ({name}`TauCeti.Real.li`).
* {forward}`Chebyshev.abs_primeCounting_sub_logIntegral_sub_div_log_le`: the combined-endpoint
  transfer, which keeps $`\pi(x) - \operatorname{Li}(x)` together with its boundary term
  $`(\theta(x) - x) / \log x`.
* {forward}`Chebyshev.abs_primeCounting_sub_logIntegral_sub_div_log_le_const`: the
  combined-endpoint transfer with the remainder integral evaluated for constant relative error.
* {forward}`Chebyshev.abs_primeCounting_sub_logIntegral_le_combined`,
  {forward}`Chebyshev.abs_primeCounting_sub_logIntegral_le`: two-sided bounds for
  $`|\pi(x) - \operatorname{Li}(x)|`, keeping the initial endpoint terms together or estimating them
  separately.
* {forward}`Chebyshev.primeCounting_le_logIntegral_add`,
  {forward}`Chebyshev.logIntegral_add_sub_le_primeCounting`: the one-sided transfers from the base
  point $`2`, where the constant $`2 / \log 2` of the identity is exact and no boundary term at a
  second point appears.
* {forward}`Chebyshev.abs_primeCounting_sub_li_sub_div_log_le`,
  {forward}`Chebyshev.abs_primeCounting_sub_li_sub_div_log_le_const`,
  {forward}`Chebyshev.abs_primeCounting_sub_li_le_combined`,
  {forward}`Chebyshev.abs_primeCounting_sub_li_le`,
  {forward}`Chebyshev.primeCounting_le_li_sub_add`,
  {forward}`Chebyshev.li_sub_add_sub_le_primeCounting`: the same transfers with
  {name (full := TauCeti.Real.li)}`li` in place of $`\operatorname{Li}`.

## References

* J. B. Rosser, L. Schoenfeld, _Approximate formulas for some functions of prime numbers_,
  Illinois J. Math. 6 (1962), (4.17).
* D. J. Platt, T. S. Trudgian, _The error term in the prime number theorem_, Math. Comp. 90
  (2021), §5 (the one-sided transfers from $`2`).
* A. Fiori, H. Kadiri, J. Swidinsky, *Sharper bounds for the error term in the prime number
  theorem*, Res. Number Theory 9 (2023), article 63, (30) (the combined-endpoint transfer).
* T. S. Trudgian, _Updating the error term in the prime number theorem_, Ramanujan J. 39 (2016)
  (the identity in the normalisation of {name (full := TauCeti.Real.li)}`li`).
* J. Büthe, _An analytic method for bounding ψ(x)_, Math. Comp. 87 (2018), (6.17) (the difference
  form with {name (full := TauCeti.Real.li)}`li`).
-/

public section

open MeasureTheory Set
open scoped Chebyshev Nat.Prime

namespace Chebyshev

open TauCeti.Real (logIntegral li li_eq_logIntegral_add_li_two intervalIntegrable_div_mul_log_sq
  integral_div_mul_log_sq_eq_sub_add
  integral_inv_log_sq_eq_logIntegral_sub_div_log_sub integral_div_mul_log_sq_le_integral_div_log_sq
  neg_integral_div_log_sq_le_integral_div_mul_log_sq
  abs_integral_div_mul_log_sq_le_integral_div_log_sq)

/-- The error $`\theta(t) - t` of the Chebyshev function is interval integrable: $`\theta` is
monotone and the identity is continuous. -/
theorem intervalIntegrable_theta_sub_id (a b : ℝ) :
    IntervalIntegrable (fun t ↦ θ t - t) volume a b :=
  theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)

/-- Mathlib's Abel-summation formula {name}`Chebyshev.primeCounting_eq_theta_div_log_add_integral`,
$`\pi(x) = \theta(x) / \log x + \int_2^x \theta(t) / (t \log^2 t)\,dt`, holds for every real
{lean}`x`: for $`x < 2` both $`\pi(x)` and $`\theta(x)` vanish, and so does $`\theta` on $`(x, 2)`.
-/
theorem primeCounting_eq_theta_div_log_add_integral' (x : ℝ) :
    (π ⌊x⌋₊ : ℝ) = θ x / Real.log x + ∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2) := by
  rcases le_or_gt 2 x with h2 | h2
  · exact primeCounting_eq_theta_div_log_add_integral h2
  have hπ : π ⌊x⌋₊ = 0 := Nat.primeCounting_eq_zero_iff.mpr <|
    Nat.lt_succ_iff.mp <| (Nat.floor_lt' two_ne_zero).mpr (by exact_mod_cast h2)
  have hint : ∫ t in (2 : ℝ)..x, θ t / (t * Real.log t ^ 2) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)), intervalIntegral.integral_zero]
    filter_upwards [volume.ae_ne 2] with t ht htI
    rw [uIoc_of_ge h2.le] at htI
    rw [theta_eq_zero_of_lt_two (lt_of_le_of_ne htI.2 ht), zero_div]
  simp [hπ, theta_eq_zero_of_lt_two h2, hint]

/-- *The exact remainder between $`\pi` and $`\operatorname{Li}`.* For $`x > 1`,
$`\pi(x) - \operatorname{Li}(x) = (\theta(x) - x) / \log x + \int_2^x (\theta(t) - t) / (t \log^2 t)\,dt + 2 / \log 2`.

The constant $`2 / \log 2` comes from the base point $`2` of $`\operatorname{Li}`. -/
theorem primeCounting_sub_logIntegral_eq {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - logIntegral x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 := by
  have hsplit := integral_div_mul_log_sq_eq_sub_add 1 one_lt_two hx theta_mono.intervalIntegrable
  simp only [one_mul] at hsplit
  have hLi := integral_inv_log_sq_eq_logIntegral_sub_div_log_sub one_lt_two hx
  rw [TauCeti.Real.logIntegral_two] at hLi
  rw [primeCounting_eq_theta_div_log_add_integral' x, hsplit, hLi, sub_div]
  ring

/-- *The difference form of the remainder identity.* For $`x_0, x > 1`,
$`(\pi(x) - \operatorname{Li}(x)) - (\pi(x_0) - \operatorname{Li}(x_0))` equals
$`(\theta(x) - x) / \log x - (\theta(x_0) - x_0) / \log x_0 + \int_{x_0}^x (\theta(t) - t) / (t \log^2 t)\,dt`.
-/
theorem primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq {x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx : 1 < x) :
    ((π ⌊x⌋₊ : ℝ) - logIntegral x) - ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀) =
      (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by
  rw [primeCounting_sub_logIntegral_eq hx, primeCounting_sub_logIntegral_eq hx₀,
    ← intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_div_mul_log_sq one_lt_two hx (intervalIntegrable_theta_sub_id 2 x))
      (intervalIntegrable_div_mul_log_sq one_lt_two hx₀ (intervalIntegrable_theta_sub_id 2 x₀))]
  ring

/-- *The exact remainder between $`\pi` and {name}`li`.* For $`x > 1`,
$`\pi(x) - \operatorname{li}(x) = (\theta(x) - x) / \log x + \int_2^x (\theta(t) - t) / (t \log^2 t)\,dt + 2 / \log 2 - \operatorname{li}(2)`.

This is {name}`Chebyshev.primeCounting_sub_logIntegral_eq` in the normalisation
$`\operatorname{li}(x) = \operatorname{Li}(x) + \operatorname{li}(2)` of the unoffset logarithmic
integral {name}`TauCeti.Real.li`. -/
theorem primeCounting_sub_li_eq {x : ℝ} (hx : 1 < x) :
    (π ⌊x⌋₊ : ℝ) - li x =
      (θ x - x) / Real.log x + (∫ t in (2 : ℝ)..x, (θ t - t) / (t * Real.log t ^ 2)) +
        2 / Real.log 2 - li 2 := by
  rw [li_eq_logIntegral_add_li_two hx, ← primeCounting_sub_logIntegral_eq hx]
  ring

/-- *The difference form of the remainder identity with {name}`li`.* For $`x_0, x > 1`,
$`(\pi(x) - li x) - (\pi(x_0) - li x_0)` equals
$`(\theta(x) - x) / \log x - (\theta(x_0) - x_0) / \log x_0 + \int_{x_0}^x (\theta(t) - t) / (t \log^2 t)\,dt`,
the same right side as for $`\operatorname{Li}`, since $`\operatorname{li} - \operatorname{Li}` is
constant on $`(1, \infty)`. -/
theorem primeCounting_sub_li_sub_primeCounting_sub_li_eq {x₀ x : ℝ} (hx₀ : 1 < x₀) (hx : 1 < x) :
    ((π ⌊x⌋₊ : ℝ) - li x) - ((π ⌊x₀⌋₊ : ℝ) - li x₀) =
      (θ x - x) / Real.log x - (θ x₀ - x₀) / Real.log x₀ +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) := by
  rw [li_eq_logIntegral_add_li_two hx, li_eq_logIntegral_add_li_two hx₀,
    ← primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq hx₀ hx]
  ring

/-- *The combined-endpoint transfer of a $`\theta`-bound.* If
$`|\theta(t) - t| \le t \varepsilon(t)` on $`[x_0, x]` with $`1 < x_0 \le x`, then the absolute
value of $`\pi(x) - \operatorname{Li}(x) - (\theta(x) - x) / \log x` is at most its value at
{lean}`x₀` plus $`\int_{x_0}^x \varepsilon(t) / \log^2 t\,dt`.

Keeping $`\pi - \operatorname{Li}` together with its boundary term avoids bounding the two
separately, which is sharper than {forward}`Chebyshev.abs_primeCounting_sub_logIntegral_le` when
they nearly cancel. -/
theorem abs_primeCounting_sub_logIntegral_sub_div_log_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hdiff :=
    primeCounting_sub_logIntegral_sub_primeCounting_sub_logIntegral_eq hx₀ (hx₀.trans_le hx₀x)
  have hint := abs_integral_div_mul_log_sq_le_integral_div_log_sq hx₀ hx₀x hε h
  rw [show (π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x =
      ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀) +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) by linarith]
  exact (abs_add_le _ _).trans (add_le_add_right hint _)

/-- For a constant relative $`\theta`-error, the combined-endpoint transfer has an explicit
remainder: {lean}`ε` times the increment of $`t \mapsto \operatorname{Li}(t) - t / \log t`. -/
theorem abs_primeCounting_sub_logIntegral_sub_div_log_le_const {ε x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x) (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ε * (logIntegral x - x / Real.log x - (logIntegral x₀ - x₀ / Real.log x₀)) := by
  have hcomb := abs_primeCounting_sub_logIntegral_sub_div_log_le (ε := fun _ ↦ ε)
    hx₀ hx₀x intervalIntegrable_const h
  simpa only [div_eq_mul_inv ε, intervalIntegral.integral_const_mul,
    integral_inv_log_sq_eq_logIntegral_sub_div_log_sub hx₀ (hx₀.trans_le hx₀x)] using hcomb

/-- A pointwise bound $`|\theta(x) - x| \le x \varepsilon(x)` bounds the boundary term of the
remainder identity. -/
private theorem abs_theta_sub_div_log_le {ε : ℝ → ℝ} {x : ℝ} (hx : 1 < x)
    (h : |θ x - x| ≤ x * ε x) : |(θ x - x) / Real.log x| ≤ x * ε x / Real.log x := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  rw [abs_div, abs_of_pos hlog]
  exact div_le_div_of_nonneg_right h hlog.le

/-- A two-sided bound for $`\pi(x) - \operatorname{Li}(x)` that keeps the initial prime-counting and
$`\theta` errors inside a single absolute value, allowing them to cancel. -/
theorem abs_primeCounting_sub_logIntegral_le_combined {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀ - (θ x₀ - x₀) / Real.log x₀| + x * ε x / Real.log x +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_logIntegral_sub_div_log_le hx₀ hx₀x hε h
  have hbx := abs_theta_sub_div_log_le (hx₀.trans_le hx₀x) (h x ⟨hx₀x, le_rfl⟩)
  have htri := abs_sub_abs_le_abs_sub ((π ⌊x⌋₊ : ℝ) - logIntegral x) ((θ x - x) / Real.log x)
  linarith

/-- *The transfer of a $`\theta`-bound to $`\pi`.* If $`|\theta(t) - t| \le t \varepsilon(t)` on
$`[x_0, x]` with $`1 < x_0 \le x`, then $`|\pi(x) - \operatorname{Li}(x)|` is at most
$`|\pi(x_0) - \operatorname{Li}(x_0)| + x \varepsilon(x) / \log x + x_0 \varepsilon(x_0) / \log x_0 + \int_{x_0}^x \varepsilon(t) / \log^2 t\,dt`.

For a constant {lean}`ε`, the integral is {lean}`ε` times the increment of
$`t \mapsto \operatorname{Li}(t) - t / \log t` from {lean}`x₀` to {lean}`x`
({name}`TauCeti.Real.integral_inv_log_sq_eq_logIntegral_sub_div_log_sub`). -/
theorem abs_primeCounting_sub_logIntegral_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - logIntegral x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - logIntegral x₀| + x * ε x / Real.log x + x₀ * ε x₀ / Real.log x₀ +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_logIntegral_le_combined hx₀ hx₀x hε h
  have hbx₀ := abs_theta_sub_div_log_le hx₀ (h x₀ ⟨le_rfl, hx₀x⟩)
  have htri := abs_sub ((π ⌊x₀⌋₊ : ℝ) - logIntegral x₀) ((θ x₀ - x₀) / Real.log x₀)
  linarith

/-- *The one-sided upper transfer from $`2`.* If $`\theta(t) - t \le t \varepsilon(t)` on $`[2, x]`,
then
$`\pi(x) \le \operatorname{Li}(x) + 2 / \log 2 + x \varepsilon(x) / \log x + \int_2^x \varepsilon(t) / \log^2 t\,dt`.

The constant $`2 / \log 2` of the remainder identity is exact, so no boundary term at a second point
appears; $`\operatorname{Li}(x) + 2 / \log 2 = x / \log x + \int_2^x ((\log t)^2)^{-1}\,dt` by
{name}`TauCeti.Real.logIntegral_eq_div_log_sub_add`. -/
theorem primeCounting_le_logIntegral_add {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, θ t - t ≤ t * ε t) :
    (π ⌊x⌋₊ : ℝ) ≤
      logIntegral x + 2 / Real.log 2 + x * ε x / Real.log x +
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 := by
  have hid := primeCounting_sub_logIntegral_eq (one_lt_two.trans_le hx)
  have hint := integral_div_mul_log_sq_le_integral_div_log_sq one_lt_two hx
    (intervalIntegrable_theta_sub_id 2 x) hε h
  have hb : (θ x - x) / Real.log x ≤ x * ε x / Real.log x :=
    div_le_div_of_nonneg_right (h x ⟨hx, le_rfl⟩) (Real.log_pos (by linarith)).le
  linarith

/-- *The one-sided lower transfer from $`2`.* If $`-(t \varepsilon(t)) \le \theta(t) - t` on
$`[2, x]`, then
$`\operatorname{Li}(x) + 2 / \log 2 - x \varepsilon(x) / \log x - \int_2^x \varepsilon(t) / \log^2 t\,dt \le \pi(x)`.
-/
theorem logIntegral_add_sub_le_primeCounting {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, -(t * ε t) ≤ θ t - t) :
    logIntegral x + 2 / Real.log 2 - x * ε x / Real.log x -
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 ≤ (π ⌊x⌋₊ : ℝ) := by
  have hid := primeCounting_sub_logIntegral_eq (one_lt_two.trans_le hx)
  have hint := neg_integral_div_log_sq_le_integral_div_mul_log_sq one_lt_two hx
    (intervalIntegrable_theta_sub_id 2 x) hε h
  have hb : -(x * ε x) / Real.log x ≤ (θ x - x) / Real.log x :=
    div_le_div_of_nonneg_right (h x ⟨hx, le_rfl⟩) (Real.log_pos (by linarith)).le
  rw [neg_div] at hb
  linarith

/-! ### The transfers with {name}`li`

Since $`\operatorname{li}(x) = \operatorname{Li}(x) + \operatorname{li}(2)` on $`(1, \infty)`, the
difference form is the same for {name}`li` as for $`\operatorname{Li}`, and the transfers above hold
verbatim with {name}`li` in place of $`\operatorname{Li}`. -/

/-- *The combined-endpoint transfer with {name}`li`.* If $`|\theta(t) - t| \le t \varepsilon(t)` on
$`[x_0, x]` with $`1 < x_0 \le x`, then the absolute value of
$`\pi(x) - li x - (\theta(x) - x) / \log x` is at most its value at {lean}`x₀` plus
$`\int_{x_0}^x \varepsilon(t) / \log^2 t\,dt`. -/
theorem abs_primeCounting_sub_li_sub_div_log_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hdiff := primeCounting_sub_li_sub_primeCounting_sub_li_eq hx₀ (hx₀.trans_le hx₀x)
  have hint := abs_integral_div_mul_log_sq_le_integral_div_log_sq hx₀ hx₀x hε h
  rw [show (π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x =
      ((π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀) +
        ∫ t in x₀..x, (θ t - t) / (t * Real.log t ^ 2) by linarith]
  exact (abs_add_le _ _).trans (add_le_add_right hint _)

/-- For a constant relative $`\theta`-error, the combined-endpoint transfer with {name}`li` has an
explicit remainder: {lean}`ε` times the increment of $`t \mapsto li t - t / \log t`. -/
theorem abs_primeCounting_sub_li_sub_div_log_le_const {ε x₀ x : ℝ}
    (hx₀ : 1 < x₀) (hx₀x : x₀ ≤ x) (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε) :
    |(π ⌊x⌋₊ : ℝ) - li x - (θ x - x) / Real.log x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| +
        ε * (li x - x / Real.log x - (li x₀ - x₀ / Real.log x₀)) := by
  have hcomb := abs_primeCounting_sub_li_sub_div_log_le (ε := fun _ ↦ ε)
    hx₀ hx₀x intervalIntegrable_const h
  simp only [div_eq_mul_inv ε, intervalIntegral.integral_const_mul,
    integral_inv_log_sq_eq_logIntegral_sub_div_log_sub hx₀ (hx₀.trans_le hx₀x)] at hcomb
  convert hcomb using 3
  rw [li_eq_logIntegral_add_li_two (hx₀.trans_le hx₀x), li_eq_logIntegral_add_li_two hx₀]
  ring

/-- A two-sided bound for $`\pi(x) - li x` that keeps the initial prime-counting and $`\theta`
errors inside a single absolute value, allowing them to cancel. -/
theorem abs_primeCounting_sub_li_le_combined {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀ - (θ x₀ - x₀) / Real.log x₀| + x * ε x / Real.log x +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_li_sub_div_log_le hx₀ hx₀x hε h
  have hbx := abs_theta_sub_div_log_le (hx₀.trans_le hx₀x) (h x ⟨hx₀x, le_rfl⟩)
  have htri := abs_sub_abs_le_abs_sub ((π ⌊x⌋₊ : ℝ) - li x) ((θ x - x) / Real.log x)
  linarith

/-- *The transfer of a $`\theta`-bound to $`\pi` with {name}`li`.* If
$`|\theta(t) - t| \le t \varepsilon(t)` on $`[x_0, x]` with $`1 < x_0 \le x`, then
$`|\pi(x) - li x|` is at most
$`|\pi(x_0) - \operatorname{li}(x_0)| + x \varepsilon(x) / \log x + x_0 \varepsilon(x_0) / \log x_0 + \int_{x_0}^x \varepsilon(t) / \log^2 t\,dt`.
-/
theorem abs_primeCounting_sub_li_le {ε : ℝ → ℝ} {x₀ x : ℝ} (hx₀ : 1 < x₀)
    (hx₀x : x₀ ≤ x) (hε : IntervalIntegrable ε volume x₀ x)
    (h : ∀ t ∈ Icc x₀ x, |θ t - t| ≤ t * ε t) :
    |(π ⌊x⌋₊ : ℝ) - li x| ≤
      |(π ⌊x₀⌋₊ : ℝ) - li x₀| + x * ε x / Real.log x + x₀ * ε x₀ / Real.log x₀ +
        ∫ t in x₀..x, ε t / Real.log t ^ 2 := by
  have hcomb := abs_primeCounting_sub_li_le_combined hx₀ hx₀x hε h
  have hbx₀ := abs_theta_sub_div_log_le hx₀ (h x₀ ⟨le_rfl, hx₀x⟩)
  have htri := abs_sub ((π ⌊x₀⌋₊ : ℝ) - li x₀) ((θ x₀ - x₀) / Real.log x₀)
  linarith

/-- *The one-sided upper transfer from $`2` with {name}`li`.* If
$`\theta(t) - t \le t \varepsilon(t)` on $`[2, x]`, then
$`\pi(x) \le \operatorname{li}(x) - \operatorname{li}(2) + 2 / \log 2 + x \varepsilon(x) / \log x + \int_2^x \varepsilon(t) / \log^2 t\,dt`.
-/
theorem primeCounting_le_li_sub_add {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, θ t - t ≤ t * ε t) :
    (π ⌊x⌋₊ : ℝ) ≤
      li x - li 2 + 2 / Real.log 2 + x * ε x / Real.log x +
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 := by
  rw [li_eq_logIntegral_add_li_two (one_lt_two.trans_le hx), add_sub_cancel_right]
  exact primeCounting_le_logIntegral_add hx hε h

/-- *The one-sided lower transfer from $`2` with {name}`li`.* If
$`-(t \varepsilon(t)) \le \theta(t) - t` on $`[2, x]`, then
$`\operatorname{li}(x) - \operatorname{li}(2) + 2 / \log 2 - x \varepsilon(x) / \log x - \int_2^x \varepsilon(t) / \log^2 t\,dt \le \pi(x)`.
-/
theorem li_sub_add_sub_le_primeCounting {ε : ℝ → ℝ} {x : ℝ} (hx : 2 ≤ x)
    (hε : IntervalIntegrable ε volume 2 x) (h : ∀ t ∈ Icc 2 x, -(t * ε t) ≤ θ t - t) :
    li x - li 2 + 2 / Real.log 2 - x * ε x / Real.log x -
        ∫ t in (2 : ℝ)..x, ε t / Real.log t ^ 2 ≤ (π ⌊x⌋₊ : ℝ) := by
  rw [li_eq_logIntegral_add_li_two (one_lt_two.trans_le hx), add_sub_cancel_right]
  exact logIntegral_add_sub_le_primeCounting hx hε h

end Chebyshev
