/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Spline.BSpline.Basic
public import TauCeti.Analysis.Calculus.DividedDifference.Basic
public import TauCeti.Analysis.SpecialFunctions.TruncatedPower
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Calculus.DividedDifference.Leibniz
import TauCeti.Order.Fin.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# B-splines as divided differences of truncated powers

For $`x : \mathbb{R}` and $`k : \mathbb{N}`, the truncated power
{forward_lean}`TauCeti.truncatedPower x k y` is $`(y - x)^k` for $`y > x` and $`0` for $`y \le x`;
in degree $`0` it is the indicator function of $`y > x`. For a nondecreasing knot sequence $`t`, the
B-spline of degree $`k` is at every point $`x`, also at the knots, the scaled divided difference of
the truncated power in the knot variable,
$`N_{i,k}(x) = (t_{i+k+1} - t_i) [t_i, \ldots, t_{i+k+1}] (\cdot - x)_+^k`
({forward}`TauCeti.bSpline_eq_dividedDifference`), and away from the knots the B-splines satisfy the
derivative formula
$`N'_{i,k+1} = (k + 1) (N_{i,k} / (t_{i+k+1} - t_i) - N_{i+1,k} / (t_{i+k+2} - t_{i+1}))`
({forward}`TauCeti.hasDerivAt_bSpline`).

The first formula follows from the Cox–de Boor recurrence by induction on $`k`, through the Leibniz
rule for the product of the truncated power with the linear factor $`y - x`
({forward}`TauCeti.dividedDifference_truncatedPower_succ`): it holds for nondecreasing nodes,
repeated or not, because away from $`x` the truncated power is locally a polynomial, and at $`x` all
its iterated derivatives are $`0`. The second follows from the first, since differentiating the
truncated power in $`x` lowers its degree
({forward}`TauCeti.hasDerivAt_dividedDifference_truncatedPower`).

## Main results

* {forward}`TauCeti.bSpline_eq_dividedDifference`: the B-spline as a divided difference.
* {forward}`TauCeti.hasDerivAt_bSpline`: the derivative formula.

## References

* L. L. Schumaker, _Spline Functions: Basic Theory_, 3rd ed., Cambridge University Press, 2007,
  Definition 4.12, Theorems 4.15 and 4.16.
* R. A. DeVore and G. G. Lorentz, _Constructive Approximation_, Springer, 1993, Chapter 5,
  (2.1), (2.7) and (2.9).
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti

/-! ### Divided differences of truncated powers -/

/-- The Leibniz rule for $`(y - x)_+^{k + 1} = (y - x) (y - x)_+^k` on equal nodes. -/
private theorem dividedDifference_truncatedPower_succ_of_forall_eq {n : ℕ} {τ : Fin (n + 2) → ℝ}
    (hc : ∀ j, τ j = τ 0) (x : ℝ) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ 0 - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.tail τ) := by
  have ht (j : Fin (n + 1)) : Fin.tail τ j = τ 0 := by
    rw [Fin.tail_def]
    exact hc _
  have hct : Fin.tail τ (Fin.last n) = Fin.tail τ 0 := (ht _).trans (ht _).symm
  rw [dividedDifference_of_last_eq _ (hc _), dividedDifference_of_last_eq _ (hc _),
    dividedDifference_of_last_eq _ hct, ht 0, iteratedDeriv_truncatedPower_succ,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- *The Leibniz rule for truncated powers.* On nondecreasing nodes
$`\tau_0 \le \cdots \le \tau_{n+1}`, repeated or not, and possibly equal to {lean}`x`,
$`[\tau_0, \ldots, \tau_{n+1}] (\cdot - x)_+^{k+1} = (\tau_0 - x) [\tau_0, \ldots, \tau_{n+1}] (\cdot - x)_+^{k} + [\tau_1, \ldots, \tau_{n+1}] (\cdot - x)_+^{k}`.
-/
theorem dividedDifference_truncatedPower_succ {n : ℕ} {τ : Fin (n + 2) → ℝ} (hτ : Monotone τ)
    (x : ℝ) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ 0 - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.tail τ) := by
  induction n with
  | zero =>
    by_cases h : τ 0 = τ (Fin.last 1)
    · exact dividedDifference_truncatedPower_succ_of_forall_eq (τ := τ)
        (hτ.eq_apply_zero_of_zero_eq_last h) x k
    rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h]
    have hne : τ (Fin.last 1) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [dividedDifference_zero, truncatedPower_succ]
    field_simp
    simp only [Fin.tail_def, Fin.init_def, Fin.castSucc_zero, ← Fin.succ_last, Fin.last_zero]
    ring
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 2))
    · exact dividedDifference_truncatedPower_succ_of_forall_eq (τ := τ)
        (hτ.eq_apply_zero_of_zero_eq_last h) x k
    have hτt : Monotone (Fin.tail τ) := by
      simpa only [Fin.tail_def, Function.comp_def] using hτ.comp Fin.strictMono_succ.monotone
    have hτi : Monotone (Fin.init τ) := by
      simpa only [Fin.init_def, Function.comp_def] using hτ.comp Fin.strictMono_castSucc.monotone
    have key := sub_mul_dividedDifference_succ (truncatedPower x k) hτt
    rw [dividedDifference_succ_of_ne _ h, dividedDifference_succ_of_ne _ h,
      ih hτt, ih hτi, Fin.tail_init_eq_init_tail]
    have hne : τ (Fin.last (n + 2)) - τ 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [Fin.tail_def, Fin.init_def, Fin.castSucc_zero, Fin.succ_last] at key ⊢
    field_simp
    linear_combination -key

/-- The Leibniz rule for truncated powers, with the last node: on nondecreasing nodes,
$`[\tau_0, \ldots, \tau_{n+1}] (\cdot - x)_+^{k+1} = (\tau_{n+1} - x) [\tau_0, \ldots, \tau_{n+1}] (\cdot - x)_+^{k} + [\tau_0, \ldots, \tau_n] (\cdot - x)_+^{k}`.
-/
theorem dividedDifference_truncatedPower_succ' {n : ℕ} {τ : Fin (n + 2) → ℝ} (hτ : Monotone τ)
    (x : ℝ) (k : ℕ) :
    dividedDifference (truncatedPower x (k + 1)) (n + 1) τ =
      (τ (Fin.last (n + 1)) - x) * dividedDifference (truncatedPower x k) (n + 1) τ +
        dividedDifference (truncatedPower x k) n (Fin.init τ) := by
  rw [dividedDifference_truncatedPower_succ hτ x k]
  linear_combination -sub_mul_dividedDifference_succ (truncatedPower x k) hτ

/-- When the endpoints coincide, the divided difference of order $`k + 1` of $`(\cdot - x)_+^k`
vanishes, because the iterated derivative of order $`k + 1` of the truncated power is $`0`
everywhere. -/
theorem dividedDifference_truncatedPower_eq_zero_of_last_eq {k : ℕ} {τ : Fin (k + 2) → ℝ}
    (hc : τ (Fin.last (k + 1)) = τ 0) (x : ℝ) :
    dividedDifference (truncatedPower x k) (k + 1) τ = 0 := by
  rw [dividedDifference_of_last_eq _ hc, iteratedDeriv_truncatedPower,
    Nat.descFactorial_of_lt (Nat.lt_succ_self k)]
  simp

/-- Differentiating in {lean}`x` lowers the degree of the truncated power inside a divided
difference: on nodes avoiding {lean}`x`, the derivative in {lean}`x` of
$`[\tau_0, \ldots, \tau_n] (\cdot - x)_+^{k + 1}` is
$`-(k + 1) [\tau_0, \ldots, \tau_n] (\cdot - x)_+^k`. -/
theorem hasDerivAt_dividedDifference_truncatedPower {n : ℕ} {τ : Fin (n + 1) → ℝ}
    {x : ℝ} (hx : ∀ j, τ j ≠ x) (k : ℕ) :
    HasDerivAt (fun x' => dividedDifference (truncatedPower x' (k + 1)) n τ)
      (-(k + 1) * dividedDifference (truncatedPower x k) n τ) x := by
  induction n with
  | zero => simpa using hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k 0
  | succ n ih =>
    by_cases h : τ 0 = τ (Fin.last (n + 1))
    · simp_rw [dividedDifference_succ_of_eq _ h]
      convert (hasDerivAt_iteratedDeriv_truncatedPower (hx 0) k (n + 1)).div_const
        ((n + 1).factorial : ℝ) using 1
      ring
    · simp_rw [dividedDifference_succ_of_ne _ h]
      convert ((ih (τ := Fin.tail τ) fun j ↦ hx _).sub
        (ih (τ := Fin.init τ) fun j ↦ hx _)).div_const
        (τ (Fin.last (n + 1)) - τ 0) using 1
      ring

/-! ### B-splines -/

-- Cancel the span using the formula at degree k, including when both endpoints agree.
private theorem bSpline_div_eq_dividedDifference {t : ℕ → ℝ} {k i : ℕ} {x : ℝ}
    (heq : bSpline t k i x = (t (i + k + 1) - t i) *
      dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (i + j))) :
    bSpline t k i x / (t (i + k + 1) - t i) =
      dividedDifference (truncatedPower x k) (k + 1) (fun j : Fin (k + 2) => t (i + j)) := by
  rw [heq]
  by_cases ha : t (i + k + 1) - t i = 0
  · rw [ha, zero_mul, zero_div]
    exact (dividedDifference_truncatedPower_eq_zero_of_last_eq
      (by simpa [← add_assoc] using sub_eq_zero.mp ha) x).symm
  · exact mul_div_cancel_left₀ _ ha

/-- The recurrence behind {forward}`TauCeti.bSpline_eq_dividedDifference`: on the knots
$`t i, \ldots, t (i + k + 2)`,
$`(t_{i+k+2} - t_i) [t_i, \ldots, t_{i+k+2}] (\cdot - x)_+^{k + 1}` is
$`(t_{i+k+2} - x) [t_{i+1}, \ldots, t_{i+k+2}] (\cdot - x)_+^k`
$`- (t_i - x) [t_i, \ldots, t_{i+k+1}] (\cdot - x)_+^k`. -/
private theorem sub_mul_dividedDifference_truncatedPower_succ
    {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) (x : ℝ) :
    (t (i + k + 2) - t i) * dividedDifference (truncatedPower x (k + 1)) (k + 2)
        (fun j : Fin (k + 3) => t (i + j)) =
      (t (i + k + 2) - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + 1 + j)) -
        (t i - x) * dividedDifference (truncatedPower x k) (k + 1)
          (fun j : Fin (k + 2) => t (i + j)) := by
  have hmid : Fin.init (fun j : Fin (k + 2) => t (i + 1 + j)) =
      Fin.tail (fun j : Fin (k + 2) => t (i + j)) := by
    simp only [Fin.init_def, Fin.tail_def, Fin.val_succ, Fin.val_castSucc, add_assoc, add_comm 1]
  rw [show i + k + 2 = i + (k + 1) + 1 by omega, sub_mul_dividedDifference_succ_comp_add _ ht,
    dividedDifference_truncatedPower_succ' (ht.comp_add_val (i + 1) _),
    dividedDifference_truncatedPower_succ (ht.comp_add_val i _), hmid]
  simp only [Fin.val_last, Fin.val_zero, add_zero, ← add_assoc, add_right_comm i 1 k]
  ring

/-- *The B-spline as a divided difference.* For a nondecreasing knot sequence and
every {lean}`x`, also at the knots,
$`N_{i,k}(x) = (t_{i+k+1} - t_i) [t_i, \ldots, t_{i+k+1}] (\cdot - x)_+^k`. -/
theorem bSpline_eq_dividedDifference {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) (x : ℝ) :
    bSpline t k i x = (t (i + k + 1) - t i) *
      dividedDifference (fun y => if x < y then (y - x) ^ k else 0) (k + 1)
        (fun j : Fin (k + 2) => t (i + j)) := by
  rw [fun_ite_eq_truncatedPower]
  induction k generalizing i with
  | zero =>
    simp only [add_zero]
    rw [bSpline_zero]
    by_cases h : t i = t (i + 1)
    · simp [h]
    have hlt : t i < t (i + 1) := lt_of_le_of_ne (ht (Nat.le_succ i)) h
    rw [dividedDifference_succ_of_ne _ (by simpa using h)]
    simp only [dividedDifference_zero, Fin.tail_def, Fin.init_def, truncatedPower_zero,
      Fin.val_succ, Fin.val_castSucc, Fin.val_zero, add_zero, zero_add, Fin.val_last]
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))]
    rcases lt_or_ge x (t i) with hxi | hxi
    · simp [hxi, hxi.trans hlt, not_le.mpr hxi]
    rcases lt_or_ge x (t (i + 1)) with hxj | hxj
    · simp [hxi, hxj, not_lt.mpr hxi]
    · simp [not_lt.mpr hxj, not_lt.mpr hxi]
  | succ k ih =>
    have hshift : i + k + 2 = i + 1 + k + 1 := by omega
    rw [bSpline_succ, hshift]
    simp only [div_mul_eq_mul_div, mul_div_assoc]
    rw [bSpline_div_eq_dividedDifference (ih i), bSpline_div_eq_dividedDifference (ih (i + 1)),
      ← hshift,
      show i + (k + 1) + 1 = i + k + 2 by omega,
      sub_mul_dividedDifference_truncatedPower_succ ht]
    ring

/-- *The derivative of a B-spline.* At a point {lean}`x` that is not one of the knots
$`t i, \ldots, t (i + k + 2)` of a nondecreasing knot sequence,
$`N'_{i,k+1}(x) = (k + 1) (N_{i,k}(x) / (t_{i+k+1} - t_i) - N_{i+1,k}(x) / (t_{i+k+2} - t_{i+1}))`,
with the convention $`x / 0 = 0` at repeated knots. -/
theorem hasDerivAt_bSpline {t : ℕ → ℝ} (ht : Monotone t) (k i : ℕ) {x : ℝ}
    (hx : ∀ j ≤ k + 2, t (i + j) ≠ x) :
    HasDerivAt (bSpline t (k + 1) i)
      ((k + 1) * (bSpline t k i x / (t (i + k + 1) - t i) -
        bSpline t k (i + 1) x / (t (i + k + 2) - t (i + 1)))) x := by
  set τ : Fin (k + 3) → ℝ := fun j => t (i + j)
  have hfun : bSpline t (k + 1) i = fun x' =>
      (t (i + k + 2) - t i) * dividedDifference (truncatedPower x' (k + 1)) (k + 2) τ := by
    funext x'
    rw [bSpline_eq_dividedDifference ht (k + 1) i,
      fun_ite_eq_truncatedPower, show i + (k + 1) + 1 = i + k + 2 by omega]
  rw [hfun]
  refine ((hasDerivAt_dividedDifference_truncatedPower (τ := τ)
    (fun j ↦ hx j (by omega)) k).const_mul (t (i + k + 2) - t i)).congr_deriv ?_
  have hkey := sub_mul_dividedDifference_succ_comp_add (truncatedPower x k) ht i (k + 1)
  have hshift : i + k + 2 = i + 1 + k + 1 := by omega
  rw [show i + (k + 1) + 1 = i + 1 + k + 1 by omega] at hkey
  rw [hshift]
  rw [bSpline_div_eq_dividedDifference
      (by rw [bSpline_eq_dividedDifference ht k i, fun_ite_eq_truncatedPower]),
    bSpline_div_eq_dividedDifference
      (by rw [bSpline_eq_dividedDifference ht k (i + 1), fun_ite_eq_truncatedPower])]
  linear_combination -(k + 1 : ℝ) * hkey

end TauCeti
