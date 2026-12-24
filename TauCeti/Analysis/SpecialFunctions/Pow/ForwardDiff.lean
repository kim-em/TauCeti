/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# First- and second-order forward differences of real powers

For every real exponent $`\alpha` and real numbers $`0 \le h \le x`, the first- and second-order
forward differences of $`t \mapsto t^{\alpha}` satisfy the explicit uniform bounds
{lean}`∀ x h α : ℝ, |(x + h) ^ α - x ^ α| ≤ max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1) * h` and
{lean}`∀ x h α : ℝ, |((x + h) ^ α - x ^ α) - α * h * x ^ (α - 1)| ≤ 2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2) * h ^ 2`.
At $`h = 0` both sides vanish for every $`x` (including $`x \le 0`), while for $`0 < h \le x`
positivity of $`x` holds automatically; the factor $`\max 1 (2^{\beta})` accounts uniformly for both
signs of the derivative exponent $`\beta` across $`[x, x + h] \subseteq [x, 2 \cdot x]`.

Specializing to unit step $`h = 1` gives the forward-difference expansion
$`(x^{\alpha} - (x + 1)^{\alpha}) + \alpha \cdot x^{\alpha - 1} = O(\alpha \cdot (\alpha - 1) \cdot x^{\alpha - 2})`
uniformly on $`[1, \infty)`, hence as $`x \to \infty` and along natural indices $`j \to \infty`.
Retaining the scalar factor $`\alpha \cdot (\alpha - 1)` on the right-hand side makes the asymptotic
estimate valid for every real $`\alpha`, including $`\alpha = 0` and $`\alpha = 1` where both sides
vanish identically. This avoids a spurious logarithmic term when summing the second-order remainder
at $`\alpha = 1` in summation by parts.

## Main results

* {forward}`Real.abs_add_rpow_sub_rpow_le`: explicit first-order increment bound for
  $`0 \le h \le x`.
* {forward}`Real.abs_add_rpow_sub_rpow_sub_mul_le`: explicit second-order Taylor remainder bound
  with the sharp constant $`1 / 2` for $`0 \le h \le x`.
* {forward}`Real.abs_rpow_sub_add_one_rpow_le` and
  {forward}`Real.abs_rpow_sub_add_one_rpow_add_mul_le`: unit-step specializations for $`1 \le x`.
* {forward}`Real.isBigO_rpow_sub_add_one_rpow_atTop`:
  $`x^{\alpha} - (x + 1)^{\alpha} = O(\alpha \cdot x^{\alpha - 1})`.
* {forward}`Real.isBigO_rpow_sub_add_one_rpow_add_mul_principal_Ici`,
  {forward}`Real.isBigO_rpow_sub_add_one_rpow_add_mul_atTop`, and
  {forward}`Real.isBigO_natCast_rpow_sub_add_one_rpow_add_mul_atTop`: uniform and asymptotic forms
  of
  $`(x^{\alpha} - (x + 1)^{\alpha}) + \alpha \cdot x^{\alpha - 1} = O(\alpha \cdot (\alpha - 1) \cdot x^{\alpha - 2})`.

## References

* NIST _Digital Library of Mathematical Functions_, §2.10(ii), formula 2.10.15.
* F. W. J. Olver, _Asymptotics and Special Functions_, Chapter 8, §4.
-/

public section

open Asymptotics Filter Set

namespace Real

/-- *First-order forward difference of a real power.* For every real {lean}`α` and $`0 \le h \le x`,
{lean}`|(x + h) ^ α - x ^ α| ≤ max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1) * h`. -/
theorem abs_add_rpow_sub_rpow_le (α : ℝ) {x h : ℝ} (hh₀ : 0 ≤ h) (hhx : h ≤ x) :
    |(x + h) ^ α - x ^ α| ≤ max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1) * h := by
  rcases hh₀.eq_or_lt with rfl | hh
  · simp
  have hx : 0 < x := hh.trans_le hhx
  let C : ℝ := max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1)
  have hderiv : ∀ t ∈ Icc 0 h,
      HasDerivWithinAt (fun s : ℝ ↦ (x + s) ^ α) (α * (x + t) ^ (α - 1)) (Icc 0 h) t := by
    intro t ht
    have hxt : 0 < x + t := add_pos_of_pos_of_nonneg hx ht.1
    have hd := (Real.hasDerivAt_rpow_const (x := x + t) (p := α) (Or.inl hxt.ne')).comp t
      ((hasDerivAt_id t).const_add x)
    simpa only [Function.comp_def, id_eq, mul_one] using hd.hasDerivWithinAt
  have hbound : ∀ t ∈ Icc 0 h, ‖α * (x + t) ^ (α - 1)‖ ≤ C := by
    intro t ht
    have hxt : 0 < x + t := add_pos_of_pos_of_nonneg hx ht.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxt _), mul_comm |α|]
    have hle := Real.add_rpow_le_max_two_rpow_mul (α - 1) ht.1 (ht.2.trans hhx)
    calc (x + t) ^ (α - 1) * |α| ≤ (max 1 (2 ^ (α - 1)) * x ^ (α - 1)) * |α| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg α)
      _ = C := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc 0 h)
    (left_mem_Icc.mpr hh₀) (right_mem_Icc.mpr hh₀)
  simpa only [Real.norm_eq_abs, add_zero, sub_zero, abs_of_nonneg hh₀, C] using hmvt

/-- *Second-order forward difference of a real power.* For every real {lean}`α` and
$`0 \le h \le x`,
{lean}`|((x + h) ^ α - x ^ α) - α * h * x ^ (α - 1)| ≤ 2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2) * h ^ 2`.
-/
theorem abs_add_rpow_sub_rpow_sub_mul_le (α : ℝ) {x h : ℝ} (hh₀ : 0 ≤ h) (hhx : h ≤ x) :
    |((x + h) ^ α - x ^ α) - α * h * x ^ (α - 1)| ≤
      2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2) * h ^ 2 := by
  rcases hh₀.eq_or_lt with rfl | hh
  · simp
  have hx : 0 < x := hh.trans_le hhx
  let M : ℝ := max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2)
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le (f := fun s : ℝ ↦ s ^ α) (n := 1) (M := M)
    (x₀ := x) (x := x + h)
    (by
      rw [uIcc_of_le (by linarith)]
      exact fun t ht ↦ Real.contDiffAt_rpow_const_of_ne (hx.trans_le ht.1).ne')
    (by
      rw [uIoo_of_le (by linarith)]
      intro t ht
      have ht₀ : 0 < t := hx.trans ht.1
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_rpow_const', deriv_const_mul_field,
        Real.deriv_rpow_const]
      have hexp : α - 1 - 1 = α - 2 := by ring
      rw [hexp, ← mul_assoc, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht₀ _)]
      have ht_eq : t = x + (t - x) := (add_sub_cancel x t).symm
      have hle : t ^ (α - 2) ≤ max 1 (2 ^ (α - 2)) * x ^ (α - 2) := by
        rw [ht_eq]
        exact Real.add_rpow_le_max_two_rpow_mul (α - 2) (by linarith [ht.1]) (by linarith [ht.2])
      calc |α * (α - 1)| * t ^ (α - 2)
          ≤ |α * (α - 1)| * (max 1 (2 ^ (α - 2)) * x ^ (α - 2)) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = M := by simp only [M]; ring)
  have hpoly : taylorWithinEval (fun s : ℝ ↦ s ^ α) 1 univ x (x + h) =
      x ^ α + α * h * x ^ (α - 1) := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ,
      iteratedDeriv_one, Real.deriv_rpow_const, Nat.factorial_zero, Nat.cast_one, zero_add,
      pow_one, smul_eq_mul]
    ring
  have hlhs : ((x + h) ^ α - x ^ α) - α * h * x ^ (α - 1) =
      (x + h) ^ α - taylorWithinEval (fun s : ℝ ↦ s ^ α) 1 univ x (x + h) := by
    rw [hpoly]
    ring
  have hrhs : M * |(x + h) - x| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ) =
      2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2) * h ^ 2 := by
    rw [add_sub_cancel_left, abs_of_nonneg hh₀, Nat.factorial_two, Nat.cast_ofNat]
    simp only [M]
    ring
  rwa [← hlhs, hrhs] at htaylor

/-- For every real {lean}`α` and $`1 \le x`,
{lean}`|x ^ α - (x + 1) ^ α| ≤ max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1)`. -/
theorem abs_rpow_sub_add_one_rpow_le (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |x ^ α - (x + 1) ^ α| ≤ max 1 (2 ^ (α - 1)) * |α| * x ^ (α - 1) := by
  rw [abs_sub_comm]
  simpa only [mul_one] using abs_add_rpow_sub_rpow_le α zero_le_one hx

/-- *Unit-step second-order forward difference of a real power (DLMF 2.10.15, explicit form).* For
every real {lean}`α` and $`1 \le x`,
{lean}`|(x ^ α - (x + 1) ^ α) + α * x ^ (α - 1)| ≤ 2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2)`.
-/
theorem abs_rpow_sub_add_one_rpow_add_mul_le (α : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    |(x ^ α - (x + 1) ^ α) + α * x ^ (α - 1)| ≤
      2⁻¹ * max 1 (2 ^ (α - 2)) * |α * (α - 1)| * x ^ (α - 2) := by
  have h := abs_add_rpow_sub_rpow_sub_mul_le α zero_le_one hx
  have heq : (x ^ α - (x + 1) ^ α) + α * x ^ (α - 1) =
      -(((x + 1) ^ α - x ^ α) - α * 1 * x ^ (α - 1)) := by ring
  rw [heq, abs_neg]
  simpa only [one_pow, mul_one] using h

/-- For every real {lean}`α`, $`x^{\alpha} - (x + 1)^{\alpha} = O(\alpha \cdot x^{\alpha - 1})` as
$`x \to \infty`. -/
theorem isBigO_rpow_sub_add_one_rpow_atTop (α : ℝ) :
    (fun x : ℝ ↦ x ^ α - (x + 1) ^ α) =O[atTop] fun x : ℝ ↦ α * x ^ (α - 1) := by
  refine .of_bound (max 1 (2 ^ (α - 1))) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx₀ _),
    ← mul_assoc]
  exact abs_rpow_sub_add_one_rpow_le α hx

/-- Uniformly on $`[1, \infty)`,
$`(x^{\alpha} - (x + 1)^{\alpha}) + \alpha \cdot x^{\alpha - 1} = O(\alpha \cdot (\alpha - 1) \cdot x^{\alpha - 2})`
for every real {lean}`α`. -/
theorem isBigO_rpow_sub_add_one_rpow_add_mul_principal_Ici (α : ℝ) :
    (fun x : ℝ ↦ (x ^ α - (x + 1) ^ α) + α * x ^ (α - 1)) =O[𝓟 (Ici 1)]
      fun x : ℝ ↦ α * (α - 1) * x ^ (α - 2) := by
  refine .of_bound (2⁻¹ * max 1 (2 ^ (α - 2))) ?_
  rw [eventually_principal]
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx₀ _),
    ← mul_assoc]
  exact abs_rpow_sub_add_one_rpow_add_mul_le α hx

/-- For every real {lean}`α`,
$`(x^{\alpha} - (x + 1)^{\alpha}) + \alpha \cdot x^{\alpha - 1} = O(\alpha \cdot (\alpha - 1) \cdot x^{\alpha - 2})`
as $`x \to \infty`. -/
theorem isBigO_rpow_sub_add_one_rpow_add_mul_atTop (α : ℝ) :
    (fun x : ℝ ↦ (x ^ α - (x + 1) ^ α) + α * x ^ (α - 1)) =O[atTop]
      fun x : ℝ ↦ α * (α - 1) * x ^ (α - 2) :=
  (isBigO_rpow_sub_add_one_rpow_add_mul_principal_Ici α).mono
    (le_principal_iff.mpr (eventually_ge_atTop 1))

/-- *Second-order forward difference of natural powers (DLMF 2.10.15).* For every real {lean}`α`,
$`(j^{\alpha} - (j + 1)^{\alpha}) + \alpha \cdot j^{\alpha - 1} = O(\alpha \cdot (\alpha - 1) \cdot j^{\alpha - 2})`
as $`j \to \infty` in $`\mathbb{N}`. -/
theorem isBigO_natCast_rpow_sub_add_one_rpow_add_mul_atTop (α : ℝ) :
    (fun j : ℕ ↦ ((j : ℝ) ^ α - (j + 1 : ℝ) ^ α) + α * (j : ℝ) ^ (α - 1)) =O[atTop]
      fun j : ℕ ↦ α * (α - 1) * (j : ℝ) ^ (α - 2) :=
  (isBigO_rpow_sub_add_one_rpow_add_mul_atTop α).comp_tendsto tendsto_natCast_atTop_atTop

end Real
