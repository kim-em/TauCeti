/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import TauCeti.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# Polynomial cases of the regularized Kummer function

If an upper parameter of the regularized hypergeometric function
{forward_lean}`Complex.regularizedHGFun a b` is a nonpositive integer $`-n`, the series terminates
and the function is a polynomial of degree at most $`n`
({name}`Complex.regularizedHGFun_eq_sum_range_of_neg_natCast_mem` and
{name}`Complex.exists_natDegree_le_regularizedHGFun_of_neg_natCast_mem`, the latter applying to
$`\mathbf{M}(-n, b, \cdot)` with {name}`Multiset.mem_singleton_self`). For Olver's regularized
Kummer function $`\mathbf{M}(a, b, z)` this gives, for every natural $`n` and every complex $`b`,
including the nonpositive integers,
$`\mathbf{M}(-n, b, z) = \sum_{k \le n} (-n)_k z^k / (k! \Gamma(b + k))` ([DLMF
13.2.3](https://dlmf.nist.gov/13.2#E3) and the paragraph following 13.2.5). In particular
$`\mathbf{M}(-1, b, z) = \Gamma(b)^{-1} - z \Gamma(b + 1)^{-1}`, which {tactic}`simp` reduces to
$`-z` at $`b = 0`.

With Kummer's function $`M(a, b, z) = \Gamma(b) \mathbf{M}(a, b, z)` these polynomials are the
generalized Laguerre polynomials:
$`L_n^{(\alpha)}(z) = (\alpha + 1)_n / n! \cdot M(-n, \alpha + 1, z)` for $`\alpha + 1` outside the
nonpositive integers ([DLMF 13.6.19](https://dlmf.nist.gov/13.6#E19)). At $`\alpha + 1 = -m` the
factor $`\Gamma(\alpha + 1)` vanishes in Mathlib, while $`L_n^{(\alpha)}` has exact degree $`n`, so
the hypothesis cannot be dropped.

## Main results

* {forward}`Complex.regularizedHGFun_singleton_neg_natCast` — the Kummer case DLMF 13.2.3 with
  $`a = -n`.
* {forward}`Complex.regularizedHGFun_singleton_neg_one` —
  $`\mathbf{M}(-1, b, z) = \Gamma(b)^{-1} - z \Gamma(b + 1)^{-1}`.
* {forward}`Complex.regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum` — the pole-free
  binomial expansion, with the common factor $`\Gamma(b + m)^{-1}`.
* {forward}`Complex.ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast` —
  $`(b)_m \Gamma(b) \mathbf{M}(-m, b, z) = \sum_{s \le m} C(m, s) (b + s)_{m - s} (-z)^s` for $`b`
  outside the nonpositive integers, the Kummer side of DLMF 13.2.7.
* {forward}`Complex.eval_laguerre_eq_regularizedHGFun` — the Laguerre polynomials as Kummer
  functions (DLMF 13.6.19).

The binomial expansion follows the source's lemma on sums at negative integer parameters in
[DLMF/Confluent/BasicProperties/Continuity.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Confluent/BasicProperties/Continuity.lean)
of B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), adapted to the regularized Kummer function.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Nat

namespace Complex

/-- *DLMF 13.2.3* for $`a = -n`: for every natural {lean}`n` and every complex {lean}`b`,
$`\mathbf{M}(-n, b, z) = \sum_{k \le n} (-n)_k z^k / (k! \Gamma(b + k))`. -/
theorem regularizedHGFun_singleton_neg_natCast (b z : ℂ) (n : ℕ) :
    regularizedHGFun {-(n : ℂ)} {b} z =
      ∑ k ∈ range (n + 1), (ascPochhammer ℂ k).eval (-(n : ℂ)) * z ^ k /
        (k ! * Gamma (b + k)) := by
  rw [regularizedHGFun_eq_sum_range_of_neg_natCast_mem (Multiset.mem_singleton_self _) z]
  exact sum_congr rfl fun k _ => by rw [regularizedHGFunCoeff_singleton, div_mul_eq_mul_div₀]

/-- $`\mathbf{M}(-1, b, z) = \Gamma(b)^{-1} - z \Gamma(b + 1)^{-1}` for every complex {lean}`b`. -/
@[simp]
theorem regularizedHGFun_singleton_neg_one (b z : ℂ) :
    regularizedHGFun {-1} {b} z = (Gamma b)⁻¹ - z * (Gamma (b + 1))⁻¹ := by
  simpa [sum_range_succ, sub_eq_add_neg, div_eq_mul_inv] using
    regularizedHGFun_singleton_neg_natCast b z 1

/-- A pole-free binomial expansion of the terminating regularized Kummer function:
$`\mathbf{M}(-m, b, z) = \Gamma(b + m)^{-1} \sum_{s \le m} C(m, s) (b + s)_{m-s} (-z)^s` for every
complex {lean}`b`. -/
theorem regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum (b z : ℂ) (m : ℕ) :
    regularizedHGFun {-(m : ℂ)} {b} z = (Gamma (b + m))⁻¹ *
      ∑ s ∈ range (m + 1), (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) *
        (-z) ^ s := by
  rw [regularizedHGFun_singleton_neg_natCast, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  have hsm : s ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hs)
  have hG := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (b + s) (m - s)
  -- Combine the two shifts to match the common Gamma factor `Γ(b + m)⁻¹`.
  rw [show b + s + ((m - s : ℕ) : ℂ) = b + m by
    push_cast [Nat.cast_sub hsm]
    ring] at hG
  rw [div_eq_mul_inv, mul_inv_rev, hG, TauCeti.ascPochhammer_eval_neg_natCast, neg_pow z]
  have hs0 : (s ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero s
  field_simp

/-- The Kummer side of *DLMF 13.2.7*: for {lean}`b` outside the nonpositive integers,
$`(b)_m \Gamma(b) \mathbf{M}(-m, b, z) = \sum_{s \le m} C(m, s) (b + s)_{m - s} (-z)^s`, that is
$`(b)_m M(-m, b, z)` with Kummer's function $`M(a, b, z) = \Gamma(b) \mathbf{M}(a, b, z)`. At
$`b = -j` the left side is $`0` through $`\Gamma(b) = 0`, while the right side is not $`0` in
general (it is $`-z` at $`m = 1`, $`b = 0`). -/
theorem ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast {b : ℂ}
    (hb : ∀ k : ℕ, b ≠ -k) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ m).eval b * (Gamma b * regularizedHGFun {-(m : ℂ)} {b} z) =
      ∑ s ∈ range (m + 1), (m.choose s : ℂ) * (ascPochhammer ℂ (m - s)).eval (b + s) *
        (-z) ^ s := by
  have hG := Gamma_add_natCast_eq_ascPochhammer_eval_mul hb m
  have hGm : Gamma (b + m) ≠ 0 := Gamma_ne_zero fun k hk => hb (k + m) (by
    push_cast
    linear_combination hk)
  rw [regularizedHGFun_singleton_neg_natCast_eq_inv_Gamma_mul_sum]
  rw [← mul_assoc, ← hG, ← mul_assoc, mul_inv_cancel₀ hGm, one_mul]

/-- *The Laguerre polynomials as Kummer functions* (DLMF 13.6.19): for $`\alpha + 1` outside the
nonpositive integers,
$`L_n^{(\alpha)}(z) = (\alpha + 1)_n / n! \cdot \Gamma(\alpha + 1) \mathbf{M}(-n, \alpha + 1, z)`,
that is $`(\alpha + 1)_n / n! \cdot M(-n, \alpha + 1, z)` with Kummer's function
$`M(a, b, z) = \Gamma(b) \mathbf{M}(a, b, z)`. -/
theorem eval_laguerre_eq_regularizedHGFun {α : ℂ} (hα : ∀ m : ℕ, α + 1 ≠ -m) (n : ℕ) (z : ℂ) :
    (laguerre α n).eval z = (ascPochhammer ℂ n).eval (α + 1) / n ! *
      (Gamma (α + 1) * regularizedHGFun {-(n : ℂ)} {α + 1} z) := by
  rw [div_mul_eq_mul_div,
    ascPochhammer_eval_mul_Gamma_mul_regularizedHGFun_singleton_neg_natCast hα, sum_div,
    eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_laguerre_le α n))]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  rw [coeff_laguerre_of_le_eq_algebraMap_mul_eval _ hkn, Nat.cast_choose ℂ hkn, neg_pow z]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
  -- Match the shifted Pochhammer arguments after expanding the Laguerre coefficient.
  rw [show α + 1 + k = α + k + 1 by ring]
  have hn0 : (n ! : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

end Complex
