/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer
import scripts.DocRoles

set_option doc.verso true

/-!
# The product of two $`{}_0F_1` functions as a $`{}_2F_3` function

For the regularized functions $`\mathbf{F}(; b; z) = {}_0F_1(; b; z) / \Gamma(b)` of
{name}`Complex.regularizedHGFun`, the product of two $`{}_0F_1` functions of the same argument is a
$`{}_2F_3` function of four times the argument,

$`\mathbf{F}(; a; z) \mathbf{F}(; b; z) = \Gamma(a + b - 1) \mathbf{F}((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; 4z)`,

for all complex $`z` and all $`a`, $`b` such that $`a + b - 1` is not a nonpositive integer (DLMF
16.12.1, in regularized form). No condition on $`a` or on $`b` separately is needed: at the
nonpositive integers both sides are given by the same everywhere convergent series. At
$`a + b - 1 = -k` the right-hand side is $`0`, by Mathlib's value $`\Gamma(-k) = 0`, and the
identity fails in general.

The coefficient of $`z^n` in the product is $`(a + b + n - 1)_n / (n! \Gamma(a + n) \Gamma(b + n))`,
by the Chu–Vandermonde sum ({name}`Complex.hasSum_regularizedHGFun_zero_singleton_mul`); the
duplication formula $`(c)_{2n} = 4^n (c/2)_n ((c + 1)/2)_n` and $`\Gamma(c + n) = (c)_n \Gamma(c)`
for $`c = a + b - 1` identify it with the coefficient of the right-hand side.

## Main results

* {forward}`Complex.regularizedHGFun_zero_singleton_mul`: the product formula.

## References

* [NIST Digital Library of Mathematical Functions, 16.12.1](https://dlmf.nist.gov/16.12.E1)

The reduction to a coefficient identity follows the proof of the classical form of the formula
in B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), file
DLMF/GeneralizedHypergeometric/Transformations.lean, theorem
generalizedHypergeometric\_0F1\_product.
-/

public section

open scoped Nat

namespace Complex

/-- For $`a + b - 1` off the nonpositive integers, $`\Gamma(a + b - 1) 4^n` times the {lean}`n`th
coefficient of $`\mathbf{F}((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; \cdot)` is the {lean}`n`th
coefficient $`(a + b + n - 1)_n / (n! \Gamma(a + n) \Gamma(b + n))` of the product
$`\mathbf{F}(; a; \cdot) \mathbf{F}(; b; \cdot)`. -/
private theorem Gamma_mul_regularizedHGFunCoeff_mul_four_pow {a b : ℂ}
    (h : ∀ k : ℕ, a + b - 1 ≠ -k) (n : ℕ) :
    Gamma (a + b - 1) *
        (regularizedHGFunCoeff {(a + b) / 2, (a + b - 1) / 2} {a, b, a + b - 1} n * 4 ^ n) =
      (ascPochhammer ℂ n).eval (a + b + n - 1) / (n ! * Gamma (a + n) * Gamma (b + n)) := by
  have hΓ : Gamma (a + b - 1 + n) = (ascPochhammer ℂ n).eval (a + b - 1) * Gamma (a + b - 1) :=
    Gamma_add_natCast_eq_ascPochhammer_eval_mul h n
  have hΓ0 : Gamma (a + b - 1) ≠ 0 := Gamma_ne_zero h
  have hp0 : (ascPochhammer ℂ n).eval (a + b - 1) ≠ 0 :=
    TauCeti.ascPochhammer_eval_ne_zero h n
  have hdup := TauCeti.ascPochhammer_eval_two_mul ((a + b - 1) / 2) n
  rw [show 2 * ((a + b - 1) / 2) = a + b - 1 by ring,
    show (a + b - 1) / 2 + 1 / 2 = (a + b) / 2 by ring, two_mul,
    TauCeti.ascPochhammer_add_eval] at hdup
  have key : Gamma (a + b - 1) * ((ascPochhammer ℂ n).eval ((a + b) / 2) *
      (ascPochhammer ℂ n).eval ((a + b - 1) / 2) * 4 ^ n) / Gamma (a + b - 1 + n) =
      (ascPochhammer ℂ n).eval (a + b + n - 1) := by
    rw [hΓ, show a + b + n - 1 = a + b - 1 + n by ring, div_eq_iff (mul_ne_zero hp0 hΓ0)]
    linear_combination -Gamma (a + b - 1) * hdup
  rw [← key]
  simp only [regularizedHGFunCoeff, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  ring

/-- *The product of two $`{}_0F_1` functions* (DLMF 16.12.1, in regularized form): for all complex
{lean}`z` and all {lean}`a`, {lean}`b` such that $`a + b - 1` is not a nonpositive integer,
$`\mathbf{F}(; a; z) \mathbf{F}(; b; z) = \Gamma(a + b - 1) \mathbf{F}((a + b)/2, (a + b - 1)/2; a, b, a + b - 1; 4z)`.
-/
theorem regularizedHGFun_zero_singleton_mul (a b : ℂ) (h : ∀ k : ℕ, a + b - 1 ≠ -k) (z : ℂ) :
    regularizedHGFun 0 {a} z * regularizedHGFun 0 {b} z =
      Gamma (a + b - 1) *
        regularizedHGFun {(a + b) / 2, (a + b - 1) / 2} {a, b, a + b - 1} (4 * z) := by
  refine (hasSum_regularizedHGFun_zero_singleton_mul a b z).unique ?_
  convert (hasSum_regularizedHGFun (a := {(a + b) / 2, (a + b - 1) / 2})
    (b := {a, b, a + b - 1}) (by simp) (4 * z)).mul_left (Gamma (a + b - 1)) using 1
  funext n
  rw [← Gamma_mul_regularizedHGFunCoeff_mul_four_pow h n, mul_pow]
  ring

end Complex
