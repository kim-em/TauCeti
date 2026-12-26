/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.T3.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The addition formula for $`{}_0F_1` from Miller's group $`T_3`

The matrix elements of the multiplier representation of Miller's complex group $`T_3` are, up to
powers of the group coordinates, functions $`{}_0F_1` at positive integral parameter (Miller
(3.12)). So their addition theorem $`A_{lk}(g h) = \sum_j A_{lj}(g) A_{jk}(h)`, taken at
$`\tau = 0`, is an addition formula for $`{}_0F_1` (Miller (3.16)): for complex $`b_1`, $`b_2`,
$`c_1`, $`c_2` and a natural number $`n`,

$`\frac{(b_1 + b_2)^n}{n!} {}_0F_1(; n + 1; (b_1 + b_2)(c_1 + c_2)) = \sum_{j \in \mathbb{Z}} \frac{b_1^{j^+} c_1^{j^-} b_2^{(n - j)^+} c_2^{(n - j)^-}}{|j|!\,|n - j|!} {}_0F_1(; |j| + 1; b_1 c_1)\, {}_0F_1(; |n - j| + 1; b_2 c_2)`,

where $`m^+ = \max m 0` and $`m^- = \max (-m) 0`. It is stated here for every integer $`n`, the left
side then being
$`\frac{(b_1 + b_2)^{n^+} (c_1 + c_2)^{n^-}}{|n|!} {}_0F_1(; |n| + 1; (b_1 + b_2)(c_1 + c_2))`, and
it is written with Mathlib's regularized $`{}_0F_1(; c; w) / \Gamma(c) =`
{forward_lean}`Complex.regularizedHGFun 0 {c} w`, which absorbs the factorials.

The proof uses the $`{}_0F_1` form {name}`TauCeti.T3.millerMatrix_eq_mul_regularizedHGFun` of the
matrix elements (Miller (3.12)′).

Miller lists four special cases (p. 57).
* At $`(b_1, c_1, b_2, c_2) = (1, 0, 0, x)` the formula is the power series of $`{}_0F_1`, which is
  Mathlib's definition.
* At $`(1, x, 0, y)` only the terms $`j \ge n` survive, and the formula is the Taylor expansion
  $`{}_0F_1(; b; x + y) / \Gamma(b) = \sum_j \frac{y^j}{j!} {}_0F_1(; b + j; x) / \Gamma(b + j)` at
  $`b = n + 1`. For every complex $`b` it is
  {name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative")}`Complex.hasSum_regularizedHGFun_zero_singleton_add`,
  in {module -checked}`TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative`.
* At $`(x, 1, 0, -1)` it is
  $`1 / \Gamma(b) = \sum_j \frac{(-x)^j}{j!} {}_0F_1(; b + j; x) / \Gamma(b + j)`, again at
  $`b = n + 1`; for every complex $`b` it is
  {name (scope := "TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative")}`Complex.hasSum_neg_pow_mul_regularizedHGFun_zero_singleton`,
  in the same file.
* At $`(x, x, y, y)` it is an expansion of $`{}_0F_1` at $`(x + y)^2` in products of functions
  $`{}_0F_1` at $`x^2` and $`y^2`.

## Main statements

* {forward}`Complex.hasSum_regularizedHGFun_zero_addition`: the addition formula (3.16).
* {forward}`Complex.hasSum_regularizedHGFun_zero_addition_sq`: the special case at $`(x, x, y, y)`.

## References

* W. Miller, Jr., _Lie Theory and Special Functions_, Mathematics in Science and Engineering 43,
  Academic Press, 1968, §3-1, (3.10), (3.12)′ and (3.16), pp. 55–57.
-/

public section

open Complex

namespace Complex

open TauCeti

/-- *The addition formula for $`{}_0F_1`* (Miller (3.16)): for complex {lean}`b₁`, {lean}`c₁`,
{lean}`b₂`, {lean}`c₂` and every integer {lean}`n`, with $`m^+ = \max m 0` and
$`\mathbf{F}(c; w) = {}_0F_1(; c; w) / \Gamma(c)`,
$`(b_1 + b_2)^{n^+} (c_1 + c_2)^{(-n)^+} \mathbf{F}(|n| + 1; (b_1 + b_2)(c_1 + c_2))` is the sum
over $`j \in \mathbb{Z}` of
$`b_1^{j^+} c_1^{(-j)^+} \mathbf{F}(|j| + 1; b_1 c_1)\, b_2^{(n - j)^+} c_2^{(j - n)^+} \mathbf{F}(|n - j| + 1; b_2 c_2)`.
For $`n \ge 0` the factor $`(c_1 + c_2)^{(-n)^+}` is $`1`. -/
theorem hasSum_regularizedHGFun_zero_addition (b₁ c₁ b₂ c₂ : ℂ) (n : ℤ) :
    HasSum (fun j : ℤ =>
        (b₁ ^ j.toNat * c₁ ^ (-j).toNat * regularizedHGFun 0 {(j.natAbs : ℂ) + 1} (b₁ * c₁)) *
          (b₂ ^ (n - j).toNat * c₂ ^ (j - n).toNat *
            regularizedHGFun 0 {((n - j).natAbs : ℂ) + 1} (b₂ * c₂)))
      ((b₁ + b₂) ^ n.toNat * (c₁ + c₂) ^ (-n).toNat *
        regularizedHGFun 0 {(n.natAbs : ℂ) + 1} ((b₁ + b₂) * (c₁ + c₂))) := by
  -- the addition theorem of the matrix elements for the product of `(b₂, c₂, 0)` and `(b₁, c₁, 0)`
  have h := T3.hasSum_millerMatrix_mul 1 0 n 0 ⟨b₂, c₂, 0⟩ ⟨b₁, c₁, 0⟩
  simp only [T3.millerMatrix_eq_mul_regularizedHGFun, T3.mul_b, T3.mul_c, T3.mul_τ, add_zero,
    neg_zero, mul_zero, exp_zero, one_mul, one_pow, sub_zero, zero_sub, add_comm b₂,
    add_comm c₂] at h
  exact h.congr_fun fun j => mul_comm _ _

/-- The addition formula for $`{}_0F_1` at squares (Miller, p. 57): for complex {lean}`x`, {lean}`y`
and every integer {lean}`n`, with $`\mathbf{F}(c; w) = {}_0F_1(; c; w) / \Gamma(c)`,
$`(x + y)^{|n|} \mathbf{F}(|n| + 1; (x + y)^2) = \sum_{j \in \mathbb{Z}} x^{|j|} y^{|n - j|} \mathbf{F}(|j| + 1; x^2)\, \mathbf{F}(|n - j| + 1; y^2)`.
-/
theorem hasSum_regularizedHGFun_zero_addition_sq (x y : ℂ) (n : ℤ) :
    HasSum (fun j : ℤ => (x ^ j.natAbs * regularizedHGFun 0 {(j.natAbs : ℂ) + 1} (x ^ 2)) *
        (y ^ (n - j).natAbs * regularizedHGFun 0 {((n - j).natAbs : ℂ) + 1} (y ^ 2)))
      ((x + y) ^ n.natAbs * regularizedHGFun 0 {(n.natAbs : ℂ) + 1} ((x + y) ^ 2)) := by
  have hpow (z : ℂ) (m : ℤ) : z ^ m.toNat * z ^ (-m).toNat = z ^ m.natAbs := by
    rw [← pow_add, Int.toNat_add_toNat_neg_eq_natAbs]
  simpa only [← neg_sub n, hpow, ← sq] using hasSum_regularizedHGFun_zero_addition x x y y n

end Complex
