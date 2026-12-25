/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L`-series of $`\zeta \cdot \chi`

For a Dirichlet character $`\chi`, Mathlib's {forward_lean}`DirichletCharacter.zetaMul χ` is the
Dirichlet convolution $`\zeta \cdot \chi` of the constant function $`1` with $`\chi`. On the
half-plane $`\operatorname{Re} s > 1` its $`L`-series is $`\zeta(s) L(s, \chi)`. For the character
of a quadratic field this is the factorization of its Dedekind zeta function
({name (scope := "TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta")}`TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction`).

## Main results

* {forward}`DirichletCharacter.LSeries_zetaMul`: for every character $`\chi`, the $`L`-series of
  $`\zeta \cdot \chi` is $`\zeta(s) L(s, \chi)` on $`\operatorname{Re} s > 1`.
* {forward}`DirichletCharacter.zetaMul_prime_pow_of_eq_neg_one`: when $`\chi(p) = -1`, the
  prime-power coefficients of $`\zeta \cdot \chi` are $`1` at even exponents and $`0` at odd
  exponents.

## References

* The proof of {forward}`DirichletCharacter.LSeries_zetaMul` follows the private lemma
  {name (scope := "Mathlib.NumberTheory.LSeries.Nonvanishing")}`DirichletCharacter.BadChar.F_eq_LSeries`
  of Mathlib's {module}`Mathlib.NumberTheory.LSeries.Nonvanishing`.
* The prime-power evaluation follows the calculation in Mathlib's
  {name}`DirichletCharacter.zetaMul_prime_pow_nonneg` in the same file.
-/

public section

namespace DirichletCharacter

variable {N : ℕ}

/-- If $`\chi(p) = -1`, the coefficients of $`\zeta \cdot \chi` at powers of {lean}`p` are $`1` at
even exponents and $`0` at odd exponents. -/
theorem zetaMul_prime_pow_of_eq_neg_one {χ : DirichletCharacter ℂ N} {p : ℕ}
    (hp : p.Prime) (hχ : χ p = -1) (k : ℕ) :
    χ.zetaMul (p ^ k) = if _root_.Even k then 1 else 0 := by
  simp only [zetaMul, ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [← χ.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp.ne_zero),
    Nat.cast_pow, map_pow, hχ, neg_one_geom_sum]
  simp only [Nat.even_add_one, ite_not]

variable [NeZero N]

/-- *The $`L`-series of $`\zeta \cdot \chi`.* On $`\operatorname{Re} s > 1`, the $`L`-series of
Mathlib's convolution {lean}`DirichletCharacter.zetaMul χ` of the constant function $`1` with
{lean}`χ` is $`\zeta(s) L(s, \chi)`. -/
theorem LSeries_zetaMul (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries χ.zetaMul s = riemannZeta s * χ.LFunction s := by
  rw [zetaMul, ← ArithmeticFunction.coe_mul, LSeries_convolution', χ.LFunction_eq_LSeries hs]
  · congr 1
    · simp_rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,
        ← ArithmeticFunction.natCoe_apply]
    · exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
  · exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs
  · exact (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr <|
      ZMod.LSeriesSummable_of_one_lt_re χ hs

/-- On $`\operatorname{Re} s > 1`, the convolution $`\zeta \cdot \chi` has an absolutely convergent
Dirichlet series with sum $`\zeta(s) L(s, \chi)`. -/
theorem LSeriesHasSum_zetaMul (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum χ.zetaMul s (riemannZeta s * χ.LFunction s) := by
  rw [← LSeries_zetaMul χ hs]
  exact (χ.LSeriesSummable_zetaMul hs).LSeriesHasSum

end DirichletCharacter
