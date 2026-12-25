/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import TauCeti.Data.Nat.GCD
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign of the four-factor product to the left of $`1`

For quadratic characters $`\chi` and $`\psi`, the product
$`F(s) = \zeta(s) L(s, \chi) L(s, \psi) L(s, \chi\psi)` has nonnegative Dirichlet coefficients
({name (scope := "TauCeti.NumberTheory.LSeries.Quadratic.Pair.Basic")}`DirichletCharacter.zetaMulPairCoeffs_nonneg`)
and a pole at $`1`. Siegel's theorem, in Goldfeld's form, bounds its residue at $`1` from below in
terms of $`1 - \beta` at any real point $`\beta < 1` where $`F(\beta) \le 0`. This file supplies
that sign condition.

Let $`0 < \beta < 1`. Then $`\zeta(\beta)` is a negative real number
({name}`TauCeti.riemannZeta_lt_zero`). If none of the three L-functions vanishes on $`(\beta, 1)`,
each of them is a nonnegative real number at $`\beta`
({name}`DirichletCharacter.LFunction_nonneg_of_forall_ne_zero`), so $`F(\beta) \le 0`. If one of
them vanishes at $`\beta` itself, then $`F(\beta) = 0` trivially. These are the two alternatives of
the argument: either no character has a real zero close to $`1`, or a fixed character has one.

The product character must be nonprincipal. If $`\chi\psi` is principal, for instance if
$`\chi = \psi`, the fourth factor is $`\zeta` times finitely many Euler factors that are positive on
$`(0, 1)`, so it has the same sign as $`\zeta` there and this argument gives no sign for
$`F(\beta)`. The product character $`\chi\psi` lives at the common level and is usually imprimitive,
but on $`(0, 1)` its L-function has the same zeros as that of its primitive character
({name (scope := "TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel")}`DirichletCharacter.LFunction_changeLevel_eq_zero_iff`).

## Main results

* {forward}`DirichletCharacter.pair_nonpos_of_forall_ne_zero`: if the three L-functions have no zero
  on $`(\beta, 1)` with $`0 < \beta < 1`, then $`F(\beta) \le 0`.

## References

* D. Goldfeld, _A simple proof of Siegel's theorem_, Proc. Nat. Acad. Sci. USA 71 (1974), 1055.
* H. Davenport, _Multiplicative Number Theory_, the chapter on Siegel's theorem.
-/

public section

open Complex
open scoped ComplexOrder

namespace DirichletCharacter

variable {M N : ℕ} [NeZero M] [NeZero N] {χ : DirichletCharacter ℂ M} {ψ : DirichletCharacter ℂ N}

/-- Let {lean}`χ`, {lean}`ψ` be nonprincipal quadratic characters with nonprincipal product, and
$`0 < \beta < 1`. If none of $`L(s, \chi)`, $`L(s, \psi)` and $`L(s, \chi\psi)` vanishes on
$`(\beta, 1)`, then the four-factor product
$`\zeta(\beta) L(\beta, \chi) L(\beta, \psi) L(\beta, \chi\psi)` is a nonpositive real number. -/
theorem pair_nonpos_of_forall_ne_zero (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) (hχ₁ : χ ≠ 1)
    (hψ₁ : ψ ≠ 1) (hχψ₁ : χ.mul ψ ≠ 1) {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (h : ∀ σ ∈ Set.Ioo β 1,
      χ.LFunction σ ≠ 0 ∧ ψ.LFunction σ ≠ 0 ∧ (χ.mul ψ).LFunction σ ≠ 0) :
    riemannZeta β * χ.LFunction β * ψ.LFunction β * (χ.mul ψ).LFunction β ≤ 0 := by
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (TauCeti.riemannZeta_lt_zero hβ₀ hβ₁).le
      (LFunction_nonneg_of_forall_ne_zero hχ hχ₁ fun σ hσ ↦ (h σ hσ).1))
      (LFunction_nonneg_of_forall_ne_zero hψ hψ₁ fun σ hσ ↦ (h σ hσ).2.1))
      (LFunction_nonneg_of_forall_ne_zero (isQuadratic_mul hχ hψ) hχψ₁
        fun σ hσ ↦ (h σ hσ).2.2)

end DirichletCharacter
