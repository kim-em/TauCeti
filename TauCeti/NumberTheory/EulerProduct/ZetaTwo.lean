/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues
import scripts.DocRoles

set_option doc.verso true

/-!
# The Euler product of $`\zeta(2)` over the reals

Euler's product formula for $`\zeta(2) = \sum n^{-2} = \pi^2 / 6` ({name}`hasSum_zeta_two`) gives
$`\prod_p (1 - 1/p^2) = 6/\pi^2`, the product over all primes. This is the probability that an
integer is squarefree, or that two integers are coprime, and it is the shape of the Euler products
of local densities that are $`1 - 1/p^2` at almost every prime.

Mathlib states the Euler product of the Riemann zeta function over $`\mathbb{C}`
({name (scope := "Mathlib.NumberTheory.EulerProduct.DirichletLSeries")}`riemannZeta_eulerProduct_hasProd`).
The real form here is obtained directly from the completely multiplicative function
$`n \mapsto 1/n^2` on $`\mathbb{R}`.

## Main results

* {forward}`TauCeti.hasProd_one_sub_one_div_prime_sq`: the product over the primes of $`1 - 1/p^2`
  is $`6/\pi^2`.
* {forward}`TauCeti.tprod_one_sub_one_div_prime_sq`: the same as an equality of {name}`tprod`.
-/

public section

open Real

namespace TauCeti

/-- *Euler's product for $`1/\zeta(2)`.* The product over all primes of $`1 - 1/p^2` converges to
$`6/\pi^2`. -/
theorem hasProd_one_sub_one_div_prime_sq :
    HasProd (fun p : Nat.Primes ↦ 1 - 1 / (p : ℝ) ^ 2) (6 / π ^ 2) := by
  -- The completely multiplicative function `n ↦ 1/n²`, which vanishes at `0`.
  let f : ℕ →*₀ ℝ :=
    { toFun n := 1 / (n : ℝ) ^ 2
      map_zero' := by simp
      map_one' := by simp
      map_mul' m n := by push_cast; ring }
  have hf (n : ℕ) : f n = 1 / (n : ℝ) ^ 2 := (rfl)
  have hsum : Summable (‖f ·‖) := by
    simpa [hf, abs_of_nonneg] using hasSum_zeta_two.summable
  have H := EulerProduct.eulerProduct_completely_multiplicative_hasProd hsum
  rw [funext hf, hasSum_zeta_two.tsum_eq] at H
  simpa [hf] using H.inv₀ (by positivity)

/-- *Euler's product for $`1/\zeta(2)`.* The product over all primes of $`1 - 1/p^2` is $`6/\pi^2`.
-/
theorem tprod_one_sub_one_div_prime_sq :
    ∏' p : Nat.Primes, (1 - 1 / (p : ℝ) ^ 2) = 6 / π ^ 2 :=
  hasProd_one_sub_one_div_prime_sq.tprod_eq

end TauCeti
