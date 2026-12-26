/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RingTheory.Polynomial.Cyclotomic.Reflect
import scripts.DocRoles

set_option doc.verso true

/-!
# Cyclotomic derivatives at roots of unity

Palindromicity determines how the derivative of a cyclotomic polynomial changes when the
primitive root at which it is evaluated is inverted
({forward}`IsPrimitiveRoot.eval_derivative_cyclotomic_inv_mul_pow`).

At any root $`\zeta` of $`\Phi_n` in a commutative ring $`R`, differentiating
$`X^n - 1 = \Phi_n \cdot \prod_{d \mid n, d < n} \Phi_d` shows that $`\Phi_n'(\zeta)` divides $`n`
in $`R` with explicit integral cofactor
$`\zeta \cdot \prod_{d \in \operatorname{properDivisors}(n)} \Phi_d(\zeta)`
({forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`,
{forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_dvd`), without needing any domain,
characteristic, or different-ideal hypotheses. For a prime-power order $`p^{k + 1}` the cofactor is
$`(\zeta^{p^k} - 1) \cdot \zeta`
({forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_prime_pow_mul`).

## Main results

* {forward}`IsPrimitiveRoot.eval_derivative_cyclotomic_inv_mul_pow`: relation between
  $`\Phi_n'(\zeta^{-1})` and $`\Phi_n'(\zeta)` for a primitive $`n`-th root of unity ($`n > 2`).
* {forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`: at a root $`\zeta` of $`\Phi_n`,
  $`\Phi_n'(\zeta) \cdot \left(\zeta \cdot \prod_{d \in \operatorname{properDivisors}(n)} \Phi_d(\zeta)\right) = n`.
* {forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_dvd`: at a root $`\zeta` of $`\Phi_n`,
  $`\Phi_n'(\zeta) \mid n`.
* {forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_prime_pow_mul`: for a prime $`p` and a root
  $`\zeta` of $`\Phi_{p^{k+1}}`,
  $`\Phi_{p^{k+1}}'(\zeta) \cdot ((\zeta^{p^k} - 1) \cdot \zeta) = p^{k + 1}`.

## Provenance

{forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod` and
{forward}`Polynomial.IsRoot.eval_derivative_cyclotomic_dvd` are due to
[sqrt-of-2](https://github.com/sqrt-of-2) (Apache 2.0 license). The divisibility target and
differentiation argument are adapted from the source's relative-different specification lemma and
the source's lemma that the derivative of the cyclotomic polynomial at the root divides $`q_1` in
[grh/src/New/Derivatives/Field/PrimeDecomposition.lean][PrimeDecomposition] of lsernau/grh-lean
(https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC), using Mathlib's {name}`Polynomial.eq_cyclotomic_iff` for the explicit cofactor.

[PrimeDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/PrimeDecomposition.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Polynomial

namespace IsPrimitiveRoot

/-- For an order $`n > 2`, the derivative of $`\Phi_n` at the inverse primitive root is minus the
original derivative times the inverse of $`\zeta^{\varphi(n) - 2}`. -/
theorem eval_derivative_cyclotomic_inv_mul_pow {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {ζ : Rˣ} (hζ : IsPrimitiveRoot (ζ : R) n) (hn : 2 < n) :
    (cyclotomic n R).derivative.eval (↑ζ⁻¹ : R) * (ζ : R) ^ (n.totient - 2) =
      -(cyclotomic n R).derivative.eval (ζ : R) := by
  have hn0 : 0 < n := by omega
  have hφ : 2 ≤ n.totient := by
    obtain ⟨m, hm⟩ := Nat.totient_even hn
    have := Nat.totient_pos.mpr hn0
    omega
  have hdeg : (n.totient - 2) + 1 + 1 = n.totient := by omega
  have h := eval_derivative_reflect_mul_pow (cyclotomic n R) (k := n.totient - 2 + 1)
    (by simp [natDegree_cyclotomic, hdeg]) ζ (hζ.isRoot_cyclotomic hn0)
  rw [hdeg, reflect_cyclotomic (by omega)] at h
  apply ζ.isUnit.mul_left_cancel
  simpa only [pow_succ, neg_mul, mul_neg, mul_assoc, mul_comm, mul_left_comm] using h

end IsPrimitiveRoot

namespace Polynomial.IsRoot

variable {R : Type*} [CommRing R] {n : ℕ} {ζ : R}

/-- At a root of $`\Phi_n`, the product of $`\Phi_n'(\zeta)`, {lean}`ζ`, and $`\Phi_d(\zeta)` over
the proper divisors $`d` of {lean}`n` is {lean}`n`. This holds even in residue characteristic
dividing {lean}`n`. -/
theorem eval_derivative_cyclotomic_mul_prod (hζ : (cyclotomic n R).IsRoot ζ) :
    (cyclotomic n R).derivative.eval ζ *
      (ζ * ∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ) = (n : R) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  have hfac := (eq_cyclotomic_iff hn (cyclotomic n R)).mp rfl
  have hpow : ζ ^ n = 1 := by
    simpa [IsRoot.def, sub_eq_zero] using
      isRoot_of_unity_of_root_cyclotomic (Nat.mem_divisors_self n hn.ne') hζ
  have hder : (cyclotomic n R).derivative.eval ζ *
      (∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ) = (n : R) * ζ ^ (n - 1) := by
    simpa [derivative_X_pow, eval_prod, hζ.eq_zero] using
      congrArg (fun p : R[X] ↦ p.derivative.eval ζ) hfac
  calc
    _ = ((cyclotomic n R).derivative.eval ζ *
          (∏ d ∈ n.properDivisors, (cyclotomic d R).eval ζ)) * ζ := by ac_rfl
    _ = (n : R) * ζ ^ n := by rw [hder, mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
    _ = n := by simp [hpow]

/-- The value of $`\Phi_n'` at a root of $`\Phi_n` divides the level in the coefficient ring. -/
theorem eval_derivative_cyclotomic_dvd (hζ : (cyclotomic n R).IsRoot ζ) :
    (cyclotomic n R).derivative.eval ζ ∣ (n : R) :=
  ⟨_, hζ.eval_derivative_cyclotomic_mul_prod.symm⟩

/-- At a root {lean}`ζ` of $`\Phi_{p^{k+1}}` for a prime {lean}`p`, the product of
$`\Phi_{p^{k+1}}'(\zeta)` with $`\zeta^{p^k} - 1` and {lean}`ζ` is $`p^{k + 1}`. This is the
prime-power case of {name}`Polynomial.IsRoot.eval_derivative_cyclotomic_mul_prod`. -/
theorem eval_derivative_cyclotomic_prime_pow_mul {p k : ℕ} [hp : Fact p.Prime]
    (hζ : (cyclotomic (p ^ (k + 1)) R).IsRoot ζ) :
    (cyclotomic (p ^ (k + 1)) R).derivative.eval ζ * ((ζ ^ p ^ k - 1) * ζ) =
      (p : R) ^ (k + 1) := by
  have h := hζ.eval_derivative_cyclotomic_mul_prod
  rw [Nat.properDivisors_prime_pow hp.out, ← Nat.divisors_prime_pow hp.out, ← eval_prod,
    prod_cyclotomic_eq_X_pow_sub_one (pow_pos hp.out.pos k)] at h
  simpa [mul_comm ζ] using h

end Polynomial.IsRoot
