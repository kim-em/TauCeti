/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Hermite.Basic

import TauCeti.RingTheory.Polynomial.Hermite.Heat
import scripts.DocRoles

set_option doc.verso true

/-!
# The rotation formula for the probabilists' Hermite polynomials

For $`c, s \in R` in a commutative ring with $`c^2 + s^2 = 1`, the probabilists' Hermite polynomials
{forward_lean}`Hₙ = Polynomial.hermite n` satisfy

  $`H_n(c x + s y) = \sum_{m \le n} \binom{n}{m} c^{n-m} s^m H_{n-m}(x) H_m(y)`.

Over $`\mathbb{C}` this is the coefficient form of the factorization of the generating function
$`\exp(z t - t^2/2)` at $`z = c x + s y` into the generating functions at $`x` (with $`t` scaled by
$`c`) and at $`y` (with $`t` scaled by $`s`). Here it is proved over an arbitrary commutative ring,
as the case of total variance $`c^2 + s^2 = 1` of the addition formula
{name}`TauCeti.eval_hermiteHeat_add_add` for the Hermite polynomials with a variance parameter,
together with the scaling {name}`TauCeti.eval_hermiteHeat_sq_mul`. With $`c = \cos t` and
$`s = \sin t` it is the terminating case $`a = -n - 1/2` of the rotational addition theorem for
parabolic cylinder functions (DLMF 12.13.5), where $`U(-k - 1/2, z) = \exp(-z^2/4) H_k(z)` (DLMF
12.7.2).

## Main statements

* {forward}`Polynomial.hermite_aeval_mul_add_mul`: the rotation formula.

## References

* _NIST Digital Library of Mathematical Functions_, [12.7.2](https://dlmf.nist.gov/12.7#E2) and
  [12.13.5](https://dlmf.nist.gov/12.13#E5).
-/

public section

namespace Polynomial

open Finset

variable {R : Type*} [CommRing R]

/-- *Rotation formula for the Hermite polynomials.* If $`c^2 + s^2 = 1`, then
$`H_n(c x + s y) = \sum_{m \le n} \binom{n}{m} c^{n-m} s^m H_{n-m}(x) H_m(y)`, where
{forward_lean}`Hₙ = Polynomial.hermite n` are the probabilists' Hermite polynomials. -/
theorem hermite_aeval_mul_add_mul {c s : R} (h : c ^ 2 + s ^ 2 = 1) (x y : R) (n : ℕ) :
    aeval (c * x + s * y) (hermite n) =
      ∑ m ∈ range (n + 1), (n.choose m : R) * c ^ (n - m) * s ^ m *
        aeval x (hermite (n - m)) * aeval y (hermite m) := by
  have hone : (TauCeti.hermiteHeat n (1 : R)).eval (c * x + s * y) =
      aeval (c * x + s * y) (hermite n) := by
    simpa using TauCeti.eval_hermiteHeat_sq_mul n (1 : R) (c * x + s * y)
  rw [← hone, ← h, TauCeti.eval_hermiteHeat_add_add]
  simp_rw [TauCeti.eval_hermiteHeat_sq_mul]
  exact sum_congr rfl fun m _ => by ring

end Polynomial
