/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum
public import TauCeti.NumberTheory.HyperKloosterman.Basic
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.GaussSum.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Character sums of powers of Gauss sums

Let $`\psi` be an additive character of {forward_lean}`ZMod n` and
$`\tau(\chi) = \operatorname{gaussSum}(\chi, \psi)` the Gauss sum of a Dirichlet character $`\chi`
of level $`n`. Expanding $`\tau(\chi)^k` over $`k`-tuples and applying the orthogonality of
characters, the sum of $`\chi^{-1} (r) \tau(\chi)^k` over all characters selects the tuples of
product $`r`, which gives the hyper-Kloosterman sum:

  $`\sum_{\chi} \chi^{-1} (r) \tau(\chi)^k = \varphi(n) \operatorname{Kl}_k(\psi, r)`.

Restricting to the even characters selects the tuples of product $`\pm r`. At an odd prime level
$`q` and for a nontrivial $`\psi`, the trivial character contributes $`\tau(1)^k = (-1)^k`, so that

  $`\sum_{\chi \text{ even}, \chi \ne 1} \chi^{-1}(r) \tau(\chi)^k = \frac{q - 1}{2} \left(\operatorname{Kl}_k(\psi, r) + \operatorname{Kl}_k(\psi, -r)\right) - (-1)^k`.

This exact identity is the finite-field step of the first moment of the even prime twists of Luo,
Rudnick and Sarnak: combined with Deligne's estimate for hyper-Kloosterman sums it bounds the
absolute value of this sum by $`(q - 1) k q^{(k - 1) / 2} + 1` for $`k \ge 1`. Over $`\mathbb{C}`
the factor $`\chi^{-1} (r)` is the complex conjugate of $`\chi (r)` ({name}`MulChar.star_apply'`).

## Main statements

* {forward}`TauCeti.sum_inv_apply_mul_gaussSum_pow`: the sum over all Dirichlet characters.
* {forward}`TauCeti.two_mul_sum_even_inv_apply_mul_gaussSum_pow`,
  {forward}`TauCeti.sum_even_inv_apply_mul_gaussSum_pow`: the sum over the even characters.
* {forward}`TauCeti.sum_even_ne_one_inv_apply_mul_gaussSum_pow`: the sum over the even nontrivial
  characters at an odd prime level.

## References

* W. Luo, Z. Rudnick and P. Sarnak, _On Selberg's eigenvalue conjecture_, Geom. Funct. Anal. 5
  (1995), 387–401, equations (3.18)–(3.20).
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} [CommRing R] [IsDomain R]

section Level

variable {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod n)ˣ)]

/-- *Gauss-power sum over all characters.* The sum of $`\chi^{-1} (r) \tau(\chi)^k` over the
Dirichlet characters of level {lean}`n` is $`\varphi(n)` times the hyper-Kloosterman sum of rank
{lean}`k` at {lean}`r`. -/
theorem sum_inv_apply_mul_gaussSum_pow (ψ : AddChar (ZMod n) R) (k : ℕ) (r : (ZMod n)ˣ) :
    ∑ χ : DirichletCharacter R n, χ⁻¹ r * gaussSum χ ψ ^ k =
      n.totient * hyperKloosterman (ZMod n) k ψ r := by
  classical
  -- Expand the powers and exchange the two sums; orthogonality then selects the tuples of
  -- product `r`.
  have h (b : ZMod n) :
      ∑ χ : DirichletCharacter R n, χ⁻¹ r * χ b =
        if (r : ZMod n) = b then (n.totient : R) else 0 := by
    simp_rw [MulChar.inv_apply, Ring.inverse_unit, ← ZMod.inv_coe_unit]
    exact DirichletCharacter.sum_char_inv_mul_char_eq R r.isUnit b
  simp_rw [MulChar.gaussSum_pow_eq_sum, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h, ite_mul, zero_mul]
  rw [← sum_filter, hyperKloosterman_eq_sum_prod_eq, mul_sum]
  simp_rw [eq_comm (a := (r : ZMod n))]

open scoped Classical in
/-- *Gauss-power sum over the even characters.* Twice the sum of $`\chi^{-1} (r) \tau(\chi)^k`
over the even Dirichlet characters of level {lean}`n` is $`\varphi(n)` times the sum of the
hyper-Kloosterman sums of rank {lean}`k` at {lean}`r` and at $`-r`. -/
theorem two_mul_sum_even_inv_apply_mul_gaussSum_pow (ψ : AddChar (ZMod n) R) (k : ℕ)
    (r : (ZMod n)ˣ) :
    2 * ∑ χ : DirichletCharacter R n with χ.Even, χ⁻¹ r * gaussSum χ ψ ^ k =
      n.totient * (hyperKloosterman (ZMod n) k ψ r + hyperKloosterman (ZMod n) k ψ (-r)) := by
  have h (χ : DirichletCharacter R n) : χ (-1) * χ⁻¹ r = χ⁻¹ ↑(-r) := by
    simp_rw [MulChar.inv_apply, Ring.inverse_unit, ← map_mul]
    simp
  rw [DirichletCharacter.two_mul_sum_even, mul_add, ← sum_inv_apply_mul_gaussSum_pow,
    ← sum_inv_apply_mul_gaussSum_pow]
  simp_rw [← mul_assoc, h]

open scoped Classical in
/-- *Gauss-power sum over the even characters*, above level two: the sum of
$`\chi^{-1} (r) \tau(\chi)^k` over the even Dirichlet characters of level {lean}`n` is
$`\varphi(n) / 2` times the sum of the hyper-Kloosterman sums of rank {lean}`k` at {lean}`r` and at
$`-r`. -/
theorem sum_even_inv_apply_mul_gaussSum_pow (hn : 2 < n) (ψ : AddChar (ZMod n) R) (k : ℕ)
    (r : (ZMod n)ˣ) :
    ∑ χ : DirichletCharacter R n with χ.Even, χ⁻¹ r * gaussSum χ ψ ^ k =
      ((n.totient / 2 : ℕ) : R) *
        (hyperKloosterman (ZMod n) k ψ r + hyperKloosterman (ZMod n) k ψ (-r)) :=
  DirichletCharacter.sum_even_eq_totient_div_two_mul hn
    (two_mul_sum_even_inv_apply_mul_gaussSum_pow ψ k r)

end Level

open scoped Classical in
/-- *Gauss-power sum over the even nontrivial characters.* At an odd prime level {lean}`q` and for a
nontrivial additive character {lean}`ψ`, the sum of $`\chi^{-1} (r) \tau(\chi)^k` over the even
Dirichlet characters $`\chi \ne 1` is $`(q - 1) / 2` times the sum of the hyper-Kloosterman sums of
rank {lean}`k` at {lean}`r` and at $`-r`, minus the contribution $`\tau(1)^k = (-1)^k` of the
trivial character. -/
theorem sum_even_ne_one_inv_apply_mul_gaussSum_pow {q : ℕ} [Fact q.Prime]
    [HasEnoughRootsOfUnity R (Monoid.exponent (ZMod q)ˣ)] (hq : 2 < q) {ψ : AddChar (ZMod q) R}
    (hψ : ψ ≠ 1) (k : ℕ) (r : (ZMod q)ˣ) :
    ∑ χ : DirichletCharacter R q with χ.Even ∧ χ ≠ 1, χ⁻¹ r * gaussSum χ ψ ^ k =
      (((q - 1) / 2 : ℕ) : R) *
        (hyperKloosterman (ZMod q) k ψ r + hyperKloosterman (ZMod q) k ψ (-r)) - (-1) ^ k := by
  rw [DirichletCharacter.sum_even_ne_one, sum_even_inv_apply_mul_gaussSum_pow hq, inv_one,
    MulChar.one_apply r.isUnit, gaussSum_one_left hψ, one_mul, Nat.totient_prime Fact.out]

end TauCeti
