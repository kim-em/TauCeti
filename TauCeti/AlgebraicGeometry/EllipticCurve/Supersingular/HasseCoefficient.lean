/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.Supersingular
-- Proof-only: `deg Ψ₂Sq ≤ 3`.
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
-- Proof-only: `a_q` modulo `p` as the coefficient of `X ^ (q - 1)` in `Ψ₂Sq ^ ((q - 1) / 2)`.
import TauCeti.AlgebraicGeometry.EllipticCurve.CharacterSum
-- Proof-only: `Ψ₂Sq = 4 (X³ + a₂X² + a₄X + a₆)` in normal form.
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
-- Proof-only: the trace criterion `W` supersingular `↔ p ∣ a_q`.
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
-- Proof-only: multiplicativity of the coefficient of `X ^ (q - 1)` in `g ^ ((q - 1) / 2)`.
import TauCeti.Algebra.Polynomial.PowChar
import scripts.DocRoles

set_option doc.verso true

/-!
# Supersingularity from the coefficients of {name}`WeierstrassCurve.Ψ₂Sq` raised to the power
$`(p - 1) / 2`

Let $`W` be an elliptic curve over a finite field $`F` of odd characteristic $`p` with $`q = p^n`
elements, and write $`W` as $`(2y + a_1 x + a_3)^2 = \Psi_2\mathrm{Sq}(x)`, where
$`\Psi_2\mathrm{Sq} = 4X^3 + b_2X^2 + 2b_4X + b_6`. The trace of Frobenius $`a_q` reduces modulo
$`p` to the coefficient of $`X^{q - 1}` in {name}`WeierstrassCurve.Ψ₂Sq` raised to the power
$`(q - 1) / 2` ({name}`WeierstrassCurve.intCast_frobeniusTrace_eq_coeff_Ψ₂Sq_pow`).

That coefficient is the norm from $`F` to $`\mathbb{F}_p` of the coefficient $`A` of $`X^{p - 1}` in
{name}`WeierstrassCurve.Ψ₂Sq` raised to the power $`(p - 1) / 2`
({name}`Polynomial.coeff_pow_pow_sub_one_div_two`), so it vanishes exactly when $`A` does. With the
trace criterion ($`W` is supersingular exactly when $`p \mid a_q`), this is Silverman's criterion
V.4.1(a): $`W` is supersingular exactly when $`A = 0`. For a model $`y^2 = f(x)` in normal form
$`\Psi_2\mathrm{Sq} = 4f`, so the criterion reads off the coefficient of $`X^{p - 1}` in
$`f^{(p - 1) / 2}`.

The coefficient $`A` is, up to a nonzero constant, the Hasse invariant of $`W`. The criterion is
stated over finite fields; extending it to all fields of characteristic $`p` needs, in addition,
that a supersingular curve is defined over a finite field (Silverman V.3.1(a)).

## Main results

* {forward}`WeierstrassCurve.isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero`: an elliptic curve over a
  finite field of odd characteristic $`p` is supersingular exactly when the coefficient of
  $`X^{p - 1}` in {name}`WeierstrassCurve.Ψ₂Sq` raised to the power $`(p - 1) / 2` vanishes.
* {forward}`WeierstrassCurve.isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF`: the same for
  $`y^2 = f(x)`, with $`f` in place of {name (full := WeierstrassCurve.Ψ₂Sq)}`Ψ₂Sq`.

## References

* {cite "silverman2009"}[J. Silverman, _The Arithmetic of Elliptic Curves_], V.4.1.
-/

public section

open Polynomial

namespace WeierstrassCurve

variable {F : Type*} [Field F] [Finite F] {p : ℕ} [CharP F p]

/-- *Silverman V.4.1(a)*: an elliptic curve {lean}`W` over a finite field of odd characteristic
{lean}`p` is supersingular exactly when the coefficient of $`X^{p - 1}` in
{name}`WeierstrassCurve.Ψ₂Sq` raised to the power $`(p - 1) / 2` vanishes, where
$`\Psi_2\mathrm{Sq} = 4X^3 + b_2X^2 + 2b_4X + b_6` and {lean}`W` is
$`(2y + a_1 x + a_3)^2 = \Psi_2\mathrm{Sq}(x)`. -/
theorem isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero (W : WeierstrassCurve F) [W.IsElliptic]
    (hp : p ≠ 2) :
    W.IsSupersingular p ↔ (W.Ψ₂Sq ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  let := Fintype.ofFinite F
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F p
  have : ExpChar F p := .prime hprime
  -- the coefficient for `q = p ^ n` is the norm of the coefficient for `p`, which vanishes
  -- exactly when the latter does, as `n ≥ 1`
  have hn : ∑ i ∈ Finset.range n, p ^ i ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ pow_pos hprime.pos i) (Finset.nonempty_range_iff.2 n.ne_zero)).ne'
  rw [isSupersingular_iff_dvd_frobeniusTrace, ← CharP.intCast_eq_zero_iff F p,
    W.intCast_frobeniusTrace_eq_coeff_Ψ₂Sq_pow (by rwa [ringChar.eq F p]), hcard,
    coeff_pow_pow_sub_one_div_two (W.natDegree_Ψ₂Sq_le.trans (by norm_num))
      (hprime.odd_of_ne_two hp), pow_eq_zero_iff hn]

/-- *Silverman V.4.1(a) in normal form*: the elliptic curve $`y^2 = f(x)`, with
$`f = X^3 + a_2X^2 + a_4X + a_6`, over a finite field of odd characteristic {lean}`p` is
supersingular exactly when the coefficient of $`X^{p - 1}` in $`f^{(p - 1) / 2}` vanishes. -/
theorem isSupersingular_iff_coeff_pow_eq_zero_of_isCharNeTwoNF (W : WeierstrassCurve F)
    [W.IsElliptic] [W.IsCharNeTwoNF] (hp : p ≠ 2) :
    W.IsSupersingular p ↔
      ((X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ^ ((p - 1) / 2)).coeff (p - 1) = 0 := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (by rwa [ringChar.eq F p])
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  rw [W.isSupersingular_iff_coeff_Ψ₂Sq_pow_eq_zero hp, Ψ₂Sq_of_isCharNeTwoNF, mul_pow, ← C_pow,
    coeff_C_mul, mul_eq_zero, or_iff_right (pow_ne_zero _ h4)]

end WeierstrassCurve
