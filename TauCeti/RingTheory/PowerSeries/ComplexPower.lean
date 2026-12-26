/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.RingTheory.Binomial
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal complex powers of power series

For a complex power series $`P \in \mathbb{C}[[X]]` whose constant coefficient is
{forward_lean}`Complex.exp ℓ`, this file defines the formal complex power
{forward_lean}`(P : PowerSeries ℂ).formalCpow ℓ r` ($`P^r` on the branch specified by
$`\mathcal{l}`) by writing {forward_lean}`P = Complex.exp ℓ * (1 + U)` with
{forward_lean (ns := PowerSeries)}`constantCoeff U = 0` and taking the formal binomial power
{name}`PowerSeries.binomialPow`:

{forward_lean (ns := PowerSeries)}`(P : PowerSeries ℂ).formalCpow ℓ r = C (Complex.exp (r * ℓ)) * (C (Complex.exp (-ℓ)) * P).binomialPow r`.

The branch parameter $`\mathcal{l}` fixes the constant term to {forward_lean}`Complex.exp (r * ℓ)`,
makes {forward_lean}`fun r => (P : PowerSeries ℂ).formalCpow ℓ r` a homomorphism in the exponent
$`r` ({forward (full := PowerSeries.formalCpow_add)}`formalCpow_add`,
{forward (full := PowerSeries.formalCpow_zero)}`formalCpow_zero`,
{forward (full := PowerSeries.formalCpow_one)}`formalCpow_one`,
{forward (full := PowerSeries.formalCpow_natCast)}`formalCpow_natCast`,
{forward (full := PowerSeries.formalCpow_neg)}`formalCpow_neg`), and shifts by $`\exp(2 \pi i r)`
when $`\mathcal{l}` is shifted by $`2 \pi i`.

## Main definitions

* {forward}`PowerSeries.formalCpow`: the formal power $`P^r` of $`P \in \mathbb{C}[[X]]` whose
  constant coefficient is {forward_lean}`Complex.exp ℓ`, with constant term fixed to
  {forward_lean}`Complex.exp (r * ℓ)`.

## Main results

* {forward}`PowerSeries.constantCoeff_C_cexp_neg_mul`,
  {forward}`PowerSeries.constantCoeff_C_cexp_neg_mul_sub_one`,
  {forward}`PowerSeries.constantCoeff_formalCpow`: rescaling and constant-term normalization for
  {forward (full := PowerSeries.formalCpow)}`formalCpow`.
* {forward}`PowerSeries.coeff_one_formalCpow`, {forward}`PowerSeries.coeff_two_formalCpow`: the
  linear and quadratic coefficients of {forward (full := PowerSeries.formalCpow)}`formalCpow`.
* {forward}`Complex.exp_sub_natCast_mul`: the shift
  {forward_lean}`Complex.exp ((r - (k : ℕ)) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ ^ k` used for
  them.
* {forward}`PowerSeries.formalCpow_zero`, {forward}`PowerSeries.formalCpow_one`,
  {forward}`PowerSeries.formalCpow_add`, {forward}`PowerSeries.formalCpow_natCast`,
  {forward}`PowerSeries.formalCpow_intCast`, {forward}`PowerSeries.formalCpow_neg`,
  {forward}`PowerSeries.formalCpow_pow`: exponent laws for
  {forward (full := PowerSeries.formalCpow)}`formalCpow`.
* {forward}`PowerSeries.mul_derivative_formalCpow`: the derivative $`P (P^r)' = r P^r P'`.
* {forward}`PowerSeries.formalCpow_C_cexp`, {forward}`PowerSeries.formalCpow_mul`: base-side rules
  for constant series and products with compatible branch parameters.
* {forward}`PowerSeries.formalCpow_one_add_X_branch_zero`: on $`1 + X` with branch
  $`\mathcal{l} = 0`, {forward (full := PowerSeries.formalCpow)}`formalCpow` reduces to
  {forward_lean}`PowerSeries.binomialSeries ℂ (r : ℂ)`.
* {forward}`PowerSeries.formalCpow_add_two_pi_mul_I`: shifting $`\mathcal{l}` by $`2 \pi i`
  multiplies {forward_lean}`(P : PowerSeries ℂ).formalCpow ℓ r` by $`\exp(2 \pi i r)`.

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §2.1(iii),
  {url}`https://dlmf.nist.gov/2.1#iii`.
* F. W. J. Olver, _Asymptotics and Special Functions_, Academic Press, 1974, Chapter 1, §8.
-/

public section

open scoped Real

namespace PowerSeries

/-- The formal complex power $`P^r` of a power series {lean}`P : ℂ⟦X⟧` whose constant term is
{lean}`Complex.exp ℓ`, with the branch fixed so that the constant term of {lean}`P.formalCpow ℓ r`
is {lean}`Complex.exp (r * ℓ)` (DLMF §2.1(iii)). -/
noncomputable def formalCpow (P : ℂ⟦X⟧) (ℓ r : ℂ) : ℂ⟦X⟧ :=
  C (Complex.exp (r * ℓ)) * (C (Complex.exp (-ℓ)) * P).binomialPow r

/-- Definitional equation for {name}`formalCpow`. -/
theorem formalCpow_def (P : ℂ⟦X⟧) (ℓ r : ℂ) :
    P.formalCpow ℓ r =
      C (Complex.exp (r * ℓ)) * (C (Complex.exp (-ℓ)) * P).binomialPow r := by
  rfl

/-- Rescaling a power series {lean}`P` with constant coefficient {lean}`Complex.exp ℓ` by
{lean}`Complex.exp (-ℓ)` yields a power series with constant coefficient $`1`. -/
theorem constantCoeff_C_cexp_neg_mul {ℓ : ℂ} {P : ℂ⟦X⟧}
    (hP : constantCoeff P = Complex.exp ℓ) :
    constantCoeff (C (Complex.exp (-ℓ)) * P) = 1 := by
  rw [map_mul, constantCoeff_C, hP, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Rescaling a power series {lean}`P` with constant coefficient {lean}`Complex.exp ℓ` by
{lean}`Complex.exp (-ℓ)` and subtracting $`1` yields a power series with constant coefficient $`0`.
-/
theorem constantCoeff_C_cexp_neg_mul_sub_one {P : ℂ⟦X⟧} {ℓ : ℂ}
    (hP : constantCoeff P = Complex.exp ℓ) :
    constantCoeff (C (Complex.exp (-ℓ)) * P - 1) = 0 := by
  rw [map_sub, map_one, constantCoeff_C_cexp_neg_mul hP, sub_self]

/-- The constant term of {lean}`P.formalCpow ℓ r` is {lean}`Complex.exp (r * ℓ)` when
{lean}`constantCoeff P = Complex.exp ℓ`. -/
@[simp]
theorem constantCoeff_formalCpow {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ)
    (r : ℂ) :
    constantCoeff (P.formalCpow ℓ r) = Complex.exp (r * ℓ) := by
  rw [formalCpow_def, map_mul, constantCoeff_C,
    constantCoeff_binomialPow (constantCoeff_C_cexp_neg_mul hP), mul_one]

/-- Shifting an exponent by a natural number {lean}`k` divides {lean}`Complex.exp (r * ℓ)` by
{lean}`Complex.exp ℓ ^ k`. -/
theorem _root_.Complex.exp_sub_natCast_mul (r ℓ : ℂ) (k : ℕ) :
    Complex.exp ((r - k) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ ^ k := by
  rw [sub_mul, Complex.exp_sub, Complex.exp_natCast_mul]

/-- The linear coefficient of {lean}`P.formalCpow ℓ r` is
{forward_lean}`r * Complex.exp ((r - 1) * ℓ) * p₁` when {lean}`constantCoeff P = Complex.exp ℓ` and
$`p_1 =` {lean}`coeff 1 P`. -/
theorem coeff_one_formalCpow {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ)
    (r : ℂ) :
    coeff 1 (P.formalCpow ℓ r) = r * Complex.exp ((r - 1) * ℓ) * coeff 1 P := by
  have h1 : Complex.exp ((r - 1) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 1
  rw [formalCpow_def, coeff_C_mul, coeff_one_binomialPow (constantCoeff_C_cexp_neg_mul hP),
    smul_eq_mul, coeff_C_mul, h1, Complex.exp_neg]
  ring

/-- The quadratic coefficient of {lean}`P.formalCpow ℓ r` is
{forward_lean}`r * Complex.exp ((r - 1) * ℓ) * p₂ + r * (r - 1) / 2 * Complex.exp ((r - 2) * ℓ) * p₁ ^ 2`
when {lean}`constantCoeff P = Complex.exp ℓ`, $`p_1 =` {lean}`coeff 1 P` and $`p_2 =`
{lean}`coeff 2 P`. -/
theorem coeff_two_formalCpow {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ)
    (r : ℂ) :
    coeff 2 (P.formalCpow ℓ r) = r * Complex.exp ((r - 1) * ℓ) * coeff 2 P +
      r * (r - 1) / 2 * Complex.exp ((r - 2) * ℓ) * coeff 1 P ^ 2 := by
  have h1 : Complex.exp ((r - 1) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 1
  have h2 : Complex.exp ((r - 2) * ℓ) = Complex.exp (r * ℓ) / Complex.exp ℓ ^ 2 := by
    simpa using Complex.exp_sub_natCast_mul r ℓ 2
  rw [formalCpow_def, coeff_C_mul, coeff_two_binomialPow (constantCoeff_C_cexp_neg_mul hP),
    smul_eq_mul, smul_eq_mul, coeff_C_mul, coeff_C_mul, TauCeti.Ring.choose_two_right, h1, h2,
    Complex.exp_neg]
  ring

/-- The formal complex power of a constant series {lean}`C (Complex.exp ℓ)` on branch {lean}`ℓ` is
{lean}`C (Complex.exp (r * ℓ))`. -/
@[simp]
theorem formalCpow_C_cexp (ℓ r : ℂ) :
    (C (Complex.exp ℓ)).formalCpow ℓ r = C (Complex.exp (r * ℓ)) := by
  rw [formalCpow_def, ← map_mul, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, map_one,
    binomialPow_one_left, mul_one]

/-- The zeroth formal complex power of any power series is $`1`. -/
@[simp]
theorem formalCpow_zero (P : ℂ⟦X⟧) (ℓ : ℂ) : P.formalCpow ℓ 0 = 1 := by
  rw [formalCpow_def, zero_mul, Complex.exp_zero, map_one, one_mul, binomialPow_zero]

/-- The first formal complex power recovers {lean}`P` when {lean}`constantCoeff P = Complex.exp ℓ`.
-/
@[simp]
theorem formalCpow_one {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ) :
    P.formalCpow ℓ 1 = P := by
  rw [formalCpow_def, one_mul, binomialPow_one (constantCoeff_C_cexp_neg_mul hP), ← mul_assoc,
    ← map_mul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, map_one, one_mul]

/-- Exponent addition law for formal complex powers with a fixed branch {lean}`ℓ`. -/
theorem formalCpow_add {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ) (r r' : ℂ) :
    P.formalCpow ℓ (r + r') = P.formalCpow ℓ r * P.formalCpow ℓ r' := by
  rw [formalCpow_def, formalCpow_def, formalCpow_def, add_mul, Complex.exp_add, map_mul,
    binomialPow_add (constantCoeff_C_cexp_neg_mul hP)]
  ring

/-- Multiplicativity of formal complex powers in the base with compatible branch parameters:
if {lean}`constantCoeff P = Complex.exp ℓ₁` and {lean}`constantCoeff Q = Complex.exp ℓ₂`, then
{lean}`(P * Q).formalCpow (ℓ₁ + ℓ₂) r = P.formalCpow ℓ₁ r * Q.formalCpow ℓ₂ r`. -/
theorem formalCpow_mul {P Q : ℂ⟦X⟧} {ℓ₁ ℓ₂ : ℂ}
    (hP : constantCoeff P = Complex.exp ℓ₁) (hQ : constantCoeff Q = Complex.exp ℓ₂) (r : ℂ) :
    (P * Q).formalCpow (ℓ₁ + ℓ₂) r = P.formalCpow ℓ₁ r * Q.formalCpow ℓ₂ r := by
  have hP1 : constantCoeff (C (Complex.exp (-ℓ₁)) * P) = 1 := constantCoeff_C_cexp_neg_mul hP
  have hQ1 : constantCoeff (C (Complex.exp (-ℓ₂)) * Q) = 1 := constantCoeff_C_cexp_neg_mul hQ
  have hmul : C (Complex.exp (-(ℓ₁ + ℓ₂))) * (P * Q) =
      (C (Complex.exp (-ℓ₁)) * P) * (C (Complex.exp (-ℓ₂)) * Q) := by
    rw [neg_add, Complex.exp_add, map_mul]
    ring
  rw [formalCpow_def, formalCpow_def, formalCpow_def, hmul, binomialPow_mul hP1 hQ1,
    mul_add, Complex.exp_add, map_mul]
  ring

/-- Natural formal complex powers agree with ordinary powers in {lean}`ℂ⟦X⟧`. -/
@[simp]
theorem formalCpow_natCast {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ) (n : ℕ) :
    P.formalCpow ℓ (n : ℂ) = P ^ n := by
  rw [formalCpow_def, binomialPow_natCast (constantCoeff_C_cexp_neg_mul hP), mul_pow, ← map_pow,
    ← Complex.exp_natCast_mul, ← mul_assoc, ← map_mul, ← Complex.exp_add]
  simp

/-- Negating the exponent in {name}`formalCpow` gives the reciprocal power series. -/
@[simp]
theorem formalCpow_neg {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ) (r : ℂ) :
    P.formalCpow ℓ (-r) = (P.formalCpow ℓ r)⁻¹ := by
  refine (PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_
  · rw [constantCoeff_formalCpow hP]
    exact Complex.exp_ne_zero _
  · rw [← formalCpow_add hP (-r) r, neg_add_cancel, formalCpow_zero]

/-- Natural powers of a formal complex power multiply the exponent:
$`(P^r)^n = P^{n \cdot r}` on a fixed branch {lean}`ℓ`. -/
theorem formalCpow_pow {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ) (r : ℂ)
    (n : ℕ) : P.formalCpow ℓ r ^ n = P.formalCpow ℓ (n * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, ← formalCpow_add hP]
    push_cast
    ring_nf

/-- *Derivative of a formal complex power*, in the form $`P (P^r)' = r P^r P'`, which needs
no division by {lean}`P`. -/
theorem mul_derivative_formalCpow {P : ℂ⟦X⟧} {ℓ : ℂ} (hP : constantCoeff P = Complex.exp ℓ)
    (r : ℂ) : P * d⁄dX (P.formalCpow ℓ r) = r • (P.formalCpow ℓ r * d⁄dX P) := by
  have h := mul_derivative_binomialPow (constantCoeff_C_cexp_neg_mul hP) r
  have hc : C (Complex.exp ℓ) * C (Complex.exp (-ℓ)) = (1 : ℂ⟦X⟧) := by
    simp [← map_mul, ← Complex.exp_add]
  simp only [formalCpow_def, Derivation.leibniz, derivative_C, mul_zero, add_zero,
    smul_eq_C_mul, smul_eq_mul] at h ⊢
  -- With `F = C(e^{-ℓ}) P` and `B = F ^ r` (a binomial power), `P ^ r = C(e^{rℓ}) B` and
  -- `h : F B′ = r B F′`. Multiplying `h` by `C(e^{rℓ}) C(e^ℓ)` gives the claim up to the factor
  -- `C(e^ℓ) C(e^{-ℓ})`, which is `1` by `hc`; the second summand accounts for that factor.
  linear_combination C (Complex.exp (r * ℓ)) * C (Complex.exp ℓ) * h +
    (C r * C (Complex.exp (r * ℓ)) * (C (Complex.exp (-ℓ)) * P).binomialPow r * d⁄dX P -
      P * C (Complex.exp (r * ℓ)) * d⁄dX ((C (Complex.exp (-ℓ)) * P).binomialPow r)) * hc

/-- For a unit {lean}`u : ℂ⟦X⟧ˣ` with compatible branch
{lean}`constantCoeff (u : ℂ⟦X⟧) = Complex.exp ℓ`, the formal complex power at an integer exponent
$`(z : \mathbb{C})` agrees with the coerced unit power {lean}`↑(u ^ z)`. -/
@[simp]
theorem formalCpow_intCast {u : ℂ⟦X⟧ˣ} {ℓ : ℂ}
    (hu : constantCoeff (u : ℂ⟦X⟧) = Complex.exp ℓ) (z : ℤ) :
    (u : ℂ⟦X⟧).formalCpow ℓ (z : ℂ) = ↑(u ^ z) := by
  cases z with
  | ofNat n =>
    simp [hu]
  | negSucc n =>
    rw [Int.cast_negSucc, formalCpow_neg hu, formalCpow_natCast hu (n + 1), zpow_negSucc]
    refine ((PowerSeries.eq_inv_iff_mul_eq_one ?_).mpr ?_).symm
    · rw [map_pow, hu, ← Complex.exp_natCast_mul]
      exact Complex.exp_ne_zero _
    · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- On $`1 + X` with branch $`\mathcal{l} = 0`, {name}`formalCpow` reduces to
{lean}`PowerSeries.binomialSeries ℂ r`. -/
@[simp]
theorem formalCpow_one_add_X_branch_zero (r : ℂ) :
    (1 + X : ℂ⟦X⟧).formalCpow 0 r = PowerSeries.binomialSeries ℂ r := by
  rw [formalCpow_def, mul_zero, neg_zero, Complex.exp_zero, map_one, one_mul, one_mul,
    binomialPow_one_add_X]

/-- Shifting the branch parameter {lean}`ℓ` by $`2 \pi i` multiplies {lean}`P.formalCpow ℓ r` by
$`\exp(2 \pi i r)`. -/
theorem formalCpow_add_two_pi_mul_I (P : ℂ⟦X⟧) (ℓ r : ℂ) :
    P.formalCpow (ℓ + 2 * π * Complex.I) r =
      C (Complex.exp (2 * π * Complex.I * r)) * P.formalCpow ℓ r := by
  have hexp_neg : Complex.exp (-(ℓ + 2 * π * Complex.I)) = Complex.exp (-ℓ) := by
    rw [neg_add, Complex.exp_add, Complex.exp_neg (2 * π * Complex.I), Complex.exp_two_pi_mul_I,
      inv_one, mul_one]
  have hexp_pos : Complex.exp (r * (ℓ + 2 * π * Complex.I)) =
      Complex.exp (2 * π * Complex.I * r) * Complex.exp (r * ℓ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [formalCpow_def, formalCpow_def, hexp_neg, hexp_pos, map_mul, mul_assoc]

end PowerSeries
