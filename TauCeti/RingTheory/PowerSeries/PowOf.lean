/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Binomial.Basic

import TauCeti.Algebra.Module.Rat
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import scripts.DocRoles

set_option doc.verso true

/-!
# Formal powers of power series with constant coefficient one

Over a commutative $`\mathbb{Q}`-algebra $`A`, a power series $`f` with constant coefficient $`1`
has a power $`f^a = \exp(a \log f)` for every exponent $`a : A`, not only for natural numbers. This
file defines it as {forward}`PowerSeries.powOf` applied to $`f` and $`a`, the substitution of
$`a \cdot \operatorname{logOf}(f)` into {name}`PowerSeries.exp`, and proves the laws of exponents
for it. They all come from the formal logarithm: {name (full := PowerSeries.logOf)}`logOf` is an
injective homomorphism from the series with constant coefficient $`1` to the series without constant
term, with inverse $`g \mapsto \exp g`.

The powers give the binomial series $`(1 + X)^a` with Newton's coefficients
$`a (a - 1) \cdots (a - n + 1) / n!`, the $`m`-th roots of power series, and the powers $`C^r` of
generating functions defined by functional equations, as in Lagrange inversion. Over a binomial
ring, {forward (full := PowerSeries.powOf)}`powOf` of $`f` and $`a` is the formal binomial power
{name}`PowerSeries.binomialPow` of $`f` and $`a`, the binomial series evaluated at $`f - 1`;
{forward (full := PowerSeries.powOf)}`powOf` needs no binomial-ring structure on $`A`. For
{forward_lean (ns := PowerSeries)}`constantCoeff f ≠ 1` the value of
{forward_lean (ns := PowerSeries)}`powOf f a` is a junk value about which nothing is proved, except
{forward (full := PowerSeries.powOf_zero)}`powOf_zero`.

## Main definitions

* {forward}`PowerSeries.powOf`: the power $`f^a = \exp(a \log f)`.

## Main results

* {forward}`PowerSeries.hasSubst_smul_logOf`: the exponent $`a \log f` can be substituted.
* {forward}`PowerSeries.constantCoeff_powOf`, {forward}`PowerSeries.logOf_powOf`,
  {forward}`PowerSeries.eq_powOf_iff`: $`f^a` is the only series with constant coefficient $`1` and
  logarithm $`a \log f`.
* {forward}`PowerSeries.powOf_zero`, {forward}`PowerSeries.powOf_one`,
  {forward}`PowerSeries.powOf_natCast`, {forward}`PowerSeries.powOf_add`,
  {forward}`PowerSeries.powOf_neg_mul_powOf`, {forward}`PowerSeries.powOf_mul`: the laws of
  exponents $`f^0 = 1`, $`f^1 = f`, $`f^{n : A} = f^n`, $`f^{a + b} = f^a f^b`, $`f^{-a} f^a = 1`
  and $`f^{a b} = (f^a)^b`.
* {forward}`PowerSeries.one_powOf`, {forward}`PowerSeries.mul_powOf`: $`1^a = 1` and
  $`(f g)^a = f^a g^a`.
* {forward}`PowerSeries.derivative_powOf`: $`f D(f^a) = a f^a D f`.
* {forward}`PowerSeries.subst_powOf`: $`(f^a) (g) = (f (g))^a` for substitutable $`g`.
* {forward}`PowerSeries.map_powOf`: powers commute with ring homomorphisms between
  $`\mathbb{Q}`-algebras.
* {forward}`PowerSeries.coeff_powOf_one_add_X`: Newton's binomial series, the coefficients of
  $`(1 + X)^a` written with {name}`descPochhammer`.
* {forward}`PowerSeries.powOf_algebraMap_eq_binomialPow`,
  {forward}`PowerSeries.powOf_one_add_X_algebraMap_eq_binomialSeries`,
  {forward}`PowerSeries.powOf_algebraMap_eq_subst_binomialSeries`: for an exponent $`r` in a
  binomial ring $`R`, $`f^r` is the binomial series evaluated at $`f - 1`.
* {forward}`PowerSeries.powOf_eq_binomialPow`,
  {forward}`PowerSeries.powOf_one_add_X_eq_binomialSeries`,
  {forward}`PowerSeries.powOf_eq_subst_binomialSeries`: the same over a binomial ring $`A`, with the
  exponent in $`A`.
* {forward}`PowerSeries.existsUnique_pow_eq`, {forward}`PowerSeries.powOf_inv_natCast_pow`: for
  $`m \ne 0`, a series with constant coefficient $`1` has exactly one $`m`-th root with constant
  coefficient $`1`, namely its power with exponent $`1 / m`.

## References

* B. Sambale, An invitation to formal power series, _Jahresber. Dtsch. Math.-Ver._ 125 (2023),
  3–69, Definition 3.14 and Theorem 4.1.
* I. P. Goulden and D. M. Jackson, _Combinatorial Enumeration_, Wiley, 1983, 1.1.6 and 1.1.9.
-/

public section

namespace PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- The *formal power* $`f^a = \exp(a \log f)` of a power series {lean}`f` with constant coefficient
$`1`, for an exponent {lean}`a` in the coefficient ring. When {lean}`constantCoeff f ≠ 1` the value
is unspecified. -/
noncomputable def powOf (f : A⟦X⟧) (a : A) : A⟦X⟧ :=
  (exp A).subst (a • logOf f)

/-- The defining formula of {name}`powOf`. -/
theorem powOf_def (f : A⟦X⟧) (a : A) : powOf f a = (exp A).subst (a • logOf f) := (rfl)

/-- The exponent $`a \cdot \log f` of $`f^a` has no constant term. -/
private theorem constantCoeff_smul_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    constantCoeff (a • logOf f) = 0 := by
  simp [constantCoeff_logOf hf]

/-- The exponent $`a \cdot \log f` of $`f^a` can be substituted into power series. -/
theorem hasSubst_smul_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    HasSubst (a • logOf f) :=
  .of_constantCoeff_zero' (constantCoeff_smul_logOf hf a)

/-- The power $`f^a` of a series with constant coefficient $`1` has constant coefficient $`1`. -/
@[simp]
theorem constantCoeff_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    constantCoeff (powOf f a) = 1 := by
  rw [powOf_def, constantCoeff_subst_exp (constantCoeff_smul_logOf hf a)]

/-- The logarithm of $`f^a` is $`a \log f`. -/
@[simp]
theorem logOf_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    logOf (powOf f a) = a • logOf f := by
  rw [powOf_def, logOf_subst_exp (constantCoeff_smul_logOf hf a)]

/-- $`f^a` is the only series with constant coefficient $`1` whose logarithm is $`a \log f`. -/
theorem eq_powOf_iff {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (a : A) : g = powOf f a ↔ logOf g = a • logOf f := by
  rw [← logOf_inj hg (constantCoeff_powOf hf a), logOf_powOf hf]

/-- $`f^0 = 1`, for every {lean}`f`. -/
@[simp]
theorem powOf_zero (f : A⟦X⟧) : powOf f 0 = 1 := by
  simp [powOf_def, subst_zero_eq_C_constantCoeff]

/-- $`f^1 = f`. -/
@[simp]
theorem powOf_one {f : A⟦X⟧} (hf : constantCoeff f = 1) : powOf f 1 = f := by
  simpa [powOf_def] using subst_exp_logOf hf

/-- $`1^a = 1`. -/
@[simp]
theorem one_powOf (a : A) : powOf 1 a = 1 := by
  simp [powOf_def, subst_zero_eq_C_constantCoeff]

/-- $`f^{a + b} = f^a f^b`. -/
theorem powOf_add {f : A⟦X⟧} (hf : constantCoeff f = 1) (a b : A) :
    powOf f (a + b) = powOf f a * powOf f b := by
  simp only [powOf_def]
  rw [add_smul, subst_exp_add (hasSubst_smul_logOf hf a) (hasSubst_smul_logOf hf b)]

/-- $`f^{n : A}` is the monoid power $`f^n`. -/
@[simp]
theorem powOf_natCast {f : A⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    powOf f (n : A) = f ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, powOf_add hf, ih, powOf_one hf, pow_succ]

/-- $`f^{-a}` is the inverse of $`f^a`. -/
theorem powOf_neg_mul_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    powOf f (-a) * powOf f a = 1 := by
  rw [← powOf_add hf, neg_add_cancel, powOf_zero]

/-- $`f^{a b} = (f^a)^b`. -/
theorem powOf_mul {f : A⟦X⟧} (hf : constantCoeff f = 1) (a b : A) :
    powOf f (a * b) = powOf (powOf f a) b := by
  rw [powOf_def, powOf_def, logOf_powOf hf, smul_smul, mul_comm]

/-- $`(f g)^a = f^a g^a`. -/
theorem mul_powOf {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (a : A) :
    powOf (f * g) a = powOf f a * powOf g a := by
  simp only [powOf_def]
  rw [logOf_mul hf hg, smul_add,
    subst_exp_add (hasSubst_smul_logOf hf a) (hasSubst_smul_logOf hg a)]

/-- The derivative of a power: $`f D(f^a) = a f^a D f`. -/
theorem derivative_powOf {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    f * d⁄dX (powOf f a) = a • (powOf f a * d⁄dX f) := by
  -- Both derivatives are computed from the logarithmic derivative `(log f)' f = f'`.
  rw [← logDeriv_mul _ (constantCoeff_powOf hf a), ← logDeriv_mul f hf, logDeriv_def,
    logDeriv_def, logOf_powOf hf, Derivation.map_smul, smul_eq_C_mul, smul_eq_C_mul]
  ring

/-- Powers commute with substitution of a substitutable series {lean}`g` (for instance one without
constant term): $`(f^a) (g) = (f (g))^a`. -/
theorem subst_powOf {f g : A⟦X⟧} (hf : constantCoeff f = 1) (hg : HasSubst g) (a : A) :
    (powOf f a).subst g = powOf (f.subst g) a := by
  rw [powOf_def, powOf_def, subst_comp_subst_apply (hasSubst_smul_logOf hf a) hg,
    subst_smul hg, logOf_subst hf hg]

/-- Powers commute with ring homomorphisms between $`\mathbb{Q}`-algebras. -/
theorem map_powOf {B : Type*} [CommRing B] [Algebra ℚ B] (φ : A →+* B) {f : A⟦X⟧}
    (hf : constantCoeff f = 1) (a : A) : map φ (powOf f a) = powOf (map φ f) (φ a) := by
  rw [powOf_def, powOf_def, map_subst_exp φ (hasSubst_smul_logOf hf a), smul_eq_C_mul,
    map_mul, map_C, map_logOf φ hf, smul_eq_C_mul]

/-- The power of {lean}`f` with exponent $`1 / m` is an {lean}`m`-th root of {lean}`f`. -/
theorem powOf_inv_natCast_pow {f : A⟦X⟧} (hf : constantCoeff f = 1) {m : ℕ} (hm : m ≠ 0) :
    powOf f (algebraMap ℚ A (m : ℚ)⁻¹) ^ m = f := by
  rw [← powOf_natCast (constantCoeff_powOf hf _), ← powOf_mul hf, ← Algebra.smul_def,
    ← mul_one (m : A), TauCeti.inv_natCast_smul_natCast_mul hm, powOf_one hf]

/-- *Unique roots.* For $`m \ne 0`, a power series with constant coefficient $`1` has exactly one
{lean}`m`-th root with constant coefficient $`1`. It is $`f^{1/m}`, by
{name}`powOf_inv_natCast_pow`. -/
theorem existsUnique_pow_eq {f : A⟦X⟧} (hf : constantCoeff f = 1) {m : ℕ} (hm : m ≠ 0) :
    ∃! g : A⟦X⟧, constantCoeff g = 1 ∧ g ^ m = f := by
  refine ⟨_, ⟨constantCoeff_powOf hf _, powOf_inv_natCast_pow hf hm⟩, ?_⟩
  rintro g ⟨hg, rfl⟩
  rw [eq_powOf_iff (f := g ^ m) hf hg, logOf_pow hg, algebraMap_smul, nsmul_eq_mul,
    TauCeti.inv_natCast_smul_natCast_mul hm]

/-! ### The binomial series -/

section BinomialRing

variable {R : Type*} [CommRing R] [BinomialRing R] [Algebra R A]

/-- For an exponent {lean}`r` in a binomial ring {lean}`R`, $`f^r` is the formal binomial power
{lean}`f.binomialPow r`, so that the API of {name}`PowerSeries.binomialPow` applies to it. -/
theorem powOf_algebraMap_eq_binomialPow {f : A⟦X⟧} (hf : constantCoeff f = 1) (r : R) :
    powOf f (algebraMap R A r) = f.binomialPow r := by
  rw [powOf_def, algebraMap_smul, subst_exp_smul_logOf hf]

/-- For an exponent {lean}`r` in a binomial ring {lean}`R`, $`(1 + X)^r` is Mathlib's binomial
series. -/
theorem powOf_one_add_X_algebraMap_eq_binomialSeries (r : R) :
    powOf (1 + X) (algebraMap R A r) = binomialSeries A r := by
  rw [powOf_def, logOf_one_add_X, algebraMap_smul, subst_exp_smul_log]

/-- For an exponent {lean}`r` in a binomial ring {lean}`R`, $`f^r` is the binomial series evaluated
at $`f - 1`. -/
theorem powOf_algebraMap_eq_subst_binomialSeries {f : A⟦X⟧} (hf : constantCoeff f = 1) (r : R) :
    powOf f (algebraMap R A r) = (binomialSeries A r).subst (f - 1) := by
  rw [powOf_algebraMap_eq_binomialPow hf, binomialPow_def]

end BinomialRing

/-- Over a binomial ring, $`f^a` is the formal binomial power {lean}`f.binomialPow a`, so that the
API of {name}`PowerSeries.binomialPow` applies to it. -/
theorem powOf_eq_binomialPow [BinomialRing A] {f : A⟦X⟧} (hf : constantCoeff f = 1) (a : A) :
    powOf f a = f.binomialPow a := by
  simpa using powOf_algebraMap_eq_binomialPow hf a

/-- Over a binomial ring, $`(1 + X)^a` is Mathlib's binomial series. -/
theorem powOf_one_add_X_eq_binomialSeries [BinomialRing A] (a : A) :
    powOf (1 + X) a = binomialSeries A a := by
  simpa using powOf_one_add_X_algebraMap_eq_binomialSeries (A := A) a

/-- Over a binomial ring, $`f^a` is the binomial series evaluated at $`f - 1`. -/
theorem powOf_eq_subst_binomialSeries [BinomialRing A] {f : A⟦X⟧} (hf : constantCoeff f = 1)
    (a : A) : powOf f a = (binomialSeries A a).subst (f - 1) := by
  simpa using powOf_algebraMap_eq_subst_binomialSeries hf a

section NewtonBinomial

-- A `ℚ`-algebra is a binomial ring, through its `ℚ≥0`-module structure.
attribute [local instance] TauCeti.moduleNNRat

/-- *Newton's binomial series.* The coefficients of $`(1 + X)^a` are
$`a (a - 1) \cdots (a - n + 1) / n!`. -/
theorem coeff_powOf_one_add_X (a : A) (n : ℕ) :
    coeff n (powOf (1 + X) a) = (n.factorial : ℚ)⁻¹ • (descPochhammer A n).eval a := by
  -- `(descPochhammer A n).eval a = n! • choose a n`, so that `n!` cancels against `n!⁻¹`.
  have h : (descPochhammer A n).eval a = n.factorial • Ring.choose a n := by
    rw [← Ring.descPochhammer_eq_factorial_smul_choose, ← Polynomial.aeval_eq_smeval,
      ← descPochhammer_map (algebraMap ℤ A), Polynomial.eval_map_algebraMap]
  rw [h, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]
  simp [powOf_one_add_X_eq_binomialSeries, binomialSeries_coeff]

end NewtonBinomial

end PowerSeries
