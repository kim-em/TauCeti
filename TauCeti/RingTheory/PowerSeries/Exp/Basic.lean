/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Rescale

import Mathlib.RingTheory.PowerSeries.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The exponential specialization of a monoid algebra

The functional equation $`e^{aX} e^{bX} = e^{(a+b)X}` of the exponential power series
({name}`PowerSeries.exp_mul_exp_eq_exp_add`) says that $`a \mapsto e^{aX}` is a homomorphism from
the additive group of a $`\mathbb{Q}`-algebra $`R` to the multiplicative monoid of
{forward_lean (ns := PowerSeries)}`R⟦X⟧`. Composed with an additive map $`\varphi : M \to R` and
extended linearly, it turns the monoid algebra $`k[M]` into power series:

$`\sum c_m e^m \mapsto \sum c_m e^{\varphi(m) X}`.

This is the *exponential specialization* of $`k[M]` along $`\varphi`. It is the device by which a
formal identity in a group algebra, such as the Weyl character formula, is turned into a
numerical identity between its coefficients: the constant coefficient of the image is the sum of
the coefficients (the augmentation), and the higher coefficients are the moments
$`\sum c_m \varphi(m)^n / n!`.

## Main definitions

* {forward}`PowerSeries.expMonoidHom`: $`a \mapsto e^{aX}` as a monoid homomorphism
  from {name}`Multiplicative` $`R` to $`R[\![X]\!]`.
* {forward}`AddMonoidAlgebra.expAlgHom` along $`\varphi`: the exponential specialization
  $`k[M] \to R[\![X]\!]` (a $`k`-algebra homomorphism) along an additive map
  $`\varphi : M \to R`.

## Main results

* {forward}`PowerSeries.rescale_exp_mul_rescale_neg_exp`,
  {forward}`PowerSeries.rescale_exp_mul_self`: $`e^{aX} e^{-aX} = 1` and $`e^{aX} e^{aX} = e^{2aX}`.
* {forward}`PowerSeries.coeff_exp_eq_inv_factorial`: over a division ring, the coefficients
  $`(n!)^{-1}` of $`\exp`.
* {forward}`Polynomial.coeff_coe_mul_exp`: the coefficients of $`q \cdot \exp` for a polynomial
  $`q`.
* {forward}`PowerSeries.isUnit_rescale_exp_add_rescale_neg_exp`: $`e^{aX} + e^{-aX}` is a unit.
* {forward}`PowerSeries.exists_isUnit_exp_sub_one_eq_X_mul`: $`\exp X - 1` is $`X` times a unit.
* {forward}`AddMonoidAlgebra.expAlgHom_single`: $`e^m \mapsto e^{\varphi(m) X}`.
* {forward}`AddMonoidAlgebra.constantCoeff_expAlgHom`: the constant coefficient of the exponential
  specialization is the sum of the coefficients.
-/

public section

namespace PowerSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- *The exponential $`a \mapsto e^{aX}` as a monoid homomorphism* {lean}`Multiplicative R →* R⟦X⟧`.
That this is a homomorphism is the functional equation {name}`PowerSeries.exp_mul_exp_eq_exp_add`.
-/
noncomputable def expMonoidHom : Multiplicative R →* R⟦X⟧ where
  toFun a := rescale a.toAdd (exp R)
  map_one' := by simp
  map_mul' a b := by simp [exp_mul_exp_eq_exp_add]

variable {R}

/-- $`e^{aX} e^{-aX} = 1`. -/
theorem rescale_exp_mul_rescale_neg_exp (a : R) :
    rescale a (exp R) * rescale (-a) (exp R) = 1 := by
  simp [exp_mul_exp_eq_exp_add]

/-- $`e^{aX} e^{aX} = e^{2aX}`. -/
theorem rescale_exp_mul_self (a : R) :
    rescale a (exp R) * rescale a (exp R) = rescale (2 * a) (exp R) := by
  rw [exp_mul_exp_eq_exp_add, two_mul]

/-- $`e^{aX} + e^{-aX}` is a unit, since its constant coefficient is $`2`. -/
theorem isUnit_rescale_exp_add_rescale_neg_exp (a : R) :
    IsUnit (rescale a (exp R) + rescale (-a) (exp R)) := by
  rw [isUnit_iff_constantCoeff]
  simpa [constantCoeff_rescale, one_add_one_eq_two, map_ofNat] using
    (isUnit_iff_ne_zero.mpr (two_ne_zero' ℚ)).map (algebraMap ℚ R)

/-- $`\exp X - 1` is {name}`X` times a unit: its quotient by {name}`X` has constant coefficient
$`1`. -/
theorem exists_isUnit_exp_sub_one_eq_X_mul : ∃ U : R⟦X⟧, IsUnit U ∧ exp R - 1 = X * U := by
  refine ⟨mk fun n ↦ coeff (n + 1) (exp R), ?_, ?_⟩
  · rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  · simpa using sub_const_eq_X_mul_shift (exp R)

/-- The exponential monoid homomorphism sends {lean}`a` to the exponential series rescaled by
{lean}`a`. -/
@[simp]
theorem expMonoidHom_apply (a : Multiplicative R) :
    expMonoidHom R a = rescale a.toAdd (exp R) :=
  (rfl)

/-- $`e^{aX}` is the exponential series rescaled by {lean}`a`. -/
theorem expMonoidHom_ofAdd (a : R) :
    expMonoidHom R (Multiplicative.ofAdd a) = rescale a (exp R) :=
  (rfl)

/-- Over a division ring, the coefficient of {name}`exp` in degree {lean}`n` is $`(n!)^{-1}`. -/
theorem coeff_exp_eq_inv_factorial {k : Type*} [DivisionRing k] [Algebra ℚ k] (n : ℕ) :
    coeff n (exp k) = (n.factorial : k)⁻¹ := by
  simp [coeff_exp]

end PowerSeries

namespace Polynomial

open PowerSeries

/-- Over a division ring, the coefficient of $`q \cdot \exp` in degree {lean}`n`, for a polynomial
{lean}`q`, is $`\sum_{j \le n} q_j / (n - j)!`. -/
theorem coeff_coe_mul_exp {k : Type*} [DivisionRing k] [Algebra ℚ k] (q : k[X]) (n : ℕ) :
    PowerSeries.coeff n ((q : k⟦X⟧) * exp k) =
      ∑ j ∈ Finset.range (n + 1), q.coeff j / (n - j).factorial := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ PowerSeries.coeff a (q : k⟦X⟧) * PowerSeries.coeff b (exp k))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_coe, coeff_exp_eq_inv_factorial, div_eq_mul_inv]

end Polynomial

namespace AddMonoidAlgebra

open PowerSeries

variable {k : Type*} [CommSemiring k] {M : Type*} [AddMonoid M] {R : Type*} [CommRing R]
  [Algebra ℚ R] [Algebra k R]

/-- *The exponential specialization* of the monoid algebra $`k[M]` along an additive map
{lean}`φ : M →+ R`: the {lean}`k`-algebra homomorphism {lean}`k[M] →ₐ[k] R⟦X⟧` sending $`e^m` to
$`e^{\varphi(m) X}`. Its constant coefficient is the augmentation $`\sum c_m e^m \mapsto \sum c_m`
({forward}`AddMonoidAlgebra.constantCoeff_expAlgHom`), and its higher coefficients are the moments
of the coefficients against {lean}`φ`. -/
noncomputable def expAlgHom (φ : M →+ R) : k[M] →ₐ[k] R⟦X⟧ :=
  lift k R⟦X⟧ M ((expMonoidHom R).comp (AddMonoidHom.toMultiplicative φ))

/-- The exponential specialization sends $`c e^m` to $`c e^{\varphi(m) X}`, the scalar {lean}`c`
acting through {lean}`algebraMap k R⟦X⟧`.

The scalar is written as a ring element rather than as $`c \bullet \_`: for $`k = \mathbb{Z}` the
scalar action of $`\mathbb{Z}` on {lean}`R⟦X⟧` through the algebra structure is not syntactically
the action $`n \cdot p` elaborates to, whereas
$`\operatorname{algebraMap}(\mathbb{Z}, R[\![X]\!], n)` simplifies to the cast
{forward_lean}`(n : R⟦X⟧)`. -/
@[simp]
theorem expAlgHom_single (φ : M →+ R) (m : M) (c : k) :
    expAlgHom φ (single m c) = algebraMap k R⟦X⟧ c * rescale (φ m) (exp R) := by
  simp [expAlgHom, Algebra.smul_def]

/-- *The constant coefficient of the exponential specialization is the sum of the
coefficients*: the specialization at $`X = 0` is the augmentation of the monoid algebra. -/
@[simp]
theorem constantCoeff_expAlgHom (φ : M →+ R) (f : k[M]) :
    constantCoeff (expAlgHom φ f) = algebraMap k R (f.coeff.sum fun _ c ↦ c) := by
  simp [expAlgHom, lift_apply, Finsupp.sum, Algebra.smul_def, PowerSeries.algebraMap_apply]

end AddMonoidAlgebra
