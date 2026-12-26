/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant
public import TauCeti.RingTheory.PolynomialLaw.Mul
public import Mathlib.Algebra.Polynomial.Monic

set_option doc.verso true

/-!
# Direct sums of determinants

For determinants $`D_1, D_2` on an $`A`-algebra $`R` of dimensions $`d_1, d_2`, the product
$`D_1 D_2`, taken pointwise after every scalar extension, is a determinant of dimension
$`d_1 + d_2`: the determinant of a direct sum. Its value is $`D_1(x) D_2(x)`, its characteristic
polynomial is $`\chi_1 \chi_2` and its trace is $`\operatorname{Tr}_1 + \operatorname{Tr}_2`.
Multiplying by the determinant of dimension zero changes nothing.

## Main declarations

* {forward}`TauCeti.Determinant.mul`: the product $`D_1 D_2`, with
  {forward}`TauCeti.Determinant.mul_apply`, {forward}`TauCeti.Determinant.charpoly_mul`,
  {forward}`TauCeti.Determinant.trace_mul`.
* {forward}`TauCeti.Determinant.toLaw_mul_default`: the product with the determinant of dimension
  zero has the law of $`D`.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, proof of Lemma 2.2](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open Polynomial

namespace TauCeti

namespace Determinant

section CommSemiring

variable {A : Type u} [CommSemiring A] {R : Type*} [Semiring R] [Algebra A R] {d₁ d₂ : ℕ}

/-- The product $`D_1 D_2` of determinants of dimensions {lean}`d₁` and {lean}`d₂`, taken pointwise
after every scalar extension: the determinant of the direct sum, of dimension $`d_1 + d_2`. -/
def mul (D₁ : Determinant A R d₁) (D₂ : Determinant A R d₂) : Determinant A R (d₁ + d₂) where
  toLaw := D₁.toLaw * D₂.toLaw
  isHomogeneousOfDegree := D₁.isHomogeneousOfDegree.mul D₂.isHomogeneousOfDegree
  isMultiplicative := D₁.isMultiplicative.mul D₂.isMultiplicative

theorem toLaw_mul (D₁ : Determinant A R d₁) (D₂ : Determinant A R d₂) :
    (D₁.mul D₂).toLaw = D₁.toLaw * D₂.toLaw :=
  (rfl)

/-- The value of the product: $`(D_1 D_2)(x) = D_1(x) D_2(x)`. -/
@[simp]
theorem mul_apply (D₁ : Determinant A R d₁) (D₂ : Determinant A R d₂) (x : R) :
    D₁.mul D₂ x = D₁ x * D₂ x := by
  rw [← ground_toLaw, toLaw_mul, PolynomialLaw.ground_mul, ground_toLaw, ground_toLaw]

/-- Multiplying by the determinant of dimension zero does not change the law. -/
@[simp]
theorem toLaw_mul_default (D : Determinant A R d₁) :
    (D.mul (default : Determinant A R 0)).toLaw = D.toLaw := by
  ext S _ _ x
  rw [toLaw_mul, PolynomialLaw.mul_toFun', PolynomialLaw.toFun'_eq_toFun,
    PolynomialLaw.toFun'_eq_toFun, toFun_eq_one_of_dim_zero, mul_one]

end CommSemiring

section CommRing

variable {A : Type u} [CommRing A] {R : Type*} [Semiring R] [Algebra A R] {d₁ d₂ : ℕ}

/-- The characteristic polynomial of the product is the product of the characteristic polynomials:
$`\chi(D_1 D_2, x) = \chi(D_1, x) \chi(D_2, x)`. -/
@[simp]
theorem charpoly_mul (D₁ : Determinant A R d₁) (D₂ : Determinant A R d₂) (x : R) :
    (D₁.mul D₂).charpoly x = D₁.charpoly x * D₂.charpoly x := by
  rw [charpoly_def, charpoly_def, charpoly_def, toLaw_mul, PolynomialLaw.mul_toFun', _root_.map_mul]

/-- Traces add: $`\operatorname{Tr}(D_1 D_2) = \operatorname{Tr}(D_1) + \operatorname{Tr}(D_2)`. -/
@[simp]
theorem trace_mul (D₁ : Determinant A R d₁) (D₂ : Determinant A R d₂) (x : R) :
    (D₁.mul D₂).trace x = D₁.trace x + D₂.trace x := by
  rw [trace_eq_neg_charpoly_nextCoeff, trace_eq_neg_charpoly_nextCoeff,
    trace_eq_neg_charpoly_nextCoeff, charpoly_mul,
    (charpoly_monic D₁ x).nextCoeff_mul (charpoly_monic D₂ x), neg_add]

end CommRing

end Determinant

end TauCeti
