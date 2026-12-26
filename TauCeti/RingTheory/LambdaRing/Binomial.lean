/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.LambdaRing.Basic
import TauCeti.RingTheory.Binomial
import scripts.DocRoles

set_option doc.verso true

/-!
# The binomial pre-λ structure

On a commutative binomial ring $`R` the generalized binomial coefficients
$`\lambda^n(x) = \binom{x}{n}` form a pre-λ structure, with total operation
$`\lambda_t(x) = (1 + t)^x`. The sum law is the Chu–Vandermonde identity. This is the pre-λ
structure of $`\mathbb{Z}` used as the rank target of projective $`K_0`, and its pointwise form on
locally constant integer-valued functions is the target of the rank augmentation.

Every ring homomorphism between binomial rings is a morphism of binomial structures, and $`1` is a
line element. The operations are not additive: $`\lambda^2(2) = 1` while
$`\lambda^2(1) + \lambda^2(1) = 0`.

Conversely, in any pre-λ structure the integer multiples of a line element $`l`,
$`\lambda_t(l) = 1 + l t`, carry the binomial operations: $`\lambda_t(m l) = (1 + l t)^m`, so
$`\lambda^n(m l) = \binom{m}{n} l^n`. When $`1` is a line element, the canonical ring homomorphism
$`\mathbb{Z} \to A` is therefore a morphism from the binomial structure, so
$`\lambda^n(m) = \binom{m}{n}` for every integer $`m`. For a negative integer $`-m`, $`m \ge 1`,
this is $`\lambda^n(-m) = (-1)^n \binom{m + n - 1}{n}`.

## Main definitions

* {forward}`TauCeti.PreLambdaStructure.binomial` $`R`: the binomial pre-λ structure on a binomial
  ring.
* {forward}`TauCeti.PreLambdaStructure.binomialHom`: a ring homomorphism between binomial rings, as
  a morphism of binomial pre-λ structures.
* {forward}`TauCeti.PreLambdaStructure.intCastHom`: if $`1` is a line element of $`\Lambda`, the
  canonical ring homomorphism $`\mathbb{Z} \to A` as a morphism from the binomial structure to
  $`\Lambda`.

## Main results

* {forward}`TauCeti.PreLambdaStructure.IsLine.totalSeries_zsmul` and
  {forward}`TauCeti.PreLambdaStructure.IsLine.lambda_zsmul`: the operations on integer multiples of
  a line element.
* {forward}`TauCeti.PreLambdaStructure.lambda_intCast_of_isLine_one`,
  {forward}`TauCeti.PreLambdaStructure.lambda_natCast_of_isLine_one` and
  {forward}`TauCeti.PreLambdaStructure.lambda_neg_natCast_sub_one_of_isLine_one`: the operations on
  integers when $`1` is a line element.
* {forward}`TauCeti.PreLambdaStructure.algebraMap_binomial_int_lambda`: if $`1` is a line element,
  the structure map of every $`\mathbb{Z}`-algebra structure commutes with the λ-operations.

## References

* C. A. Weibel, _The K-book_, §II.4.
* J. Elliott, _Binomial rings, integer-valued polynomials, and λ-rings_,
  J. Pure Appl. Algebra 207 (2006).
-/

public noncomputable section

open PowerSeries

namespace TauCeti

namespace PreLambdaStructure

variable (R : Type*) [CommRing R] [BinomialRing R]
variable {S : Type*} [CommRing S] [BinomialRing S]

/-- The binomial pre-λ structure $`\lambda^n(x) = \binom{x}{n}` on a binomial ring. -/
def binomial : PreLambdaStructure R where
  lambda n x := Ring.choose x n
  lambda_zero := Ring.choose_zero_right
  lambda_one := Ring.choose_one_right
  lambda_add n x y := Ring.add_choose_eq n (Commute.all x y)

variable {R}

@[simp]
theorem binomial_lambda (n : ℕ) (x : R) : (binomial R).lambda n x = Ring.choose x n :=
  (rfl)

/-- The total operation of the binomial structure is the binomial series $`(1 + t)^x`. -/
theorem totalSeries_binomial (x : R) : (binomial R).totalSeries x = binomialSeries R x := by
  ext n
  simp

/-- On natural numbers the binomial operations are the ordinary binomial coefficients. -/
theorem binomial_lambda_natCast (n k : ℕ) : (binomial R).lambda n (k : R) = k.choose n := by
  simp [Ring.choose_natCast]

/-- $`1` is a line element of the binomial structure: $`\lambda_t(1) = 1 + t`. -/
@[simp]
theorem isLine_binomial_one : (binomial R).IsLine 1 :=
  (isLine_iff _).2 fun _ hn => Ring.choose_one_of_two_le R hn

/-- $`\lambda^2(2) = 1` in the binomial structure. Together with $`\lambda^2(1) = 0`
({name}`isLine_binomial_one`), this shows that $`\lambda^2` is not additive in any nonzero binomial
ring. -/
theorem binomial_lambda_two_two : (binomial R).lambda 2 2 = 1 := by
  rw [← Nat.cast_ofNat (R := R) (n := 2), binomial_lambda_natCast]
  simp

/-- A ring homomorphism between binomial rings commutes with the binomial operations. -/
def binomialHom (f : R →+* S) : PreLambdaHom (binomial R) (binomial S) where
  __ := f
  map_lambda' n x := Ring.map_choose f x n

@[simp]
theorem coe_binomialHom (f : R →+* S) : ⇑(binomialHom f) = f :=
  (rfl)

/-! ### Integer multiples of a line element -/

section IsLine

variable {A : Type*} [CommRing A] {Λ : PreLambdaStructure A}

/-- The total operation on an integer multiple of a line element {lean}`l` is
$`\lambda_t(m l) = (1 + l t)^m`, the binomial series $`(1 + t)^m` rescaled by {lean}`l`. -/
theorem IsLine.totalSeries_zsmul {l : A} (h : Λ.IsLine l) (m : ℤ) :
    Λ.totalSeries (m • l) = rescale l (binomialSeries A m) := by
  -- Both sides are monoid homomorphisms `Multiplicative ℤ →* A⟦X⟧` in `m`, equal at `m = 1`.
  let g : Multiplicative ℤ →* A⟦X⟧ := (rescale l).toMonoidHom.comp
    { toFun m := binomialSeries A m.toAdd
      map_one' := binomialSeries_zero
      map_mul' a b := binomialSeries_add a.toAdd b.toAdd }
  have h1 : binomialSeries A (1 : ℤ) = 1 + X := by
    simpa using binomialSeries_nat (R := ℤ) (A := A) 1
  have hg : Λ.totalHom.comp (zmultiplesHom A l).toMultiplicative = g := MonoidHom.ext_mint <| by
    simp [g, totalHom_apply, h.totalSeries_eq, h1, rescale_X]
  simpa [g, totalHom_apply] using DFunLike.congr_fun hg (.ofAdd m)

/-- The operations on an integer multiple of a line element {lean}`l` are
$`\lambda^n(m l) = \binom{m}{n} l^n`. -/
theorem IsLine.lambda_zsmul {l : A} (h : Λ.IsLine l) (n : ℕ) (m : ℤ) :
    Λ.lambda n (m • l) = Ring.choose m n • l ^ n := by
  rw [← coeff_totalSeries, h.totalSeries_zsmul, coeff_rescale, binomialSeries_coeff,
    mul_smul_comm, mul_one]

/-- If $`1` is a line element, the operations on an integer {lean}`m` are the binomial coefficients
$`\lambda^n(m) = \binom{m}{n}`. -/
theorem lambda_intCast_of_isLine_one (h : Λ.IsLine 1) (n : ℕ) (m : ℤ) :
    Λ.lambda n (m : A) = (Ring.choose m n : ℤ) := by
  simpa using h.lambda_zsmul n m

/-- If $`1` is a line element, the operations on a natural number {lean}`k` are the binomial
coefficients $`\lambda^n(k) = \binom{k}{n}`. -/
theorem lambda_natCast_of_isLine_one (h : Λ.IsLine 1) (n k : ℕ) :
    Λ.lambda n (k : A) = (k.choose n : A) := by
  simpa [Ring.choose_natCast] using lambda_intCast_of_isLine_one h n k

/-- If $`1` is a line element, the operations on a negative integer $`-m`, $`m = k + 1 \ge 1`, are
$`\lambda^n(-m) = (-1)^n \binom{m + n - 1}{n}`. -/
theorem lambda_neg_natCast_sub_one_of_isLine_one (h : Λ.IsLine 1) (n k : ℕ) :
    Λ.lambda n (-(k : A) - 1) = (-1) ^ n * ((k + n).choose n : A) := by
  have := lambda_intCast_of_isLine_one h n (-(k : ℤ) - 1)
  push_cast [TauCeti.Ring.choose_neg_natCast_sub_one] at this
  exact this

variable (Λ) in
/-- If $`1` is a line element of a pre-λ structure {lean}`Λ` on {lean}`A`, the canonical ring
homomorphism $`\mathbb{Z} \to A` is a morphism from the binomial structure:
$`\lambda^n(m) = \binom{m}{n}` for every integer $`m`. -/
def intCastHom (h : Λ.IsLine 1) : PreLambdaHom (binomial ℤ) Λ where
  __ := Int.castRingHom A
  map_lambda' n m := (lambda_intCast_of_isLine_one h n m).symm

variable (Λ) in
@[simp]
theorem coe_intCastHom (h : Λ.IsLine 1) : ⇑(Λ.intCastHom h) = Int.cast :=
  (rfl)

/-- If $`1` is a line element, the structure map $`\mathbb{Z} \to A` commutes with the λ-operations.
This is {name}`TauCeti.PreLambdaStructure.intCastHom` for an arbitrary $`\mathbb{Z}`-algebra
structure on {lean}`A`, which need not be definitionally the canonical one. -/
theorem algebraMap_binomial_int_lambda [Algebra ℤ A] (h : Λ.IsLine 1) (n : ℕ) (m : ℤ) :
    algebraMap ℤ A ((binomial ℤ).lambda n m) = Λ.lambda n (algebraMap ℤ A m) := by
  rw [eq_intCast, eq_intCast, lambda_intCast_of_isLine_one h, binomial_lambda]

end IsLine

end PreLambdaStructure

end TauCeti
