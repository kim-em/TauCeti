/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.FieldTheory.Separable
import TauCeti.Algebra.Polynomial.AlgebraMap
import TauCeti.LinearAlgebra.Matrix.Charpoly.CayleyHamilton
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Similitudes of a sesquilinear form with distinct eigenvalues

Let $`R` be a commutative semiring with an involution {name}`star` and $`\beta` a square matrix over
$`R`, the Gram matrix of the sesquilinear form
$`(u, v) \mapsto \operatorname{star}(u) \cdot (\beta v)`. A matrix $`y` is a _similitude_ of
$`\beta` with multiplier $`\nu` if $`y^{\mathsf{H}} \cdot \beta \cdot y = \nu \cdot \beta`. If $`u`
and $`v` are eigenvectors of $`y` with eigenvalues $`r` and $`s`, then
$`\operatorname{star}(r) \cdot s \cdot (\operatorname{star}(u) \cdot \beta v) = \nu \cdot (\operatorname{star}(u) \cdot \beta v)`.
When nonzero elements of $`R` can be cancelled on the right ({name}`IsRightCancelMulZero`, for
instance when $`R` is a commutative ring without zero divisors), it follows that $`u` and $`v` are
orthogonal for $`\beta` unless $`\operatorname{star}(r) \cdot s = \nu`. This file records the
consequences of this for the Gram matrix of $`\beta` in a family of eigenvectors of $`y`.

Over a field, when the eigenvalues $`r` of $`y` are distinct and all satisfy
$`\operatorname{star}(r) \cdot r = \nu`, the condition $`\operatorname{star}(r) \cdot s = \nu` for
two eigenvalues forces $`r = s`. So the Gram matrix of $`\beta` in an eigenbasis of $`y` is diagonal
({forward}`Matrix.exists_mul_eq_mul_diagonal_and_conjTranspose_mul_mul_eq_diagonal`). For every
polynomial $`p`, the same basis diagonalises $`\beta \cdot p(y)`, with diagonal entries
$`b(i) \cdot p(d(i))`, where $`b` is the diagonal of the Gram matrix of $`\beta` and $`d` the
eigenvalues. Over a nontrivial commutative ring without zero divisors with a partial order
compatible with the involution (a {name}`StarOrderedRing`), such as $`\mathbb{C}`, this computes the
positive definiteness of $`\beta \cdot p(y)` ({forward}`Matrix.posDef_mul_aeval_iff`): it holds
exactly when every $`b(i) \cdot p(d(i))` is positive. The matrix $`\beta \cdot \delta(y)` is again a
form of which $`y` is a similitude with multiplier $`\nu`
({forward}`Matrix.conjTranspose_mul_mul_aeval_mul_eq_smul`), with diagonal entries
$`b(i) \cdot \delta(d(i))`: passing from $`\beta` to $`\beta \cdot \delta(y)` multiplies the
diagonal entries by the $`\delta(d(i))`. When these are real, as for a Hermitian $`\beta` and
real-valued $`\delta(d(i))`, this multiplies their signs.

Frames that are polynomials in $`y` change the form in the same way. If
$`y \cdot c(y) = \nu \cdot 1` for a polynomial $`c` and $`\nu` can be cancelled, then $`c(y)` is the
adjoint of $`y` for $`\beta`, so
$`\operatorname{star}(g(y)) \cdot \beta = \beta \cdot (\operatorname{conj}(g))(c(y))` for a
polynomial $`g`, where $`\operatorname{conj}(g)` has the conjugated coefficients of $`g`. Hence if
$`(\operatorname{conj}(g))(c) \cdot g \equiv \delta` modulo the characteristic polynomial of $`y`,
the Gram matrix of $`\beta` in the frame $`g(y)` is $`\beta \cdot \delta(y)`. The polynomial $`g`
may have coefficients in any commutative algebra with a compatible involution, such as the finite
adeles of a CM field.

This is the linear algebra behind the change of signs of an elliptic similitude at the infinite
places of a CM field
({name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.EllipticSimilitude")}`Matrix.IsEllipticSimilitude`),
where $`y` has irreducible characteristic polynomial and its complex eigenvalues all have absolute
value $`\sqrt{\nu}`.

## Main results

* {forward}`Matrix.isDiag_of_conjTranspose_diagonal_mul_mul_diagonal_eq_smul`: over a commutative
  semiring with right cancellation of nonzero elements, a matrix $`B` with
  $`(\operatorname{diagonal}(d))^{\mathsf{H}} \cdot B \cdot \operatorname{diagonal}(d) = \nu \cdot B`
  is diagonal when $`\operatorname{star}(d(i)) \cdot d(j) \ne \nu` for $`i \ne j`.
* {forward}`Matrix.isDiag_conjTranspose_mul_mul_of_mul_eq_mul_diagonal`: under the same cancellation
  hypothesis, the Gram matrix of a form in a family of eigenvectors of a similitude is diagonal
  under the same condition on the eigenvalues.
* {forward}`Matrix.exists_mul_eq_mul_diagonal_and_conjTranspose_mul_mul_eq_diagonal`: over a field,
  a similitude with split separable characteristic polynomial whose eigenvalues all satisfy
  $`\operatorname{star}(r) \cdot r = \nu` has an eigenbasis in which the form is diagonal.
* {forward}`Matrix.conjTranspose_mul_mul_aeval_mul_eq_diagonal`,
  {forward}`Matrix.posDef_mul_aeval_iff`: in such a basis, $`\beta \cdot p(y)` is diagonal with
  entries $`b(i) \cdot p(d(i))`, and, over a nontrivial star-ordered commutative ring without zero
  divisors, it is positive definite iff these are positive.
* {forward}`Matrix.conjTranspose_mul_mul_aeval_mul_eq_smul`: $`y` is a similitude of
  $`\beta \cdot \delta(y)`.
* {forward}`Matrix.mul_aeval_eq_conjTranspose_mul`: if $`y \cdot c(y) = \nu \cdot 1`, then $`c(y)`
  is the adjoint of $`y` for $`\beta`.
* {forward}`Matrix.conjTranspose_aeval_mul_map_mul_aeval_eq_map_mul_aeval`: if
  $`X \cdot c \equiv \nu` and $`(\operatorname{conj}(g))(c) \cdot g \equiv \delta` modulo the
  characteristic polynomial of $`y`, then the Gram matrix of $`\beta` in the frame $`g(y)` over an
  algebra with involution is $`\beta \cdot \delta(y)`.
-/

public section

open Polynomial

namespace Matrix

variable {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

section CommSemiring

variable [CommSemiring R]

/-- Over a commutative semiring in which nonzero elements cancel on the right, a matrix {lean}`B`
with {lean}`(diagonal d)ᴴ * B * diagonal d = ν • B` is diagonal as soon as
{lean}`star (d i) * d j ≠ ν` for all $`i \ne j`: its off-diagonal entries satisfy
{lean}`star (d i) * d j * B i j = ν * B i j`. -/
theorem isDiag_of_conjTranspose_diagonal_mul_mul_diagonal_eq_smul [StarAddMonoid R]
    [IsRightCancelMulZero R] {B : Matrix n n R} {d : n → R} {ν : R}
    (h : (diagonal d)ᴴ * B * diagonal d = ν • B) (hd : Pairwise fun i j ↦ star (d i) * d j ≠ ν) :
    B.IsDiag := by
  intro i j hij
  have hij' : star (d i) * B i j * d j = ν * B i j := by
    simpa [diagonal_conjTranspose] using congrFun (congrFun h i) j
  by_contra hB
  exact hd hij (mul_right_cancel₀ hB (by rwa [mul_right_comm]))

omit [DecidableEq n] in
/-- *The form is diagonal in a family of eigenvectors of a similitude.* Over a commutative semiring
in which nonzero elements cancel on the right, if {lean}`y` is a similitude of {lean}`β` with
multiplier {lean}`ν`, {lean}`y * P = P * diagonal d`, and {lean}`star (d i) * d j ≠ ν` for
$`i \ne j`, then the Gram matrix {lean}`Pᴴ * β * P` of {lean}`β` in the columns of {lean}`P` is
diagonal. -/
theorem isDiag_conjTranspose_mul_mul_of_mul_eq_mul_diagonal [StarRing R] [IsRightCancelMulZero R]
    {y β : Matrix n n R} {P : Matrix n m R} {d : m → R} {ν : R} (hβ : yᴴ * β * y = ν • β)
    (hP : y * P = P * diagonal d) (hd : Pairwise fun i j ↦ star (d i) * d j ≠ ν) :
    (Pᴴ * β * P).IsDiag := by
  refine isDiag_of_conjTranspose_diagonal_mul_mul_diagonal_eq_smul ?_ hd
  -- `diagonal d` is a similitude of the Gram matrix `Pᴴ * β * P`, since `P * diagonal d = y * P`.
  calc (diagonal d)ᴴ * (Pᴴ * β * P) * diagonal d
      = (P * diagonal d)ᴴ * β * (P * diagonal d) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Pᴴ * (yᴴ * β * y) * P := by
        simp only [← hP, conjTranspose_mul, Matrix.mul_assoc]
    _ = ν • (Pᴴ * β * P) := by
        rw [hβ, Matrix.mul_smul, Matrix.smul_mul]

variable [Star R]

/-- If {lean}`y` is a similitude of {lean}`β` with multiplier {lean}`ν`, then it is also a
similitude of $`\beta \cdot p(y)` with multiplier {lean}`ν`, for every polynomial {lean}`p`. -/
theorem conjTranspose_mul_mul_aeval_mul_eq_smul {y β : Matrix n n R} {ν : R}
    (hβ : yᴴ * β * y = ν • β) (p : R[X]) :
    yᴴ * (β * aeval y p) * y = ν • (β * aeval y p) := by
  have hc : aeval y p * y = y * aeval y p := by
    simpa only [map_mul, aeval_X] using congrArg (aeval y) (mul_comm p X)
  calc yᴴ * (β * aeval y p) * y = yᴴ * β * (aeval y p * y) := by
        simp only [Matrix.mul_assoc]
    _ = (yᴴ * β * y) * aeval y p := by
        rw [hc]
        simp only [Matrix.mul_assoc]
    _ = ν • (β * aeval y p) := by
        rw [hβ, Matrix.smul_mul]

/-- *A polynomial adjoint of a similitude.* If {lean}`y` is a similitude of {lean}`β` with a
left-regular multiplier {lean}`ν` and $`y \cdot c(y) = \nu \cdot 1` for a polynomial {lean}`c`, then
$`c(y)` is the adjoint of {lean}`y` for the form {lean}`β`: {lean}`β * aeval y c = yᴴ * β`. -/
theorem mul_aeval_eq_conjTranspose_mul {y β : Matrix n n R} {ν : R} (hν : IsLeftRegular ν)
    (hβ : yᴴ * β * y = ν • β) {c : R[X]} (hc : y * aeval y c = ν • 1) :
    β * aeval y c = yᴴ * β := by
  have h : ν • (β * aeval y c) = ν • (yᴴ * β) := by
    rw [← Matrix.smul_mul, ← hβ, Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one]
  ext i j
  have hij := Matrix.ext_iff.2 h i j
  rw [Matrix.smul_apply, Matrix.smul_apply] at hij
  exact hν hij

/-- In a family of eigenvectors of {lean}`y` in which the form {lean}`β` is diagonal, the form
$`\beta \cdot p(y)` is diagonal with entries $`b(i) \cdot p(d(i))`. -/
theorem conjTranspose_mul_mul_aeval_mul_eq_diagonal {y β : Matrix n n R} {P : Matrix n m R}
    {d b : m → R} (hP : y * P = P * diagonal d) (hb : Pᴴ * β * P = diagonal b) (p : R[X]) :
    Pᴴ * (β * aeval y p) * P = diagonal fun i ↦ b i * p.eval (d i) := by
  calc Pᴴ * (β * aeval y p) * P = Pᴴ * β * (aeval y p * P) := by
        simp only [Matrix.mul_assoc]
    _ = diagonal fun i ↦ b i * p.eval (d i) := by
        rw [aeval_mul_eq_mul_aeval hP, aeval_diagonal, ← Matrix.mul_assoc, hb,
          diagonal_mul_diagonal]

end CommSemiring

/-- *Positivity of $`\beta \cdot p(y)` in an eigenbasis.* Over a nontrivial star-ordered commutative
ring without zero divisors, if {lean}`P` is invertible with {lean}`y * P = P * diagonal d` and
$`P^{\mathsf{H}} \cdot \beta \cdot P = \operatorname{diagonal}(b)`, then $`\beta \cdot p(y)` is
positive definite if and only if $`0 < b(i) \cdot p(d(i))` for every $`i`. -/
theorem posDef_mul_aeval_iff [CommRing R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    [NoZeroDivisors R] [Nontrivial R] {y β : Matrix n n R} {P : GL n R} {d b : n → R}
    (hP : y * P = P * diagonal d) (hb : (P : Matrix n n R)ᴴ * β * P = diagonal b) (p : R[X]) :
    (β * aeval y p).PosDef ↔ ∀ i, 0 < b i * p.eval (d i) := by
  rw [← IsUnit.posDef_star_left_conjugate_iff (Units.isUnit P), star_eq_conjTranspose,
    conjTranspose_mul_mul_aeval_mul_eq_diagonal hP hb, posDef_diagonal_iff]

section Field

variable {F : Type*} [Field F] [StarRing F]

/-- *A similitude with distinct eigenvalues of norm {lean}`ν` is diagonal in an eigenbasis.* Let
{lean}`y` be a similitude over a field of {lean}`β` with multiplier {lean}`ν` whose characteristic
polynomial splits with distinct roots, each root $`r` satisfying
$`\operatorname{star}(r) \cdot r = \nu`. Then there are an invertible $`P` and $`d`, $`b` with
$`y \cdot P = P \cdot \operatorname{diagonal}(d)`,
$`P^{\mathsf{H}} \cdot \beta \cdot P = \operatorname{diagonal}(b)`, and
$`\operatorname{star}(d(i)) \cdot d(i) = \nu` for all $`i`. -/
theorem exists_mul_eq_mul_diagonal_and_conjTranspose_mul_mul_eq_diagonal {y β : Matrix n n F}
    {ν : F} (hβ : yᴴ * β * y = ν • β) (hs : y.charpoly.Splits) (hsep : y.charpoly.Separable)
    (hroots : ∀ r ∈ y.charpoly.roots, star r * r = ν) :
    ∃ (P : GL n F) (d b : n → F), y * P = P * diagonal d ∧
      (P : Matrix n n F)ᴴ * β * P = diagonal b ∧ ∀ i, star (d i) * d i = ν := by
  obtain ⟨P, d, hP⟩ := exists_mul_eq_mul_diagonal_of_separable y hs hsep
  have hd i : star (d i) * d i = ν := hroots _ (mem_roots_charpoly_of_mul_eq_mul_diagonal hP i)
  -- Two distinct eigenvalues `d i ≠ d j` have `star (d i) * d j ≠ ν = star (d i) * d i`: cancel
  -- `star (d i)` if it is nonzero; if `d i = 0`, then `ν = 0` forces `d j = 0` too.
  have hne : Pairwise fun i j ↦ star (d i) * d j ≠ ν := by
    intro i j hij h
    have hdij := (injective_of_separable_of_mul_eq_mul_diagonal hsep hP).ne hij
    by_cases hi : d i = 0
    · rw [hi, star_zero, zero_mul] at h
      have hj := hd j
      rw [← h, mul_eq_zero, star_eq_zero, or_self] at hj
      exact hdij (hi.trans hj.symm)
    · exact hdij (mul_left_cancel₀ (star_ne_zero.2 hi) ((hd i).trans h.symm))
  have hdiag := isDiag_conjTranspose_mul_mul_of_mul_eq_mul_diagonal hβ hP hne
  exact ⟨P, d, _, hP, hdiag.diagonal_diag.symm, hd⟩

end Field

section PolynomialFrame

variable [CommRing R] [StarRing R] {A : Type*} [CommRing A] [StarRing A] [Algebra R A]
  [StarModule R A]

/-- *The Gram matrix of a similitude form in a polynomial frame.* Let {lean}`y` be a similitude of
{lean}`β` over {lean}`R` with left-regular multiplier {lean}`ν`, and let {lean}`A` be a commutative
{lean}`R`-algebra with a compatible involution. Let {lean}`c`, {lean}`δ` be polynomials over
{lean}`R` and {lean}`g` a polynomial over {lean}`A` such that $`X \cdot c \equiv \nu` modulo the
characteristic polynomial $`P` of {lean}`y`, and
$`(\operatorname{conj}(g))(c) \cdot g \equiv \delta` modulo the image of $`P` in $`A[X]`, where
$`\operatorname{conj}(g)` has the conjugated coefficients of {lean}`g`. Then the Gram matrix of
{lean}`β` in the frame $`g(y)` over {lean}`A` is the image of $`\beta \cdot \delta(y)`. -/
theorem conjTranspose_aeval_mul_map_mul_aeval_eq_map_mul_aeval {y β : Matrix n n R} {ν : R}
    (hν : IsLeftRegular ν) (hβ : yᴴ * β * y = ν • β) {c δ : R[X]} {g : A[X]}
    (hc : y.charpoly ∣ X * c - C ν)
    (hg : y.charpoly.map (algebraMap R A) ∣
      (g.map (starRingEnd A)).comp (c.map (algebraMap R A)) * g - δ.map (algebraMap R A)) :
    (aeval (y.map (algebraMap R A)) g)ᴴ * β.map (algebraMap R A) *
        aeval (y.map (algebraMap R A)) g =
      (β * aeval y δ).map (algebraMap R A) := by
  set ι := algebraMap R A
  set Y := y.map ι
  -- By Cayley–Hamilton the congruence `X * c ≡ ν` becomes `y * c(y) = ν • 1`.
  have hmul : y * aeval y c = ν • 1 := by
    have h := aeval_eq_aeval_of_dvd_sub (aeval_self_charpoly y) hc
    rwa [map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at h
  -- `c(Y)` is the adjoint of `Y` for the form `β` over `A`.
  have hadj : Yᴴ * β.map ι = β.map ι * aeval Y (c.map ι) := by
    rw [aeval_map, ← conjTranspose_map ι fun r ↦ algebraMap_star_comm r, ← Matrix.map_mul,
      ← Matrix.map_mul, mul_aeval_eq_conjTranspose_mul hν hβ hmul]
  calc (aeval Y g)ᴴ * β.map ι * aeval Y g
      = β.map ι * aeval (aeval Y (c.map ι)) (g.map (starRingEnd A)) * aeval Y g := by
        rw [conjTranspose_aeval, aeval_mul_eq_mul_aeval hadj]
    _ = (β * aeval y δ).map ι := by
        rw [Matrix.mul_assoc, ← aeval_comp, aeval_map_mul_aeval_map_of_dvd hg, Matrix.map_mul]

end PolynomialFrame

end Matrix
