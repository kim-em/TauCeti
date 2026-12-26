/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Data.Matrix.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# Separability idempotents

A separability idempotent for an $`R`-algebra $`A` is an element $`e = \sum_i x_i \otimes y_i` of
$`A \otimes_{R} A` with $`\sum_i x_i y_i = 1` and $`(a \otimes 1) e = e (1 \otimes a)` for every
$`a : A`.

The name follows DeMeyer–Ingraham, where $`e` is viewed in the enveloping algebra
$`A \otimes_{R} A^{mop}` and is idempotent there. Here $`e` is stated in $`A \otimes_{R} A`, and it
is generally _not_ idempotent for the ring structure of $`A \otimes_{R} A`: for the matrix example
$`e = \sum_j E_{jr} \otimes E_{rj}` below, $`e \cdot e = E_{rr} \otimes E_{rr}`.

The ground ring $`R` (with $`e = 1 \otimes 1`) and the matrix algebras {forward_lean}`Matrix ι ι R`
(with $`e = \sum_j E_{jr} \otimes E_{rj}` for a fixed index $`r`) have separability idempotents.

## Main definitions

* {forward}`TauCeti.IsSeparabilityIdempotent`: $`e \in A \otimes_{R} A` with $`\sum_i x_i y_i = 1`
  and $`(a \otimes 1) e = e (1 \otimes a)`.

## Main results

* {forward}`TauCeti.isSeparabilityIdempotent_one_tmul_one`,
  {forward}`TauCeti.isSeparabilityIdempotent_matrix_sum_single`: separability idempotents for $`R`
  and for matrix algebras over $`R`.

## References

* F. DeMeyer and E. Ingraham, _Separable Algebras over Commutative Rings_, Lecture Notes in
  Mathematics 181, Springer, 1971.
-/

public section

open TensorProduct

namespace TauCeti

section Idempotent

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- An element $`e = \sum_i x_i \otimes y_i` of $`A \otimes_{R} A` is a separability idempotent when
its product $`\sum_i x_i y_i` is $`1` and $`(a \otimes 1) e = e (1 \otimes a)` for every $`a : A`.

The name follows DeMeyer–Ingraham, where {lean}`e` is idempotent in the enveloping algebra
$`A \otimes_{R} A^{mop}`. As an element of the ring $`A \otimes_{R} A` it is generally not
idempotent: the matrix example $`\sum_j E_{jr} \otimes E_{rj}` squares to $`E_{rr} \otimes E_{rr}`.
-/
structure IsSeparabilityIdempotent (e : A ⊗[R] A) : Prop where
  /-- The product $`\sum_i x_i y_i` of $`e = \sum_i x_i \otimes y_i` is $`1`. -/
  mul'_eq_one : LinearMap.mul' R A e = 1
  /-- Multiplying {lean}`e` by $`a \otimes 1` on the left agrees with multiplying it by
  $`1 \otimes a` on the right. -/
  tmul_one_mul_eq_mul_one_tmul : ∀ a : A, (a ⊗ₜ[R] (1 : A)) * e = e * ((1 : A) ⊗ₜ[R] a)

/-- The ground ring has the separability idempotent $`1 \otimes 1`. -/
theorem isSeparabilityIdempotent_one_tmul_one :
    IsSeparabilityIdempotent R R ((1 : R) ⊗ₜ[R] (1 : R)) where
  mul'_eq_one := by simp
  tmul_one_mul_eq_mul_one_tmul a := by
    simpa using Algebra.TensorProduct.tmul_one_eq_one_tmul (A := R) (B := R) a

end Idempotent

section Matrix

variable (R : Type*) [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a fixed index {lean}`r`, $`\sum_j E_{jr} \otimes E_{rj}` is a separability idempotent of the
matrix algebra.
-/
theorem isSeparabilityIdempotent_matrix_sum_single (r : ι) :
    IsSeparabilityIdempotent R (Matrix ι ι R)
      (∑ j, Matrix.single j r (1 : R) ⊗ₜ[R] Matrix.single r j (1 : R)) := by
  refine ⟨?_, fun a ↦ ?_⟩
  · simp only [map_sum, LinearMap.mul'_apply, Matrix.single_mul_single_same, mul_one]
    exact Matrix.sum_single_one
  · simp only [Finset.mul_sum, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]
    simp_rw [← Matrix.sum_single_eq_mul_single_one, ← Matrix.sum_single_mul_single_one _ _ r r,
      Matrix.single_mul_single_same, mul_one, sum_tmul, tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Matrix.single_eq_smul_single_one j r (a j l), Matrix.single_eq_smul_single_one r l (a j l),
      smul_tmul]

end Matrix

end TauCeti
