/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Bool.Sign
public import TauCeti.LinearAlgebra.Matrix.HadamardMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# The inner product function and Lindsey's lemma

The _inner product function_
{forward_lean (ns := TauCeti.CommunicationComplexity)}`innerProduct n x y` of two $`n`-bit strings
is the parity of the number of positions where both strings carry {name}`true`, that is the inner
product modulo $`2`. Its sign
$`\operatorname{boolSign}(\operatorname{innerProduct}(n, x, y)) = (-1)^{\langle x, y\rangle}`
factors as a product over the positions, and the real matrix of these signs, indexed by $`n`-bit
strings, is a Hadamard matrix of order $`2^n` (classically, Sylvester's matrix): its rows are
pairwise orthogonal.

Lindsey's lemma for Hadamard matrices then bounds the sum of the signs of the inner product over any
combinatorial rectangle $`A \times B` of inputs by $`\sqrt{|A| \cdot |B| \cdot 2^n}`. This is the
estimate behind the discrepancy bound $`2^{-n/2}` for the inner product function under the uniform
distribution, and so behind the lower bounds for its randomized communication complexity.

## Main definitions

* {forward_lean}`TauCeti.CommunicationComplexity.innerProduct n x y`: the inner product modulo $`2`
  of the $`n`-bit strings $`x` and $`y`.

## Main results

* {forward}`TauCeti.CommunicationComplexity.boolSign_innerProduct`: the sign of the inner product is
  the product over the positions of the signs of $`x_i \land y_i`.
* {forward}`TauCeti.CommunicationComplexity.isHadamard_innerProduct`: the sign matrix of the inner
  product function is a Hadamard matrix.
* {forward}`TauCeti.CommunicationComplexity.abs_sum_boolSign_innerProduct_le`: Lindsey's lemma for
  the inner product function.

## References

* Troy Lee and Adi Shraibman, _Lower Bounds in Communication Complexity_, Foundations and Trends
  in Theoretical Computer Science 3(4), 2009, p. 23 (the sign matrix as the Sylvester matrix).
* Sanjeev Arora and Boaz Barak, _Computational Complexity: A Modern Approach_, draft of January
  2007, Example 12.14.
* Mark Bun, _Lecture Notes 5: Discrepancy_, CAS CS 591 B (Communication Complexity), Boston
  University, Fall 2019, Claim 4 and Lemma 5.
-/

public section

open Finset

namespace TauCeti.CommunicationComplexity

/-- The inner product modulo $`2` of two {lean}`n`-bit strings: {name}`true` when the number of
positions where both strings are {name}`true` is odd. -/
def innerProduct (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (Odd #{i | x i = true ∧ y i = true})

variable {n : ℕ}

theorem innerProduct_eq_true_iff {x y : Fin n → Bool} :
    innerProduct n x y = true ↔ Odd #{i | x i = true ∧ y i = true} := by
  simp [innerProduct]

theorem innerProduct_comm (x y : Fin n → Bool) : innerProduct n x y = innerProduct n y x := by
  simp only [innerProduct, and_comm]

/-- The sign of the inner product is the product over the positions of the signs of the bitwise
{name}`and`: $`(-1)^{\langle x, y\rangle} = \prod_i (-1)^{x_i y_i}`. -/
theorem boolSign_innerProduct (x y : Fin n → Bool) :
    boolSign (innerProduct n x y) = ∏ i, boolSign (x i && y i) := by
  simp [innerProduct, prod_boolSign]

/-- Two distinct rows of the sign matrix of the inner product are orthogonal, and each row has
squared length $`2^n`. -/
theorem sum_boolSign_innerProduct_mul_boolSign_innerProduct (x x' : Fin n → Bool) :
    ∑ y, boolSign (innerProduct n x y) * boolSign (innerProduct n x' y) =
      if x = x' then 2 ^ n else 0 := by
  -- The summand is a product over the positions of a function of `y i`, so the sum over `y`
  -- factors as a product over the positions of a sum over one bit.
  have h (i : Fin n) :
      ∑ b, boolSign (x i && b) * boolSign (x' i && b) = if x i = x' i then 2 else 0 := by
    cases x i <;> cases x' i <;> norm_num
  simp_rw [boolSign_innerProduct, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => boolSign (x i && b) * boolSign (x' i && b))]
  simp_rw [h, prod_ite_zero, prod_const, card_univ, Fintype.card_fin, funext_iff]
  simp

/-- The real matrix of the signs $`(-1)^{\langle x, y\rangle}` of the inner product function,
indexed by {lean}`n`-bit strings, is a Hadamard matrix: its entries are $`\pm1` and its rows and its
columns are orthogonal. -/
theorem isHadamard_innerProduct :
    (Matrix.of fun x y : Fin n → Bool => boolSign (innerProduct n x y)).IsHadamard := by
  rw [Matrix.isHadamard_iff_mul_conjTranspose (.of_ne_zero (by simp))]
  refine ⟨fun x y => boolSign_mem_unitary _, ?_⟩
  ext x x'
  simp [Matrix.mul_apply, Matrix.one_apply,
    sum_boolSign_innerProduct_mul_boolSign_innerProduct]

/-- *Lindsey's lemma* for the inner product function: for all sets {lean}`A` and {lean}`B` of
{lean}`n`-bit strings, the signs $`(-1)^{\langle x, y\rangle}` over $`A \times B` add up to at most
$`\sqrt{|A| \cdot |B| \cdot 2^n}` in absolute value. -/
theorem abs_sum_boolSign_innerProduct_le (A B : Finset (Fin n → Bool)) :
    |∑ x ∈ A, ∑ y ∈ B, boolSign (innerProduct n x y)| ≤ √(#A * #B * 2 ^ n) := by
  simpa using isHadamard_innerProduct.norm_sum_sum_le_sqrt A B

end TauCeti.CommunicationComplexity
