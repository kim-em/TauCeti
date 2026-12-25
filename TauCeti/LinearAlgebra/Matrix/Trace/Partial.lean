/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
import scripts.DocRoles

set_option doc.verso true

/-!
# The partial trace of a matrix on a product index

For a square matrix $`Y` with rows and columns indexed by $`m \times n`, the *partial trace over the
second factor* is the $`m \times m` matrix {forward}`Matrix.partialTraceRight` $`Y` with entries
$`\sum_k Y((i, k), (j, k))`, the sum of the diagonal blocks {forward_lean}`Matrix.blockDiag Y k`.
When the index $`m \times n` labels the monomial basis of a tensor product of two finite-dimensional
spaces, this is the partial trace $`\operatorname{Tr}_2` of quantum mechanics, which forgets the
second subsystem.

The partial trace preserves the trace, {forward}`Matrix.trace_partialTraceRight`, sends a Kronecker
product $`A \otimes_k B` to $`\operatorname{Tr} B \cdot A`,
{forward}`Matrix.partialTraceRight_kronecker`, sends $`1` to $`\operatorname{card} n \cdot 1`,
{forward}`Matrix.partialTraceRight_one`, sends a block-diagonal matrix to the sum of its blocks,
{forward}`Matrix.partialTraceRight_blockDiagonal`, and is a bimodule map over the first factor:
$`\operatorname{Tr}_2((A \otimes_k 1) Y (B \otimes_k 1)) = A \operatorname{Tr}_2(Y) B`
({forward}`Matrix.partialTraceRight_kronecker_one_mul`,
{forward}`Matrix.partialTraceRight_mul_kronecker_one`). It commutes with conjugate transposition and
preserves positive semidefiniteness, since each diagonal block is a compression of $`Y`.

Symmetrically, the _partial trace over the first factor_ is the $`n \times n` matrix
{forward}`Matrix.partialTraceLeft` $`Y` with entries $`\sum_k Y((k, i), (k, j))`, the partial trace
$`\operatorname{Tr}_1` that forgets the first subsystem. It has the mirror-image properties: it
preserves the trace and positive semidefiniteness, sends $`A \otimes_k B` to
$`\operatorname{Tr} A \cdot B`, and is a bimodule map over the second factor,
$`\operatorname{Tr}_1((1 \otimes_k A) Y (1 \otimes_k B)) = A \operatorname{Tr}_1(Y) B`. Together,
$`\operatorname{Tr}_2 \rho` and $`\operatorname{Tr}_1 \rho` are the two reduced density matrices of
a state $`\rho` of a bipartite system. Over a nonempty traced factor both partial traces also
preserve positive definiteness.

On a tripartite system indexed by $`(m \times n) \times o`, regrouped to $`m \times (n \times o)` by
{name}`Equiv.prodAssoc`, the partial traces over the first and third factors commute, and tracing
out the third factor of $`A \otimes_k Y` traces out the second factor of $`Y`.
-/

public section

open scoped Kronecker

namespace Matrix

variable {R m n : Type*} [Fintype n]

section AddCommMonoid

variable [AddCommMonoid R]

/-- The *partial trace* over the second factor of a square matrix indexed by $`m \times n`: the
$`m \times m` matrix with entries $`\sum_k Y((i, k), (j, k))`, the sum of the diagonal blocks of
{lean}`Y`. -/
def partialTraceRight (Y : Matrix (m × n) (m × n) R) : Matrix m m R :=
  ∑ k, blockDiag Y k

@[simp]
theorem partialTraceRight_apply (Y : Matrix (m × n) (m × n) R) (i j : m) :
    partialTraceRight Y i j = ∑ k, Y (i, k) (j, k) := by
  simp [partialTraceRight, Matrix.sum_apply, blockDiag_apply]

@[simp]
theorem partialTraceRight_zero : partialTraceRight (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext
  simp

@[simp]
theorem partialTraceRight_add (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceRight (Y + Z) = partialTraceRight Y + partialTraceRight Z := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem partialTraceRight_smul {α : Type*} [DistribSMul α R] (c : α)
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight (c • Y) = c • partialTraceRight Y := by
  ext
  simp [Finset.smul_sum]

/-- The partial trace preserves the trace. -/
@[simp]
theorem trace_partialTraceRight [Fintype m] (Y : Matrix (m × n) (m × n) R) :
    trace (partialTraceRight Y) = trace Y := by
  simp [trace, Fintype.sum_prod_type]

/-- The partial trace commutes with conjugate transposition. -/
@[simp]
theorem partialTraceRight_conjTranspose [StarAddMonoid R] (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight Yᴴ = (partialTraceRight Y)ᴴ := by
  ext
  simp [star_sum]

/-- The partial trace of a block-diagonal matrix is the sum of its blocks. -/
@[simp]
theorem partialTraceRight_blockDiagonal [DecidableEq n] (M : n → Matrix m m R) :
    partialTraceRight (blockDiagonal M) = ∑ k, M k := by
  simp [partialTraceRight]

end AddCommMonoid

section Semiring

/-- The partial trace of a Kronecker product {lean}`A ⊗ₖ B` is $`\operatorname{Tr} B \cdot A`. -/
@[simp]
theorem partialTraceRight_kronecker [CommSemiring R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTraceRight (A ⊗ₖ B) = trace B • A := by
  ext
  simp [trace, Finset.sum_mul, mul_comm (A _ _)]

/-- The partial trace of the identity is $`\operatorname{card} n \cdot 1`. -/
@[simp]
theorem partialTraceRight_one [NonAssocSemiring R] [DecidableEq m] [DecidableEq n] :
    partialTraceRight (1 : Matrix (m × n) (m × n) R) = (Fintype.card n : R) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

variable [Semiring R] [Fintype m] [DecidableEq n]

/-- The partial trace is left linear over the first factor:
$`\operatorname{Tr}_2((A \otimes_k 1) Y) = A \operatorname{Tr}_2(Y)`. -/
theorem partialTraceRight_kronecker_one_mul (A : Matrix m m R) (Y : Matrix (m × n) (m × n) R) :
    partialTraceRight ((A ⊗ₖ (1 : Matrix n n R)) * Y) = A * partialTraceRight Y := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.one_apply, Finset.mul_sum]

/-- The partial trace is right linear over the first factor:
$`\operatorname{Tr}_2(Y (B \otimes_k 1)) = \operatorname{Tr}_2(Y) B`. -/
theorem partialTraceRight_mul_kronecker_one (Y : Matrix (m × n) (m × n) R) (B : Matrix m m R) :
    partialTraceRight (Y * (B ⊗ₖ (1 : Matrix n n R))) = partialTraceRight Y * B := by
  ext i j
  simp only [partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Matrix.one_apply, Finset.sum_mul]

end Semiring

/-- The partial trace of a positive semidefinite matrix is positive semidefinite: it is the sum of
the compressions of {lean}`Y` to the diagonal blocks. -/
theorem PosSemidef.partialTraceRight [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosSemidef) :
    Y.partialTraceRight.PosSemidef := by
  have hblock (k : n) : blockDiag Y k = Y.submatrix (·, k) (·, k) := by
    ext
    simp [blockDiag_apply]
  exact posSemidef_sum _ fun k _ => hblock k ▸ hY.submatrix _

/-- The partial trace over a nonempty second factor of a positive definite matrix is positive
definite. -/
theorem PosDef.partialTraceRight [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Nonempty n] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosDef) :
    Y.partialTraceRight.PosDef := by
  classical
  obtain ⟨k⟩ := ‹Nonempty n›
  have hsum : Y.partialTraceRight = ∑ k, Y.submatrix (·, k) (·, k) := by
    ext
    simp [Matrix.sum_apply]
  rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact (hY.submatrix fun _ _ h ↦ (Prod.ext_iff.1 h).1).add_posSemidef
    (posSemidef_sum _ fun _ _ ↦ hY.posSemidef.submatrix _)

section Left

omit [Fintype n]

variable [Fintype m]

section AddCommMonoid

variable [AddCommMonoid R]

/-- The *partial trace* over the first factor of a square matrix indexed by $`m \times n`: the
$`n \times n` matrix with entries $`\sum_k Y((k, i), (k, j))`, the sum of the compressions of
{lean}`Y` to the blocks $`\{k\} \times n`. -/
def partialTraceLeft (Y : Matrix (m × n) (m × n) R) : Matrix n n R :=
  ∑ k, Y.submatrix (k, ·) (k, ·)

@[simp]
theorem partialTraceLeft_apply (Y : Matrix (m × n) (m × n) R) (i j : n) :
    partialTraceLeft Y i j = ∑ k, Y (k, i) (k, j) := by
  simp [partialTraceLeft, Matrix.sum_apply]

@[simp]
theorem partialTraceLeft_zero : partialTraceLeft (0 : Matrix (m × n) (m × n) R) = 0 := by
  ext
  simp

@[simp]
theorem partialTraceLeft_add (Y Z : Matrix (m × n) (m × n) R) :
    partialTraceLeft (Y + Z) = partialTraceLeft Y + partialTraceLeft Z := by
  ext
  simp [Finset.sum_add_distrib]

@[simp]
theorem partialTraceLeft_smul {α : Type*} [DistribSMul α R] (c : α)
    (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (c • Y) = c • partialTraceLeft Y := by
  ext
  simp [Finset.smul_sum]

/-- The partial trace over the first factor preserves the trace. -/
@[simp]
theorem trace_partialTraceLeft [Fintype n] (Y : Matrix (m × n) (m × n) R) :
    trace (partialTraceLeft Y) = trace Y := by
  simp [trace, Fintype.sum_prod_type, Finset.sum_comm (γ := n)]

/-- The partial trace over the first factor commutes with conjugate transposition. -/
@[simp]
theorem partialTraceLeft_conjTranspose [StarAddMonoid R] (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft Yᴴ = (partialTraceLeft Y)ᴴ := by
  ext
  simp [star_sum]

end AddCommMonoid

section Semiring

/-- The partial trace over the first factor of a Kronecker product {lean}`A ⊗ₖ B` is
$`\operatorname{Tr} A \cdot B`. -/
@[simp]
theorem partialTraceLeft_kronecker [Semiring R] (A : Matrix m m R) (B : Matrix n n R) :
    partialTraceLeft (A ⊗ₖ B) = trace A • B := by
  ext
  simp [trace, Finset.sum_mul]

/-- The partial trace over the first factor of the identity is $`\operatorname{card} m \cdot 1`. -/
@[simp]
theorem partialTraceLeft_one [NonAssocSemiring R] [DecidableEq m] [DecidableEq n] :
    partialTraceLeft (1 : Matrix (m × n) (m × n) R) = (Fintype.card m : R) • 1 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

variable [Semiring R] [Fintype n] [DecidableEq m]

/-- The partial trace over the first factor is left linear over the second factor:
$`\operatorname{Tr}_1((1 \otimes_k A) Y) = A \operatorname{Tr}_1(Y)`. -/
theorem partialTraceLeft_one_kronecker_mul (A : Matrix n n R) (Y : Matrix (m × n) (m × n) R) :
    partialTraceLeft (((1 : Matrix m m R) ⊗ₖ A) * Y) = A * partialTraceLeft Y := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [Matrix.one_apply, Finset.mul_sum] using Finset.sum_comm (β := R)

/-- The partial trace over the first factor is right linear over the second factor:
$`\operatorname{Tr}_1(Y (1 \otimes_k B)) = \operatorname{Tr}_1(Y) B`. -/
theorem partialTraceLeft_mul_one_kronecker (Y : Matrix (m × n) (m × n) R) (B : Matrix n n R) :
    partialTraceLeft (Y * ((1 : Matrix m m R) ⊗ₖ B)) = partialTraceLeft Y * B := by
  ext i j
  simp only [partialTraceLeft_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simpa [Matrix.one_apply, Finset.sum_mul] using Finset.sum_comm (β := R)

end Semiring

/-- The partial trace over the first factor of a positive semidefinite matrix is positive
semidefinite: it is the sum of the compressions of {lean}`Y` to the blocks $`\{k\} \times n`. -/
theorem PosSemidef.partialTraceLeft [Ring R] [PartialOrder R] [StarRing R]
    [AddLeftMono R] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosSemidef) :
    Y.partialTraceLeft.PosSemidef :=
  posSemidef_sum _ fun _ _ => hY.submatrix _

/-- The partial trace over a nonempty first factor of a positive definite matrix is positive
definite. -/
theorem PosDef.partialTraceLeft [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    [Nonempty m] {Y : Matrix (m × n) (m × n) R} (hY : Y.PosDef) :
    Y.partialTraceLeft.PosDef := by
  classical
  obtain ⟨k⟩ := ‹Nonempty m›
  rw [Matrix.partialTraceLeft, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  exact (hY.submatrix fun _ _ h ↦ (Prod.ext_iff.1 h).2).add_posSemidef
    (posSemidef_sum _ fun _ _ ↦ hY.posSemidef.submatrix _)

end Left

section Assoc

variable {o : Type*} [Fintype m] [Fintype o]

omit [Fintype n] [Fintype m] in
/-- On a tripartite system, tracing out the third factor of {lean}`A ⊗ₖ Y`, regrouped from
$`m \times (n \times o)` to $`(m \times n) \times o`, traces out the second factor of {lean}`Y`. -/
theorem partialTraceRight_reindex_prodAssoc_symm_kronecker [NonUnitalNonAssocSemiring R]
    (A : Matrix m m R) (Y : Matrix (n × o) (n × o) R) :
    partialTraceRight
        (reindex (Equiv.prodAssoc m n o).symm (Equiv.prodAssoc m n o).symm (A ⊗ₖ Y)) =
      A ⊗ₖ Y.partialTraceRight := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Finset.mul_sum]

omit [Fintype n] in
/-- On a tripartite system indexed by $`(m \times n) \times o`, tracing out the third and then the
first factor gives the same reduced matrix of the middle factor as tracing out the first factor,
after regrouping to $`m \times (n \times o)`, and then the third. -/
theorem partialTraceRight_partialTraceLeft_reindex_prodAssoc [AddCommMonoid R]
    (Y : Matrix ((m × n) × o) ((m × n) × o) R) :
    partialTraceRight
        (reindex (Equiv.prodAssoc m n o) (Equiv.prodAssoc m n o) Y).partialTraceLeft =
      Y.partialTraceRight.partialTraceLeft := by
  ext j j'
  simpa using Finset.sum_comm

end Assoc

end Matrix
