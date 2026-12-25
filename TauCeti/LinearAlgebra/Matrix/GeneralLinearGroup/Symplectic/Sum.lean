/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify
import scripts.DocRoles

set_option doc.verso true

/-!
# Direct sums of symplectic matrices

The standard symplectic form {name}`Matrix.J` on coordinates indexed by $`l \oplus l` pairs the
coordinate {name}`Sum.inl` $`i` with {name}`Sum.inr` $`i`. For two index types $`n` and $`m`, the
coordinates $`(n \oplus m) \oplus (n \oplus m)` of $`R^{2(n + m)}` regroup, by
{name}`Equiv.sumSumSumComm`, into the coordinates $`(n \oplus n) \oplus (m \oplus m)` of
$`R^{2n} \times R^{2m}`, and through this regrouping $`J (n \oplus m)` is the block-diagonal matrix
with blocks {forward_lean (ns := Matrix.PosSemidef)}`J n` and
{forward_lean (ns := Matrix.PosSemidef)}`J m` ({forward}`Matrix.symplecticSum_J`).

The *symplectic direct sum* {forward_lean}`Matrix.symplecticSum A B` of a matrix $`A` indexed by
$`n \oplus n` and
a matrix $`B` indexed by $`m \oplus m` is the block-diagonal matrix with blocks $`A` and $`B`, read
in the coordinates $`(n \oplus m) \oplus (n \oplus m)`. It is multiplicative and compatible with
transposes, so it carries symplectic matrices to symplectic matrices, orthogonal or unitary matrices
to unitary matrices and positive semidefinite matrices to positive semidefinite matrices. It induces
the group morphism {forward}`TauCeti.GLSymplectic.sum`, a monoid homomorphism from
$`\operatorname{Sp}(2n, R) \times \operatorname{Sp}(2m, R)` to $`\operatorname{Sp}(2(n + m), R)`.
Realifying a block-diagonal complex matrix gives the symplectic direct sum of the realifications
({forward}`Matrix.realify_fromBlocks_zero`), which identifies the direct sum on the realified
unitary groups with the block sum $`U(n) \times U(m) \to U(n + m)`.

This is the operation in the direct-sum axiom of the Maslov index of loops of symplectic
matrices.

## Main definitions

* {forward}`Matrix.symplecticSum`: the direct sum of matrices indexed by $`n \oplus n` and by
  $`m \oplus m`.
* {forward}`TauCeti.GLSymplectic.sum`: the direct sum (a monoid homomorphism) from
  $`\operatorname{Sp}(2n, R) \times \operatorname{Sp}(2m, R)` to $`\operatorname{Sp}(2(n + m), R)`.

## Main results

* {forward}`Matrix.symplecticSum_J`: the standard symplectic form is the direct sum of standard
  forms.
* {forward}`Matrix.symplecticSum_mem_symplecticGroup`,
  {forward}`Matrix.symplecticSum_mem_unitaryGroup` and {forward}`Matrix.PosSemidef.symplecticSum`:
  the direct sum preserves symplectic, unitary and positive semidefinite matrices.
* {forward}`Matrix.realify_fromBlocks_zero`: realification turns block-diagonal complex matrices
  into symplectic direct sums.
* {forward}`Matrix.det_symplecticSum` and {forward}`Matrix.symplecticSum_map`: the determinant of a
  direct sum is the product of the determinants, and entrywise maps fixing $`0` commute with direct
  sums.

## References

* Dusa McDuff and Dietmar Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  Graduate Texts in Mathematics 27, Oxford University Press, 2017, Section 2.2 (the direct sum of
  symplectic matrices in Theorem 2.2.12).
-/

public section

namespace Matrix

variable {n m R : Type*}

/-- The *symplectic direct sum* of a matrix {lean}`A` on the coordinates $`n \oplus n` and a matrix
{lean}`B` on the coordinates $`m \oplus m`: the block-diagonal matrix with blocks {lean}`A` and
{lean}`B`, read in the coordinates $`(n \oplus m) \oplus (n \oplus m)` through
{name}`Equiv.sumSumSumComm`, which pairs {name}`Sum.inl` $`i` with {name}`Sum.inr` $`i` in both
summands. -/
def symplecticSum [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    Matrix ((n ⊕ m) ⊕ (n ⊕ m)) ((n ⊕ m) ⊕ (n ⊕ m)) R :=
  (fromBlocks A 0 0 B).submatrix (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m)

/-- The symplectic direct sum is the regrouped block-diagonal matrix. -/
theorem symplecticSum_def [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum A B =
      (fromBlocks A 0 0 B).submatrix (Equiv.sumSumSumComm n m n m) (Equiv.sumSumSumComm n m n m) :=
  (rfl)

/-- The symplectic direct sum is multiplicative. -/
@[simp]
theorem symplecticSum_mul [Fintype n] [Fintype m] [NonUnitalNonAssocSemiring R]
    (A A' : Matrix (n ⊕ n) (n ⊕ n) R) (B B' : Matrix (m ⊕ m) (m ⊕ m) R) :
    symplecticSum (A * A') (B * B') = symplecticSum A B * symplecticSum A' B' := by
  rw [symplecticSum, symplecticSum, symplecticSum, submatrix_mul_equiv, fromBlocks_multiply]
  simp

/-- The direct sum of identity matrices is the identity. -/
@[simp]
theorem symplecticSum_one [DecidableEq n] [DecidableEq m] [Zero R] [One R] :
    symplecticSum (1 : Matrix (n ⊕ n) (n ⊕ n) R) (1 : Matrix (m ⊕ m) (m ⊕ m) R) = 1 := by
  rw [symplecticSum, fromBlocks_one, submatrix_one_equiv]

/-- The transpose of a direct sum is the direct sum of the transposes. -/
@[simp]
theorem symplecticSum_transpose [Zero R] (A : Matrix (n ⊕ n) (n ⊕ n) R)
    (B : Matrix (m ⊕ m) (m ⊕ m) R) : (symplecticSum A B)ᵀ = symplecticSum Aᵀ Bᵀ := by
  simp only [symplecticSum, transpose_submatrix, fromBlocks_transpose, transpose_zero]

/-- The conjugate transpose of a direct sum is the direct sum of the conjugate transposes. -/
@[simp]
theorem symplecticSum_conjTranspose [AddMonoid R] [StarAddMonoid R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B)ᴴ = symplecticSum Aᴴ Bᴴ := by
  simp only [symplecticSum, conjTranspose_submatrix, fromBlocks_conjTranspose, conjTranspose_zero]

/-- Applying an entrywise map that fixes $`0` to a direct sum gives the direct sum of the mapped
matrices. -/
theorem symplecticSum_map {S : Type*} [Zero R] [Zero S] (f : R → S) (hf : f 0 = 0)
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).map f = symplecticSum (A.map f) (B.map f) := by
  rw [symplecticSum, symplecticSum, ← submatrix_map, fromBlocks_map, Matrix.map_zero f hf,
    Matrix.map_zero f hf]

/-- The determinant of a direct sum is the product of the determinants. -/
@[simp]
theorem det_symplecticSum [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]
    (A : Matrix (n ⊕ n) (n ⊕ n) R) (B : Matrix (m ⊕ m) (m ⊕ m) R) :
    (symplecticSum A B).det = A.det * B.det := by
  rw [symplecticSum, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

/-- The standard symplectic form on $`R^{2(n + m)}` is the direct sum of the standard symplectic
forms on $`R^{2n}` and $`R^{2m}`. -/
theorem symplecticSum_J [DecidableEq n] [DecidableEq m] [CommRing R] :
    symplecticSum (J n R) (J m R) = J (n ⊕ m) R := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum, J, Equiv.sumSumSumComm, ← fromBlocks_one]

/-- The direct sum of two symplectic matrices is symplectic. -/
theorem symplecticSum_mem_symplecticGroup [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing R] {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R}
    (hA : A ∈ symplecticGroup n R) (hB : B ∈ symplecticGroup m R) :
    symplecticSum A B ∈ symplecticGroup (n ⊕ m) R := by
  rw [SymplecticGroup.mem_iff] at hA hB ⊢
  rw [← symplecticSum_J, symplecticSum_transpose, ← symplecticSum_mul, ← symplecticSum_mul, hA,
    hB]

/-- The direct sum of two unitary matrices is unitary. -/
theorem symplecticSum_mem_unitaryGroup [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    [CommRing R] [StarRing R] {A : Matrix (n ⊕ n) (n ⊕ n) R} {B : Matrix (m ⊕ m) (m ⊕ m) R}
    (hA : A ∈ unitaryGroup (n ⊕ n) R) (hB : B ∈ unitaryGroup (m ⊕ m) R) :
    symplecticSum A B ∈ unitaryGroup ((n ⊕ m) ⊕ (n ⊕ m)) R := by
  rw [mem_unitaryGroup_iff] at hA hB ⊢
  rw [star_eq_conjTranspose, symplecticSum_conjTranspose, ← symplecticSum_mul,
    ← star_eq_conjTranspose, ← star_eq_conjTranspose, hA, hB, symplecticSum_one]

/-- The direct sum of two positive semidefinite matrices is positive semidefinite. -/
theorem PosSemidef.symplecticSum [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A : Matrix (n ⊕ n) (n ⊕ n) R}
    {B : Matrix (m ⊕ m) (m ⊕ m) R} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.symplecticSum A B).PosSemidef := by
  rw [Matrix.symplecticSum, posSemidef_submatrix_equiv]
  refine ⟨hA.1.fromBlocks (by simp) hB.1, fun x ↦ ?_⟩
  obtain ⟨a, b, rfl⟩ : ∃ (a : (n ⊕ n) →₀ R) (b : (m ⊕ m) →₀ R), x = Finsupp.sumElim a b :=
    ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain x).symm⟩
  simpa [Finsupp.sum_sumElim, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Function.comp_def] using add_nonneg (hA.2 a) (hB.2 b)

/-- Realification turns a block-diagonal complex matrix into the symplectic direct sum of the
realifications of its blocks. -/
theorem realify_fromBlocks_zero {𝕜 : Type*} [RCLike 𝕜] (U : Matrix n n 𝕜) (V : Matrix m m 𝕜) :
    (fromBlocks U 0 0 V).realify = symplecticSum U.realify V.realify := by
  ext i j
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [symplecticSum, Equiv.sumSumSumComm]

end Matrix

namespace TauCeti.GLSymplectic

open Matrix

variable {n m R : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [CommRing R]

/-- The direct sum (a monoid homomorphism) from
$`\operatorname{Sp}(2n, R) \times \operatorname{Sp}(2m, R)` to $`\operatorname{Sp}(2(n + m), R)` of
symplectic matrices, by {name}`Matrix.symplecticSum`. -/
def sum : GLSymplectic n R × GLSymplectic m R →* GLSymplectic (n ⊕ m) R where
  toFun p :=
    ⟨⟨symplecticSum (p.1 : GL (n ⊕ n) R) (p.2 : GL (m ⊕ m) R),
      symplecticSum ((p.1 : GL (n ⊕ n) R)⁻¹ : GL (n ⊕ n) R) ((p.2 : GL (m ⊕ m) R)⁻¹ : GL _ R),
      by rw [← symplecticSum_mul, Units.mul_inv, Units.mul_inv, symplecticSum_one],
      by rw [← symplecticSum_mul, Units.inv_mul, Units.inv_mul, symplecticSum_one]⟩,
      mem_iff_mem_symplecticGroup.2 (symplecticSum_mem_symplecticGroup
        (mem_iff_mem_symplecticGroup.1 p.1.property) (mem_iff_mem_symplecticGroup.1 p.2.property))⟩
  map_one' := Subtype.ext (Units.ext (by simp))
  map_mul' p q := Subtype.ext (Units.ext (by simp))

/-- The direct sum of symplectic matrices is their symplectic direct sum as matrices. -/
@[simp]
theorem coe_sum (A : GLSymplectic n R) (B : GLSymplectic m R) :
    ((sum (A, B) : GL ((n ⊕ m) ⊕ (n ⊕ m)) R) : Matrix ((n ⊕ m) ⊕ (n ⊕ m)) _ R) =
      symplecticSum (A : GL (n ⊕ n) R) (B : GL (m ⊕ m) R) :=
  (rfl)

end TauCeti.GLSymplectic
