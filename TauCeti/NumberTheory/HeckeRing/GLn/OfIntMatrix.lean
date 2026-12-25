/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
-- `Matrix.map_mul_intCast`: the entrywise integer cast is multiplicative on matrices.
public import Mathlib.LinearAlgebra.Matrix.Integer
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral matrices as rational invertible matrices

An integral $`n \times n` matrix of nonzero determinant is invertible over $`\mathbb{Q}`. This file
packages that observation as a total map
{forward_lean (ns := HeckeRing.GLn)}`(HeckeRing.GLn.ofIntMatrix n : Matrix (Fin n) (Fin n) ℤ → GL (Fin n) ℚ)`,
sending a matrix of nonzero determinant to its entrywise cast and a singular matrix to $`1`. The
value at singular matrices is a convention: every statement about the cast carries a
nonzero-determinant hypothesis, and consumers restrict the map to a submonoid of nonsingular
integral matrices, where it is a monoid homomorphism.

This is the form in which monoids of integral matrices, such as the monoid $`\Sigma_0(N)` of Hecke
operators on modular symbols, act on the cusps $`\mathbb{P}^1(\mathbb{Q})` and on the divisors
supported on them. On nonsingular matrices the map is inverse to
{forward_lean}`HeckeRing.GLn.intMatrix n`, which reads the integral matrix off an element of
{forward_lean}`HeckeRing.GLn.intEntries n`. The map
{name (scope := "TauCeti.LinearAlgebra.Matrix.FixedDetMatrices")}`FixedDetMatrices.toGL` does the
same for matrices of one fixed nonzero determinant; a monoid such as $`\Sigma_0(N)` mixes
determinants, which is why a single map defined on all integral matrices is needed here.

## Main definitions

* {forward_lean}`HeckeRing.GLn.ofIntMatrix n A`: the entrywise cast of $`A` when $`\det A \ne 0`,
  and $`1` otherwise.

## Main results

* {forward}`HeckeRing.GLn.coe_ofIntMatrix`, {forward}`HeckeRing.GLn.ofIntMatrix_of_det_eq_zero`: the
  two cases of the definition.
* {forward}`HeckeRing.GLn.ofIntMatrix_mul`: the map is multiplicative on nonsingular matrices.
* {forward}`HeckeRing.GLn.ofIntMatrix_diagonal_natCast`,
  {forward}`HeckeRing.GLn.ofIntMatrix_natCast_smul_one`: the diagonal matrix of a tuple of naturals
  is sent to {name}`HeckeRing.GLn.natDiagGL`, and the scalar matrix $`d \cdot 1` to the constant
  diagonal.
* {forward}`HeckeRing.GLn.ofIntMatrix_coe_SL`: on $`\operatorname{SL}_n(\mathbb{Z})` it is
  $`\operatorname{mapGL}(\mathbb{Q})`.
* {forward}`HeckeRing.GLn.ofIntMatrix_coe_SL_mul`, {forward}`HeckeRing.GLn.ofIntMatrix_mul_coe_SL`,
  {forward}`HeckeRing.GLn.ofIntMatrix_eq_mapGL_mul_iff`: multiplication by
  $`\operatorname{SL}_n(\mathbb{Z})` on either side of a nonsingular matrix is multiplication by its
  image under $`\operatorname{mapGL}(\mathbb{Q})`, and an identity
  $`\operatorname{ofIntMatrix}(n, B) = \operatorname{mapGL}(\mathbb{Q})(\sigma) \cdot \operatorname{ofIntMatrix}(n, A)`
  holds exactly when $`B = \sigma A`.
* {forward}`HeckeRing.GLn.ofIntMatrix_mem_posDetInt_iff`: the image lies in Shimura's $`\Delta`
  exactly when $`\det A \ge 0` (a singular $`A` is sent to $`1`).
* {forward}`HeckeRing.GLn.intMatrix_ofIntMatrix`, {forward}`HeckeRing.GLn.ofIntMatrix_intMatrix`: it
  is inverse to {forward_lean}`HeckeRing.GLn.intMatrix n` on nonsingular matrices.
-/

public section

open Matrix Matrix.SpecialLinearGroup

namespace HeckeRing.GLn

variable (n : ℕ)

/-- *An integral matrix as an invertible rational matrix.* For {lean}`det A ≠ 0` this is the
entrywise cast of {lean}`A` to $`\mathbb{Q}`, which is invertible there; a singular {lean}`A` is
sent to $`1`. Only the nonsingular case carries meaning; {forward}`HeckeRing.GLn.ofIntMatrix_mul`
shows that the map is multiplicative there. -/
noncomputable def ofIntMatrix (A : Matrix (Fin n) (Fin n) ℤ) : GL (Fin n) ℚ :=
  if h : A.det = 0 then 1
  else .mkOfDetNeZero (A.map (Int.cast : ℤ → ℚ)) (by rwa [← Int.cast_det, Int.cast_ne_zero])

variable {n}

/-- For {lean}`det A ≠ 0`, the matrix of {lean}`ofIntMatrix n A` is the entrywise cast of {lean}`A`.
-/
@[simp]
theorem coe_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    (ofIntMatrix n A : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ) := by
  simp [ofIntMatrix, hA, GeneralLinearGroup.mkOfDetNeZero]

/-- A singular integral matrix is sent to $`1`. -/
@[simp]
theorem ofIntMatrix_of_det_eq_zero {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det = 0) :
    ofIntMatrix n A = 1 := by
  simp [ofIntMatrix, hA]

/-- For {lean}`det A ≠ 0`, the determinant of {lean}`ofIntMatrix n A` is the determinant of
{lean}`A`. -/
theorem det_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    (ofIntMatrix n A : Matrix (Fin n) (Fin n) ℚ).det = A.det := by
  rw [coe_ofIntMatrix hA, Int.cast_det]

/-- The identity matrix is sent to $`1`. -/
@[simp]
theorem ofIntMatrix_one : ofIntMatrix n 1 = 1 := by
  ext : 1
  rw [coe_ofIntMatrix (by simp), Matrix.map_one _ Int.cast_zero Int.cast_one, Units.val_one]

/-- *Multiplicativity on nonsingular matrices.* -/
theorem ofIntMatrix_mul {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ofIntMatrix n (A * B) = ofIntMatrix n A * ofIntMatrix n B := by
  ext : 1
  rw [coe_ofIntMatrix (by simpa [det_mul] using mul_ne_zero hA hB), Units.val_mul,
    coe_ofIntMatrix hA, coe_ofIntMatrix hB, Matrix.map_mul_intCast]

/-- The integral diagonal matrix with entries $`a(i)` is sent to {lean}`natDiagGL n a`. No
positivity is needed: when some $`a(i)` vanishes, both sides are $`1`. -/
@[simp]
theorem ofIntMatrix_diagonal_natCast (a : Fin n → ℕ) :
    ofIntMatrix n (diagonal fun i ↦ (a i : ℤ)) = natDiagGL n a := by
  by_cases ha : ∀ i, 0 < a i
  · ext : 1
    rw [coe_ofIntMatrix (by simp [Finset.prod_ne_zero_iff, fun i ↦ (ha i).ne']),
      natDiagGL_coe_eq_map_intCast n a ha]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    rw [natDiagGL_of_not_pos n ha, ofIntMatrix_of_det_eq_zero]
    simpa [Finset.prod_eq_zero_iff] using ⟨i, by omega⟩

/-- The scalar matrix $`d \cdot 1` is sent to the constant diagonal {lean}`natDiagGL n (fun _ ↦ d)`,
for every {lean}`d`. -/
theorem ofIntMatrix_natCast_smul_one (d : ℕ) :
    ofIntMatrix n ((d : ℤ) • 1) = natDiagGL n fun _ ↦ d := by
  rw [smul_one_eq_diagonal, ofIntMatrix_diagonal_natCast]

/-- {lean}`ofIntMatrix n` is injective on nonsingular matrices. -/
theorem ofIntMatrix_injOn :
    Set.InjOn (ofIntMatrix n) {A : Matrix (Fin n) (Fin n) ℤ | A.det ≠ 0} := fun A hA B hB h ↦
  Matrix.map_injective Int.cast_injective <| by
    simpa only [coe_ofIntMatrix hA, coe_ofIntMatrix hB] using congrArg Units.val h

/-- On $`\operatorname{SL}_n(\mathbb{Z})` the map is the inclusion
$`\operatorname{mapGL}(\mathbb{Q})`. -/
@[simp]
theorem ofIntMatrix_coe_SL (σ : SpecialLinearGroup (Fin n) ℤ) :
    ofIntMatrix n (σ : Matrix (Fin n) (Fin n) ℤ) = mapGL ℚ σ := by
  ext : 1
  rw [coe_ofIntMatrix (by simp)]
  simp [mapGL_coe_matrix, algebraMap_int_eq]

/-- Left multiplication of a nonsingular matrix by $`\sigma \in \operatorname{SL}_n(\mathbb{Z})` is
left multiplication by {lean}`mapGL ℚ σ`. -/
theorem ofIntMatrix_coe_SL_mul (σ : SpecialLinearGroup (Fin n) ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    ofIntMatrix n (σ * A) = mapGL ℚ σ * ofIntMatrix n A := by
  rw [ofIntMatrix_mul σ.det_ne_zero hA, ofIntMatrix_coe_SL]

/-- Right multiplication of a nonsingular matrix by $`\sigma \in \operatorname{SL}_n(\mathbb{Z})` is
right multiplication by {lean}`mapGL ℚ σ`. -/
theorem ofIntMatrix_mul_coe_SL (σ : SpecialLinearGroup (Fin n) ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    ofIntMatrix n (A * σ) = ofIntMatrix n A * mapGL ℚ σ := by
  rw [ofIntMatrix_mul hA σ.det_ne_zero, ofIntMatrix_coe_SL]

/-- On nonsingular matrices, {lean}`ofIntMatrix n` reads left multiplication by
$`\operatorname{SL}_n(\mathbb{Z})` faithfully: {lean}`ofIntMatrix n B = mapGL ℚ σ * ofIntMatrix n A`
exactly when $`B = \sigma A`. -/
theorem ofIntMatrix_eq_mapGL_mul_iff (σ : SpecialLinearGroup (Fin n) ℤ)
    {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ofIntMatrix n B = mapGL ℚ σ * ofIntMatrix n A ↔ B = σ * A := by
  rw [← ofIntMatrix_coe_SL_mul σ hA]
  exact ofIntMatrix_injOn.eq_iff hB (by simpa [det_mul] using hA)

/-- Every value of {lean}`ofIntMatrix n` has integer entries, including the value $`1` at singular
matrices. -/
theorem ofIntMatrix_mem_intEntries (A : Matrix (Fin n) (Fin n) ℤ) :
    ofIntMatrix n A ∈ intEntries n := by
  by_cases hA : A.det = 0
  · rw [ofIntMatrix_of_det_eq_zero hA]
    exact (intEntries n).one_mem
  · exact (mem_intEntries n).mpr ((hasIntEntries_iff n).mpr ⟨A, coe_ofIntMatrix hA⟩)

/-- {lean}`ofIntMatrix n A` lies in Shimura's $`\Delta = \operatorname{posDetInt}(n)` exactly when
{lean}`det A ≥ 0`: for {lean}`det A > 0` it is the cast of {lean}`A`, and a singular {lean}`A` is
sent to $`1`. -/
theorem ofIntMatrix_mem_posDetInt_iff {A : Matrix (Fin n) (Fin n) ℤ} :
    ofIntMatrix n A ∈ posDetInt n ↔ 0 ≤ A.det := by
  rcases eq_or_ne A.det 0 with hA | hA
  · simp [hA]
  · rw [mem_posDetInt_iff, det_ofIntMatrix hA, Int.cast_pos, hA.symm.le_iff_lt]
    exact and_iff_right ((mem_intEntries n).mp (ofIntMatrix_mem_intEntries A))

/-- *{name}`intMatrix` undoes {name}`ofIntMatrix` on nonsingular matrices.* -/
theorem intMatrix_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    intMatrix n ⟨ofIntMatrix n A, ofIntMatrix_mem_intEntries A⟩ = A :=
  (intMatrix_eq_iff n).mpr (coe_ofIntMatrix hA)

/-- *{name}`ofIntMatrix` undoes {name}`intMatrix`.* -/
@[simp]
theorem ofIntMatrix_intMatrix (g : intEntries n) : ofIntMatrix n (intMatrix n g) = g := by
  -- the determinant of `intMatrix n g` casts to that of the invertible matrix `g`
  have hdet := (GeneralLinearGroup.det (g : GL (Fin n) ℚ)).ne_zero
  rw [GeneralLinearGroup.val_det_apply, ← map_intMatrix, ← Int.cast_det, Int.cast_ne_zero] at hdet
  ext : 1
  rw [coe_ofIntMatrix hdet, map_intMatrix]

end HeckeRing.GLn
