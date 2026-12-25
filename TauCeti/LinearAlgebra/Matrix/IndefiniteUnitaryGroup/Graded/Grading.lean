/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Basic
public import TauCeti.Algebra.Group.Subgroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import scripts.DocRoles

set_option doc.verso true

/-!
# Gradings of a Gram matrix

Let $`J` be a square matrix on an index set $`\iota` over a ring $`R`, $`X` a type, $`m` a natural
number, and $`N`, $`c` elements of $`R` (in applications, units fixed by an involution; that is
assumed only where it is used). A *grading* of $`J` by $`(X, m, N, c)` is an identification of
$`\iota` with {forward_lean}`X ⊕ Fin m`, the basis $`X` and the _string_ $`e_0, \ldots, e_{m-1}`,
under which $`J` is the graded Gram matrix {name}`TauCeti.gradedGram` of $`(X, m, N)`: the identity
on $`X`, $`X` orthogonal to the string, and $`e_a` paired with $`e_{m-1-a}` to $`1`, except that the
middle vector of a string of odd length has norm $`-N`. The string length is called $`m`, since
gradings are used for hermitian spaces with an adelic frame of signs $`s`. A grading of such a space
$`V` is a grading of its Gram matrix $`\operatorname{gram}(V)`, and a grading over a number field
passes to its completions and adeles by {forward}`Matrix.Grading.map`.

The *grade* of $`i \in \iota` is that of its image, $`0` on $`X` and $`m - 1 - 2a` on $`e_a`, and
$`J` pairs only opposite grades. The *shift* $`\mathfrak{e}` is {name}`TauCeti.gradedShift` of
$`(X, m, N, c)` read along the identification. It raises the grade by at least $`-2`, and on
{forward_lean}`X ⊕ Fin m` the string powers are its orbit
({name}`TauCeti.gradedShift_mulVec_stringPower`). Over a commutative star ring, with finite index
sets, a self-adjoint unit $`N` and a self-adjoint $`c`, the shift of the longer string is
$`T^\dagger T` for the string map $`T` ({name}`TauCeti.formAdjoint_stringMap_mul_stringMap`). The
string spans the complement $`X^\perp`: the rows of $`J` at $`X` are those of the identity, the
vectors with zero coordinates on $`X` are the images of the string inclusion, and the rows of $`J`
on the string are those of {forward_lean}`TauCeti.gradedStringGram m N`.

## Main definitions

* {forward}`Matrix.Grading` of $`(J, X, m, N, c)`: the gradings of $`J` by $`(X, m, N, c)`.
* {forward}`Matrix.Grading.grade`, {forward}`Matrix.Grading.shift`: the grade of an index and the
  shift.
* {forward}`Matrix.Grading.stringIncl`: the matrix of the string inclusion, with columns the $`e_a`.
* {forward}`Matrix.Grading.map`: the image of a grading under a ring homomorphism.
* {forward}`Matrix.Grading.unitaryGroupEquiv`: $`U(J)` read in the coordinates of the grading, as
  the unitary group of the graded Gram matrix.
* {forward}`TauCeti.splitGramGrading`: the canonical grading of
  $`\operatorname{splitGram}(\varrho, \operatorname{middleGram}(N))` by $`(X, 2\varrho + 1, N, 0)`
  along {forward_lean (ns := TauCeti)}`(gradedSplitEquiv X ϱ).symm`.

## Main results

* {forward}`Matrix.Grading.gram_apply_eq_zero_of_grade_add_ne_zero`,
  {forward}`Matrix.Grading.inv_gram_apply_eq_zero_of_grade_add_ne_zero`: $`J` and $`J^{-1}` pair
  only opposite grades.
* {forward}`Matrix.Grading.raisesDegree_shift`: the shift raises the grade by at least $`-2`.
* {forward}`Matrix.Grading.gram_mul_apply_symm_inl`: the rows of $`J` at $`X` are those of the
  identity.
* {forward}`Matrix.Grading.transpose_stringIncl_mul`: multiplying by the transpose of the string
  inclusion takes the rows on the string.
* {forward}`Matrix.Grading.transpose_stringIncl_mul_gram`,
  {forward}`Matrix.Grading.transpose_stringIncl_mul_gram_mul_stringIncl`: the rows of $`J` on the
  string, and the Gram matrix {forward_lean}`TauCeti.gradedStringGram m N` of the string.
* {forward}`Matrix.Grading.transpose_stringIncl_mul_stringIncl`,
  {forward}`Matrix.Grading.exists_stringIncl_mulVec_eq_iff`: the transpose of the string inclusion
  is a left inverse, and the vectors with zero coordinates on $`X` are its images.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/Weil/Periods/Grading.lean][Grading], declarations the source's grading structure, its
grade function, its lemma on the grade of a basis vector, its lemma on the grade of a string vector,
its shift. Here a grading is one of a matrix rather than of a hermitian space, the identification
runs from $`\iota` to {forward_lean}`X ⊕ Fin m`, and $`N` and $`c` are parameters.

[Grading]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/Grading.lean
-/

public section

open TauCeti

namespace Matrix

variable {R : Type*} {ι : Type*}

/-- A *grading* of a square matrix {name}`J` by $`(X, m, N, c)`: an identification of its index set
with {lean}`X ⊕ Fin m`, the basis {lean}`X` and the string $`e_0, \ldots, e_{m-1}`, under which
{name}`J` is the graded Gram matrix {lean}`gradedGram X m N`. The constant {lean}`c` enters the
shift and the string maps; the conditions that {lean}`N` and {lean}`c` be units fixed by an
involution are hypotheses of the results that need them. -/
@[ext]
structure Grading [Zero R] [One R] [Neg R] (J : Matrix ι ι R) (X : Type*) [DecidableEq X] (m : ℕ)
    (N c : R) where
  /-- The identification of the index set with {lean}`X` and the string. -/
  indexEquiv : ι ≃ X ⊕ Fin m
  /-- Under the identification, {name}`J` is the graded Gram matrix. -/
  gram_eq : J = (gradedGram X m N).submatrix indexEquiv indexEquiv

namespace Grading

variable {X : Type*} [DecidableEq X] {m : ℕ}

section Basic

variable [Zero R] [One R] [Neg R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-! ### The Gram matrix and the grade -/

/-- The entries of {name}`J` are those of the graded Gram matrix at the images of the indices. -/
theorem gram_apply (i j : ι) : J i j = gradedGram X m N (Y.indexEquiv i) (Y.indexEquiv j) :=
  congrFun (congrFun Y.gram_eq i) j

/-- Read along the identification, {name}`J` is the graded Gram matrix. -/
@[simp] theorem submatrix_gram :
    J.submatrix Y.indexEquiv.symm Y.indexEquiv.symm = gradedGram X m N := by
  ext a b
  simp [Y.gram_apply]

include Y in
/-- If {name}`J` is hermitian, so is the graded Gram matrix. -/
theorem isHermitian_gradedGram [Star R] (hJ : J.IsHermitian) : (gradedGram X m N).IsHermitian :=
  Y.submatrix_gram ▸ hJ.submatrix _

/-- The *grade* of an index: $`0` on {lean}`X` and $`m - 1 - 2a` on the string vector $`e_a`. -/
def grade : ι → ℤ :=
  gradedGrade X m ∘ Y.indexEquiv

/-- The grade is the grade of {lean}`X ⊕ Fin m` read along the identification. -/
theorem grade_def : Y.grade = gradedGrade X m ∘ Y.indexEquiv := (rfl)

/-- The vectors of {lean}`X` have grade $`0`. -/
@[simp] theorem grade_symm_inl (x : X) : Y.grade (Y.indexEquiv.symm (.inl x)) = 0 := by
  simp [grade_def]

/-- The string vector $`e_a` has grade $`m - 1 - 2a`. -/
@[simp] theorem grade_symm_inr (a : Fin m) :
    Y.grade (Y.indexEquiv.symm (.inr a)) = m - 1 - 2 * a := by
  simp [grade_def]

/-- *{name}`J` pairs only opposite grades.* -/
theorem gram_apply_eq_zero_of_grade_add_ne_zero {i j : ι} (h : Y.grade i + Y.grade j ≠ 0) :
    J i j = 0 := by
  rw [Y.gram_apply]
  exact gradedGram_apply_eq_zero_of_add_ne_zero N h

/-! ### The string and the complement of $`X` -/

/-- The matrix of the *string inclusion* {lean}`Fin m → ι`: its column $`a` is the basis vector
$`e_a`. -/
def stringIncl : Matrix ι (Fin m) R :=
  (1 : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R).submatrix Y.indexEquiv Sum.inr

/-- The entry of the string inclusion at $`(i, a)` is $`1` if {lean}`i` is $`e_a`, and $`0`
otherwise. -/
@[simp] theorem stringIncl_apply (i : ι) (a : Fin m) :
    Y.stringIncl i a = if Y.indexEquiv i = .inr a then 1 else 0 := by
  rw [stringIncl, submatrix_apply, Matrix.one_apply]

end Basic

section Inverse

variable [CommRing R] [Fintype ι] [DecidableEq ι] {J : Matrix ι ι R} {N c : R}
  (Y : J.Grading X m N c)

/-- *$`J^{-1}` pairs only opposite grades.* -/
theorem inv_gram_apply_eq_zero_of_grade_add_ne_zero {i j : ι}
    (h : Y.grade i + Y.grade j ≠ 0) : J⁻¹ i j = 0 := by
  -- `X` is finite, as it embeds in `ι`
  let : Fintype X := @Fintype.sumLeft X (Fin m) (Fintype.ofEquiv ι Y.indexEquiv)
  rw [Y.gram_eq, inv_submatrix_equiv]
  exact inv_gradedGram_apply_eq_zero_of_add_ne_zero (by simpa [grade_def] using h)

end Inverse

/-! ### The shift -/

section Shift

variable [Ring R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- The *shift* $`\mathfrak{e}` of the grading: {lean}`gradedShift X m N c` read along the
identification. It maps $`e_a` to a multiple of $`e_{a+1}` and kills {lean}`X` and $`e_{m-1}`. -/
def shift : Matrix ι ι R :=
  (gradedShift X m N c).submatrix Y.indexEquiv Y.indexEquiv

/-- The shift is {lean}`gradedShift X m N c` transported along the identification. -/
theorem shift_def : Y.shift = (gradedShift X m N c).submatrix Y.indexEquiv Y.indexEquiv := (rfl)

/-- Read along the identification, the shift is {lean}`gradedShift X m N c`. -/
@[simp] theorem submatrix_shift :
    Y.shift.submatrix Y.indexEquiv.symm Y.indexEquiv.symm = gradedShift X m N c := by
  rw [shift_def, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- *The shift raises the grade by at least $`-2`*: it maps $`e_a` to a multiple of $`e_{a+1}`. -/
theorem raisesDegree_shift : RaisesDegree Y.grade (-2) Y.shift :=
  (raisesDegree_gradedShift N c).submatrix Y.indexEquiv

end Shift

section NonAssocRing

variable [NonAssocRing R] {J : Matrix ι ι R} {N c : R} (Y : J.Grading X m N c)

/-- The string inclusion places a vector on the string, with zero coordinates on {lean}`X`. -/
theorem stringIncl_mulVec (t : Fin m → R) :
    Y.stringIncl *ᵥ t = fun i ↦ Sum.elim (0 : X → R) t (Y.indexEquiv i) := by
  ext i
  rcases h : Y.indexEquiv i with x | a <;> simp [mulVec, dotProduct, h]

/-- *The vectors with zero coordinates on {lean}`X` are the images of the string inclusion.* -/
theorem exists_stringIncl_mulVec_eq_iff (v : ι → R) :
    (∃ t, Y.stringIncl *ᵥ t = v) ↔ ∀ x, v (Y.indexEquiv.symm (.inl x)) = 0 := by
  simp only [stringIncl_mulVec]
  refine ⟨?_, fun h ↦ ⟨fun a ↦ v (Y.indexEquiv.symm (.inr a)), funext fun i ↦ ?_⟩⟩
  · rintro ⟨t, rfl⟩ x
    simp
  · rcases hi : Y.indexEquiv i with x | a <;>
      obtain rfl := Y.indexEquiv.symm_apply_eq.2 hi.symm
    · simp [h]
    · simp

section Fintype

variable [Fintype ι]

/-- Multiplying by the transpose of the string inclusion takes the rows on the string. -/
theorem transpose_stringIncl_mul {n : Type*} (M : Matrix ι n R) :
    Y.stringInclᵀ * M = M.submatrix (Y.indexEquiv.symm ∘ Sum.inr) id := by
  have := Finite.of_equiv ι Y.indexEquiv
  rw [stringIncl, transpose_submatrix, transpose_one, one_submatrix_mul]

/-- *The transpose of the string inclusion is a left inverse*: it reads the string
coordinates. -/
@[simp] theorem transpose_stringIncl_mul_stringIncl : Y.stringInclᵀ * Y.stringIncl = 1 := by
  rw [transpose_stringIncl_mul]
  ext a b
  simp [Matrix.one_apply]

/-- *The rows of {name}`J` at {lean}`X` are those of the identity*: the pairing of $`x \in X` with a
vector is its coordinate at {lean}`x`. -/
theorem gram_mul_apply_symm_inl {n : Type*} (M : Matrix ι n R) (x : X) (k : n) :
    (J * M) (Y.indexEquiv.symm (.inl x)) k = M (Y.indexEquiv.symm (.inl x)) k := by
  let : Fintype X := @Fintype.sumLeft X (Fin m) (Fintype.ofEquiv ι Y.indexEquiv)
  have h := congrFun (congrFun (submatrix_mul_equiv (gradedGram X m N)
    (M.submatrix Y.indexEquiv.symm id) Y.indexEquiv Y.indexEquiv id) (Y.indexEquiv.symm (.inl x))) k
  rw [← Y.gram_eq] at h
  simpa [gradedGram_mul_apply_inl] using h

/-- *The rows of {name}`J` on the string* are those of the string block
{lean}`gradedStringGram m N`. -/
theorem transpose_stringIncl_mul_gram :
    Y.stringInclᵀ * J = gradedStringGram m N * Y.stringInclᵀ := by
  rw [transpose_stringIncl_mul]
  ext a j
  rcases h : Y.indexEquiv j with x | b <;> simp [Matrix.mul_apply, Y.gram_apply, h]

/-- *The Gram matrix of the string* is the string block {lean}`gradedStringGram m N`. -/
theorem transpose_stringIncl_mul_gram_mul_stringIncl :
    Y.stringInclᵀ * J * Y.stringIncl = gradedStringGram m N := by
  have := Finite.of_equiv ι Y.indexEquiv
  rw [transpose_stringIncl_mul, stringIncl, mul_submatrix_one, submatrix_submatrix]
  ext a b
  simp [Y.gram_apply]

end Fintype

/-! ### Change of rings -/

variable {S : Type*} [NonAssocRing S] (f : R →+* S)

/-- The image of a grading of {name}`J` under a ring homomorphism {lean}`f`: a grading of
{lean}`J.map f` by {lean}`(X, m, f N, f c)`, with the same identification. -/
def map : (J.map f).Grading X m (f N) (f c) where
  indexEquiv := Y.indexEquiv
  gram_eq := by rw [← TauCeti.gradedGram_map, submatrix_map, ← Y.gram_eq]

/-- The image of a grading has the same identification. -/
@[simp] theorem map_indexEquiv : (Y.map f).indexEquiv = Y.indexEquiv := (rfl)

/-- The image of a grading has the same grades. -/
@[simp] theorem grade_map : (Y.map f).grade = Y.grade := (rfl)

/-- The string inclusion of the image of a grading is the image of the string inclusion. -/
@[simp] theorem stringIncl_map : (Y.map f).stringIncl = Y.stringIncl.map f := by
  ext i a
  simp [apply_ite f]

end NonAssocRing

/-- The shift of the image of a grading is the image of the shift. -/
@[simp] theorem shift_map [Ring R] {S : Type*} [Ring S] {J : Matrix ι ι R} {N c : R}
    (Y : J.Grading X m N c) (f : R →+* S) : (Y.map f).shift = Y.shift.map f := by
  rw [shift_def, shift_def, map_indexEquiv, ← submatrix_map, gradedShift_map]

/-! ### The unitary group in the coordinates of a grading -/

section Unitary

variable [Ring R] [StarRing R] [Fintype ι] [DecidableEq ι] [Fintype X] {J : Matrix ι ι R}
  {N c : R} (Y : J.Grading X m N c)

/-- The *unitary group in graded coordinates*: reindexing along the identification of a grading
{lean}`Y` of {name}`J` is an isomorphism from $`U(J)` onto the unitary group of the graded Gram
matrix. -/
def unitaryGroupEquiv : unitaryGroupOf J ≃* unitaryGroupOf (gradedGram X m N) :=
  TauCeti.Subgroup.congrOfMapEq (Y.indexEquiv.reindexGL R) <| by
    rw [Equiv.map_reindexGL_unitaryGroupOf, reindex_apply, Y.submatrix_gram]

/-- In graded coordinates the matrix of {lean}`g` is reindexed along the identification. -/
@[simp] theorem coe_unitaryGroupEquiv (g : unitaryGroupOf J) :
    ((Y.unitaryGroupEquiv g : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R) =
      ((g : GL ι R) : Matrix ι ι R).submatrix Y.indexEquiv.symm Y.indexEquiv.symm := by
  rw [unitaryGroupEquiv, TauCeti.Subgroup.coe_congrOfMapEq_apply, Equiv.coe_reindexGL]

/-- Back from graded coordinates, the matrix of {lean}`h` is reindexed along the identification. -/
@[simp] theorem coe_unitaryGroupEquiv_symm (h : unitaryGroupOf (gradedGram X m N)) :
    ((Y.unitaryGroupEquiv.symm h : GL ι R) : Matrix ι ι R) =
      ((h : GL (X ⊕ Fin m) R) : Matrix (X ⊕ Fin m) (X ⊕ Fin m) R).submatrix Y.indexEquiv
        Y.indexEquiv := by
  rw [unitaryGroupEquiv, TauCeti.Subgroup.coe_congrOfMapEq_symm_apply, Equiv.reindexGL_symm,
    Equiv.coe_reindexGL, Equiv.symm_symm]

end Unitary

end Grading

end Matrix

namespace TauCeti

/-- For an odd string length $`2 \cdot \varrho + 1`, the split Gram matrix
{lean}`splitGram ϱ (middleGram (κ := X) N)` carries a canonical grading by
$`(X, 2 \cdot \varrho + 1, N, 0)` along {lean}`(gradedSplitEquiv X ϱ).symm`. -/
def splitGramGrading {R : Type*} [Zero R] [One R] [Neg R] (X : Type*) [DecidableEq X] (ϱ : ℕ)
    (N : R) :
    (splitGram ϱ (middleGram (κ := X) N)).Grading X (2 * ϱ + 1) N 0 where
  indexEquiv := (gradedSplitEquiv X ϱ).symm
  gram_eq := by
    rw [← reindex_gradedGram (R := R) (X := X) ϱ N, Matrix.reindex_apply]

/-- The index identification of {name}`splitGramGrading` is {lean}`(gradedSplitEquiv X ϱ).symm`. -/
@[simp] theorem splitGramGrading_indexEquiv {R : Type*} [Zero R] [One R] [Neg R]
    (X : Type*) [DecidableEq X] (ϱ : ℕ) (N : R) :
    (splitGramGrading X ϱ N).indexEquiv = (gradedSplitEquiv X ϱ).symm := (rfl)

end TauCeti
