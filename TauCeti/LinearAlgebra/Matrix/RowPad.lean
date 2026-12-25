/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.LDU
import scripts.DocRoles

set_option doc.verso true

/-!
# Row-padded matrices and leading-minor determinants

Given a square matrix {forward_lean (ns := Matrix)}`(A : Matrix n n R)` and a decidable predicate
{forward_lean (ns := Matrix)}`(p : n → Prop)`, the *row-padded matrix* {forward}`Matrix.rowPad`
applied to $`p` and $`A` keeps the rows of $`A` at indices $`i` satisfying $`p(i)` and replaces all
other rows by the corresponding rows of the identity matrix $`1`.

Reindexing along {name}`Equiv.sumCompl` of $`p`, an equivalence
$`\{i \mid p(i)\} \oplus \{i \mid \neg p(i)\} \simeq n` puts {forward}`Matrix.rowPad` applied to
$`p` and $`A` in block upper-triangular form
$`\operatorname{fromBlocks}(\operatorname{toBlock}(A, p, p), \operatorname{toBlock}(A, p, \neg p), 0, 1)`,
so its determinant equals the principal minor $`\det(\operatorname{toBlock}(A, p, p))`
({forward}`Matrix.det_rowPad`). When {forward_lean}`n = Fin m` and
$`p(i) := (\operatorname{val}(i) < j)` ($`j \le m`), this recovers the leading minor of order $`j`
({forward}`Matrix.det_rowPad_lt`).

Whenever this principal minor is a unit, {forward}`Matrix.rowPad` applied to $`p` and $`A` is
invertible ({forward}`Matrix.isUnit_rowPad_iff`), yielding a characterization of the columns of
$`\operatorname{rowPad}(p, A)^{-1}` at indices $`b` with $`\neg p b`
({forward}`Matrix.col_inv_rowPad_eq_of_mulVec_eq_zero`).

## Main definitions

* {forward}`Matrix.rowPad`: replaces every row $`i` with $`\neg p i` in
  {forward_lean (ns := Matrix)}`(A : Matrix n n R)` by row $`i` of $`1`.

## Main results

* {forward}`Matrix.rowPad_def`, {forward}`Matrix.rowPad_apply`,
  {forward}`Matrix.rowPad_apply_of_pos`, {forward}`Matrix.rowPad_apply_of_neg`: entry formulas.
* {forward}`Matrix.rowPad_one`, {forward}`Matrix.rowPad_true`, {forward}`Matrix.rowPad_false`,
  {forward}`Matrix.map_rowPad`, {forward}`Matrix.submatrix_rowPad_sumCompl`: basic algebraic,
  functorial, and block identities.
* {forward}`Matrix.rowPad_mulVec_of_pos`, {forward}`Matrix.rowPad_mulVec_of_neg`,
  {forward}`Matrix.rowPad_mulVec_eq_iff`: action of {forward}`Matrix.rowPad` applied to $`p` and
  $`A` on vectors.
* {forward}`Matrix.det_rowPad`, {forward}`Matrix.det_rowPad_lt`,
  {forward}`Matrix.isUnit_rowPad_iff`: determinant equals the principal minor on $`\{i \mid p(i)\}`
  (and the leading minor of order $`j` for $`\operatorname{val}(i) < j`).
* {forward}`Matrix.col_inv_rowPad_eq_of_mulVec_eq_zero`: inverse-column characterization when the
  principal minor is a unit.

## Provenance

Adapted from the source's padded leading-minor matrix definition, the source's determinant lemma for
that matrix, and the source's shared-frame-vector existence lemma in
[src/New/Spanning/RemainingTerms/BorderedDeterminant.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/New/Spanning/RemainingTerms/BorderedDeterminant.lean),
and the source's vanishing lemma for vectors killed by the frame products in
[src/New/Spanning/RemainingTerms/Denominators.lean](https://github.com/lsernau/grh-lean/blob/HEAD/src/New/Spanning/RemainingTerms/Denominators.lean)
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Matrix

/-! ### Definition and entrywise properties -/

section Basic

variable {R n : Type*} [Zero R] [One R] [DecidableEq n]

/-- The matrix obtained from {lean}`A : Matrix n n R` by keeping the rows $`i` where $`p(i)` holds
and replacing all other rows with rows of the identity matrix $`1`. -/
def rowPad (p : n → Prop) [DecidablePred p] (A : Matrix n n R) : Matrix n n R :=
  of fun i j ↦ if p i then A i j else (1 : Matrix n n R) i j

/-- Unfolding lemma for {name}`Matrix.rowPad`. -/
theorem rowPad_def (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    rowPad p A = of fun i j ↦ if p i then A i j else (1 : Matrix n n R) i j :=
  (rfl)

/-- General entry formula for {name}`Matrix.rowPad`. -/
theorem rowPad_apply (p : n → Prop) [DecidablePred p] (A : Matrix n n R) (i j : n) :
    rowPad p A i j = if p i then A i j else (1 : Matrix n n R) i j :=
  (rfl)

/-- On a row {lean}`i` satisfying {lean}`p i`, {lean}`rowPad p A` agrees with {lean}`A`. -/
@[simp]
theorem rowPad_apply_of_pos {p : n → Prop} [DecidablePred p] (A : Matrix n n R) {i : n}
    (hi : p i) (j : n) : rowPad p A i j = A i j := by
  simp [rowPad, hi]

/-- On a row {lean}`i` not satisfying {lean}`p i`, {lean}`rowPad p A` agrees with the identity
matrix $`1`. -/
@[simp]
theorem rowPad_apply_of_neg {p : n → Prop} [DecidablePred p] (A : Matrix n n R) {i : n}
    (hi : ¬ p i) (j : n) : rowPad p A i j = (1 : Matrix n n R) i j := by
  simp [rowPad, hi]

/-- Row-padding the identity matrix gives the identity matrix. -/
@[simp]
theorem rowPad_one (p : n → Prop) [DecidablePred p] :
    rowPad p (1 : Matrix n n R) = 1 := by
  ext i j
  by_cases hi : p i <;> simp [hi]

/-- Row-padding with the everywhere-true predicate leaves {lean}`A` unchanged. -/
@[simp]
theorem rowPad_true (A : Matrix n n R) :
    rowPad (fun _ : n ↦ True) A = A := by
  ext i j
  simp

/-- Row-padding with the everywhere-false predicate produces the identity matrix $`1`. -/
@[simp]
theorem rowPad_false (A : Matrix n n R) :
    rowPad (fun _ : n ↦ False) A = 1 := by
  ext i j
  simp

/-- Entrywise application of a $`0`- and $`1`-preserving map commutes with {name}`Matrix.rowPad`. -/
@[simp]
theorem map_rowPad {S F : Type*} [Zero S] [One S] [FunLike F R S] [ZeroHomClass F R S]
    [OneHomClass F R S] (f : F) (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).map f = rowPad p (A.map f) := by
  ext i j
  by_cases hi : p i
  · simp [hi]
  · by_cases hij : i = j
    · subst hij
      simp [hi]
    · simp [hi, hij]

/-- Reindexing {lean}`rowPad p A` along {lean}`Equiv.sumCompl p : {i // p i} ⊕ {i // ¬ p i} ≃ n`
yields a block upper-triangular matrix with top-left block {lean}`A.toBlock p p` and bottom-right
block $`1`. -/
theorem submatrix_rowPad_sumCompl (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).submatrix (Equiv.sumCompl p) (Equiv.sumCompl p) =
      fromBlocks (A.toBlock p p) (A.toBlock p (fun i ↦ ¬ p i)) 0 1 := by
  ext (i | i) (j | j)
  · simp [i.property]
  · simp [i.property, toBlock]
  · have hne : (i : n) ≠ (j : n) := fun h ↦ i.property (h ▸ j.property)
    simp [i.property, hne]
  · simp [i.property, Matrix.one_apply, Subtype.ext_iff]

end Basic

/-! ### Action on vectors -/

section MulVec

variable {R n : Type*} [NonAssocSemiring R] [Fintype n] [DecidableEq n]

/-- At an index {lean}`i` with {lean}`p i`, {lean}`(rowPad p A *ᵥ v) i` agrees with
{lean}`(A *ᵥ v) i`. -/
@[simp]
theorem rowPad_mulVec_of_pos {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v : n → R)
    {i : n} (hi : p i) : (rowPad p A *ᵥ v) i = (A *ᵥ v) i := by
  simp [mulVec, dotProduct, hi]

/-- At an index {lean}`i` with {lean}`¬ p i`, {lean}`(rowPad p A *ᵥ v) i` equals {lean}`v i`. -/
@[simp]
theorem rowPad_mulVec_of_neg {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v : n → R)
    {i : n} (hi : ¬ p i) : (rowPad p A *ᵥ v) i = v i := by
  simp [mulVec, dotProduct, hi, Matrix.one_apply]

/-- {lean}`rowPad p A *ᵥ v = w` holds if and only if $`(A \mathbin{*_v} v)(i) = w(i)` wherever
$`p(i)` holds and $`v(i) = w(i)` wherever $`\neg p i` holds. -/
theorem rowPad_mulVec_eq_iff {p : n → Prop} [DecidablePred p] (A : Matrix n n R) (v w : n → R) :
    rowPad p A *ᵥ v = w ↔ (∀ i, p i → (A *ᵥ v) i = w i) ∧ (∀ i, ¬ p i → v i = w i) := by
  constructor
  · intro h
    exact ⟨fun i hi ↦ by rw [← rowPad_mulVec_of_pos A v hi, h],
      fun i hi ↦ by rw [← rowPad_mulVec_of_neg A v hi, h]⟩
  · rintro ⟨hpos, hneg⟩
    ext i
    by_cases hi : p i
    · rw [rowPad_mulVec_of_pos A v hi, hpos i hi]
    · rw [rowPad_mulVec_of_neg A v hi, hneg i hi]

end MulVec

/-! ### Determinant and invertibility -/

section Determinant

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- *Determinant of a row-padded matrix*: replacing every row $`i` with $`\neg p i` by the
corresponding row of $`1` leaves the principal minor {lean}`(A.toBlock p p).det`. -/
@[simp]
theorem det_rowPad (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    (rowPad p A).det = (A.toBlock p p).det := by
  rw [← det_submatrix_equiv_self (Equiv.sumCompl p), submatrix_rowPad_sumCompl,
    det_fromBlocks_zero₂₁, det_one, mul_one]

/-- Specialization of {name}`det_rowPad` to the first {lean}`j` rows of a {lean}`Fin m × Fin m`
matrix: its determinant is the leading principal minor of order {lean}`j`. -/
theorem det_rowPad_lt {m j : ℕ} (hj : j ≤ m) (A : Matrix (Fin m) (Fin m) R) :
    (rowPad (fun i : Fin m ↦ i.val < j) A).det =
      (A.submatrix (Fin.castLE hj) (Fin.castLE hj)).det :=
  (det_rowPad _ A).trans (det_submatrix_castLE_eq_det_toSquareBlockProp A hj).symm

/-- {lean}`rowPad p A` is invertible if and only if the principal minor {lean}`(A.toBlock p p).det`
is a unit. -/
theorem isUnit_rowPad_iff (p : n → Prop) [DecidablePred p] (A : Matrix n n R) :
    IsUnit (rowPad p A) ↔ IsUnit (A.toBlock p p).det := by
  rw [isUnit_iff_isUnit_det, det_rowPad]

/-- If the principal minor {lean}`(A.toBlock p p).det` is a unit and {lean}`¬ p b`, then a vector
{lean}`v` with $`(A \mathbin{*_v} v)(i) = 0` for $`p(i)` and $`v(i) = \operatorname{col}(1, b)(i)`
for $`\neg p i` equals column {lean}`b` of {lean}`(rowPad p A)⁻¹`. -/
theorem col_inv_rowPad_eq_of_mulVec_eq_zero {p : n → Prop} [DecidablePred p] {A : Matrix n n R}
    (hdet : IsUnit (A.toBlock p p).det) {b : n} (hb : ¬ p b) {v : n → R}
    (hpos : ∀ i, p i → (A *ᵥ v) i = 0) (hneg : ∀ i, ¬ p i → v i = (1 : Matrix n n R).col b i) :
    (rowPad p A)⁻¹.col b = v := by
  have hmul : rowPad p A *ᵥ v = Pi.single b 1 := by
    refine (rowPad_mulVec_eq_iff A v (Pi.single b 1)).mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have hib : i ≠ b := fun h ↦ hb (h ▸ hi)
      rw [hpos i hi, Pi.single_eq_of_ne hib]
    · rw [hneg i hi, col_apply, Matrix.one_apply, Pi.single_apply]
  calc (rowPad p A)⁻¹.col b = (rowPad p A)⁻¹ *ᵥ Pi.single b 1 := (mulVec_single_one _ b).symm
    _ = ((rowPad p A)⁻¹ * rowPad p A) *ᵥ v := by rw [← hmul, mulVec_mulVec]
    _ = v := by rw [nonsing_inv_mul _ (by rwa [det_rowPad]), one_mulVec]

end Determinant

end Matrix
