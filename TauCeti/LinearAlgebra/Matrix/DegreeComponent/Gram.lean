/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.LinearAlgebra.Matrix.DegreeComponent.Basic
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# Unimodular hermitian matrices carried to their part between opposite degrees

Let $`A` be a commutative star ring containing an element $`a` with {forward_lean}`a + star a = 1`,
and give the indices of a square matrix integer weights $`w : \iota \to \mathbb{Z}`. Let $`G` be a
hermitian matrix over $`A` with unit determinant whose entries vanish when $`w(i) + w(j) > 0` and
whose inverse has entries vanishing when $`w(i) + w(j) < 0`. Then the part $`G_0` of $`G` on the
entries with $`w(i) + w(j) = 0` (the degree $`0` component of $`G` from the weights $`w` on the
columns to $`-w` on the rows) is congruent to $`G` by an invertible matrix $`n` with $`n - 1`
raising the weights: $`n^H \cdot G \cdot n = G_0`.

This is the algebraic core of the Iwasawa decomposition for the flag of the grades of a graded
hermitian space. There $`G` is the Gram matrix of a basis $`b` of a lattice such that $`b` and
$`b^{-1}` do not lower the grades; when the form itself pairs only opposite grades, $`G_0` is the
Gram matrix of the part $`b_0` of $`b` between equal grades (by {name}`Matrix.degreeComponent_mul`).

## Main results

* {forward}`Matrix.IsHermitian.exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one`:
  the congruence $`n^H \cdot G \cdot n = G_0` with $`n - 1` raising the weights by at least $`1`.
* {forward}`Matrix.RaisesDegree.degreeComponent_conjTranspose_mul_mul`: when $`J` pairs only
  opposite weights and $`b` raises the weights by at least $`0`, the part of $`b^H \cdot J \cdot b`
  between opposite weights is the Gram matrix of the part $`b_0` of $`b` between equal weights.
* {forward}`Matrix.RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree`: if $`b` raises the
  weights by at least $`0` and has a right inverse $`b'`, and $`n`, with $`n - 1` raising them by at
  least $`1`, gives $`b \cdot n` the Gram matrix of $`b_0`, then $`b \cdot n \cdot b'_0` is an
  isometry of $`J` differing from $`1` by a matrix raising the weights by at least $`1`.

## Method

$`G_0` is unimodular, its inverse being the corresponding part of $`G^{-1}`
({name}`Matrix.degreeComponent_nonsing_inv_mul_degreeComponent`). Hence $`G = G_0 \cdot (1 + T)`
where $`T = G_0^{-1} \cdot (G - G_0)` raises the weights by at least $`1` and is self-adjoint for
$`G_0`, and {name}`Matrix.exists_conjTranspose_mul_mul_one_add_mul_eq` removes $`T` using $`a`.

## Attribution

The statement is adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/Weil/Periods/GradedLattice.lean][GradedLattice], declaration stating that the Gram
matrix is congruent to its degree zero part. There the ring is the integral finite adeles
{forward_lean}`Ô` of a CM field and the Gram matrix is given as $`k^H \cdot k` for $`k` in
$`\operatorname{GL}(\hat{O})`; here it is any unimodular hermitian matrix over a commutative star
ring with an element $`a` such that {forward_lean}`a + star a = 1`. The proof is not grh-lean's:
removing the self-adjoint error $`T`, instead of orthonormal frames and Witt's theorem, follows a
suggestion of the Tau Ceti contributor witeg4.

{forward}`Matrix.RaisesDegree.sub_degreeComponent`,
{forward}`Matrix.RaisesDegree.degreeComponent_conjTranspose_mul_mul` and
{forward}`Matrix.RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree` are adapted from
leanprover-community/riemann-hypothesis (at commit bc0e48a9c6, Apache 2.0, descending from
grh-lean), file [src/Lib/Weil/Periods/GradedLattice.lean][GradedLattice], declarations the source's
lemma on subtracting the degree zero part, the source's lemma on the Gram matrix of the degree zero
part and the source's lemma characterizing membership in the unipotent lattice.

## References

* J. Tits, _Reductive groups over local fields_, Proc. Sympos. Pure Math. 33 (1979), 3.3.2.

[GradedLattice]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Periods/GradedLattice.lean
-/

public section

namespace Matrix

variable {ι A : Type*}

/-- The component of degree {lean}`d` of a matrix raises the weights by at least {lean}`d`. -/
theorem raisesDegree_degreeComponent [Zero A] (M : Matrix ι ι A) (w : ι → ℤ) (d : ℤ) :
    RaisesDegree w d (M.degreeComponent w w d) := raisesDegree_iff.2 fun r s h ↦ by
  simp only [degreeComponent_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at h
  omega

/-- Removing from a matrix raising the weights by at least {lean}`d` its component of degree
{lean}`d` leaves a matrix raising them by at least $`d + 1`. -/
theorem RaisesDegree.sub_degreeComponent [AddGroup A] {w : ι → ℤ} {d : ℤ} {b : Matrix ι ι A}
    (hb : RaisesDegree w d b) : RaisesDegree w (d + 1) (b - b.degreeComponent w w d) := by
  refine raisesDegree_iff.2 fun r s h ↦ ?_
  by_cases hrs : w r = w s + d
  · simp [hrs] at h
  · have := raisesDegree_iff.1 hb r s fun h0 ↦ h (by simp [h0])
    omega

section Semiring

variable [Fintype ι] [NonUnitalNonAssocSemiring A] [StarAddMonoid A] {w : ι → ℤ}

/-- Let {lean}`b` raise the weights {lean}`w` by at least $`0` and let {lean}`J` pair only opposite
weights. Then the entries of {lean}`bᴴ * J` vanish where {lean}`w i + w j > 0`. -/
theorem RaisesDegree.conjTranspose_mul_apply_eq_zero {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) {i j : ι}
    (h : 0 < w i + w j) : (bᴴ * J) i j = 0 := by
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : b k i = 0
  · simp [hk]
  have := raisesDegree_iff.1 hb k i hk
  simp [hJ k j (by omega)]

/-- Let {lean}`b` raise the weights {lean}`w` by at least $`0` and let {lean}`J` pair only opposite
weights. Then the entries of the Gram matrix {lean}`bᴴ * J * b` vanish where {lean}`w i + w j > 0`.
-/
theorem RaisesDegree.conjTranspose_mul_mul_apply_eq_zero {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) {i j : ι}
    (h : 0 < w i + w j) : (bᴴ * J * b) i j = 0 := by
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : b l j = 0
  · simp [hl]
  have := raisesDegree_iff.1 hb l j hl
  simp [hb.conjTranspose_mul_apply_eq_zero hJ (i := i) (j := l) (by omega)]

/-- Let {lean}`c` raise the weights {lean}`w` by at least $`0` and let {lean}`K` pair only opposite
weights. Then the entries of {lean}`c * K * cᴴ` vanish where {lean}`w i + w j < 0`. -/
theorem RaisesDegree.mul_mul_conjTranspose_apply_eq_zero {c K : Matrix ι ι A}
    (hc : RaisesDegree w 0 c) (hK : ∀ i j, w i + w j ≠ 0 → K i j = 0) {i j : ι}
    (h : w i + w j < 0) : (c * K * cᴴ) i j = 0 := by
  simpa using hc.conjTranspose.conjTranspose_mul_mul_apply_eq_zero
    (fun k l hkl ↦ hK k l (by simp only [Pi.neg_apply] at hkl; omega)) (i := i) (j := j)
    (by simp only [Pi.neg_apply]; omega)

/-- Let {lean}`b` raise the weights {lean}`w` by at least $`0` and let {lean}`J` pair only opposite
weights. Then the part of the Gram matrix {lean}`bᴴ * J * b` between opposite weights is the Gram
matrix of the part $`b_0` of {lean}`b` between equal weights. -/
theorem RaisesDegree.degreeComponent_conjTranspose_mul_mul {b J : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hJ : ∀ i j, w i + w j ≠ 0 → J i j = 0) :
    (bᴴ * J * b).degreeComponent w (-w) 0 =
      (b.degreeComponent w w 0)ᴴ * J * b.degreeComponent w w 0 := by
  have h₁ := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := w) (dst := -w)
    (M := bᴴ * J) (N := b)
    (fun i l h ↦ hb.conjTranspose_mul_apply_eq_zero hJ (by simp at h; omega))
    (fun l j h ↦ hb.apply_eq_zero (by omega))
  have h₂ := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := -w) (dst := -w)
    (M := bᴴ) (N := J)
    (fun i l h ↦ hb.conjTranspose.apply_eq_zero h)
    (fun l j h ↦ hJ l j (by simp at h; omega))
  have hJ₀ : J.degreeComponent w (-w) 0 = J := by
    ext i j
    by_cases hij : w i + w j = 0
    · simp [show -w i = w j + 0 by omega]
    · simp [hJ i j hij]
  rw [add_zero] at h₁ h₂
  rw [h₁, h₂, hJ₀, ← degreeComponent_conjTranspose]

end Semiring

variable [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A] {w : ι → ℤ}

/-- *A unipotent isometry from a corrected basis.* Let {lean}`b` raise the weights by at least $`0`
and have a right inverse {lean}`b'`, and let {lean}`n`, with $`n - 1` raising the weights by at
least $`1`, give $`b \cdot n` the Gram matrix for {lean}`J` of the part $`b_0` of {lean}`b` between
equal weights. Then $`v = b \cdot n \cdot b'_0`, where $`b'_0` is the part of {lean}`b'` between
equal weights, is an isometry of {lean}`J` and $`v - 1` raises the weights by at least $`1`. -/
theorem RaisesDegree.conjTranspose_mul_mul_eq_and_raisesDegree {b b' J n : Matrix ι ι A}
    (hb : RaisesDegree w 0 b) (hbb' : b * b' = 1) (hn : RaisesDegree w 1 (n - 1))
    (hbn : (b * n)ᴴ * J * (b * n) = (b.degreeComponent w w 0)ᴴ * J * b.degreeComponent w w 0) :
    (b * n * b'.degreeComponent w w 0)ᴴ * J * (b * n * b'.degreeComponent w w 0) = J ∧
      RaisesDegree w 1 (b * n * b'.degreeComponent w w 0 - 1) := by
  set d := b.degreeComponent w w 0
  set d' := b'.degreeComponent w w 0
  have hb' : RaisesDegree w 0 b' := by
    rw [← inv_eq_right_inv hbb']
    exact hb.inv
  -- the parts of `b` and `b'` between equal weights are inverse to each other
  have hdd' : d * d' = 1 := by
    have := degreeComponent_mul (d := 0) (d' := 0) (src := w) (mid := w) (dst := w)
      (fun i l h ↦ hb.apply_eq_zero h) (fun l j h ↦ hb'.apply_eq_zero h)
    rw [add_zero, hbb', degreeComponent_one] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul_mul_mul_of_star_mul_mul_eq (x := b * n)
      (by rw [star_eq_conjTranspose, hbn])]
    simp only [← Matrix.mul_assoc, ← conjTranspose_mul, hdd', conjTranspose_one, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hdd', Matrix.mul_one]
  · have : b * n * d' - 1 = (b - d) * n * d' + d * (n - 1) * d' := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, hdd']
      abel
    rw [this]
    have hn₀ : RaisesDegree w 0 n := (hn.mono zero_le_one).of_sub_one
    exact ((hb.sub_degreeComponent.mul hn₀).mul (raisesDegree_degreeComponent _ w 0)).add
      ((((raisesDegree_degreeComponent _ w 0).mul hn).mul
        (raisesDegree_degreeComponent _ w 0)).mono (by omega))

end Matrix

namespace Matrix.IsHermitian

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A] [StarRing A]

/-- *A unimodular hermitian matrix is congruent to its part between opposite weights, by a unipotent
matrix.* Let {lean}`a + star a = 1` and let {lean}`G` be a hermitian matrix with unit determinant.
Let $`w : \iota \to \mathbb{Z}` be weights with $`G_{ij} = 0` when $`w(i) + w(j) > 0` and
$`G^{-1} i j = 0` when $`w(i) + w(j) < 0`. Then some invertible $`n` with $`n - 1` raising the
weights by at least $`1` carries {lean}`G` to its part on the entries with $`w(i) + w(j) = 0`. -/
theorem exists_conjTranspose_mul_mul_eq_degreeComponent_of_add_star_eq_one {a : A}
    (ha : a + star a = 1) {G : Matrix ι ι A} (hG : G.IsHermitian) (hdet : IsUnit G.det)
    {w : ι → ℤ} (hG_zero : ∀ i j, 0 < w i + w j → G i j = 0)
    (hG_inv_zero : ∀ i j, w i + w j < 0 → G⁻¹ i j = 0) :
    ∃ n, IsUnit n ∧ RaisesDegree w 1 (n - 1) ∧ nᴴ * G * n = G.degreeComponent w (-w) 0 := by
  set B := G.degreeComponent w (-w) 0
  have hBG := degreeComponent_nonsing_inv_mul_degreeComponent hdet hG_zero hG_inv_zero
  have hBdet : IsUnit B.det := isUnit_det_of_left_inverse hBG
  have hB : Bᴴ = B := by rw [← degreeComponent_conjTranspose, hG.eq, neg_neg]
  -- `T = B⁻¹ * (G - B)` raises the weights: `B⁻¹` pairs opposite weights and `G - B` lives on the
  -- entries of negative total weight
  have hT : RaisesDegree w 1 (B⁻¹ * (G - B)) := by
    refine raisesDegree_iff.2 fun r s h ↦ ?_
    obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h₁ := left_ne_zero_of_mul hk
    have h₂ := right_ne_zero_of_mul hk
    rw [inv_eq_left_inv hBG] at h₁
    simp only [B, Matrix.sub_apply, degreeComponent_apply, Pi.neg_apply, add_zero] at h₁ h₂
    split_ifs at h₁ h₂ <;> simp only [sub_self, sub_zero, ne_eq, not_true_eq_false] at h₁ h₂
    have : ¬0 < w k + w s := fun h' ↦ h₂ (hG_zero k s h')
    omega
  have hTB : (B⁻¹ * (G - B))ᴴ * B = B * (B⁻¹ * (G - B)) := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_sub, hG.eq, hB,
      nonsing_inv_mul_cancel_right (A := B) _ hBdet, mul_nonsing_inv_cancel_left (A := B) _ hBdet]
  obtain ⟨n, hn, hnG⟩ := exists_conjTranspose_mul_mul_one_add_mul_eq ha hT hTB
  rw [Matrix.mul_add, Matrix.mul_one, mul_nonsing_inv_cancel_left (A := B) _ hBdet,
    add_sub_cancel] at hnG
  exact ⟨n, by simpa using (hn.isNilpotent one_pos).isUnit_one_add, hn, hnG⟩

end Matrix.IsHermitian
