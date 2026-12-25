/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Covolume
import TauCeti.LinearAlgebra.Matrix.Gram.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# The height of the row space and the kernel of an integer matrix

Let $`A` be a $`p \times \iota` integer matrix and let $`g = \operatorname{minorGcd}(A)` (with
{name}`Matrix.minorGcd`) be the greatest common divisor of its maximal minors, equivalently of the
Plücker coordinates $`\operatorname{plucker}(\operatorname{row}(A))` of its rows
({name}`Matrix.minorGcd_eq_gcd_plucker`). The absolute Euclidean height of the rational row space of
$`A`, and that of the rational solution space of $`A y = 0`, satisfy
$`g \cdot \operatorname{subspaceHeight}(\ker A) = \sqrt{\det(A A^\top)}`, which holds without any
rank hypothesis: if the rows of $`A` are linearly dependent, then all maximal minors vanish and both
sides are zero. If the rows of $`A` are linearly independent, then $`g \ne 0` and both heights are
$`\sqrt{\det(A A^\top)} / g`.

With {name}`Submodule.covolume_intLattice` this computes the covolume of the lattice of integral
solutions of $`A y = 0`: for $`A` with linearly independent rows it is $`\sqrt{\det(A A^\top)} / g`.
This is the quantity bounding the product of the sup norms of independent integral solutions in
Bombieri and Vaaler's version of Siegel's lemma, and the identity shows that it is unchanged when
$`A` is replaced by any integer matrix with the same rational row space.

## Main results

* {forward}`Matrix.minorGcd_mul_subspaceHeight_span_range_row`: the identity for the row space.
* {forward}`Matrix.minorGcd_mul_subspaceHeight_ker_mulVecLin`: the identity for the kernel.
* {forward}`Matrix.covolume_intLattice_ker_mulVecLin`: the covolume of the lattice of integral
  solutions.
* {forward}`Matrix.sqrt_det_div_minorGcd_mul_left` and
  {forward}`Matrix.sqrt_det_div_minorGcd_unit_mul`: the quotient $`\sqrt{\det(A A^\top)} / g` is
  unchanged by $`A \mapsto B \cdot A` for $`\det B \ne 0`, in particular for
  $`B \in \operatorname{GL}_m(\mathbb{Z})`, unlike Siegel's bound in terms of the entries of $`A`.
  This is proved directly, without a rank hypothesis: the maximal minors are multiplied by $`\det B`
  and the Gram determinant by $`\det B^2`.

## Implementation notes

The height of the row space is the Euclidean height of the Plücker coordinates of the rows
({name}`Submodule.subspaceHeight_span_range`). Dividing out the greatest common divisor
({name}`TauCeti.gcd_mul_height2_intCast`) leaves the Euclidean norm of the maximal minors, whose
square is $`\det(A(A^T))` by the Cauchy–Binet formula
({name}`TauCeti.det_mul_transpose_eq_sum_plucker_mul`). The kernel has the same height as the row
space ({name}`Matrix.subspaceHeight_ker_mulVecLin`).

## References

* E. Bombieri and J. Vaaler, _On Siegel's lemma_, Invent. Math. *73* (1983), 11–32, Theorem 2.
* I. Aliev and M. Henk, _Minkowski's successive minima in convex and discrete geometry_,
  Commun. Math. *31* (2023), no. 2, 35–59, §6.

The proof plan follows Ralf Stephan's lemma on the minor gcd times the Arakelov height of the kernel
and lemma on the gcd times the Arakelov height of integer points in
[ArithmeticHeights/BombieriVaaler.lean][BombieriVaaler] of
[rwst/Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/blob/09835cb23557ae5ae0cf55a9c4ab9055f5d60338/ArithmeticHeights/BombieriVaaler.lean),
commit [09835cb23557ae5ae0cf55a9c4ab9055f5d60338][SubspaceTheorems-09835cb] (Apache 2.0).

[BombieriVaaler]: https://github.com/rwst/Subspace-Theorems/blob/09835cb23557ae5ae0cf55a9c4ab9055f5d60338/ArithmeticHeights/BombieriVaaler.lean
[SubspaceTheorems-09835cb]: https://github.com/rwst/Subspace-Theorems/tree/09835cb23557ae5ae0cf55a9c4ab9055f5d60338
-/

public section

noncomputable section

open Set Submodule TauCeti

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {p : ℕ}

/-- *The height of the row space of an integer matrix.* The greatest common divisor of the maximal
minors of an integer matrix {lean}`A`, times the absolute Euclidean height of the rational row space
of {lean}`A`, is $`\sqrt{\det(A A^\top)}`. If the rows are linearly dependent, both sides vanish. -/
theorem minorGcd_mul_subspaceHeight_span_range_row (A : Matrix (Fin p) ι ℤ) :
    (A.minorGcd : ℝ) * (span ℚ (range (A.map ((↑) : ℤ → ℚ)).row)).subspaceHeight =
      √((A * Aᵀ).det : ℝ) := by
  rw [minorGcd_eq_gcd_plucker, det_mul_transpose_eq_sum_plucker_sq]
  by_cases hA : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row
  · have h := plucker_row_map (Int.castRingHom ℚ) A
    rw [Int.coe_castRingHom] at h
    rw [subspaceHeight_span_range hA, h, gcd_mul_height2_intCast]
    simp
  · -- Dependent rows have vanishing maximal minors.
    have hg : A.minorGcd = 0 :=
      not_not.1 (mt minorGcd_ne_zero_iff.1 (mt linearIndependent_rat_row_iff.2 hA))
    rw [minorGcd_eq_gcd_plucker] at hg
    have h0 : plucker A.row = 0 := funext fun s ↦ Finset.gcd_eq_zero_iff.mp hg s (Finset.mem_univ s)
    simp [h0, Finset.gcd_eq_zero_iff.mpr]

/-- *The height of the kernel of an integer matrix.* The greatest common divisor of the maximal
minors of an integer matrix {lean}`A`, times the absolute Euclidean height of the space of rational
solutions of $`A y = 0`, is $`\sqrt{\det(A A^\top)}`. If the rows are linearly dependent, both sides
vanish. -/
theorem minorGcd_mul_subspaceHeight_ker_mulVecLin (A : Matrix (Fin p) ι ℤ) :
    (A.minorGcd : ℝ) * (LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin).subspaceHeight =
      √((A * Aᵀ).det : ℝ) := by
  rw [subspaceHeight_ker_mulVecLin, minorGcd_mul_subspaceHeight_span_range_row]

omit [LinearOrder ι] in
/-- *The covolume of the lattice of integral solutions of $`A y = 0`.* For an integer matrix
{lean}`A` with linearly independent rows, the lattice of integral solutions of $`A y = 0` has
covolume $`\sqrt{\det(A A^\top)}` divided by the greatest common divisor of the maximal minors of
{lean}`A`. -/
theorem covolume_intLattice_ker_mulVecLin {A : Matrix (Fin p) ι ℤ}
    (hA : LinearIndependent ℚ (A.map ((↑) : ℤ → ℚ)).row) :
    ZLattice.covolume (LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin).intLattice =
      √((A * Aᵀ).det : ℝ) / (A.minorGcd : ℝ) := by
  -- The height of a subspace of `ℚ^ι` is defined through an ordering of `ι`; any one will do.
  let : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  have hg : A.minorGcd ≠ 0 := minorGcd_ne_zero_iff.2 (linearIndependent_rat_row_iff.1 hA)
  rw [covolume_intLattice, ← minorGcd_mul_subspaceHeight_ker_mulVecLin,
    mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hg)]

section Invariance

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- The quotient {lean}`√((A * Aᵀ).det : ℝ) / (A.minorGcd : ℝ)` is unchanged by
$`A \mapsto B \cdot A` for any square integer matrix {lean}`B` with {lean}`det B ≠ 0`: both
numerator and denominator are multiplied by {lean}`|det B|`. -/
theorem sqrt_det_div_minorGcd_mul_left {B : Matrix m m ℤ} (hB : B.det ≠ 0)
    (A : Matrix m n ℤ) :
    √((B * A * (B * A)ᵀ).det : ℝ) / ((B * A).minorGcd : ℝ) =
      √((A * Aᵀ).det : ℝ) / (A.minorGcd : ℝ) := by
  rw [det_mul_transpose_mul_left, minorGcd_mul_left, ← Int.abs_eq_normalize]
  push_cast [-Int.cast_det]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs, mul_div_mul_left _ _ (by simpa)]

/-- The quotient {lean}`√((A * Aᵀ).det : ℝ) / (A.minorGcd : ℝ)` is invariant under
$`A \mapsto U \cdot A` for $`U \in \operatorname{GL}_m(\mathbb{Z})`. -/
theorem sqrt_det_div_minorGcd_unit_mul (U : GL m ℤ) (A : Matrix m n ℤ) :
    √(((U : Matrix m m ℤ) * A * ((U : Matrix m m ℤ) * A)ᵀ).det : ℝ) /
        (((U : Matrix m m ℤ) * A).minorGcd : ℝ) =
      √((A * Aᵀ).det : ℝ) / (A.minorGcd : ℝ) :=
  sqrt_det_div_minorGcd_mul_left (isUnits_det_units U).ne_zero A

end Invariance

end Matrix

open Matrix in
/-- The row `(2, 2)` has maximal minors `2, 2` and Gram determinant `8`, so its kernel, the line
through `(1, -1)`, has height `√8 / 2 = √2`. -/
example : (LinearMap.ker (!![(2 : ℚ), 2]).mulVecLin).subspaceHeight = √2 := by
  have hA : (!![(2 : ℤ), 2]).map ((↑) : ℤ → ℚ) = !![(2 : ℚ), 2] := by
    ext i j
    fin_cases i
    fin_cases j <;> rfl
  have hp : plucker (!![(2 : ℤ), 2]).row = fun _ ↦ 2 := by
    ext s
    rw [plucker_apply, Matrix.det_unique, Matrix.of_apply]
    generalize Set.powersetCard.ofFinEmbEquiv.symm s default = j
    fin_cases j <;> rfl
  have hg : Finset.univ.gcd (fun _ : Set.powersetCard (Fin 2) 1 ↦ (2 : ℤ)) = 2 := by
    have : Nonempty (Set.powersetCard (Fin 2) 1) := ⟨Set.powersetCard.ofSingleton 0⟩
    rw [Finset.gcd_eq_gcd_image, Finset.image_const Finset.univ_nonempty, Finset.gcd_singleton]
    rfl
  have hdet : (!![(2 : ℤ), 2] * (!![(2 : ℤ), 2])ᵀ).det = 8 := by
    rw [Matrix.det_unique]
    decide
  have h := (!![(2 : ℤ), 2]).minorGcd_mul_subspaceHeight_ker_mulVecLin
  rw [minorGcd_eq_gcd_plucker, hA, hp, hg, hdet] at h
  have h8 : √(8 : ℝ) = 2 * √2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  push_cast at h
  rw [h8] at h
  linarith

end
