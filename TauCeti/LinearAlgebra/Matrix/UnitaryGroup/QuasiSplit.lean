/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.Block.FractionalLinear
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import Mathlib.Tactic.NoncommRing
import scripts.DocRoles

set_option doc.verso true

/-!
# The block equations of the quasi-split unitary group $`U(n, n)`

The unitary group $`U(n, n)` of the skew-hermitian form with Gram matrix {name}`Matrix.J` (for $`n`
and $`R`) $`= \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` is {name}`Matrix.unitaryGroupOf` of
{name}`Matrix.J` (for $`n` and $`R`). A block matrix $`[[A, B], [C, D]]` lies in it exactly when
$`C^H A = A^H C`, $`D^H B = B^H D` and $`A^H D - C^H B = 1`
({forward}`Matrix.mem_unitaryGroupOf_J_iff`). The fourth block equation $`D^H A - B^H C = 1` is the
conjugate transpose of the third
({forward}`Matrix.conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm`).

From these equations, the numerator $`A z + B` ({name}`Matrix.blockNum`) and the automorphy factor
$`J(g, z) = C z + D` ({name}`Matrix.blockDenom`) of $`g \in U(n, n)` satisfy
$`J(g, z)^H (A w + B) - (A z + B)^H J(g, w) = w - z^H`. This identity is what makes $`U(n, n)` act
on the hermitian upper half space through {name}`Matrix.blockFractionalLinear`, with the two
automorphy factors satisfying the cocycle relation; that action is developed over $`\mathbb{C}` in
{module -checked}`TauCeti.Analysis.Complex.HermitianUpperHalfSpace`.

## Main results

* {forward}`Matrix.star_mul_J_mul_eq_J_iff`: the block equations of
  $`\operatorname{star}(M) \cdot J \cdot M = J`.
* {forward}`Matrix.mem_unitaryGroupOf_J_iff`: the block equations of $`U(n, n)`.
* {forward}`Matrix.conjTranspose_blockDenom_mul_blockNum_sub`: for $`g \in U(n, n)`,
  $`J(g, z)^H (A w + B) - (A z + B)^H J(g, w) = w - z^H`.
* {forward}`Matrix.conjTranspose_blockFractionalLinear_sub`: for $`g \in U(n, n)` with $`J(g, z)`
  invertible, $`(g \cdot z)^H - g \cdot z = J(g, z)^{-H} (z^H - z) J(g, z)^{-1}`.
* {forward}`Matrix.blockDenom_mem_unitaryGroup_of_blockNum_eq_mul`: if $`g \in U(n, n)` fixes $`w`
  and $`w - w^H` is a nonzero scalar, then $`J(g, w)` is unitary.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n]

/-- The equation $`A^H D - C^H B = 1` is equivalent to its conjugate transpose $`D^H A - B^H C = 1`.
-/
theorem conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm [DecidableEq n] [Ring R] [StarRing R]
    {A B C D : Matrix n n R} : Aᴴ * D - Cᴴ * B = 1 ↔ Dᴴ * A - Bᴴ * C = 1 := by
  constructor <;> intro h <;>
    simpa [conjTranspose_sub, conjTranspose_mul] using congrArg conjTranspose h

variable [CommRing R] [StarRing R] [DecidableEq n]

/-- *The block equations of $`U(n, n)`.* A block matrix $`M = [[A, B], [C, D]]` preserves the
skew-hermitian form of Gram matrix {lean}`Matrix.J n R`
$`= \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}`, that is
$`\operatorname{star}(M) \cdot J \cdot M = J`, exactly when $`C^H A = A^H C`, $`D^H B = B^H D` and
$`A^H D - C^H B = 1`. -/
theorem star_mul_J_mul_eq_J_iff (M : Matrix (n ⊕ n) (n ⊕ n) R) :
    star M * J n R * M = J n R ↔
      M.toBlocks₂₁ᴴ * M.toBlocks₁₁ = M.toBlocks₁₁ᴴ * M.toBlocks₂₁ ∧
        M.toBlocks₂₂ᴴ * M.toBlocks₁₂ = M.toBlocks₁₂ᴴ * M.toBlocks₂₂ ∧
        M.toBlocks₁₁ᴴ * M.toBlocks₂₂ - M.toBlocks₂₁ᴴ * M.toBlocks₁₂ = 1 := by
  conv_lhs => rw [← fromBlocks_toBlocks M]
  set A := M.toBlocks₁₁
  set B := M.toBlocks₁₂
  set C := M.toBlocks₂₁
  set D := M.toBlocks₂₂
  -- `Mᴴ J M = [[Cᴴ A - Aᴴ C, Cᴴ B - Aᴴ D], [Dᴴ A - Bᴴ C, Dᴴ B - Bᴴ D]]`, whose lower-left block is
  -- minus the conjugate transpose of its upper-right block.
  rw [star_eq_conjTranspose, J, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply,
    fromBlocks_inj]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h₁₁, h₁₂, -, h₂₂⟩
    refine ⟨(add_neg_eq_zero.1 h₁₁), (add_neg_eq_zero.1 h₂₂), ?_⟩
    rw [← neg_neg (1 : Matrix n n R), ← h₁₂]
    abel
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨by rw [h₁]; abel, ?_, ?_, by rw [h₂]; abel⟩
    · rw [← h₃]
      abel
    · rw [← conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm.1 h₃]
      abel

/-- *The block equations of $`U(n, n)`.* An invertible block matrix $`g = [[A, B], [C, D]]` lies in
the unitary group of {lean}`Matrix.J n R` $`= \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}` exactly
when $`C^H A = A^H C`, $`D^H B = B^H D` and $`A^H D - C^H B = 1`. -/
theorem mem_unitaryGroupOf_J_iff {g : GL (n ⊕ n) R} :
    g ∈ unitaryGroupOf (J n R) ↔
      (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ =
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ ∧
        (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁ᴴ * (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂ -
          (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁ᴴ *
            (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂ = 1 := by
  rw [mem_unitaryGroupOf_iff, star_mul_J_mul_eq_J_iff]

/-! ### The fractional linear maps of $`U(n, n)` -/

variable {g : GL (n ⊕ n) R}

/-- *The fundamental identity of $`U(n, n)`.* For $`g = [[A, B], [C, D]]` in the unitary group of
$`[[0, -1], [1, 0]]` and square matrices {lean}`z`, {lean}`w`,
$`J(g, z)^H (A w + B) - (A z + B)^H J(g, w) = w - z^H`. -/
theorem conjTranspose_blockDenom_mul_blockNum_sub (hg : g ∈ unitaryGroupOf (J n R))
    (z w : Matrix n n R) :
    (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ * blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) w -
        (blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ *
          blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w - zᴴ := by
  obtain ⟨h₁, h₂, h₃⟩ := mem_unitaryGroupOf_J_iff.1 hg
  set A := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₁
  set B := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₁₂
  set C := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₁
  set D := (g : Matrix (n ⊕ n) (n ⊕ n) R).toBlocks₂₂
  have h₄ : Dᴴ * A - Bᴴ * C = 1 := conjTranspose_mul_sub_conjTranspose_mul_eq_one_comm.1 h₃
  calc _ = zᴴ * (Cᴴ * A - Aᴴ * C) * w - zᴴ * (Aᴴ * D - Cᴴ * B) +
        (Dᴴ * A - Bᴴ * C) * w + (Dᴴ * B - Bᴴ * D) := by
        simp only [blockDenom_def, blockNum_def, conjTranspose_add, conjTranspose_mul]
        noncomm_ring
    _ = w - zᴴ := by
        rw [h₁, h₂, h₃, h₄, sub_self, sub_self]
        noncomm_ring

/-- If $`J(g, z)` kills a vector {lean}`v`, then {lean}`v` is isotropic for {lean}`z - zᴴ`, for
$`g \in U(n, n)`. -/
theorem dotProduct_sub_conjTranspose_mulVec_eq_zero (hg : g ∈ unitaryGroupOf (J n R))
    {z : Matrix n n R} {v : n → R} (hv : blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z *ᵥ v = 0) :
    star v ⬝ᵥ ((z - zᴴ) *ᵥ v) = 0 := by
  rw [← conjTranspose_blockDenom_mul_blockNum_sub hg z z]
  simp [sub_mulVec, ← mulVec_mulVec, hv, dotProduct_mulVec, ← star_mulVec]

/-- If $`g \in U(n, n)` fixes {lean}`w` in the sense $`A w + B = w J(g, w)`, then $`J(g, w)`
preserves the form {lean}`w - wᴴ`: $`J(g, w)^H (w - w^H) J(g, w) = w - w^H`. -/
theorem conjTranspose_blockDenom_mul_sub_mul_blockDenom (hg : g ∈ unitaryGroupOf (J n R))
    {w : Matrix n n R}
    (hw : blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w) :
    (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w)ᴴ * (w - wᴴ) *
        blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w - wᴴ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg w w
  rw [hw, conjTranspose_mul] at h
  refine Eq.trans ?_ h
  noncomm_ring

/-- If $`g \in U(n, n)` fixes {lean}`w` in the sense $`A w + B = w J(g, w)`, and
{lean}`w - wᴴ = c • 1` for a nonzero scalar {lean}`c`, then $`J(g, w)` is unitary. -/
theorem blockDenom_mem_unitaryGroup_of_blockNum_eq_mul [NoZeroDivisors R]
    (hg : g ∈ unitaryGroupOf (J n R)) {w : Matrix n n R} {c : R}
    (hw : blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) w =
      w * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w)
    (hc : c ≠ 0) (hwc : w - wᴴ = c • 1) :
    blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) w ∈ unitaryGroup n R :=
  mem_unitaryGroup_of_conjTranspose_mul_smul_one_mul hc
    (hwc ▸ conjTranspose_blockDenom_mul_sub_mul_blockDenom hg hw)

/-- If $`g \in U(n, n)` fixes {lean}`z` in the sense $`A z + B = z J(g, z)`, with $`J(g, z)`
invertible, then it fixes {lean}`zᴴ` in the same sense. -/
theorem blockNum_conjTranspose_eq_mul (hg : g ∈ unitaryGroupOf (J n R)) {z : Matrix n n R}
    (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det)
    (hfix : blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z =
      z * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z) :
    blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ =
      zᴴ * blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg z zᴴ
  rw [sub_self, hfix, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_sub,
    ← Matrix.mul_zero (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ] at h
  have hz' : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact hz.star
  exact sub_eq_zero.1 (hz'.mul_left_cancel h)

/-- *The imaginary part of the fractional linear map.* For $`g \in U(n, n)` with $`J(g, z)`
invertible, $`(g \cdot z)^H - g \cdot z = J(g, z)^{-H} (z^H - z) J(g, z)^{-1}`. -/
theorem conjTranspose_blockFractionalLinear_sub (hg : g ∈ unitaryGroupOf (J n R))
    {z : Matrix n n R} (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det) :
    (blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ -
        blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z =
      (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)⁻¹ᴴ * (zᴴ - z) *
        (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z)⁻¹ := by
  have h := conjTranspose_blockDenom_mul_blockNum_sub hg z z
  rw [blockFractionalLinear_def] at ⊢
  generalize blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) z = P at h ⊢
  generalize blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z = Q at h hz ⊢
  have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  rw [← neg_sub z zᴴ, ← h, neg_sub, conjTranspose_mul, conjTranspose_nonsing_inv, Matrix.mul_sub,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv _ hz, Matrix.mul_one, nonsing_inv_mul_cancel_left _ _ hQh]

/-- For $`g \in U(n, n)` with $`J(g, z)` and $`J(g, z^H)` invertible,
$`g \cdot z^H = (g \cdot z)^H`. -/
theorem blockFractionalLinear_conjTranspose (hg : g ∈ unitaryGroupOf (J n R)) {z : Matrix n n R}
    (hz : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z).det)
    (hz' : IsUnit (blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ).det) :
    blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ =
      (blockFractionalLinear (g : Matrix (n ⊕ n) (n ⊕ n) R) z)ᴴ := by
  -- `J(g, z)ᴴ (A zᴴ + B) = (A z + B)ᴴ J(g, zᴴ)` by the fundamental identity at `w = zᴴ`
  have h := sub_eq_zero.1 ((conjTranspose_blockDenom_mul_blockNum_sub hg z zᴴ).trans (sub_self _))
  set Q := blockDenom (g : Matrix (n ⊕ n) (n ⊕ n) R) z
  have hQh : IsUnit Qᴴ.det := by rwa [det_conjTranspose, isUnit_star]
  rw [blockFractionalLinear_def, blockFractionalLinear_def, conjTranspose_mul,
    conjTranspose_nonsing_inv, ← nonsing_inv_mul_cancel_left _
      (blockNum (g : Matrix (n ⊕ n) (n ⊕ n) R) zᴴ) hQh, h, Matrix.mul_assoc, Matrix.mul_assoc,
    mul_nonsing_inv _ hz', Matrix.mul_one]

end Matrix
