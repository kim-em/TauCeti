/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
import scripts.DocRoles

set_option doc.verso true

/-!
# The frames of an isotropic splitting, scaled by an invertible matrix

Let $`D = (k, l, \iota)` be an isotropic splitting of a hermitian Gram matrix $`B` on $`n` over
$`B_0` on $`n_0` along $`p` ({name}`TauCeti.IsotropicSplitting`), over a commutative ring with
involution. Its columns $`(l, k, \iota)`, side by side, have the Gram matrix
$`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, B_0\right)`
({forward}`TauCeti.IsotropicSplitting.conjTranspose_fromCols_mul_mul_fromCols`). For
$`t \in \operatorname{GL}_p(R)`, the block-diagonal matrix $`\operatorname{diag}((t^{-1})^*, t, 1)`
({forward}`TauCeti.IsotropicSplitting.frameScaling`) scales these columns as the Levi element
$`m(t, 1)` does ({forward}`TauCeti.IsotropicSplitting.val_levi_mul_fromCols`), and keeps their Gram
matrix; so does any matrix that preserves $`B`
({forward}`TauCeti.IsotropicSplitting.conjTranspose_mul_mul_frameScaling`).

## Main results

* {forward}`TauCeti.IsotropicSplitting.frameScaling` and
  {forward (full := TauCeti.IsotropicSplitting.frameScaling_def)}`frameScaling_def`: the matrix
  $`\operatorname{diag}((t^{-1})^*, t, 1)`.
* {forward}`TauCeti.IsotropicSplitting.frameScaling_mul`:
  {forward (full := TauCeti.IsotropicSplitting.frameScaling)}`frameScaling` is multiplicative in
  $`t`.
* {forward}`TauCeti.IsotropicSplitting.val_levi_mul_fromCols`: the Levi element $`m(t, 1)` moves the
  columns $`(l, k, \iota)` to $`(l, k, \iota) \operatorname{diag}((t^{-1})^*, t, 1)`.
* {forward}`TauCeti.IsotropicSplitting.conjTranspose_mul_mul_frameScaling`: for $`g` preserving
  $`B`, the columns $`g (l, k, \iota) \operatorname{diag}((t^{-1})^*, t, 1)` have the Gram matrix
  $`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, B_0\right)`.
* {forward}`TauCeti.IsotropicSplitting.mulVec_inv_mul_fromCols_mul_frameScaling_mulVec`: the columns
  $`g^{-1} (l, k, \iota) \operatorname{diag}((t^{-1})^*, t, 1)`, moved back by $`g`, send
  $`(a, b, w)` to $`l (t^{-1})^* a + \iota w + k t b`.

## Attribution

The Gram computations are the ring-level part of
[New.Space.Splitting.gram\_frameAt][IsotropicSplitting-966] in
[src/Lib/Weil/MixedModel/IsotropicSplitting.lean](https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c6/src/Lib/Weil/MixedModel/IsotropicSplitting.lean)
of leanprover-community/riemann-hypothesis at
[bc0e48a9c6](https://github.com/leanprover-community/riemann-hypothesis/commit/bc0e48a9c6) (Apache
2.0; descended from https://github.com/lsernau/grh-lean), stated here for an isotropic splitting
over any commutative ring with involution.

[IsotropicSplitting-966]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/IsotropicSplitting.lean#L966
-/

public section

open Matrix LieAlgebra.Orthogonal

namespace TauCeti.IsotropicSplitting

variable {R : Type*} [CommRing R] [StarRing R]
  {n n₀ p : Type*} [Fintype n] [Fintype n₀] [Fintype p] [DecidableEq n₀] [DecidableEq p]
  {B : Matrix n n R} {B₀ : Matrix n₀ n₀ R}

/-- The Gram matrix of the columns $`(l, k, \iota)` of a splitting of {lean}`B` over {lean}`B₀` is
$`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, B_0\right)`. -/
theorem conjTranspose_fromCols_mul_mul_fromCols (D : IsotropicSplitting B B₀ p) :
    (fromCols (fromCols D.l D.k) D.ι)ᴴ * B * fromCols (fromCols D.l D.k) D.ι =
      fromBlocks (JD p R) 0 0 B₀ := by
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, conjTranspose_l_mul,
    conjTranspose_k_mul, conjTranspose_ι_mul, mul_fromCols, kCoord_mul_l, lCoord_mul_l,
    Matrix.mul_assoc, ιCoord_mul_l, Matrix.mul_zero, kCoord_mul_k, lCoord_mul_k, ιCoord_mul_k,
    fromCols_fromRows_eq_fromBlocks, kCoord_mul_ι, lCoord_mul_ι, fromRows_zero, ιCoord_mul_ι,
    Matrix.mul_one]
  ext ((i | i) | i) ((j | j) | j) <;> simp [JD]

variable (n₀) in
/-- The block-diagonal matrix $`\operatorname{diag}((t^{-1})^*, t, 1)`, which scales the columns
$`(l, k, \iota)` of a splitting as the Levi element of $`(t, 1)` does. -/
def frameScaling (t : GL p R) : Matrix ((p ⊕ p) ⊕ n₀) ((p ⊕ p) ⊕ n₀) R :=
  fromBlocks (fromBlocks (↑t⁻¹ : Matrix p p R)ᴴ 0 0 (t : Matrix p p R)) 0 0 1

omit [Fintype n₀] in
variable (n₀) in
/-- The matrix {lean}`frameScaling n₀ t` is $`\operatorname{diag}((t^{-1})^*, t, 1)`. -/
theorem frameScaling_def (t : GL p R) :
    frameScaling n₀ t =
      fromBlocks (fromBlocks (↑t⁻¹ : Matrix p p R)ᴴ 0 0 (t : Matrix p p R)) 0 0 1 :=
  (rfl)

omit [Fintype n₀] in
@[simp]
theorem frameScaling_one : frameScaling n₀ (1 : GL p R) = 1 := by
  simp [frameScaling_def]

/-- Scaling by {lean}`t * u` is scaling by {lean}`t` and then by {lean}`u`:
$`\operatorname{diag}(((t u)^{-1})^*, t u, 1) = \operatorname{diag}((t^{-1})^*, t, 1) \operatorname{diag}((u^{-1})^*, u, 1)`.
-/
theorem frameScaling_mul (t u : GL p R) :
    frameScaling n₀ (t * u) = frameScaling n₀ t * frameScaling n₀ u := by
  simp [frameScaling_def, fromBlocks_multiply, _root_.mul_inv_rev, conjTranspose_mul]

/-- The Levi element $`m(t, 1)` scales the columns $`(l, k, \iota)` of a splitting by
$`\operatorname{diag}((t^{-1})^*, t, 1)`. -/
theorem val_levi_mul_fromCols [DecidableEq n] (D : IsotropicSplitting B B₀ p) (t : GL p R) :
    ((D.levi (t, 1) : GL n R) : Matrix n n R) * fromCols (fromCols D.l D.k) D.ι =
      fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t := by
  simp [frameScaling_def, mul_fromCols, fromCols_mul_fromBlocks, Matrix.coe_units_inv]

/-- Scaling the columns $`(l, k, \iota)` by $`\operatorname{diag}((t^{-1})^*, t, 1)` keeps the Gram
matrix $`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, B_0\right)`. -/
theorem conjTranspose_frameScaling_mul_mul_frameScaling (t : GL p R) (B₀ : Matrix n₀ n₀ R) :
    (frameScaling n₀ t)ᴴ * fromBlocks (JD p R) 0 0 B₀ * frameScaling n₀ t =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h₁ : (t : Matrix p p R)ᴴ * (t : Matrix p p R)⁻¹ᴴ = 1 := by
    rw [← conjTranspose_mul, ← Matrix.coe_units_inv, Units.inv_mul, conjTranspose_one]
  simp [frameScaling_def, JD, fromBlocks_conjTranspose, fromBlocks_multiply, h₁]

/-- If {lean}`g` preserves {lean}`B`, the columns $`(l, k, \iota)` of a splitting of {lean}`B` over
{lean}`B₀`, moved by {lean}`g` and scaled by $`\operatorname{diag}((t^{-1})^*, t, 1)`, have the Gram
matrix $`\operatorname{diag}\left(\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}, B_0\right)`. -/
theorem conjTranspose_mul_mul_frameScaling (D : IsotropicSplitting B B₀ p) {g : Matrix n n R}
    (hg : gᴴ * B * g = B) (t : GL p R) :
    (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      fromBlocks (JD p R) 0 0 B₀ := by
  have h : (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t)ᴴ * B *
        (g * fromCols (fromCols D.l D.k) D.ι * frameScaling n₀ t) =
      (frameScaling n₀ t)ᴴ * ((fromCols (fromCols D.l D.k) D.ι)ᴴ * (gᴴ * B * g) *
        fromCols (fromCols D.l D.k) D.ι) * frameScaling n₀ t := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [h, hg, conjTranspose_fromCols_mul_mul_fromCols,
    conjTranspose_frameScaling_mul_mul_frameScaling]

/-- The columns $`(l, k, \iota)` of a splitting, moved by $`g^{-1}` and scaled by
$`\operatorname{diag}((t^{-1})^*, t, 1)`, and then moved back by {lean}`g`, send the parts
{lean}`a`, {lean}`b`, {lean}`w` to $`l (t^{-1})^* a + \iota w + k t b`. -/
theorem mulVec_inv_mul_fromCols_mul_frameScaling_mulVec [DecidableEq n]
    (D : IsotropicSplitting B B₀ p) (g : GL n R) (t : GL p R) (a b : p → R) (w : n₀ → R) :
    (g : Matrix n n R) *ᵥ (((↑g⁻¹ : Matrix n n R) * fromCols (fromCols D.l D.k) D.ι *
        frameScaling n₀ t) *ᵥ Sum.elim (Sum.elim a b) w) =
      D.l *ᵥ ((↑t⁻¹ : Matrix p p R)ᴴ *ᵥ a) + D.ι *ᵥ w + D.k *ᵥ ((t : Matrix p p R) *ᵥ b) := by
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul, frameScaling_def, fromCols_mul_fromBlocks, fromCols_mulVec, Matrix.mul_zero,
    add_zero, zero_add, Matrix.mul_one, Sum.elim_comp_inl, Sum.elim_comp_inr]
  abel

end TauCeti.IsotropicSplitting
