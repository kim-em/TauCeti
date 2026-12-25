/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.Matrix.QuasiNewton.Basic
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import scripts.DocRoles

set_option doc.verso true

/-!
# The inverses of the BFGS and DFP updates

If $`B` is invertible, $`s^T y \ne 0` and $`s^T B s \ne 0`, the inverse of the BFGS update of a
Hessian approximation $`B` is the inverse BFGS update of $`B^{-1}`. If $`s^T y \ne 0` and
$`y^T B^{-1} y \ne 0`, the inverse of the DFP update of $`B` is the inverse DFP update of $`B^{-1}`.
The identity behind both is
$`\operatorname{bfgsUpdate}(B, s, y) \cdot \operatorname{bfgsInvUpdate}(H, s, y) = 1` for every
right inverse $`H` of $`B`, under the conditions $`s^T y \ne 0` and $`s^T B s \ne 0` of the secant
equation. The DFP statement follows by the duality
$`\operatorname{dfpInvUpdate}(H, s, y) = \operatorname{bfgsUpdate}(H, y, s)`. No symmetry of $`B` is
needed.

## Main results

* {forward}`Matrix.bfgsUpdate_mul_bfgsInvUpdate`: if $`B H = 1`, $`s^T y \ne 0` and
  $`s^T B s \ne 0`, then
  $`\operatorname{bfgsUpdate}(B, s, y) \cdot \operatorname{bfgsInvUpdate}(H, s, y) = 1`.
* {forward}`Matrix.inv_bfgsUpdate`: for $`B` invertible, $`s^T y \ne 0` and $`s^T B s \ne 0`,
  $`\operatorname{bfgsUpdate}(B, s, y)^{-1} = \operatorname{bfgsInvUpdate}(B^{-1}, s, y)`.
* {forward}`Matrix.inv_dfpUpdate`: for $`s^T y \ne 0` and $`y^T B^{-1} y \ne 0`,
  $`\operatorname{dfpUpdate}(B, s, y)^{-1} = \operatorname{dfpInvUpdate}(B^{-1}, s, y)`.

## References

* J. E. Dennis and J. J. Moré, _Quasi-Newton methods, motivation and theory_, SIAM Review 19
  (1977), 46-89: Theorems 7.7 and 7.8.
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι] [DecidableEq ι]

/-- The BFGS update times the inverse BFGS update of a right inverse is the identity: if
$`B \cdot H = 1`, $`s^T y \ne 0` and $`s^T B s \ne 0`, then
{lean}`bfgsUpdate B s y * bfgsInvUpdate H s y = 1`. -/
@[simp]
theorem bfgsUpdate_mul_bfgsInvUpdate (B : Matrix ι ι 𝕜) {H : Matrix ι ι 𝕜} (hBH : B * H = 1)
    {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0) (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) :
    bfgsUpdate B s y * bfgsInvUpdate H s y = 1 := by
  have hρ : (y ⬝ᵥ s)⁻¹ * (s ⬝ᵥ y) = 1 := by rw [dotProduct_comm y s, inv_mul_cancel₀ hsy]
  -- `B₊ P = B - (sᵀ B s)⁻¹ (B s)(sᵀ B)`, by the secant equation `B₊ s = y`.
  have h1 : bfgsUpdate B s y * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) =
      B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) := by
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, mul_vecMulVec,
      bfgsUpdate_mulVec B hsy hsBs]
    simp [bfgsUpdate_def]
  -- `(B - (sᵀ B s)⁻¹ (B s)(sᵀ B)) H = 1 - (sᵀ B s)⁻¹ (B s) sᵀ`, since `B H = 1`.
  have h2 : (B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B)) * H =
      1 - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) s := by
    simp [Matrix.sub_mul, vecMulVec_mul, vecMul_vecMul, hBH]
  -- `sᵀ (1 - ρ y sᵀ) = 0`, since `ρ sᵀ y = 1`, so the rank-one term of `h2` dies in `h3`.
  have hz : s ᵥ* (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) = 0 := by
    simp [← smul_vecMulVec, TauCeti.vecMul_one_sub_vecMulVec, hρ]
  have h3 : (1 - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) s) * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) =
      1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s := by
    simpa [neg_smul, sub_eq_add_neg] using
      one_add_vecMulVec_mul_eq_self hz (-(s ⬝ᵥ (B *ᵥ s))⁻¹ • (B *ᵥ s))
  -- `B₊ (ρ s sᵀ) = ρ y sᵀ`, by the secant equation.
  have h4 : bfgsUpdate B s y * ((y ⬝ᵥ s)⁻¹ • vecMulVec s s) = (y ⬝ᵥ s)⁻¹ • vecMulVec y s := by
    simp [mul_vecMulVec, hsy, hsBs]
  -- `bfgsInvUpdate H s y = P H Pᵀ + ρ s sᵀ` with `P = 1 - ρ s yᵀ`.
  rw [bfgsInvUpdate_def]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h1, h2, h3, h4, sub_add_cancel]

/-- *The inverse of the BFGS update.* If {lean}`B` is invertible, $`s^T y \ne 0` and
$`s^T B s \ne 0`, then the inverse of {lean}`bfgsUpdate B s y` is the inverse BFGS update
{lean}`bfgsInvUpdate B⁻¹ s y`. -/
@[simp]
theorem inv_bfgsUpdate (B : Matrix ι ι 𝕜) (hB : B.det ≠ 0) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) : (bfgsUpdate B s y)⁻¹ = bfgsInvUpdate B⁻¹ s y :=
  inv_eq_right_inv
    (bfgsUpdate_mul_bfgsInvUpdate B (mul_nonsing_inv B (isUnit_iff_ne_zero.2 hB)) hsy hsBs)

/-- *The inverse of the DFP update.* If $`s^T y \ne 0` and $`y^T B^{-1} y \ne 0`, then the inverse
of {lean}`dfpUpdate B s y` is the inverse DFP update {lean}`dfpInvUpdate B⁻¹ s y`. The second
condition forces {lean}`B` to be invertible, since otherwise $`B^{-1} = 0`. -/
@[simp]
theorem inv_dfpUpdate (B : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyBy : y ⬝ᵥ (B⁻¹ *ᵥ y) ≠ 0) : (dfpUpdate B s y)⁻¹ = dfpInvUpdate B⁻¹ s y := by
  have hBB : B⁻¹ * B = 1 :=
    ((nonsing_inv_cancel_or_zero B).resolve_right fun h ↦ hyBy (by simp [h])).1
  -- The duality turns the BFGS identity for `B⁻¹`, `y` and `s` into `H₊ B₊ = 1`.
  have h := bfgsUpdate_mul_bfgsInvUpdate B⁻¹ hBB (dotProduct_comm s y ▸ hsy) hyBy
  rw [bfgsInvUpdate_eq_dfpUpdate, ← dfpInvUpdate_eq_bfgsUpdate] at h
  exact inv_eq_left_inv h

end Matrix
