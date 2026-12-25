/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import TauCeti.LinearAlgebra.Matrix.Symmetric
import scripts.DocRoles

set_option doc.verso true

/-!
# The BFGS and DFP updates, their secant equations and the quadratic form of DFP

A quasi-Newton method keeps a matrix $`B` that approximates a Hessian, or a matrix $`H` that
approximates an inverse Hessian, and corrects it after a step $`s` with gradient change $`y`. The
corrected matrix $`B_+` should satisfy the secant equation $`B_+ s = y`, and the corrected inverse
$`H_+` the inverse secant equation $`H_+ y = s`. This file defines the updates of
Broyden-Fletcher-Goldfarb-Shanno (BFGS) and of Davidon-Fletcher-Powell (DFP), in direct and in
inverse form. With $`\rho = (y^T s)^{-1}` they are

* $`\operatorname{bfgsUpdate}(B, s, y) = B - (s^T B s)^{-1} (B s)(s^T B) + \rho y y^T`;
* $`\operatorname{bfgsInvUpdate}(H, s, y) = (1 - \rho s y^T) H (1 - \rho y s^T) + \rho s s^T`;
* $`\operatorname{dfpUpdate}(B, s, y) = (1 - \rho y s^T) B (1 - \rho s y^T) + \rho y y^T`;
* $`\operatorname{dfpInvUpdate}(H, s, y) = H - (y^T H y)^{-1} (H y)(y^T H) + \rho s s^T`.

Reciprocals of zero are zero, as everywhere in Mathlib, so the updates are defined for all
arguments. For instance, both direct updates return $`B` when $`s = 0`. The updates are rational
expressions in the entries, so they are stated over an arbitrary field $`\mathbb{k}`; quasi-Newton
methods use $`\mathbb{k} = \mathbb{R}`.

The inverse form of each method is the direct form of the other method with $`s` and $`y`
interchanged, and the file defines it in this way. This duality turns the secant equations of
the direct updates into the inverse secant equations, and the symmetry of the direct updates into
that of the inverse updates.

The DFP update is also the congruence $`Q^T B Q` of $`B` by $`Q = 1 - \rho s y^T` plus the rank-one
term $`\rho y y^T`. Its quadratic form is therefore $`x^T B_+ x = z^T B z + \rho (y^T x)^2` with
$`z = Q x`, which is what positive definiteness of the update rests on.

## Main definitions

* {forward}`Matrix.bfgsUpdate`, {forward}`Matrix.bfgsInvUpdate`: the BFGS update of a Hessian
  approximation and of an inverse Hessian approximation.
* {forward}`Matrix.dfpUpdate`, {forward}`Matrix.dfpInvUpdate`: the DFP update of a Hessian
  approximation and of an inverse Hessian approximation.

## Main results

* {forward}`Matrix.bfgsUpdate_mulVec`, {forward}`Matrix.dfpUpdate_mulVec`: the secant equations
  $`B_+ s = y`.
* {forward}`Matrix.bfgsInvUpdate_eq_dfpUpdate`, {forward}`Matrix.dfpInvUpdate_eq_bfgsUpdate`: the
  duality between the two methods.
* {forward}`Matrix.bfgsInvUpdate_mulVec`, {forward}`Matrix.dfpInvUpdate_mulVec`: the inverse secant
  equations $`H_+ y = s`.
* {forward}`Matrix.IsSymm.bfgsUpdate`, {forward}`Matrix.IsSymm.dfpUpdate`,
  {forward}`Matrix.IsSymm.bfgsInvUpdate`, {forward}`Matrix.IsSymm.dfpInvUpdate`: the updates of a
  symmetric matrix are symmetric.
* {forward}`Matrix.bfgsUpdate_zero`, {forward}`Matrix.dfpUpdate_zero`: with the step $`s = 0` both
  direct updates return $`B`.
* {forward}`Matrix.bfgsInvUpdate_zero`, {forward}`Matrix.dfpInvUpdate_zero`: with the gradient
  change $`y = 0` both inverse updates return $`H`.
* {forward}`Matrix.dfpUpdate_eq_transpose_mul_mul_add`: the DFP update is $`Q^T B Q + \rho y y^T`
  with $`Q = 1 - \rho s y^T`.
* {forward}`Matrix.dotProduct_dfpUpdate_mulVec`: the quadratic form of the DFP update,
  $`x^T B_+ x = z^T B z + \rho (y^T x)^2` with $`z = x - \rho (y^T x) s`.

## References

* J. E. Dennis and J. J. Moré, _Quasi-Newton methods, motivation and theory_, SIAM Review 19
  (1977), 46-89: equations (7.18), (7.19) and (7.25), Theorem 7.8, and the duality (7.30).
-/

public section

namespace Matrix

variable {𝕜 ι : Type*} [Field 𝕜] [Fintype ι]

/-- The BFGS update $`B - (s^T B s)^{-1} (B s)(s^T B) + (y^T s)^{-1} y y^T` of a Hessian
approximation {lean}`B` along a step {lean}`s` with gradient change {lean}`y`. -/
def bfgsUpdate (B : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) + (y ⬝ᵥ s)⁻¹ • vecMulVec y y

variable [DecidableEq ι] in
/-- The DFP update $`(1 - \rho y s^T) B (1 - \rho s y^T) + \rho y y^T`, with $`\rho = (y^T s)^{-1}`,
of a Hessian approximation {lean}`B` along a step {lean}`s` with gradient change {lean}`y`. -/
def dfpUpdate (B : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
    (y ⬝ᵥ s)⁻¹ • vecMulVec y y

variable [DecidableEq ι] in
/-- The BFGS update $`(1 - \rho s y^T) H (1 - \rho y s^T) + \rho s s^T`, with
$`\rho = (y^T s)^{-1}`, of an inverse Hessian approximation {lean}`H` along a step {lean}`s` with
gradient change {lean}`y`. It is the DFP update with {lean}`s` and {lean}`y` interchanged. -/
def bfgsInvUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  dfpUpdate H y s

/-- The DFP update $`H - (y^T H y)^{-1} (H y)(y^T H) + (s^T y)^{-1} s s^T` of an inverse Hessian
approximation {lean}`H` along a step {lean}`s` with gradient change {lean}`y`. It is the BFGS update
with {lean}`s` and {lean}`y` interchanged. -/
def dfpInvUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) : Matrix ι ι 𝕜 :=
  bfgsUpdate H y s

section Defs

variable (B H : Matrix ι ι 𝕜) (s y : ι → 𝕜)

/-- The defining formula of {name}`bfgsUpdate`. -/
theorem bfgsUpdate_def : bfgsUpdate B s y =
    B - (s ⬝ᵥ (B *ᵥ s))⁻¹ • vecMulVec (B *ᵥ s) (s ᵥ* B) + (y ⬝ᵥ s)⁻¹ • vecMulVec y y := (rfl)

variable [DecidableEq ι] in
/-- The defining formula of {name}`dfpUpdate`. -/
theorem dfpUpdate_def : dfpUpdate B s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec y y := (rfl)

variable [DecidableEq ι] in
/-- The DFP update is a congruence of {lean}`B` plus a rank-one term: with $`\rho = (y^T s)^{-1}`
and $`Q = 1 - \rho s y^T`, $`\operatorname{dfpUpdate}(B, s, y) = Q^T B Q + \rho y y^T`. -/
theorem dfpUpdate_eq_transpose_mul_mul_add : dfpUpdate B s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y)ᵀ * B * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec y y := by
  rw [dfpUpdate_def]
  simp only [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

variable [DecidableEq ι] in
/-- The explicit formula of {name}`bfgsInvUpdate`. -/
theorem bfgsInvUpdate_def : bfgsInvUpdate H s y =
    (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) * H * (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec y s) +
      (y ⬝ᵥ s)⁻¹ • vecMulVec s s := by
  rw [bfgsInvUpdate, dfpUpdate_def, dotProduct_comm s y]

/-- The explicit formula of {name}`dfpInvUpdate`. -/
theorem dfpInvUpdate_def : dfpInvUpdate H s y =
    H - (y ⬝ᵥ (H *ᵥ y))⁻¹ • vecMulVec (H *ᵥ y) (y ᵥ* H) + (s ⬝ᵥ y)⁻¹ • vecMulVec s s := by
  rw [dfpInvUpdate, bfgsUpdate_def]

end Defs

/-! ### Duality -/

variable [DecidableEq ι] in
/-- The inverse BFGS update is the DFP update with the step and the gradient change
interchanged. -/
theorem bfgsInvUpdate_eq_dfpUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    bfgsInvUpdate H s y = dfpUpdate H y s := (rfl)

/-- The inverse DFP update is the BFGS update with the step and the gradient change
interchanged. -/
theorem dfpInvUpdate_eq_bfgsUpdate (H : Matrix ι ι 𝕜) (s y : ι → 𝕜) :
    dfpInvUpdate H s y = bfgsUpdate H y s := (rfl)

/-! ### The secant equations -/

/-- The secant equation for the BFGS update: if $`s^T y \ne 0` and $`s^T B s \ne 0`, then
{lean}`bfgsUpdate B s y` sends {lean}`s` to {lean}`y`. -/
@[simp]
theorem bfgsUpdate_mulVec (B : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hsBs : s ⬝ᵥ (B *ᵥ s) ≠ 0) : bfgsUpdate B s y *ᵥ s = y := by
  have := dotProduct_comm s y ▸ hsy
  simp [bfgsUpdate_def, add_mulVec, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    ← dotProduct_mulVec, smul_smul, hsBs, this]

variable [DecidableEq ι] in
/-- The secant equation for the DFP update: if $`s^T y \ne 0`, then {lean}`dfpUpdate B s y` sends
{lean}`s` to {lean}`y`, for every square matrix {lean}`B`. -/
@[simp]
theorem dfpUpdate_mulVec (B : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0) :
    dfpUpdate B s y *ᵥ s = y := by
  have := dotProduct_comm s y ▸ hsy
  simp [dfpUpdate_def, add_mulVec, ← mulVec_mulVec, one_sub_smul_vecMulVec_mulVec, smul_mulVec,
    vecMulVec_mulVec, smul_smul, this]

variable [DecidableEq ι] in
/-- The inverse secant equation for the inverse BFGS update: if $`s^T y \ne 0`, then
{lean}`bfgsInvUpdate H s y` sends {lean}`y` to {lean}`s`, for every square matrix {lean}`H`. -/
@[simp]
theorem bfgsInvUpdate_mulVec (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0) :
    bfgsInvUpdate H s y *ᵥ y = s := by
  rw [bfgsInvUpdate_eq_dfpUpdate, dfpUpdate_mulVec H (dotProduct_comm s y ▸ hsy)]

/-- The inverse secant equation for the inverse DFP update: if $`s^T y \ne 0` and $`y^T H y \ne 0`,
then {lean}`dfpInvUpdate H s y` sends {lean}`y` to {lean}`s`. -/
@[simp]
theorem dfpInvUpdate_mulVec (H : Matrix ι ι 𝕜) {s y : ι → 𝕜} (hsy : s ⬝ᵥ y ≠ 0)
    (hyHy : y ⬝ᵥ (H *ᵥ y) ≠ 0) : dfpInvUpdate H s y *ᵥ y = s := by
  rw [dfpInvUpdate_eq_bfgsUpdate, bfgsUpdate_mulVec H (dotProduct_comm s y ▸ hsy) hyHy]

/-! ### The step zero and the gradient change zero -/

/-- With the step $`s = 0` the BFGS update returns {lean}`B`, since both reciprocals vanish. -/
@[simp]
theorem bfgsUpdate_zero (B : Matrix ι ι 𝕜) (y : ι → 𝕜) : bfgsUpdate B 0 y = B := by
  simp [bfgsUpdate_def]

variable [DecidableEq ι] in
/-- With the step $`s = 0` the DFP update returns {lean}`B`, since the reciprocal vanishes. -/
@[simp]
theorem dfpUpdate_zero (B : Matrix ι ι 𝕜) (y : ι → 𝕜) : dfpUpdate B 0 y = B := by
  simp [dfpUpdate_def]

variable [DecidableEq ι] in
/-- With the gradient change $`y = 0` the inverse BFGS update returns {lean}`H`. -/
@[simp]
theorem bfgsInvUpdate_zero (H : Matrix ι ι 𝕜) (s : ι → 𝕜) : bfgsInvUpdate H s 0 = H := by
  rw [bfgsInvUpdate_eq_dfpUpdate, dfpUpdate_zero]

/-- With the gradient change $`y = 0` the inverse DFP update returns {lean}`H`. -/
@[simp]
theorem dfpInvUpdate_zero (H : Matrix ι ι 𝕜) (s : ι → 𝕜) : dfpInvUpdate H s 0 = H := by
  rw [dfpInvUpdate_eq_bfgsUpdate, bfgsUpdate_zero]

/-! ### Symmetry -/

/-- The BFGS update of a symmetric matrix is symmetric. -/
theorem IsSymm.bfgsUpdate {B : Matrix ι ι 𝕜} (hB : B.IsSymm) (s y : ι → 𝕜) :
    (B.bfgsUpdate s y).IsSymm := by
  have hBs : s ᵥ* B = B *ᵥ s := by rw [← vecMul_transpose, hB.eq]
  rw [bfgsUpdate_def, hBs]
  exact (hB.sub ((isSymm_vecMulVec_self _).smul _)).add ((isSymm_vecMulVec_self y).smul _)

variable [DecidableEq ι] in
/-- The DFP update of a symmetric matrix is symmetric. -/
theorem IsSymm.dfpUpdate {B : Matrix ι ι 𝕜} (hB : B.IsSymm) (s y : ι → 𝕜) :
    (B.dfpUpdate s y).IsSymm := by
  have hQ := hB.mul_mul_transpose (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y)ᵀ
  rw [transpose_transpose] at hQ
  rw [dfpUpdate_eq_transpose_mul_mul_add]
  exact hQ.add ((isSymm_vecMulVec_self y).smul _)

variable [DecidableEq ι] in
/-- The inverse BFGS update of a symmetric matrix is symmetric. -/
theorem IsSymm.bfgsInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (s y : ι → 𝕜) :
    (H.bfgsInvUpdate s y).IsSymm := by
  rw [bfgsInvUpdate_eq_dfpUpdate]
  exact hH.dfpUpdate y s

/-- The inverse DFP update of a symmetric matrix is symmetric. -/
theorem IsSymm.dfpInvUpdate {H : Matrix ι ι 𝕜} (hH : H.IsSymm) (s y : ι → 𝕜) :
    (H.dfpInvUpdate s y).IsSymm := by
  rw [dfpInvUpdate_eq_bfgsUpdate]
  exact hH.bfgsUpdate y s

/-! ### The quadratic form of the DFP update -/

variable [DecidableEq ι] in
/-- The quadratic form of the DFP update: with $`\rho = (y^T s)^{-1}` and $`z = x - \rho (y^T x) s`,
$`x^T` ({lean}`dfpUpdate B s y`) $`x = z^T B z + \rho (y^T x)^2`. -/
theorem dotProduct_dfpUpdate_mulVec (B : Matrix ι ι 𝕜) (s y x : ι → 𝕜) :
    x ⬝ᵥ (dfpUpdate B s y *ᵥ x) =
      (x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s) ⬝ᵥ (B *ᵥ (x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s)) +
        (y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x) ^ 2 := by
  -- The congruence term is `(Q x)ᵀ B (Q x)` by `dotProduct_transpose_mul_mul_mulVec`,
  -- with `Q x = z`.
  have hQx : (1 - (y ⬝ᵥ s)⁻¹ • vecMulVec s y) *ᵥ x = x - ((y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x)) • s := by
    rw [one_sub_smul_vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  -- The rank-one term.
  have hyy : x ⬝ᵥ (((y ⬝ᵥ s)⁻¹ • vecMulVec y y) *ᵥ x) = (y ⬝ᵥ s)⁻¹ * (y ⬝ᵥ x) ^ 2 := by
    simp only [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x y]
    ring
  rw [dfpUpdate_eq_transpose_mul_mul_add, add_mulVec, dotProduct_add]
  rw [dotProduct_transpose_mul_mul_mulVec, hQx, hyy]

end Matrix
