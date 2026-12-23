/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Analysis.Matrix.Rpow
public import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar decomposition of an invertible matrix

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, every invertible matrix
$`A : \operatorname{GL} n \mathbb{k}` factors uniquely as $`A = P U` with $`P` positive definite and
$`U` unitary (orthogonal when $`\mathbb{k} = \mathbb{R}`): $`P = \sqrt{A A^H}` is the square root of
the continuous functional calculus and $`U` = {name}`Units.polarUnitary` applied to $`A`. This file
specializes the polar decomposition of invertible elements in
{module}`TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Polar.Basic` to matrices,
where the positive factor is positive definite, and computes the determinants of both factors:
$`\det P = \|\det A\|` and $`\det U = \det A / \|\det A\|`.

In particular, for $`A` of determinant one, as in $`\operatorname{SL}(n, \mathbb{C})` or
$`\operatorname{SL}(n, \mathbb{R})`, both factors have determinant one, and so does every real power
$`P^s` of the positive factor.

The decomposition also commutes with the inverse-transpose automorphism $`A \mapsto (A^{-1})^T` of
$`\operatorname{GL} n \mathbb{k}`: since $`(A^{-1})^T = (P^{-1})^T (U^\star)^T` with $`(P^{-1})^T`
positive definite and $`(U^\star)^T` unitary, these are its two factors, and $`(U^\star)^T` is the
entrywise conjugate of $`U`. Together with the unitary equivariance
{name}`Units.polarUnitary_unitary_mul_mul_unitary`, this shows that a matrix group cut out by an
equation $`(A^{-1})^T = W A W^\star` with $`W` unitary, such as the complex orthogonal group
($`W = 1`) or the symplectic group ($`W = J`), contains the polar factors of its elements.

## Main results

* {forward}`Matrix.GeneralLinearGroup.posDef_sqrt_mul_star`,
  {forward}`Matrix.GeneralLinearGroup.posDef_sqrt_star_mul`: the positive factors $`\sqrt{A A^H}`
  and $`\sqrt{A^H A}` of the left and right polar decompositions are positive definite.
* {forward}`Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary`: existence and uniqueness of
  the polar decomposition $`A = P U` with $`P` positive definite and $`U` unitary.
* {forward}`Matrix.GeneralLinearGroup.coe_mul_inv_toUnits_polarUnitary`: the positive factor is
  $`A U^{-1}`.
* {forward}`Matrix.det_mul_star`: the determinant of $`A A^H` is $`\|\det A\|^2`.
* {forward}`Matrix.det_sqrt_mul_star`, {forward}`Matrix.GeneralLinearGroup.det_polarUnitary`: the
  determinants of the two factors; the first holds for every square matrix, as does its right-hand
  counterpart {forward}`Matrix.det_sqrt_star_mul`.
* {forward}`Matrix.GeneralLinearGroup.exists_scalar_mul_mul_toGL_eq`: every invertible matrix is a
  scalar times a unitary matrix times a matrix of determinant one.
* {forward}`Matrix.GeneralLinearGroup.det_rpow_sqrt_mul_star_of_det_eq_one`,
  {forward}`Matrix.GeneralLinearGroup.det_polarUnitary_of_det_eq_one`: for $`\det A = 1`, every real
  power of the positive factor, and the unitary factor, have determinant one.
* {forward}`Matrix.GeneralLinearGroup.sqrt_inverseTranspose`,
  {forward}`Matrix.GeneralLinearGroup.polarUnitary_inverseTranspose`: the positive factor of
  $`(A^{-1})^T` is $`(P^{-1})^T` and its unitary factor is the entrywise conjugate of $`U`.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5.
-/

public section

noncomputable section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The determinant of $`A A^H` is {lean}`‖det A‖ ^ 2`. -/
theorem det_mul_star (A : Matrix n n 𝕜) : (A * star A).det = (‖A.det‖ : 𝕜) ^ 2 := by
  rw [det_mul, star_eq_conjTranspose, det_conjTranspose, RCLike.star_def, RCLike.mul_conj]

/-- The determinant of the positive factor $`\sqrt{A A^H}` of the polar decomposition is
{lean}`‖det A‖`; this holds for every square matrix {lean}`A`, invertible or not. -/
theorem det_sqrt_mul_star (A : Matrix n n 𝕜) : (CFC.sqrt (A * star A)).det = ‖A.det‖ := by
  have hAA : (A * star A).PosSemidef := nonneg_iff_posSemidef.1 (mul_star_self_nonneg _)
  rw [CFC.sqrt_eq_rpow, hAA.det_rpow, det_mul_star, ← RCLike.ofReal_pow, RCLike.ofReal_re,
    ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]

/-- The determinant of the right positive factor $`\sqrt{A^H A}` is {lean}`‖det A‖`; this holds for
every square matrix {lean}`A`, invertible or not. -/
theorem det_sqrt_star_mul (A : Matrix n n 𝕜) : (CFC.sqrt (star A * A)).det = ‖A.det‖ := by
  simpa [star_eq_conjTranspose, det_conjTranspose] using det_sqrt_mul_star (star A)

namespace GeneralLinearGroup

variable (A : GL n 𝕜)

/-- The positive factor $`\sqrt{A A^H}` of the polar decomposition of an invertible matrix is
positive definite. -/
theorem posDef_sqrt_mul_star : (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜))).PosDef :=
  isStrictlyPositive_iff_posDef.1 (Units.isStrictlyPositive_sqrt_mul_star A)

/-- The positive factor $`\sqrt{A^H A}` of the right polar decomposition of an invertible matrix is
positive definite. -/
theorem posDef_sqrt_star_mul : (CFC.sqrt (star (A : Matrix n n 𝕜) * (A : Matrix n n 𝕜))).PosDef :=
  isStrictlyPositive_iff_posDef.1 (Units.isStrictlyPositive_sqrt_star_mul A)

/-- *The polar decomposition of an invertible matrix.* Every {lean}`A : GL n 𝕜` is uniquely a
product $`P U` of a positive definite matrix $`P` and a unitary matrix $`U`; over $`\mathbb{R}`,
$`U` is orthogonal. -/
theorem existsUnique_posDef_mul_unitary :
    ∃! PU : Matrix n n 𝕜 × unitaryGroup n 𝕜, PU.1.PosDef ∧ PU.1 * PU.2 = A := by
  refine ⟨(CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)), Units.polarUnitary A),
    ⟨posDef_sqrt_mul_star A, Units.sqrt_mul_star_mul_polarUnitary A⟩, ?_⟩
  rintro ⟨P, U⟩ ⟨hP, h⟩
  exact Prod.ext (Units.sqrt_mul_star_eq_of_mul_eq A hP.posSemidef.nonneg h).symm
    (Units.polarUnitary_eq_of_mul_eq A hP.posSemidef.nonneg h).symm

/-- The positive factor $`\sqrt{A A^H}` of the polar decomposition $`A = P U` is $`A U^{-1}`,
computed in {lean}`GL n 𝕜`. -/
theorem coe_mul_inv_toUnits_polarUnitary :
    ((A * (Unitary.toUnits (Units.polarUnitary A))⁻¹ : GL n 𝕜) : Matrix n n 𝕜) =
      CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)) := by
  apply (Unitary.mul_left_inj (Units.polarUnitary A)).mp
  rw [Units.sqrt_mul_star_mul_polarUnitary]
  exact congrArg Units.val (inv_mul_cancel_right A (Unitary.toUnits (Units.polarUnitary A)))

/-- The determinant of the unitary factor of {lean}`A` is $`\det A / \|\det A\|`. -/
theorem det_polarUnitary :
    ((Units.polarUnitary A : unitaryGroup n 𝕜) : Matrix n n 𝕜).det =
      (A : Matrix n n 𝕜).det / ‖(A : Matrix n n 𝕜).det‖ := by
  have hdet : ((‖(A : Matrix n n 𝕜).det‖ : ℝ) : 𝕜) ≠ 0 := by
    simpa using (A.isUnit.map detMonoidHom).ne_zero
  rw [eq_div_iff hdet, mul_comm, ← det_sqrt_mul_star, ← det_mul,
    Units.sqrt_mul_star_mul_polarUnitary]

/-- For {lean}`det A = 1`, every real power of the positive factor $`\sqrt{A A^H}` has determinant
one. -/
theorem det_rpow_sqrt_mul_star_of_det_eq_one (hA : (A : Matrix n n 𝕜).det = 1) (s : ℝ) :
    (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)) ^ s).det = 1 := by
  rw [(posDef_sqrt_mul_star A).posSemidef.det_rpow, det_sqrt_mul_star, hA]
  simp

/-- For {lean}`det A = 1`, the unitary factor of {lean}`A` has determinant one. -/
theorem det_polarUnitary_of_det_eq_one (hA : (A : Matrix n n 𝕜).det = 1) :
    ((Units.polarUnitary A : unitaryGroup n 𝕜) : Matrix n n 𝕜).det = 1 := by
  rw [det_polarUnitary, hA]
  simp

/-- The inverse transpose $`(A^{-1})^T` is the product of the positive definite matrix $`(P^{-1})^T`
and the entrywise conjugate of the unitary factor $`U` of $`A = P U`. -/
private theorem inv_transpose_sqrt_mul_map_star_polarUnitary :
    (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)))⁻¹ᵀ *
        (UnitaryGroup.map_star (Units.polarUnitary A) : Matrix n n 𝕜) =
      (inverseTranspose A : Matrix n n 𝕜) := by
  set P := CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜))
  set U := Units.polarUnitary A
  have hPU : P * U = A := Units.sqrt_mul_star_mul_polarUnitary A
  have hU : (U : Matrix n n 𝕜)⁻¹ = star (U : Matrix n n 𝕜) :=
    inv_eq_left_inv (Unitary.star_mul_self_of_mem U.property)
  -- `(A⁻¹)ᵀ = ((P U)⁻¹)ᵀ = (U⋆ P⁻¹)ᵀ = (P⁻¹)ᵀ (U⋆)ᵀ`, and `(U⋆)ᵀ` is the conjugate of `U`
  rw [coe_inverseTranspose, coe_units_inv, ← hPU, mul_inv_rev, hU, transpose_mul,
    star_eq_conjTranspose, conjTranspose_transpose, UnitaryGroup.map_star_coe]

/-- The matrix $`(P^{-1})^T`, for the positive factor $`P` of {lean}`A`, is positive semidefinite.
-/
private theorem inv_transpose_sqrt_mul_star_nonneg :
    0 ≤ (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)))⁻¹ᵀ :=
  nonneg_iff_posSemidef.2 (posDef_sqrt_mul_star A).inv.transpose.posSemidef

/-- *The positive factor of the inverse transpose.* The positive factor of $`(A^{-1})^T` is
$`(P^{-1})^T`, where $`P = \sqrt{A A^H}` is the positive factor of {lean}`A`. -/
theorem sqrt_inverseTranspose :
    CFC.sqrt ((inverseTranspose A : Matrix n n 𝕜) * star (inverseTranspose A : Matrix n n 𝕜)) =
      (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)))⁻¹ᵀ :=
  Units.sqrt_mul_star_eq_of_mul_eq _ (inv_transpose_sqrt_mul_star_nonneg A)
    (inv_transpose_sqrt_mul_map_star_polarUnitary A)

/-- *The unitary factor of the inverse transpose.* The unitary factor of $`(A^{-1})^T` is the
entrywise conjugate of the unitary factor of {lean}`A`; over $`\mathbb{R}` the two coincide. -/
@[simp]
theorem polarUnitary_inverseTranspose :
    Units.polarUnitary (inverseTranspose A) = UnitaryGroup.map_star (Units.polarUnitary A) :=
  Units.polarUnitary_eq_of_mul_eq _ (inv_transpose_sqrt_mul_star_nonneg A)
    (inv_transpose_sqrt_mul_map_star_polarUnitary A)

/-- *Every invertible matrix over $`\mathbb{R}` or $`\mathbb{C}` is a scalar times a unitary matrix
times a matrix of determinant one*: $`A = c V g` with $`c` a scalar matrix, $`V` unitary and
$`g \in \operatorname{SL} n \mathbb{k}`. -/
theorem exists_scalar_mul_mul_toGL_eq :
    ∃ c : 𝕜ˣ, ∃ V ∈ unitarySubgroup (GL n 𝕜), ∃ g : SpecialLinearGroup n 𝕜,
      GeneralLinearGroup.scalar n c * V * SpecialLinearGroup.toGL g = A := by
  have hdet : (A : Matrix n n 𝕜).det ≠ 0 := det_ne_zero A
  set d := ‖(A : Matrix n n 𝕜).det‖ with hd_def
  have hd : 0 < d := norm_pos_iff.mpr hdet
  -- The positive real scalar `r` with `r ^ card n * ‖det A‖ = 1`.
  set r : ℝ := (d ^ (Fintype.card n : ℝ)⁻¹)⁻¹
  have hr : (r : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.mpr (inv_pos.mpr (Real.rpow_pos_of_pos hd _)).ne'
  have hrd : r ^ Fintype.card n * d = 1 := by
    rcases isEmpty_or_nonempty n with hn | hn
    · simp [hd_def]
    · simp [r, inv_pow, Real.rpow_inv_natCast_pow hd.le Fintype.card_ne_zero, hd.ne']
  set U : GL n 𝕜 := Unitary.toUnits (Units.polarUnitary A)
  set s : GL n 𝕜 := GeneralLinearGroup.scalar n (Units.mk0 (r : 𝕜) hr)
  have hdet' : ((s * (U⁻¹ * A) : GL n 𝕜) : Matrix n n 𝕜).det = 1 := by
    -- The unitary factor has determinant `det A / ‖det A‖`, so `U⁻¹ A` has determinant `‖det A‖`.
    have hU : ((U : GL n 𝕜) : Matrix n n 𝕜).det = (A : Matrix n n 𝕜).det / d :=
      det_polarUnitary A
    have hUA : ((U⁻¹ * A : GL n 𝕜) : Matrix n n 𝕜).det = d := by
      simp only [Units.val_mul, coe_units_inv, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hU]
      field_simp
    have hs : (s : Matrix n n 𝕜).det = (r : 𝕜) ^ Fintype.card n := by
      simp [s]
    rw [Units.val_mul, det_mul, hUA, hs]
    exact_mod_cast hrd
  refine ⟨(Units.mk0 (r : 𝕜) hr)⁻¹, U, ?_, ⟨_, hdet'⟩, ?_⟩
  · rw [mem_unitarySubgroup_iff, Units.unitary_eq]
    exact (Units.polarUnitary A).property
  have htoGL : SpecialLinearGroup.toGL (⟨_, hdet'⟩ : SpecialLinearGroup n 𝕜) = s * (U⁻¹ * A) :=
    Units.ext (SpecialLinearGroup.coe_GL_coe_matrix _)
  -- The scalar `s` is central.
  have hs : Commute s U := GeneralLinearGroup.scalar_commute _ U
  rw [htoGL, map_inv, ← mul_assoc, hs.inv_mul_cancel, mul_inv_cancel_left]

end GeneralLinearGroup

end Matrix
