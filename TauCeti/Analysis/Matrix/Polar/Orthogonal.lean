/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Orthogonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The polar decomposition of an orthogonal matrix

Over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, an invertible matrix factors uniquely as
$`A = P U` with $`P = \sqrt{A A^H}` positive definite and $`U` unitary
({name}`Matrix.GeneralLinearGroup.existsUnique_posDef_mul_unitary`). This file shows that both
factors of a transpose-orthogonal matrix, $`A^T A = 1`, are again orthogonal.

The proof uses only the uniqueness of the polar decomposition. Inverse transpose is an automorphism
of $`\operatorname{GL} n \mathbb{k}` fixing $`A`, so $`A = (P^{-1})^T (U^{-1})^T`. The matrix
$`(P^{-1})^T` is positive definite, being the transpose of the inverse of a positive definite
matrix, and $`(U^{-1})^T = (U^H)^T` is unitary. By uniqueness $`U = (U^{-1})^T` and
$`P = (P^{-1})^T`, which say that $`U` and $`P` are orthogonal.

Over $`\mathbb{C}` this is the statement that the polar decomposition of $`O(n, \mathbb{C})` takes
place inside $`O(n, \mathbb{C})`: its unitary factor lies in $`O(n, \mathbb{C}) \cap U(n)`, which is
the real orthogonal group $`O(n)`, and its positive factor in $`O(n, \mathbb{C})`. It is the input
for the maximal compactness of $`O(n)` in $`O(n, \mathbb{C})`. Over $`\mathbb{R}` the unitary factor
is orthogonal by definition, and the content is that the positive factor is orthogonal too.

## Main results

* {forward}`TauCeti.GLOrthogonal.toUnits_polarUnitary_mem`: the unitary factor of an orthogonal
  matrix is orthogonal.
* {forward}`TauCeti.GLOrthogonal.transpose_sqrt_mul_star_mul_self`: the positive factor $`P` of an
  orthogonal matrix satisfies $`P^T P = 1`.
* {forward}`TauCeti.GLSpecialOrthogonal.toUnits_polarUnitary_mem`: the unitary factor of a special
  orthogonal matrix is special orthogonal.

## References

* Brian C. Hall, _Lie Groups, Lie Algebras, and Representations_, second edition, Graduate Texts
  in Mathematics 222, Springer, 2015, Section 2.5.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

namespace GLOrthogonal

/-- *The unitary polar factor of an orthogonal matrix is orthogonal.* If $`A = P U` is the polar
decomposition of a matrix with $`A^T A = 1`, then $`U^T U = 1` as well. -/
theorem toUnits_polarUnitary_mem {A : GL n 𝕜} (hA : A ∈ GLOrthogonal n 𝕜) :
    Unitary.toUnits (Units.polarUnitary A) ∈ GLOrthogonal n 𝕜 := by
  set U := Units.polarUnitary A
  set P : GL n 𝕜 := A * (Unitary.toUnits U)⁻¹
  -- Inverse transpose fixes `A = P U`, so `A = (P⁻¹)ᵀ (U⁻¹)ᵀ`.
  have hmul : ((inverseTranspose P : GL n 𝕜) : Matrix n n 𝕜) *
      (inverseTranspose (Unitary.toUnits U) : GL n 𝕜) = A := by
    rw [← Units.val_mul, ← map_mul, inv_mul_cancel_right, inverseTranspose_eq hA]
  -- The second factor `(U⁻¹)ᵀ = (Uᴴ)ᵀ` is unitary.
  have hV : ((inverseTranspose (Unitary.toUnits U) : GL n 𝕜) : Matrix n n 𝕜) ∈
      unitary (Matrix n n 𝕜) := by
    rw [coe_inverseTranspose, Unitary.val_inv_toUnits_apply]
    exact transpose_mem_unitaryGroup_iff.mpr (U⁻¹).property
  -- The first factor `(P⁻¹)ᵀ` is positive, `P` being positive definite.
  have hQ : 0 ≤ ((inverseTranspose P : GL n 𝕜) : Matrix n n 𝕜) := by
    rw [coe_inverseTranspose, GeneralLinearGroup.coe_inv, coe_mul_inv_toUnits_polarUnitary]
    exact nonneg_iff_posSemidef.mpr (posDef_sqrt_mul_star A).posSemidef.inv.transpose
  -- By uniqueness of the polar decomposition, `U = (U⁻¹)ᵀ`.
  have hU := Units.polarUnitary_eq_of_mul_eq A hQ (v := ⟨_, hV⟩) hmul
  rw [mem_iff_inverseTranspose_eq, Units.ext_iff, Unitary.val_toUnits_apply]
  exact congrArg Subtype.val hU.symm

/-- *The positive polar factor of an orthogonal matrix is orthogonal.* If $`A = P U` is the polar
decomposition of a matrix with $`A^T A = 1`, then $`P^T P = 1`. -/
theorem transpose_sqrt_mul_star_mul_self {A : GL n 𝕜} (hA : A ∈ GLOrthogonal n 𝕜) :
    (CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)))ᵀ *
      CFC.sqrt ((A : Matrix n n 𝕜) * star (A : Matrix n n 𝕜)) = 1 := by
  rw [← coe_mul_inv_toUnits_polarUnitary, ← mem_iff]
  exact mul_mem hA (inv_mem (toUnits_polarUnitary_mem hA))

end GLOrthogonal

namespace GLSpecialOrthogonal

/-- *The unitary polar factor of a special orthogonal matrix is special orthogonal.* -/
theorem toUnits_polarUnitary_mem {A : GL n 𝕜} (hA : A ∈ GLSpecialOrthogonal n 𝕜) :
    Unitary.toUnits (Units.polarUnitary A) ∈ GLSpecialOrthogonal n 𝕜 := by
  rw [mem_iff] at hA ⊢
  exact ⟨GLOrthogonal.toUnits_polarUnitary_mem hA.1, det_polarUnitary_of_det_eq_one A hA.2⟩

end GLSpecialOrthogonal

end TauCeti
