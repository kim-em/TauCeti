/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import scripts.DocRoles

set_option doc.verso true

/-!
# Similitudes of the standard alternating form in {forward_lean}`Fin (m + m)` coordinates

A matrix $`M` is a similitude of the standard alternating form $`J_m` =
{forward_lean}`TauCeti.JFin m R` with multiplier $`r` when $`M J_m M^T = r J_m`. This file records
two facts about this condition. Since $`J_m^2 = -1`, the row convention $`M J_m M^T = r J_m` and the
column convention $`M^T J_m M = r J_m` agree for a unit multiplier. In rank two, $`m = 1`, the
multiplier is forced to be the determinant: this is {name}`Matrix.transpose_mul_J_mul_eq_smul_iff`
({module}`TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier`), read through the reindexing along
{name}`finSumFinEquiv` that defines $`J_m`.

## Main results

* {forward}`TauCeti.transpose_mul_JFin_mul_eq_smul`: a similitude $`M J_m M^T = r J_m` with unit
  multiplier is one in the column form $`M^T J_m M = r J_m`.
* {forward}`TauCeti.mul_JFin_mul_transpose_eq_smul_iff`: the similitude condition read in
  {forward_lean}`Fin m ⊕ Fin m` coordinates.
* {forward}`TauCeti.mul_JFin_one_mul_transpose_eq_smul_iff`: in rank two, $`M J_1 M^T = d J_1`
  exactly when $`\det M = d`; the case $`d = \det M` is
  {name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne")}`Matrix.mul_JFin_one_mul_transpose_eq_det_smul`.
-/

public section

open Matrix

namespace TauCeti

variable {m : ℕ} {R : Type*} [CommRing R]

/-- *The column form of the similitude condition*: if $`M J_m M^T = r J_m` with {lean}`r` a unit,
then $`M^T J_m M = r J_m`. -/
theorem transpose_mul_JFin_mul_eq_smul {M : Matrix (Fin (m + m)) (Fin (m + m)) R} (r : Rˣ)
    (h : M * JFin m R * Mᵀ = (r : R) • JFin m R) :
    Mᵀ * JFin m R * M = (r : R) • JFin m R :=
  Matrix.transpose_mul_mul_eq_smul_of_mul_mul_transpose_eq_smul (JFin_mul_self m R) r h

/-- The similitude condition $`M J_m M^T = d J_m` is Mathlib's $`A^T J A = d J` for $`A = M^T` read
in {lean}`Fin m ⊕ Fin m` coordinates. -/
theorem mul_JFin_mul_transpose_eq_smul_iff {M : Matrix (Fin (m + m)) (Fin (m + m)) R} {d : R} :
    M * JFin m R * Mᵀ = d • JFin m R ↔
      (Mᵀ.submatrix finSumFinEquiv finSumFinEquiv)ᵀ * J (Fin m) R *
          Mᵀ.submatrix finSumFinEquiv finSumFinEquiv = d • J (Fin m) R := by
  rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, ← JFin_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  -- `(d • X).submatrix e e` is `d • X.submatrix e e` by `Matrix.submatrix_smul`, which is `rfl`.
  exact (Matrix.submatrix_injective finSumFinEquiv.surjective
    finSumFinEquiv.surjective).eq_iff.symm

/-- *In rank two the similitude multiplier is the determinant*: $`M J_1 M^T = d J_1` exactly when
{lean}`det M = d`. This is {name}`Matrix.transpose_mul_J_mul_eq_smul_iff` read through the
reindexing. -/
theorem mul_JFin_one_mul_transpose_eq_smul_iff
    {M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R} {d : R} :
    M * JFin 1 R * Mᵀ = d • JFin 1 R ↔ M.det = d := by
  rw [mul_JFin_mul_transpose_eq_smul_iff, Matrix.transpose_mul_J_mul_eq_smul_iff,
    Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

end TauCeti
