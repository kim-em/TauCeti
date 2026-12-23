/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Level hierarchies and the two-grid matrix

A multigrid method for a linear system {forward_lean (ns := TauCeti.LevelHierarchy)}`A x = b` works
on a hierarchy of levels. Level $`\mathcal{l}` has
{forward_lean (ns := TauCeti.LevelHierarchy)}`size ℓ` unknowns, a system matrix $`A_{\mathcal{l}}`,
a prolongation $`p_{\mathcal{l}}` from level $`\mathcal{l}` to level $`\mathcal{l} + 1`, a
restriction $`r_{\mathcal{l}}` back from level $`\mathcal{l} + 1` to level $`\mathcal{l}`, and a
smoother: the consistent iteration $`x \mapsto x + N_{\mathcal{l}} (b - A_{\mathcal{l}} x)` with
iteration matrix $`S_{\mathcal{l}} = I - N_{\mathcal{l}} A_{\mathcal{l}}`. Level $`0` is the
coarsest.

One two-grid step at the fine level $`\mathcal{l} + 1` applies $`\nu_1` smoothing steps, then the
coarse-grid correction, then $`\nu_2` smoothing steps. When $`A_{\mathcal{l}}` is invertible, the
coarse-grid correction solves the restricted residual equation exactly on level $`\mathcal{l}`. The
error propagation matrix of the step is
$`M^{\mathrm{TG}}(\nu_1, \nu_2) = S_{\mathcal{l}+1}^{\nu_2} (I - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}) S_{\mathcal{l}+1}^{\nu_1}`.

The convergence theory of the two-grid method rests on factoring this matrix through
$`A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}`, whose norm is
controlled by the approximation property, and $`A_{\mathcal{l}+1} S_{\mathcal{l}+1}^{\nu_1}`, whose
norm is controlled by the smoothing property. This file proves that factorization when
$`A_{\mathcal{l}+1}` is invertible. Everything here is algebraic and holds over any commutative
ring; $`A^{-1}` is Mathlib's {name}`Matrix.inv`, which is $`0` at a singular matrix.

## Main definitions

* {forward}`TauCeti.LevelHierarchy`: the sizes, system matrices, prolongations, restrictions and the
  approximate inverses $`N_{\mathcal{l}} \approx A_{\mathcal{l}}^{-1}` defining the smoothers of a
  multigrid hierarchy.
* {forward}`TauCeti.LevelHierarchy.smoother`: the smoothing iteration matrix
  $`S_{\mathcal{l}} = I - N_{\mathcal{l}} A_{\mathcal{l}}`.
* {forward}`TauCeti.LevelHierarchy.coarseCorrection`: the coarse-grid correction matrix
  $`I - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}` at the fine level
  $`\mathcal{l} + 1`.
* {forward}`TauCeti.LevelHierarchy.twoGridMatrix`: the two-grid iteration matrix
  $`M^{\mathrm{TG}}(\nu_1, \nu_2)`.

## Main results

* {forward}`TauCeti.LevelHierarchy.coarseCorrection_eq_sub_mul`: if $`A_{\mathcal{l}+1}` is
  invertible, the coarse-grid correction is
  $`(A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) A_{\mathcal{l}+1}`.
* {forward}`TauCeti.LevelHierarchy.twoGridMatrix_eq`: if $`A_{\mathcal{l}+1}` is invertible,
  $`M^{\mathrm{TG}}(\nu_1, \nu_2) = S^{\nu_2} (A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) (A_{\mathcal{l}+1} S^{\nu_1})`.
* {forward}`TauCeti.LevelHierarchy.twoGridMatrix_zero_eq`: with no post-smoothing,
  $`M^{\mathrm{TG}}(\nu, 0) = (A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) (A_{\mathcal{l}+1} S^{\nu})`.

## References

* Wolfgang Hackbusch, _Iterative Solution of Large Sparse Systems of Equations_, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: (11.21) and (11.22a), Lemma 11.11 and (11.23),
  p. 274, for the two-grid matrix, and the proof of Theorem 11.35, p. 301, for its factorization.
* The same factorization $`(1 - B A) S^{\nu} = (A^{-1} - B) (A S^{\nu})`, for a unit
  {forward (full := TauCeti.LevelHierarchy.A)}`A` of a normed ring, appears in the proof of its
  two-grid norm bound lemma in Bastiaan J. Braams's lean-NASC, [NASC/Multilevel.lean][Multilevel] at
  commit 609a366 (https://github.com/bjbraams/lean-NASC).

[Multilevel]: https://github.com/bjbraams/lean-NASC/blob/609a3666274affdcb167952718103215fe94431e/NASC/Multilevel.lean
-/

public section

namespace TauCeti

/-- A multigrid hierarchy over the scalars {lean}`R`. Level $`\mathcal{l}` has
{forward_lean (ns := TauCeti.LevelHierarchy)}`size ℓ` unknowns and system matrix $`A \mathcal{l}`;
{forward_lean (ns := TauCeti.LevelHierarchy)}`prol ℓ` maps level $`\mathcal{l}` to level
$`\mathcal{l} + 1`, {forward_lean (ns := TauCeti.LevelHierarchy)}`restr ℓ` maps level
$`\mathcal{l} + 1` back to level $`\mathcal{l}`, and the smoother at level $`\mathcal{l}` is the
consistent iteration $`x \mapsto x + N(\mathcal{l}) (b - A(\mathcal{l}) x)`. Level $`0` is the
coarsest. -/
structure LevelHierarchy (R : Type*) where
  /-- The number of unknowns at level $`\mathcal{l}`. -/
  size : ℕ → ℕ
  /-- The system matrix at level {lean}`ℓ`. -/
  A : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size ℓ)) R
  /-- The prolongation from level {lean}`ℓ` to level $`\mathcal{l} + 1`. -/
  prol : (ℓ : ℕ) → Matrix (Fin (size (ℓ + 1))) (Fin (size ℓ)) R
  /-- The restriction from level $`\mathcal{l} + 1` to level {lean}`ℓ`. -/
  restr : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size (ℓ + 1))) R
  /-- The approximate inverse $`N_{\mathcal{l}} \approx A_{\mathcal{l}}^{-1}` that defines the
  smoother $`x \mapsto x + N_{\mathcal{l}} (b - A_{\mathcal{l}} x)` at level {lean}`ℓ`. -/
  N : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size ℓ)) R

namespace LevelHierarchy

section NonAssocRing

variable {R : Type*} [NonAssocRing R] (H : LevelHierarchy R)

/-- The smoothing iteration matrix $`S_{\mathcal{l}} = I - N_{\mathcal{l}} A_{\mathcal{l}}` at level
{lean}`ℓ`: the error propagation matrix of the consistent iteration
$`x \mapsto x + N_{\mathcal{l}} (b - A_{\mathcal{l}} x)`. -/
def smoother (ℓ : ℕ) : Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) R :=
  1 - H.N ℓ * H.A ℓ

theorem smoother_def (ℓ : ℕ) : H.smoother ℓ = 1 - H.N ℓ * H.A ℓ := (rfl)

end NonAssocRing

section CommRing

variable {R : Type*} [CommRing R] (H : LevelHierarchy R)

/-- The coarse-grid correction matrix
$`I - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}` at the fine level
$`\mathcal{l} + 1`. When $`A_{\mathcal{l}}` is invertible, it is the error propagation matrix of
solving the restricted residual equation exactly on level {lean}`ℓ` and adding the prolongated
solution. Otherwise $`A_{\mathcal{l}}^{-1}` is Mathlib's totalized inverse {name}`Matrix.inv`, which
is $`0` at a singular matrix. -/
noncomputable def coarseCorrection (ℓ : ℕ) :
    Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) R :=
  1 - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)

theorem coarseCorrection_def (ℓ : ℕ) :
    H.coarseCorrection ℓ = 1 - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) := (rfl)

/-- The two-grid iteration matrix
$`M^{\mathrm{TG}}(\nu_1, \nu_2) = S^{\nu_2} (I - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1}) S^{\nu_1}`
at the fine level $`\mathcal{l} + 1`, with {lean}`ν₁` pre-smoothing and {lean}`ν₂` post-smoothing
steps. -/
noncomputable def twoGridMatrix (ν₁ ν₂ ℓ : ℕ) :
    Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) R :=
  H.smoother (ℓ + 1) ^ ν₂ * H.coarseCorrection ℓ * H.smoother (ℓ + 1) ^ ν₁

theorem twoGridMatrix_def (ν₁ ν₂ ℓ : ℕ) :
    H.twoGridMatrix ν₁ ν₂ ℓ =
      H.smoother (ℓ + 1) ^ ν₂ * H.coarseCorrection ℓ * H.smoother (ℓ + 1) ^ ν₁ := (rfl)

/-- Without smoothing steps, the two-grid matrix is the coarse-grid correction matrix. -/
@[simp]
theorem twoGridMatrix_zero_zero (ℓ : ℕ) : H.twoGridMatrix 0 0 ℓ = H.coarseCorrection ℓ := by
  simp [twoGridMatrix_def]

/-- If the fine matrix $`A_{\mathcal{l}+1}` is invertible, the coarse-grid correction factors as
$`I - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}} A_{\mathcal{l}+1} = (A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) A_{\mathcal{l}+1}`.
-/
theorem coarseCorrection_eq_sub_mul (ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.coarseCorrection ℓ =
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * H.A (ℓ + 1) := by
  rw [coarseCorrection_def, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]

/-- If the fine matrix $`A_{\mathcal{l}+1}` is invertible, the two-grid matrix factors as
$`M^{\mathrm{TG}}(\nu_1, \nu_2) = S^{\nu_2} (A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) (A_{\mathcal{l}+1} S^{\nu_1})`.
-/
theorem twoGridMatrix_eq (ν₁ ν₂ ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.twoGridMatrix ν₁ ν₂ ℓ =
      H.smoother (ℓ + 1) ^ ν₂ * ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *
        (H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁) := by
  rw [twoGridMatrix_def, H.coarseCorrection_eq_sub_mul ℓ hA]
  simp only [Matrix.mul_assoc]

/-- With no post-smoothing and an invertible fine matrix $`A_{\mathcal{l}+1}`, the two-grid matrix
factors as
$`M^{\mathrm{TG}}(\nu, 0) = (A_{\mathcal{l}+1}^{-1} - p_{\mathcal{l}} A_{\mathcal{l}}^{-1} r_{\mathcal{l}}) (A_{\mathcal{l}+1} S^{\nu})`.
-/
theorem twoGridMatrix_zero_eq (ν ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.twoGridMatrix ν 0 ℓ =
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *
        (H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν) := by
  rw [H.twoGridMatrix_eq ν 0 ℓ hA, pow_zero, Matrix.one_mul]

end CommRing

end LevelHierarchy

end TauCeti
