/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.E8Coordinates
import Mathlib.Algebra.Order.Star.Rat
import scripts.DocRoles

set_option doc.verso true

/-!
# Exceptional Cartan matrices are of finite type, and the simply-laced ones positive definite

This file proves that the five exceptional Cartan matrices in {name}`TauCeti.DynkinType` are of
finite type, and that the three simply-laced ones are positive definite over $`\mathbb{Q}` -- for
those the constant-one vector is a symmetriser, whose symmetrisation is the Cartan matrix itself
read over $`\mathbb{Q}`, so the Gram model below proves positive definiteness of the Cartan matrix
directly. The proof exhibits each symmetrized Cartan matrix as $`B^{\mathsf{H}} B` for an explicit
rational matrix $`B` and reads off positive definiteness from
{name}`TauCeti.isFiniteType_of_conjTranspose_mul_self_of_det_ne_zero`, or, for $`E_8`, from
{name}`TauCeti.Matrix.posDef_conjTranspose_mul_self_of_isUnit` followed by
{name}`TauCeti.isFiniteType_of_posDef_map_intCast`.

The columns of $`B` are the simple *coroots* $`\alpha_i^\vee = 2 \alpha_i / (\alpha_i, \alpha_i)`,
in orthonormal rational coordinates and up to one common positive scale, rather than the simple
roots themselves. That is forced by the symmetrizer: the symmetrization $`d_i A_{ij}` is symmetric
exactly when $`d_i` is proportional to $`1 / (\alpha_i, \alpha_i)`, and then $`d_i A_{ij}` is
proportional to $`(\alpha_i^\vee, \alpha_j^\vee)`. The two readings agree for the simply-laced
$`E_8`, where all roots have the same length, and differ for $`F_4` and $`G_2`, where a column of
$`B` is longest exactly where the corresponding root is shortest. Node numbering is Bourbaki's
throughout: column $`i` belongs to node $`i` of {name}`TauCeti.DynkinType`.

Only $`E_8` needs a coordinate model among the simply-laced types: the $`E_6` and $`E_7` Cartan
matrices are the principal submatrices of the $`E_8` one on the first six and seven indices, so
{name}`TauCeti.IsFiniteType.submatrix` delivers them. That one model is not tabulated here but taken
from {module}`TauCeti.LinearAlgebra.RootSystem.E8Coordinates`, whose integral table has twice the
simple roots as its rows; halving and transposing it gives the $`B` above. The nonsimply-laced types
use the integral symmetrizers $`(1, 1, 2, 2)` for $`F_4` and $`(3, 1)` for $`G_2`, the inverse root
lengths recorded in
{name (scope := "TauCeti.LinearAlgebra.RootSystem.RootLength")}`TauCeti.DynkinType.rootLength_F4`
and
{name (scope := "TauCeti.LinearAlgebra.RootSystem.RootLength")}`TauCeti.DynkinType.rootLength_G2`.

## Main results

* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix_E8`
* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix_E6`
* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix_E7`
* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix_F4`
* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix_G2`
* {forward}`TauCeti.DynkinType.isFiniteType_cartanMatrix`: combining these with the classical
  families, {name}`TauCeti.DynkinType.cartanMatrix` of $`t` is of finite type for every $`t` in
  {name}`TauCeti.DynkinType`.
* {forward}`TauCeti.posDef_map_intCast_cartanMatrix_E6`,
  {forward}`TauCeti.posDef_map_intCast_cartanMatrix_E7` and
  {forward}`TauCeti.posDef_map_intCast_cartanMatrix_E8`: the exceptional simply-laced Cartan
  matrices {lean}`CartanMatrix.E 6`, {lean}`CartanMatrix.E 7` and {lean}`CartanMatrix.E 8` are
  positive definite over $`\mathbb{Q}`, $`E_6` and $`E_7` as principal submatrices of $`E_8`. Like
  {name}`TauCeti.posDef_map_intCast_cartanMatrix_A` these are stated for Mathlib's matrices and live
  in the TauCeti namespace, not in {name}`TauCeti.DynkinType`.
* {forward}`TauCeti.DynkinType.cartanMatrix_E6_eq_submatrix_E8` and
  {forward}`TauCeti.DynkinType.cartanMatrix_E7_eq_submatrix_E8`: the nesting
  $`E_6 \subset E_7 \subset E_8` at the level of Cartan matrices, which is what makes the two
  derivations above possible.

## References

The $`E_8` model is the list of simple roots of Bourbaki, *Lie Groups and Lie Algebras, Chapters
4--6*, plate VII; the $`F_4` and $`G_2` models are the coroots dual to the simple roots of plates
VIII and IX. See also Humphreys, _Introduction to Lie Algebras and Representation Theory_, Chapter
11.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType

/-- The coordinate model of type $`E_8`: column $`i` is the simple root $`\alpha_{i+1}` of
Bourbaki's plate VII, in the orthonormal coordinates $`\varepsilon_1, \ldots, \varepsilon_8` used
there. $`E_8` being simply laced, these are also the simple coroots, and the Gram matrix of the
columns is the $`E_8` Cartan matrix itself. The coordinates are read off the shared integral table
{name}`TauCeti.DynkinType.e8DoubledSimpleRoot`, whose rows are twice them. -/
private def rootsE8 : _root_.Matrix (Fin 8) (Fin 8) ℚ :=
  (2 : ℚ)⁻¹ • (e8DoubledSimpleRoot.map ((↑) : ℤ → ℚ))ᵀ

/-- The Gram matrix of the coordinate model of $`E_8` is the $`E_8` Cartan matrix read over
$`\mathbb{Q}`: the family is simply laced, so no symmetrizer is needed. -/
private theorem rootsE8_conjTranspose_mul_self :
    rootsE8ᴴ * rootsE8 = (CartanMatrix.E 8).map (Int.cast : ℤ → ℚ) := by
    ext i j
    -- The `(i, j)` entry of the Gram matrix of the doubled rows is four times the Cartan entry.
    have hrowQ : ∑ k, (e8DoubledSimpleRoot i k : ℚ) * (e8DoubledSimpleRoot j k : ℚ)
        = 4 * (CartanMatrix.E 8 i j : ℚ) := by
      exact_mod_cast sum_e8DoubledSimpleRoot_mul_e8DoubledSimpleRoot i j
    -- Halving both factors divides each term of that sum by four.
    have hpoint : ∀ k : Fin 8, (2 : ℚ)⁻¹ * (e8DoubledSimpleRoot i k : ℚ) *
        ((2 : ℚ)⁻¹ * (e8DoubledSimpleRoot j k : ℚ))
        = 4⁻¹ * ((e8DoubledSimpleRoot i k : ℚ) * (e8DoubledSimpleRoot j k : ℚ)) :=
      fun k ↦ by ring
    simp only [rootsE8, _root_.Matrix.map_apply, _root_.Matrix.mul_apply,
      _root_.Matrix.conjTranspose_apply, _root_.Matrix.smul_apply, _root_.Matrix.transpose_apply,
      star_trivial, smul_eq_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ hpoint k, ← Finset.mul_sum, hrowQ]
    ring

/-- *The $`E_8` Cartan matrix is positive definite* over $`\mathbb{Q}`: it is the Gram matrix of the
coordinate model, and it is nonsingular. -/
theorem _root_.TauCeti.posDef_map_intCast_cartanMatrix_E8 :
    ((CartanMatrix.E 8).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [← rootsE8_conjTranspose_mul_self]
  refine TauCeti.Matrix.posDef_conjTranspose_mul_self_of_isUnit _ ?_
  rw [rootsE8_conjTranspose_mul_self, _root_.Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← Int.cast_det, CartanMatrix.E₈_det]
  norm_num

/-- The standard Cartan matrix of type $`E_8` is of finite type: the family is simply laced, so the
constant-one vector is a symmetriser and {name}`TauCeti.posDef_map_intCast_cartanMatrix_E8` is the
positive definiteness of its symmetrisation. -/
theorem isFiniteType_cartanMatrix_E8 : IsFiniteType E8.cartanMatrix := by
  rw [cartanMatrix_E8]
  exact isFiniteType_of_posDef_map_intCast (CartanMatrix.E_diag 8)
    (CartanMatrix.E_off_diag_nonpos 8) posDef_map_intCast_cartanMatrix_E8


/-- The $`E_6` Cartan matrix is the principal submatrix of the $`E_8` one on the first six nodes: in
Bourbaki's numbering the exceptional $`E` diagrams are nested, $`E_6 \subset E_7 \subset E_8`. -/
theorem cartanMatrix_E6_eq_submatrix_E8 :
    CartanMatrix.E 6
      = (CartanMatrix.E 8).submatrix (Fin.castAdd 2 : Fin 6 → Fin 8) (Fin.castAdd 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The $`E_7` Cartan matrix is the principal submatrix of the $`E_8` one on the first seven nodes:
in Bourbaki's numbering the exceptional $`E` diagrams are nested, $`E_6 \subset E_7 \subset E_8`. -/
theorem cartanMatrix_E7_eq_submatrix_E8 :
    CartanMatrix.E 7
      = (CartanMatrix.E 8).submatrix (Fin.castAdd 1 : Fin 7 → Fin 8) (Fin.castAdd 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- The standard Cartan matrix of type $`E_6` is of finite type: it is the principal submatrix of
the $`E_8` Cartan matrix on the first six indices. -/
theorem isFiniteType_cartanMatrix_E6 : IsFiniteType E6.cartanMatrix := by
  simp only [cartanMatrix_E6, cartanMatrix_E6_eq_submatrix_E8]
  exact (cartanMatrix_E8 ▸ isFiniteType_cartanMatrix_E8).submatrix (Fin.castAdd_injective 6 2)

/-- The standard Cartan matrix of type $`E_7` is of finite type: it is the principal submatrix of
the $`E_8` Cartan matrix on the first seven indices. -/
theorem isFiniteType_cartanMatrix_E7 : IsFiniteType E7.cartanMatrix := by
  simp only [cartanMatrix_E7, cartanMatrix_E7_eq_submatrix_E8]
  exact (cartanMatrix_E8 ▸ isFiniteType_cartanMatrix_E8).submatrix (Fin.castAdd_injective 7 1)

/-- *The $`E_6` Cartan matrix is positive definite* over $`\mathbb{Q}`: it is a principal submatrix
of the $`E_8` one. -/
theorem _root_.TauCeti.posDef_map_intCast_cartanMatrix_E6 :
    ((CartanMatrix.E 6).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [cartanMatrix_E6_eq_submatrix_E8, ← _root_.Matrix.submatrix_map]
  exact posDef_map_intCast_cartanMatrix_E8.submatrix (Fin.castAdd_injective 6 2)

/-- *The $`E_7` Cartan matrix is positive definite* over $`\mathbb{Q}`: it is a principal submatrix
of the $`E_8` one. -/
theorem _root_.TauCeti.posDef_map_intCast_cartanMatrix_E7 :
    ((CartanMatrix.E 7).map (Int.cast : ℤ → ℚ)).PosDef := by
  rw [cartanMatrix_E7_eq_submatrix_E8, ← _root_.Matrix.submatrix_map]
  exact posDef_map_intCast_cartanMatrix_E8.submatrix (Fin.castAdd_injective 7 1)

/-- The coordinate model of type $`F_4`: column $`i` is the simple coroot $`\alpha_{i+1}^\vee` of
Bourbaki's plate VIII, in the orthonormal coordinates $`\varepsilon_1, \ldots, \varepsilon_4` used
there, cyclically relabelled so that $`\varepsilon_1` comes last. Columns $`2` and $`3` are the long
ones, being dual to the two short simple roots recorded in
{name (scope := "TauCeti.LinearAlgebra.RootSystem.RootLength")}`TauCeti.DynkinType.rootLength_F4`.
-/
private def corootsF4 : _root_.Matrix (Fin 4) (Fin 4) ℚ :=
  !![ 1,  0,  0, -1;
     -1,  1,  0, -1;
      0, -1,  2, -1;
      0,  0,  0,  1]

/-- The standard Cartan matrix of type $`F_4` is of finite type. -/
theorem isFiniteType_cartanMatrix_F4 : IsFiniteType F4.cartanMatrix := by
  have hd : ∀ i, (0 : ℚ) < ![1, 1, 2, 2] i := by intro i; fin_cases i <;> norm_num
  have hgram : _root_.Matrix.of (fun i j ↦ ![1, 1, 2, 2] i * (CartanMatrix.F₄ i j : ℚ))
      = corootsF4ᴴ * corootsF4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [corootsF4, CartanMatrix.F₄, _root_.Matrix.mul_apply, Fin.sum_univ_succ,
        _root_.Matrix.cons_val_succ]
  have hdet : CartanMatrix.F₄.det ≠ 0 := by rw [CartanMatrix.F₄_det]; norm_num
  rw [cartanMatrix_F4]
  exact isFiniteType_of_conjTranspose_mul_self_of_det_ne_zero CartanMatrix.F₄_diag
    CartanMatrix.F₄_off_diag_nonpos (d := ![1, 1, 2, 2]) hd hgram hdet

/-- The coordinate model of type $`G_2`: column $`i` is the simple coroot $`\alpha_{i+1}^\vee` of
Bourbaki's plate IX, scaled by the common factor $`\sqrt{3}` and written in an orthonormal basis of
$`\mathbb{Q}^3` for which the scaled vectors have rational coordinates. Plate IX's own coordinates
are unusable as they stand, since $`\alpha_2^\vee` has denominator $`3` there; only the Gram matrix
of the columns matters, and the scaling is what makes it integral. Column $`0` is the long one,
being dual to the short simple root recorded in
{name (scope := "TauCeti.LinearAlgebra.RootSystem.RootLength")}`TauCeti.DynkinType.rootLength_G2`.
-/
private def corootsG2 : _root_.Matrix (Fin 3) (Fin 2) ℚ :=
  !![ 1, -1;
     -2,  1;
      1,  0]

/-- The standard Bourbaki-numbered Cartan matrix of type $`G_2` is of finite type. -/
theorem isFiniteType_cartanMatrix_G2 : IsFiniteType G2.cartanMatrix := by
  have hd : ∀ i, (0 : ℚ) < ![3, 1] i := by intro i; fin_cases i <;> norm_num
  have hgram : _root_.Matrix.of (fun i j ↦ ![3, 1] i * (CartanMatrix.G₂ᵀ i j : ℚ))
      = corootsG2ᴴ * corootsG2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [corootsG2, CartanMatrix.G₂, _root_.Matrix.mul_apply, Fin.sum_univ_succ,
        _root_.Matrix.cons_val_succ]
  have hdet : CartanMatrix.G₂ᵀ.det ≠ 0 := by
    rw [_root_.Matrix.det_transpose, CartanMatrix.G₂_det]; norm_num
  rw [cartanMatrix_G2]
  -- The generalized Cartan matrix axioms transpose: `G₂ᵀ i j` is `G₂ j i` by definition.
  exact isFiniteType_of_conjTranspose_mul_self_of_det_ne_zero
    (fun i ↦ CartanMatrix.G₂_diag i)
    (fun i j hij ↦ CartanMatrix.G₂_off_diag_nonpos j i hij.symm)
    (d := ![3, 1]) hd hgram hdet

/-- Every {name}`DynkinType` has a Cartan matrix of finite type. -/
theorem isFiniteType_cartanMatrix (t : DynkinType) : IsFiniteType t.cartanMatrix := by
  cases t with
  | A n => rw [cartanMatrix_A]; exact isFiniteType_cartanMatrix_A n
  | B n => rw [cartanMatrix_B]; exact isFiniteType_cartanMatrix_B n
  | C n => rw [cartanMatrix_C]; exact isFiniteType_cartanMatrix_C n
  | D n => rw [cartanMatrix_D]; exact isFiniteType_cartanMatrix_D n
  | E6 => exact isFiniteType_cartanMatrix_E6
  | E7 => exact isFiniteType_cartanMatrix_E7
  | E8 => exact isFiniteType_cartanMatrix_E8
  | F4 => exact isFiniteType_cartanMatrix_F4
  | G2 => exact isFiniteType_cartanMatrix_G2

/-- A relabelled principal submatrix of a transposed Dynkin Cartan matrix has finite type. -/
theorem isFiniteType_of_eq_cartanMatrix_transpose_submatrix (t : DynkinType)
    {K : Type*} {M : Matrix K K ℤ} (e : K ↪ Fin t.rank)
    (h : M = t.cartanMatrixᵀ.submatrix e e) : IsFiniteType M := by
  rw [h]
  exact t.isFiniteType_cartanMatrix.transpose.submatrix e.injective

end TauCeti.DynkinType
