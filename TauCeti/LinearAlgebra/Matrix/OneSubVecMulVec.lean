/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Block
import scripts.DocRoles

set_option doc.verso true

/-!
# The matrices $`1 - u \otimes v`

This file develops the matrix calculus for the rank-one perturbations
$`1 - \operatorname{vecMulVec}(u, v)` of the identity: their products, the commutation and braid
relations, the quadratic relation, the inverse, the determinant, and the resulting element of the
general linear group. Everything is stated for plain pairs of vectors, and apart from the
annihilation hypothesis $`\operatorname{vecMul}(l, x) = 0` below, every hypothesis is a value of one
of the pairings $`v \cdot u` of the vectors involved.

The products, the commutation and braid relations, the two-sided inverse, the general linear group
element and the action on row vectors hold over an arbitrary ring, where the scalar of a product
sits between the two vectors: $`\operatorname{vecMulVec}(u, c \cdot v)` has entries
$`u(i) \cdot c \cdot v(j)`. The quadratic relation, the determinant, the matrix inverse $`{}^{-1}`
and the induced linear automorphisms are stated over a commutative ring. The action of a scaled
perturbation $`1 - c \cdot \operatorname{vecMulVec}(v, w)` on a column vector is computed for
vectors in any algebra over a commutative ring. The file also computes leading block minors of
rank-one perturbations of a diagonal matrix, and shows that over any semiring multiplication by
$`1 + \operatorname{vecMulVec}(u, l)` adds multiples of $`\operatorname{vecMul}(l, x)` to the rows
of a matrix $`x`, and so fixes $`x` when $`\operatorname{vecMul}(l, x) = 0`.

## Main definitions

* {forward}`TauCeti.oneSubVecMulVecGL`: $`1 - \operatorname{vecMulVec}(u, v)` as an element of the
  general linear group, when its self-pairing $`v \cdot u` is $`t + 1` for a unit $`t`.

## Main results

* {forward}`TauCeti.one_sub_vecMulVec_mul_comm` and {forward}`TauCeti.one_sub_vecMulVec_braid`: the
  commutation and braid relations, from the values of the pairings.
* {forward}`TauCeti.one_sub_vecMulVec_mul_self`: the quadratic relation.
* {forward}`TauCeti.det_one_sub_vecMulVec`, {forward}`TauCeti.det_one_add_smul_vecMulVec`, and
  {forward}`TauCeti.inv_one_sub_vecMulVec`: the determinants of
  $`1 - \operatorname{vecMulVec}(u, v)` and $`1 + c \cdot \operatorname{vecMulVec}(u, v)`, and the
  inverse.
* {forward}`TauCeti.one_sub_vecMulVec_mulVec`,
  {forward}`TauCeti.oneSubVecMulVecGL_toLinearEquiv_apply`, and its inverse counterpart compute the
  matrix-vector product and induced linear automorphism on column vectors, and
  {forward}`TauCeti.vecMul_one_sub_vecMulVec` the vector-matrix product on row vectors.
* {forward}`Matrix.one_add_vecMulVec_mul_eq_self`: if the row $`l` annihilates $`x`, then
  $`(1 + \operatorname{vecMulVec}(u, l)) \cdot x = x` for every column $`u`.
* {forward}`Matrix.one_add_vecMulVec_mul_apply` and {forward}`Matrix.isUnit_one_add_vecMulVec`: the
  rows of $`(1 + \operatorname{vecMulVec}(u, v)) \cdot A`, and the invertibility of
  $`1 + \operatorname{vecMulVec}(u, v)` when $`v \cdot u = 0`.
* {forward}`Matrix.one_sub_smul_vecMulVec_mulVec`: the matrix $`1 - c v w^T`, such as a Householder
  reflection, sends $`x` to $`x - c\, v\, (w \cdot x)`.
* {forward}`Matrix.det_toSquareBlockProp_diagonal_sub_smul_vecMulVec`: leading block determinant of
  $`\operatorname{diagonal}(d) - c \cdot (\operatorname{diagonal}(d) \cdot \operatorname{vecMulVec}(v, w) \cdot \operatorname{diagonal}(d))`.
-/

public section

open Matrix

namespace TauCeti

variable {R α : Type*} [Fintype α] [DecidableEq α]

section Ring

variable [Ring R]

/-- The product of two rank-one perturbations of the identity. -/
theorem one_sub_vecMulVec_mul_one_sub_vecMulVec (u₁ v₁ u₂ v₂ : α → R) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) =
      1 - vecMulVec u₁ v₁ - vecMulVec u₂ v₂ + vecMulVec u₁ ((v₁ ⬝ᵥ u₂) • v₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec]
  abel

/-- Two rank-one perturbations of the identity commute when their cross-pairings vanish. -/
theorem one_sub_vecMulVec_mul_comm {u₁ v₁ u₂ v₂ : α → R} (h₁₂ : v₁ ⬝ᵥ u₂ = 0)
    (h₂₁ : v₂ ⬝ᵥ u₁ = 0) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) =
      (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, h₁₂, h₂₁, zero_smul, vecMulVec_zero]
  abel

/-- Two rank-one perturbations of the identity obey the braid relation when each self-pairing
equals one plus the product of the cross-pairings, taken in the order starting with its own
row vector. -/
theorem one_sub_vecMulVec_braid {u₁ v₁ u₂ v₂ : α → R}
    (h₁ : v₁ ⬝ᵥ u₁ = 1 + (v₁ ⬝ᵥ u₂) * (v₂ ⬝ᵥ u₁))
    (h₂ : v₂ ⬝ᵥ u₂ = 1 + (v₂ ⬝ᵥ u₁) * (v₁ ⬝ᵥ u₂)) :
    (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) =
      (1 - vecMulVec u₂ v₂) * (1 - vecMulVec u₁ v₁) * (1 - vecMulVec u₂ v₂) := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, vecMulVec_mul_vecMulVec, smul_dotProduct,
    smul_eq_mul, h₁, h₂, add_smul, one_smul, vecMulVec_add]
  abel

/-- A right inverse for a rank-one perturbation of the identity whose self-pairing is $`t + 1`. -/
theorem one_sub_vecMulVec_mul_inv (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u v) * (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, h, smul_smul, add_mul, one_mul,
    Units.mul_inv, add_smul, one_smul, vecMulVec_add]
  abel

/-- A left inverse for a rank-one perturbation of the identity whose self-pairing is $`t + 1`. -/
theorem one_sub_vecMulVec_inv_mul (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)) * (1 - vecMulVec u v) = 1 := by
  simp only [one_sub_vecMulVec_mul_one_sub_vecMulVec, smul_dotProduct, smul_eq_mul, h, mul_add,
    Units.inv_mul, mul_one, add_smul, one_smul, vecMulVec_add]
  abel

/-- A rank-one perturbation of the identity as an element of the general linear group, when its
self-pairing is $`t + 1`. -/
def oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) : GL α R where
  val := 1 - vecMulVec u v
  inv := 1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v)
  val_inv := one_sub_vecMulVec_mul_inv t h
  inv_val := one_sub_vecMulVec_inv_mul t h

/-- The matrix underlying {name}`TauCeti.oneSubVecMulVecGL`. -/
@[simp]
theorem coe_oneSubVecMulVecGL (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) :
    (oneSubVecMulVecGL t u v h : Matrix α α R) = 1 - vecMulVec u v :=
  (rfl)

/-- The matrix underlying the inverse of {name}`TauCeti.oneSubVecMulVecGL`. -/
@[simp]
theorem coe_oneSubVecMulVecGL_inv (t : Rˣ) (u v : α → R) (h : v ⬝ᵥ u = (t : R) + 1) :
    (↑(oneSubVecMulVecGL t u v h)⁻¹ : Matrix α α R) = 1 - vecMulVec u (((t⁻¹ : Rˣ) : R) • v) :=
  (rfl)

/-- A rank-one perturbation of the identity subtracts the column pairing in the row direction:
$`w (1 - u v^T) = w - (w \cdot u) v^T`, the row counterpart of
{forward}`TauCeti.one_sub_vecMulVec_mulVec`. -/
theorem vecMul_one_sub_vecMulVec (u v w : α → R) :
    w ᵥ* (1 - vecMulVec u v) = w - (w ⬝ᵥ u) • v := by
  rw [vecMul_sub, vecMul_one, vecMul_vecMulVec]

end Ring

variable [CommRing R]

/-- A rank-one perturbation of the identity subtracts the row pairing in the column direction. -/
theorem one_sub_vecMulVec_mulVec (u v x : α → R) :
    (1 - vecMulVec u v) *ᵥ x = x - (v ⬝ᵥ x) • u := by
  rw [sub_mulVec, one_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- The quadratic relation for a rank-one perturbation of the identity whose self-pairing is
$`t + 1`. -/
theorem one_sub_vecMulVec_mul_self (t : R) {u v : α → R} (h : v ⬝ᵥ u = t + 1) :
    (1 - vecMulVec u v) * (1 - vecMulVec u v) = (1 - t) • (1 - vecMulVec u v) + t • 1 := by
  rw [one_sub_vecMulVec_mul_one_sub_vecMulVec, h, vecMulVec_smul]
  module

/-- The determinant of a rank-one perturbation of the identity in terms of its self-pairing. -/
@[simp]
theorem det_one_sub_vecMulVec (u v : α → R) : (1 - vecMulVec u v).det = 1 - v ⬝ᵥ u := by
  rw [sub_eq_add_neg, ← neg_vecMulVec, vecMulVec_eq Unit,
    det_one_add_replicateCol_mul_replicateRow, dotProduct_neg]
  ring

/-- The determinant of a scaled rank-one perturbation {lean}`1 + c • vecMulVec u v` of the identity
in terms of its self-pairing. -/
@[simp]
theorem det_one_add_smul_vecMulVec (c : R) (u v : α → R) :
    (1 + c • vecMulVec u v).det = 1 + c * (v ⬝ᵥ u) := by
  rw [← sub_neg_eq_add, ← neg_smul, ← smul_vecMulVec, det_one_sub_vecMulVec, dotProduct_smul,
    smul_eq_mul]
  ring

/-- The inverse of a rank-one perturbation of the identity whose self-pairing is $`t + 1`.

This is not a {tactic}`simp` lemma: the unit {lean}`t` occurs only in the right-hand side and in the
hypothesis, so {tactic}`simp` cannot infer it from the left-hand side. Consumers that fix {lean}`t`
— such as
{name (scope := "TauCeti.KnotTheory.Burau.Reduced.Basic")}`TauCeti.KnotTheory.inv_reducedBurauColMatrix`
— carry the {tactic}`simp` attribute instead. -/
theorem inv_one_sub_vecMulVec (t : Rˣ) {u v : α → R} (h : v ⬝ᵥ u = (t : R) + 1) :
    (1 - vecMulVec u v)⁻¹ = 1 - ((t⁻¹ : Rˣ) : R) • vecMulVec u v :=
  Matrix.inv_eq_right_inv <| by rw [← vecMulVec_smul, one_sub_vecMulVec_mul_inv t h]

/-- The induced linear automorphism subtracts the row pairing in the column direction. -/
@[simp]
theorem oneSubVecMulVecGL_toLinearEquiv_apply (t : Rˣ) (u v x : α → R)
    (h : v ⬝ᵥ u = (t : R) + 1) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (α → R)
      (Matrix.GeneralLinearGroup.toLin (oneSubVecMulVecGL t u v h))) x =
        x - (v ⬝ᵥ x) • u := by
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    Matrix.GeneralLinearGroup.toLin_apply, Matrix.mulVecLin_apply, coe_oneSubVecMulVecGL,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul]

/-- The inverse induced automorphism rescales the same row pairing by the inverse unit. -/
@[simp]
theorem oneSubVecMulVecGL_toLinearEquiv_symm_apply (t : Rˣ) (u v x : α → R)
    (h : v ⬝ᵥ u = (t : R) + 1) :
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (α → R)
      (Matrix.GeneralLinearGroup.toLin (oneSubVecMulVecGL t u v h))).symm x =
        x - ((↑t⁻¹ : R) * (v ⬝ᵥ x)) • u := by
  rw [LinearEquiv.symm_apply_eq, oneSubVecMulVecGL_toLinearEquiv_apply]
  have ht : (↑t⁻¹ : R) * (v ⬝ᵥ x) * t = v ⬝ᵥ x := by rw [mul_right_comm, Units.inv_mul, one_mul]
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, h, mul_add, mul_one, ht]
  module

end TauCeti

namespace Matrix

variable {n R α : Type*} [Fintype n] [DecidableEq n] [CommRing R] [Ring α] [Algebra R α]

/-- *Shears fixing a matrix.* If the row {lean}`l` annihilates {lean}`x`, then $`(1 + u l) x = x`
for every column {lean}`u`. -/
theorem one_add_vecMulVec_mul_eq_self {S r : Type*} [Semiring S] {x : Matrix n r S} {l : n → S}
    (hl : l ᵥ* x = 0) (u : n → S) : (1 + vecMulVec u l) * x = x := by
  rw [Matrix.add_mul, Matrix.one_mul, vecMulVec_mul, hl, vecMulVec_zero, add_zero]

/-- *Rank-one row operations.* Multiplication on the left by $`1 + u v^T` adds {lean}`u i` times the
combination $`v^T A` of the rows to the row {lean}`i` of {lean}`A`. -/
theorem one_add_vecMulVec_mul_apply {S r : Type*} [Semiring S] (u v : n → S) (A : Matrix n r S)
    (i : n) : ((1 + vecMulVec u v) * A : Matrix n r S) i = A i + u i • (v ᵥ* A) := by
  ext j
  simp [Matrix.add_mul, vecMulVec_mul, vecMulVec_apply]

/-- The matrix $`1 + u v^T` is invertible when {lean}`v ⬝ᵥ u = 0`; its inverse is $`1 - u v^T`. -/
theorem isUnit_one_add_vecMulVec {S : Type*} [Ring S] {u v : n → S} (h : v ⬝ᵥ u = 0) :
    IsUnit (1 + vecMulVec u v) := by
  have hu := (TauCeti.oneSubVecMulVecGL (-1) u (-v) (by simp [h])).isUnit
  rwa [TauCeti.coe_oneSubVecMulVecGL, vecMulVec_neg, sub_neg_eq_add] at hu

/-- The matrix $`1 - c v w^T` sends {lean}`x` to $`x - c\, v\, (w \cdot x)`, with the scalar
{lean}`w ⬝ᵥ x` acting on the right of {lean}`v`. -/
theorem one_sub_smul_vecMulVec_mulVec (c : R) (v w x : n → α) :
    (1 - c • vecMulVec v w) *ᵥ x = x - c • MulOpposite.op (w ⬝ᵥ x) • v := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]

/-- Leading block determinant of a rank-one diagonal perturbation
{lean}`diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)` on any predicate
{lean}`P : n → Prop`. -/
theorem det_toSquareBlockProp_diagonal_sub_smul_vecMulVec (d v w : n → R) (c : R) (P : n → Prop)
    [DecidablePred P] :
    ((diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)).toBlock P P).det =
      (∏ i : {i // P i}, d i) * (1 - c * ∑ l ∈ Finset.univ.filter P, w l * d l * v l) := by
  let J_P : Matrix {i // P i} {i // P i} R := diagonal fun i ↦ d i
  let v_P : {i // P i} → R := fun i ↦ v i
  let w_P : {i // P i} → R := fun i ↦ w i * d i
  have hblk : (diagonal d - c • (diagonal d * vecMulVec v w * diagonal d)).toBlock P P =
      J_P * (1 + (-c) • vecMulVec v_P w_P) := by
    ext i j
    by_cases hij : i = j <;>
      simp [J_P, v_P, w_P, vecMulVec_apply, Subtype.val_inj,
        hij] <;> ring
  have hdot : w_P ⬝ᵥ v_P = ∑ l ∈ Finset.univ.filter P, w l * d l * v l := by
    simp only [w_P, v_P, dotProduct,
      Finset.sum_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _)]
  rw [hblk, Matrix.det_mul, Matrix.det_diagonal, TauCeti.det_one_add_smul_vecMulVec, hdot]
  ring

end Matrix
