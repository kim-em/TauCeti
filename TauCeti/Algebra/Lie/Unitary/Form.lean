/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Unitary
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# The unitary Lie algebra of a Hermitian form

Let $`J` be a complex matrix, the Gram matrix of a Hermitian form. Its unitary Lie algebra
$`\mathfrak{u}(J)` is the real Lie subalgebra of $`\mathfrak{gl}_n(\mathbb{C})` of the matrices $`X`
with $`X^H \cdot J = -(J \cdot X)`, the Lie algebra of the unitary group
$`\operatorname{unitaryGroupOf}(J)`. For $`J = 1` it is the compact unitary Lie algebra
{name}`TauCeti.unitaryLieAlgebra` $`n`; the indefinite unitary Lie algebra
{forward}`TauCeti.indefiniteUnitaryLieAlgebra` $`p` $`q` is defined as the case of the indefinite
diagonal matrix.

For a Hermitian involution $`J` (that is, $`J^H = J` and $`J \cdot J = 1`), the map
$`X \mapsto (X - J \cdot X^H \cdot J) / 2` projects $`\mathfrak{gl}_n(\mathbb{C})` onto
$`\mathfrak{u}(J)` along $`i \cdot \mathfrak{u}(J)`, and
$`\mathfrak{gl}_n(\mathbb{C}) = \mathfrak{u}(J) \oplus i \cdot \mathfrak{u}(J)` is the
complexification of $`\mathfrak{u}(J)`. Writing $`X = Y_1 + i \cdot Y_2` and
$`Y = Z_1 + i \cdot Z_2` along this splitting, the bracket $`[X, Y]` splits as
$`([Y_1, Z_1] - [Y_2, Z_2]) + i \cdot ([Y_1, Z_2] + [Y_2, Z_1])`.

## Main definitions

* {forward}`Matrix.unitaryLieAlgebraOf` $`J`: the real Lie algebra $`\mathfrak{u}(J)`.
* {forward}`TauCeti.unitaryLiePart`: the projection of a complex matrix onto $`\mathfrak{u}(J)`, for
  a Hermitian involution $`J`.

## Main results

* {forward}`Matrix.unitaryLieAlgebraOf_one`: $`\mathfrak{u}(1)` is the compact unitary Lie algebra.
* {forward}`Matrix.mem_unitaryLieAlgebraOf_iff'`: for $`J \cdot J = 1`, membership as
  $`J \cdot X^H \cdot J = -X`.
* {forward}`Matrix.mul_mem_skewAdjoint_iff_mem_unitaryLieAlgebraOf`: for Hermitian $`J`,
  $`X \in \mathfrak{u}(J)` exactly when $`J \cdot X` is skew-Hermitian.
* {forward}`Matrix.sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf`: for a Hermitian involution
  $`J`, $`X - J \cdot X^H \cdot J \in \mathfrak{u}(J)`.
* {forward}`TauCeti.eq_unitaryLiePart_add_I_smul`: the complexification splitting
  $`X = Y_1 + i \cdot Y_2`, with $`Y_1 = \operatorname{unitaryLiePart}(X)` and
  $`Y_2 = \operatorname{unitaryLiePart}(-i \cdot X)`.
* {forward}`TauCeti.lie_eq_unitaryLiePart`, {forward}`TauCeti.coe_unitaryLiePart_lie`,
  {forward}`TauCeti.coe_unitaryLiePart_neg_I_smul_lie`: the bracket along the splitting.

## Provenance

Adapted from New.unitaryLie
([src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/DiscreteSeries/FlenstedJensen/Defs.lean))
and New.unitaryLiePart, the source's complexification splitting lemma
([src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/DiscreteSeries/FlenstedJensen/RightDerivatives.lean))
of [grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC),
for a general Gram matrix $`J` in place of the source's sign matrices.
-/

public section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ}

namespace Matrix

/-! ### The unitary Lie algebra of a Hermitian form -/

variable (J) in
/-- The *unitary Lie algebra* $`\mathfrak{u}(J)` of a Hermitian form with Gram matrix {lean}`J`: the
real Lie subalgebra of $`\mathfrak{gl}_n(\mathbb{C})` consisting of the matrices $`X` with
$`X^H \cdot J = -(J \cdot X)`. It is the Lie algebra of the unitary group
$`\operatorname{unitaryGroupOf}(J)`. -/
def unitaryLieAlgebraOf : LieSubalgebra ℝ (Matrix n n ℂ) where
  carrier := {X | Xᴴ * J = -(J * X)}
  add_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, neg_add] at *
    rw [hX, hY]
  zero_mem' := by simp
  smul_mem' r X hX := by
    simp only [Set.mem_ofPred_eq, conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul] at *
    rw [hX, smul_neg]
  lie_mem' {X Y} hX hY := by
    simp only [Set.mem_ofPred_eq] at hX hY ⊢
    -- `hX` and `hY` with a right factor, to rewrite right-associated products.
    have hX' (A : Matrix n n ℂ) : Xᴴ * (J * A) = -(J * (X * A)) := by
      rw [← Matrix.mul_assoc, hX, Matrix.neg_mul, Matrix.mul_assoc]
    have hY' (A : Matrix n n ℂ) : Yᴴ * (J * A) = -(J * (Y * A)) := by
      rw [← Matrix.mul_assoc, hY, Matrix.neg_mul, Matrix.mul_assoc]
    simp only [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_assoc, hX, hY, hX', hY', Matrix.mul_neg, neg_neg]
    abel

/-- Membership in $`\mathfrak{u}(J)` as the equation {lean}`Xᴴ * J = -(J * X)`. -/
@[simp]
theorem mem_unitaryLieAlgebraOf_iff {X : Matrix n n ℂ} :
    X ∈ unitaryLieAlgebraOf J ↔ Xᴴ * J = -(J * X) :=
  Iff.rfl

/-- For Hermitian {lean}`J`, a matrix {lean}`X` lies in $`\mathfrak{u}(J)` exactly when $`J \cdot X`
is skew-Hermitian. -/
theorem mul_mem_skewAdjoint_iff_mem_unitaryLieAlgebraOf (hJ : Jᴴ = J) {X : Matrix n n ℂ} :
    J * X ∈ skewAdjoint (Matrix n n ℂ) ↔ X ∈ unitaryLieAlgebraOf J := by
  rw [skewAdjoint.mem_iff, star_eq_conjTranspose, conjTranspose_mul, hJ,
    mem_unitaryLieAlgebraOf_iff]

/-- An element {lean}`X` of $`\mathfrak{u}(J)` satisfies $`X^H \cdot J = -(J \cdot X)`. -/
theorem conjTranspose_coe_unitaryLieAlgebraOf (X : unitaryLieAlgebraOf J) :
    (X : Matrix n n ℂ)ᴴ * J = -(J * (X : Matrix n n ℂ)) :=
  X.property

/-- For $`J = 1`, the unitary Lie algebra $`\mathfrak{u}(1)` is the compact unitary Lie algebra. -/
theorem unitaryLieAlgebraOf_one :
    unitaryLieAlgebraOf (1 : Matrix n n ℂ) = TauCeti.unitaryLieAlgebra n := by
  ext X
  simp

/-- Membership in $`\mathfrak{u}(J)`, for $`J \cdot J = 1`, as the equation {lean}`J * Xᴴ * J = -X`.
-/
theorem mem_unitaryLieAlgebraOf_iff' (hJJ : J * J = 1) {X : Matrix n n ℂ} :
    X ∈ unitaryLieAlgebraOf J ↔ J * Xᴴ * J = -X := by
  rw [mem_unitaryLieAlgebraOf_iff]
  constructor
  · intro h
    rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  · intro h
    calc Xᴴ * J = J * (J * Xᴴ * J) := by
          rw [Matrix.mul_assoc J Xᴴ J, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
      _ = -(J * X) := by rw [h, Matrix.mul_neg]

/-- For a Hermitian involution {lean}`J`, the matrix {lean}`X - J * Xᴴ * J` lies in
$`\mathfrak{u}(J)`. -/
theorem sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X : Matrix n n ℂ) : X - J * Xᴴ * J ∈ unitaryLieAlgebraOf J := by
  rw [mem_unitaryLieAlgebraOf_iff' hJJ]
  simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hJ,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]
  simp only [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  abel

end Matrix

namespace TauCeti

/-! ### The unitary part of a matrix -/

/-- The *unitary part* of a complex matrix {lean}`X`: its projection {lean}`(X - J * Xᴴ * J) / 2`
onto $`\mathfrak{u}(J)` along $`i \cdot \mathfrak{u}(J)`, for a Hermitian involution {lean}`J`. -/
noncomputable def unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    unitaryLieAlgebraOf J :=
  ⟨(2⁻¹ : ℝ) • (X - J * Xᴴ * J),
    (unitaryLieAlgebraOf J).smul_mem _ (sub_mul_conjTranspose_mul_mem_unitaryLieAlgebraOf hJ hJJ X)⟩

/-- The matrix underlying the unitary part of {lean}`X` is {lean}`(X - J * Xᴴ * J) / 2`. -/
@[simp]
theorem coe_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ X : Matrix n n ℂ) = (2⁻¹ : ℝ) • (X - J * Xᴴ * J) :=
  (rfl)

/-- The complexification splitting: every complex matrix is the sum of its unitary part
and $`i` times the unitary part of $`-i \cdot X`. -/
theorem eq_unitaryLiePart_add_I_smul (hJ : Jᴴ = J) (hJJ : J * J = 1) (X : Matrix n n ℂ) :
    X = unitaryLiePart hJ hJJ X +
      Complex.I • (unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ) := by
  rw [coe_unitaryLiePart, coe_unitaryLiePart, conjTranspose_smul]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, Matrix.mul_smul,
    Matrix.smul_mul]
  linear_combination (norm := module) Complex.I_mul_I • ((2⁻¹ : ℂ) • (X + J * Xᴴ * J))

/-- The unitary part of an element of $`\mathfrak{u}(J)` is the element itself. -/
theorem coe_unitaryLiePart_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1) {X : Matrix n n ℂ}
    (hX : X ∈ unitaryLieAlgebraOf J) :
    (unitaryLiePart hJ hJJ X : Matrix n n ℂ) = X := by
  rw [coe_unitaryLiePart, (mem_unitaryLieAlgebraOf_iff' hJJ).1 hX]
  module

/-- The unitary part of $`-i` times an element of $`\mathfrak{u}(J)` is zero. -/
theorem unitaryLiePart_neg_I_smul_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1) {X : Matrix n n ℂ}
    (hX : X ∈ unitaryLieAlgebraOf J) : unitaryLiePart hJ hJJ (-Complex.I • X) = 0 := by
  ext1
  rw [coe_unitaryLiePart, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul,
    (mem_unitaryLieAlgebraOf_iff' hJJ).1 hX, Complex.star_def]
  simp

/-- The unitary part of a sum of matrices is the sum of the unitary parts. -/
theorem coe_unitaryLiePart_add (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ (X + Y) : Matrix n n ℂ)
      = (unitaryLiePart hJ hJJ X : Matrix n n ℂ) + (unitaryLiePart hJ hJJ Y : Matrix n n ℂ) := by
  simp only [coe_unitaryLiePart, conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  module

/-- The unitary part of $`A + i \cdot B` with $`A, B \in \mathfrak{u}(J)` is {lean}`A`. -/
theorem coe_unitaryLiePart_add_I_smul_of_mem (hJ : Jᴴ = J) (hJJ : J * J = 1)
    {A B : Matrix n n ℂ} (hA : A ∈ unitaryLieAlgebraOf J) (hB : B ∈ unitaryLieAlgebraOf J) :
    (unitaryLiePart hJ hJJ (A + Complex.I • B) : Matrix n n ℂ) = A := by
  have h := unitaryLiePart_neg_I_smul_of_mem hJ hJJ ((unitaryLieAlgebraOf J).neg_mem hB)
  rw [smul_neg, neg_smul, neg_neg] at h
  rw [coe_unitaryLiePart_add, coe_unitaryLiePart_of_mem hJ hJJ hA, h,
    ZeroMemClass.coe_zero, add_zero]

/-- The Lie bracket of two matrices along the complexification splitting. With
$`X = Y_1 + i \cdot Y_2` and $`Y = Z_1 + i \cdot Z_2`, where
$`Y_1 = \operatorname{unitaryLiePart}(X)`, $`Y_2 = \operatorname{unitaryLiePart}(-i \cdot X)`,
$`Z_1 = \operatorname{unitaryLiePart}(Y)` and $`Z_2 = \operatorname{unitaryLiePart}(-i \cdot Y)`,
the bracket {lean}`⁅X, Y⁆` is $`[Y_1, Z_1] - [Y_2, Z_2]` plus $`i` times $`[Y_1, Z_2] + [Y_2, Z_1]`.
-/
theorem lie_eq_unitaryLiePart (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    ⁅X, Y⁆
      = (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
          - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆)
        + Complex.I • (⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
              (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
            + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
                (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆) := by
  conv_lhs => rw [eq_unitaryLiePart_add_I_smul hJ hJJ X,
    eq_unitaryLiePart_add_I_smul hJ hJJ Y]
  simp only [add_lie, lie_add, smul_lie, lie_smul, smul_add, smul_smul, Complex.I_mul_I,
    neg_smul, one_smul]
  abel

/-- The unitary part of a Lie bracket. With $`Y_1 = \operatorname{unitaryLiePart}(X)`,
$`Y_2 = \operatorname{unitaryLiePart}(-i \cdot X)`, $`Z_1 = \operatorname{unitaryLiePart}(Y)` and
$`Z_2 = \operatorname{unitaryLiePart}(-i \cdot Y)`, so that $`X = Y_1 + i \cdot Y_2` and
$`Y = Z_1 + i \cdot Z_2`, the unitary part of {lean}`⁅X, Y⁆` is $`[Y_1, Z_1] - [Y_2, Z_2]`. -/
theorem coe_unitaryLiePart_lie (hJ : Jᴴ = J) (hJJ : J * J = 1) (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ ⁅X, Y⁆ : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆
        - ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆ := by
  rw [lie_eq_unitaryLiePart hJ hJJ X Y]
  generalize unitaryLiePart hJ hJJ X = Y₁, unitaryLiePart hJ hJJ (-Complex.I • X) = Y₂,
    unitaryLiePart hJ hJJ Y = Z₁, unitaryLiePart hJ hJJ (-Complex.I • Y) = Z₂
  exact_mod_cast coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆).property
    (⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆).property

/-- The unitary part of $`-i` times a Lie bracket. With $`Y_1 = \operatorname{unitaryLiePart}(X)`,
$`Y_2 = \operatorname{unitaryLiePart}(-i \cdot X)`, $`Z_1 = \operatorname{unitaryLiePart}(Y)` and
$`Z_2 = \operatorname{unitaryLiePart}(-i \cdot Y)`, so that $`X = Y_1 + i \cdot Y_2` and
$`Y = Z_1 + i \cdot Z_2`, the unitary part of $`-i \cdot [X, Y]` is $`[Y_1, Z_2] + [Y_2, Z_1]`. -/
theorem coe_unitaryLiePart_neg_I_smul_lie (hJ : Jᴴ = J) (hJJ : J * J = 1)
    (X Y : Matrix n n ℂ) :
    (unitaryLiePart hJ hJJ (-Complex.I • ⁅X, Y⁆) : Matrix n n ℂ)
      = ⁅(unitaryLiePart hJ hJJ X : Matrix n n ℂ),
          (unitaryLiePart hJ hJJ (-Complex.I • Y) : Matrix n n ℂ)⁆
        + ⁅(unitaryLiePart hJ hJJ (-Complex.I • X) : Matrix n n ℂ),
            (unitaryLiePart hJ hJJ Y : Matrix n n ℂ)⁆ := by
  rw [lie_eq_unitaryLiePart hJ hJJ X Y]
  generalize unitaryLiePart hJ hJJ X = Y₁, unitaryLiePart hJ hJJ (-Complex.I • X) = Y₂,
    unitaryLiePart hJ hJJ Y = Z₁, unitaryLiePart hJ hJJ (-Complex.I • Y) = Z₂
  rw [smul_add, Complex.neg_I_smul_I_smul, neg_smul, ← smul_neg, add_comm]
  exact_mod_cast coe_unitaryLiePart_add_I_smul_of_mem hJ hJJ (⁅Y₁, Z₂⁆ + ⁅Y₂, Z₁⁆).property
    (-(⁅Y₁, Z₁⁆ - ⁅Y₂, Z₂⁆)).property

end TauCeti
