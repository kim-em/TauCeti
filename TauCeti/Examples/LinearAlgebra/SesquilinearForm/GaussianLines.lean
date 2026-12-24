/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Witt.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Binary.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hermitian lines over $`\mathbb{Q}(i)`: $`\langle2\rangle \cong \langle1\rangle` and their trace
forms

Over $`E = \mathbb{Q}(i)`, modelled as {lean}`QuadraticAlgebra ℚ (-1) 0` with its conjugation, let
$`\langle a\rangle` be the hermitian line
{forward (full := TauCeti.GaussianHermitianLineExamples.E)}`E` with the form
$`\operatorname{star}(x) \cdot a \cdot y` ({name}`TauCeti.SignedHermitianSpace.line`). Since
$`2 = N(1 + i) = (1 - i)(1 + i)`:

* $`x \mapsto (1 + i) x` is an isometry from $`\langle2\rangle` onto $`\langle1\rangle`, and its
  inverse $`x \mapsto (1 + i)^{-1} x` is an isometry from $`\langle1\rangle` onto
  $`\langle2\rangle`;
* hence $`\langle1\rangle \bot \langle2\rangle \cong \langle1\rangle \bot \langle1\rangle`, and Witt
  cancellation recovers $`\langle2\rangle \cong \langle1\rangle` from it;
* the trace forms $`a N(x + iy) = a x^2 + a y^2` of $`\langle1\rangle` and $`\langle2\rangle`,
  namely $`x^2 + y^2` and $`2x^2 + 2y^2`, are equivalent over $`\mathbb{Q}`, by the same
  multiplication by $`1 + i`: $`(x + iy)(1 + i) = (x - y) + i(x + y)` and
  $`(x - y)^2 + (x + y)^2 = 2x^2 + 2y^2`.

The first and last items illustrate Jacobson's theorem: isometric hermitian lines
($`\langle2\rangle \cong \langle1\rangle`) have equivalent trace forms
($`x^2 + y^2 \cong 2x^2 + 2y^2`).
-/

public section

open TauCeti SignedHermitianSpace

namespace TauCeti.GaussianHermitianLineExamples

/-- The Gaussian rationals $`\mathbb{Q}(i)`. -/
abbrev E : Type := QuadraticAlgebra ℚ (-1) 0

/-- $`\mathbb{Q}(i)` is a field: $`-1` is not a rational square. -/
local instance instFactGaussian : Fact (∀ r : ℚ, r ^ 2 ≠ -1 + 0 * r) :=
  ⟨fun r h ↦ by nlinarith [sq_nonneg r]⟩

/-- The hermitian line $`\langle a\rangle` over $`\mathbb{Q}(i)`, for a nonzero rational {lean}`a`.
-/
noncomputable abbrev lineQ (a : ℚ) (ha : a ≠ 0) : SignedHermitianSpace E E (starRingEnd E) 1 :=
  line (a : E) (by simp) (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast ha))

/-- The element $`1 + i` of $`\mathbb{Q}(i)`. -/
abbrev onePlusI : E := ⟨1, 1⟩

/-- $`N(1 + i) = (1 - i)(1 + i) = 2`. -/
theorem star_onePlusI_mul : star onePlusI * onePlusI = ((2 : ℚ) : E) := by
  ext <;> norm_num

/-- $`1 + i \ne 0`. -/
theorem onePlusI_ne_zero : onePlusI ≠ 0 := fun h ↦ by
  simpa using congrArg QuadraticAlgebra.re h

/-- Multiplication by $`1 + i` is an isometry from $`\langle2\rangle` onto $`\langle1\rangle`. -/
noncomputable def isometryEquivTwoOne :
    IsometryEquiv (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) where
  toLinearEquiv := LinearEquiv.smulOfNeZero E E onePlusI onePlusI_ne_zero
  map_app' x y := by
    simp only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
      LinearEquiv.smulOfNeZero_apply, smul_eq_mul, line_form_apply, star_mul]
    push_cast
    linear_combination (star x * y) * star_onePlusI_mul

/-- {name}`isometryEquivTwoOne` is multiplication by $`1 + i`. -/
@[simp]
theorem isometryEquivTwoOne_apply (x : E) : isometryEquivTwoOne x = onePlusI * x := by
  simp [isometryEquivTwoOne, ← IsometryEquiv.coe_toLinearEquiv]

/-- The inverse isometry from $`\langle1\rangle` onto $`\langle2\rangle` is multiplication by
$`(1 + i)^{-1}`. -/
@[simp]
theorem isometryEquivTwoOne_symm_apply (x : E) :
    isometryEquivTwoOne.symm x = onePlusI⁻¹ * x := by
  rw [IsometryEquiv.symm_apply_eq, isometryEquivTwoOne_apply, ← mul_assoc,
    mul_inv_cancel₀ onePlusI_ne_zero, one_mul]

/-- $`\langle2\rangle \cong \langle1\rangle` over $`\mathbb{Q}(i)`. -/
theorem equivalent_two_one : Equivalent (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) :=
  isometryEquivTwoOne.equivalent

/-- $`\langle1\rangle \bot \langle2\rangle \cong \langle1\rangle \bot \langle1\rangle` over
$`\mathbb{Q}(i)`. -/
theorem equivalent_prod_two_prod_one :
    Equivalent ((lineQ 1 one_ne_zero).prod (lineQ 2 two_ne_zero))
      ((lineQ 1 one_ne_zero).prod (lineQ 1 one_ne_zero)) :=
  (Equivalent.refl _).prod equivalent_two_one

/-- Witt cancellation recovers `⟨2⟩ ≅ ⟨1⟩` from `⟨1⟩ ⊥ ⟨2⟩ ≅ ⟨1⟩ ⊥ ⟨1⟩`. -/
example : Equivalent (lineQ 2 two_ne_zero) (lineQ 1 one_ne_zero) :=
  equivalent_of_equivalent_prod ⟨QuadraticAlgebra.omega, fun h ↦ by
    have := congrArg QuadraticAlgebra.im h
    rw [starRingEnd_apply, QuadraticAlgebra.im_star, QuadraticAlgebra.im_omega] at this
    norm_num at this⟩
    equivalent_prod_two_prod_one

/-- *The trace forms of `⟨1⟩` and `⟨2⟩` over `ℚ(i)` are equivalent*: `x² + y²` and
`2x² + 2y²` are equivalent quadratic forms over `ℚ`. Multiplication by `1 + i` in the coordinates
`x + iy ↦ (x, y)` is the map `(x, y) ↦ (x - y, x + y)`, which is
`TauCeti.isometryEquivBinaryNormalForm` for the representation `1 · 1² + 1 · 1² = 2`. -/
example :
    (QuadraticMap.weightedSumSquares ℚ ![(1 : ℚ), 1]).Equivalent
      (QuadraticMap.weightedSumSquares ℚ ![(2 : ℚ), 2]) :=
  ⟨((QuadraticForm.weightedSumSquaresCongr (by ext i; fin_cases i <;> simp)).trans
    (isometryEquivBinaryNormalForm (1 : ℚ) 1 1 1 (Units.mk0 2 two_ne_zero) (by norm_num))).symm⟩

end TauCeti.GaussianHermitianLineExamples
