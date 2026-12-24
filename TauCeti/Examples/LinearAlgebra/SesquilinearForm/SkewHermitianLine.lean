/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Complex
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.Dual
public import TauCeti.LinearAlgebra.SesquilinearForm.SignedHermitianSpace.SkewHermitian
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import scripts.DocRoles

set_option doc.verso true

/-!
# The skew-hermitian line $`\operatorname{conj}(x) \cdot i \cdot y` over $`\mathbb{C}/\mathbb{R}`

Let $`w(x, y) = \operatorname{conj}(x) \cdot i \cdot y` on $`\mathbb{C}`, the skew-hermitian line
$`\langle i\rangle` ({name}`TauCeti.SignedHermitianSpace.line`).

* Its diagonal values $`w(x, x) = i |x|^2` lie in $`i \mathbb{R}`, not in $`\mathbb{R}`.
* Rescaling by $`\delta^{-1}` for the trace-zero unit $`\delta = i` gives the hermitian form
  $`\operatorname{conj}(x) \cdot y`, which is positive definite; rescaling by $`\delta = -i` gives
  $`-(\operatorname{conj}(x) \cdot y)`, which is negative definite. So the signature of a
  skew-hermitian space depends on the choice of $`\delta`.
* Its trace form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}}(w(x, y))` on
  $`\mathbb{C} = \mathbb{R}^2` is $`-2 (x_1 y_2 - x_2 y_1)`, alternating and nondegenerate.
* Its linear-first form $`w(y, x)` is skew-hermitian, not hermitian: in the basis $`1` its Gram
  matrix is the transpose $`[i]` of the Gram matrix $`[i]` of
  {forward (full := TauCeti.SkewHermitianLineExamples.w)}`w`, which is $`-\sigma([i])`, not the
  conjugate $`\sigma([i]) = [-i]`.
-/

public section

open Complex TauCeti SignedHermitianSpace
open scoped ComplexConjugate

namespace TauCeti.SkewHermitianLineExamples

/-- The skew-hermitian line $`w(x, y) = \operatorname{conj}(x) \cdot i \cdot y` on $`\mathbb{C}`. -/
noncomputable abbrev w : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) (-1) :=
  line I (by simp) (mem_nonZeroDivisors_of_ne_zero I_ne_zero)

/-- $`w(x, y) = \operatorname{conj}(x) \cdot i \cdot y`. -/
theorem w_apply (x y : ℂ) : w.form x y = conj x * I * y := by
  rw [line_form_apply, starRingEnd_apply]

/-- The diagonal values of {name}`w` are $`w(x, x) = i |x|^2`, purely imaginary. -/
theorem w_apply_self (x : ℂ) : w.form x x = I * (normSq x : ℂ) := by
  rw [w_apply, mul_comm (conj x), mul_assoc, ← normSq_eq_conj_mul_self]

/-- The unit $`i`. -/
noncomputable abbrev unitI : ℂˣ := Units.mk0 I I_ne_zero

/-- The hermitian form $`\delta^{-1} w` for $`\delta = i`. -/
noncomputable abbrev hermPlus : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) 1 :=
  w.unitsSMul unitI⁻¹ (by simp [Units.val_inv_eq_inv_val, inv_I])

/-- The hermitian form $`\delta^{-1} w` for $`\delta = -i`. -/
noncomputable abbrev hermMinus : SignedHermitianSpace ℂ ℂ (starRingEnd ℂ) 1 :=
  w.unitsSMul (-unitI)⁻¹ (by simp [Units.val_inv_eq_inv_val, inv_I])

/-- For $`\delta = i`, $`\delta^{-1} w` is {lean}`conj x * y`. -/
theorem hermPlus_apply (x y : ℂ) : hermPlus.form x y = conj x * y := by
  simp only [unitsSMul_form_apply, w_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  field_simp

/-- For $`\delta = -i`, $`\delta^{-1} w` is {lean}`-(conj x * y)`. -/
theorem hermMinus_apply (x y : ℂ) : hermMinus.form x y = -(conj x * y) := by
  simp only [unitsSMul_form_apply, w_apply, Units.val_inv_eq_inv_val, Units.val_neg,
    Units.val_mk0]
  field_simp

/-- For $`\delta = i`, $`\delta^{-1} w` is positive definite: $`\delta^{-1} w(x, x) = |x|^2`. -/
theorem hermPlus_apply_self (x : ℂ) : hermPlus.form x x = (normSq x : ℂ) := by
  rw [hermPlus_apply, ← normSq_eq_conj_mul_self]

/-- For $`\delta = -i`, $`\delta^{-1} w` is negative definite: $`\delta^{-1} w(x, x) = -|x|^2`. -/
theorem hermMinus_apply_self (x : ℂ) : hermMinus.form x x = -(normSq x : ℂ) := by
  rw [hermMinus_apply, ← normSq_eq_conj_mul_self]

/-- The trace form $`\operatorname{Tr}_{\mathbb{C}/\mathbb{R}} \circ w` on
$`\mathbb{C} = \mathbb{R}^2`. -/
noncomputable abbrev traceW : LinearMap.BilinForm ℝ ℂ :=
  w.traceForm (Algebra.trace ℝ ℂ) fun a ↦ conj_ofReal a

/-- $`\operatorname{Tr}(w(x, y)) = -2 (x_1 y_2 - x_2 y_1)`. -/
theorem traceW_apply (x y : ℂ) : traceW x y = -2 * (x.re * y.im - x.im * y.re) := by
  rw [traceForm_apply, w_apply, Algebra.trace_complex_apply]
  simp only [mul_re, mul_im, conj_re, conj_im, I_re, I_im]
  ring

/-- The trace form of {name}`w` is alternating. -/
theorem isAlt_traceW : traceW.IsAlt := fun x ↦ by
  rw [traceW_apply]
  ring

/-- The trace form of {name}`w` is nondegenerate. -/
theorem nondegenerate_traceW : traceW.Nondegenerate :=
  -- The Galois lemma is stated for the twist `(τ : ℂ →+* ℂ)`, while `w` and `traceW` use
  -- `starRingEnd ℂ`. Unifying them relies on the definitional equality
  -- `((conjAe : ℂ ≃ₐ[ℝ] ℂ) : ℂ →+* ℂ) = starRingEnd ℂ`, since `conjAe` is built from
  -- `conj` (compare Mathlib's `Complex.conjAe_coe`, proved by `rfl`).
  w.nondegenerate_traceForm_trace (τ := conjAe)

/-- The basis $`1` of $`\mathbb{C}` over itself. -/
noncomputable abbrev basisOne : Module.Basis (Fin 1) ℂ ℂ := Module.Basis.singleton (Fin 1) ℂ

/-- The Gram matrix of {name}`w` in the basis $`1` of $`\mathbb{C}` is $`[i]`. -/
theorem toMatrix₂_w : LinearMap.toMatrix₂ basisOne basisOne w.form = !![I] := by
  ext i j
  simp

/-- The linear-first form $`w(y, x)` has Gram matrix $`[i]`, the transpose of that of {name}`w`. -/
theorem toMatrix₂_flip_w : LinearMap.toMatrix₂ basisOne basisOne w.form.flip = !![I] := by
  rw [LinearMap.toMatrix₂_flip, toMatrix₂_w]
  ext i j
  simp

/-- The Gram matrix $`[i]` of the linear-first form is $`-\sigma([i])`, as for a skew-hermitian
form. -/
theorem toMatrix₂_flip_w_eq_neg_map :
    LinearMap.toMatrix₂ basisOne basisOne w.form.flip = -(!![I]).map (starRingEnd ℂ) := by
  rw [toMatrix₂_flip_w]
  ext i j
  simp

/-- The Gram matrix $`[i]` of the linear-first form is not the conjugate $`\sigma([i]) = [-i]`. -/
theorem toMatrix₂_flip_w_ne_map :
    LinearMap.toMatrix₂ basisOne basisOne w.form.flip ≠ (!![I]).map (starRingEnd ℂ) := by
  rw [toMatrix₂_flip_w]
  intro h
  have := congrFun (congrFun h 0) 0
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.map_apply,
    conj_I] at this
  exact I_ne_zero (by linear_combination this / 2)

end TauCeti.SkewHermitianLineExamples
