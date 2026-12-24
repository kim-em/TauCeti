/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Complex
public import TauCeti.Algebra.Lie.RestrictScalars
public import Mathlib.Algebra.Lie.Classical
import TauCeti.Algebra.Lie.Sl2.Killing
import TauCeti.Algebra.Lie.SpecialLinear.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.Trace.Positive

set_option doc.verso true

/-!
# The Cartan involution $`X \mapsto -X^*` of $`\mathfrak{sl}_2(\mathbb{C})` viewed as real

On $`\mathfrak{sl}_2(\mathbb{C})`, viewed as a real Lie algebra, $`\theta(X) = -X^*` (minus the
conjugate transpose) is a conjugate-linear involutive automorphism with
$`\operatorname{Re} B_{\mathbb{C}}(X, \theta X) = -4 tr(X X^*) < 0` for $`X \ne 0`, so it is a
Cartan involution. Its fixed subalgebra $`\mathfrak{k}` is $`\mathfrak{su}(2)`, the skew-Hermitian
trace-zero matrices, and its $`-1`-eigenspace $`\mathfrak{p} = i\,\mathfrak{su}(2)` is the Hermitian
trace-zero matrices.
-/

public section

open LieAlgebra Matrix Complex
open scoped ComplexOrder

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The involution $`X \mapsto -X^*` of $`\mathfrak{sl}_2(\mathbb{C})`, as an automorphism of real
Lie algebras. -/
noncomputable def slFinTwoNegConjTranspose :
    SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℝ⁆ SpecialLinear.sl (Fin 2) ℂ where
  toFun X := ⟨-(X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ,
    neg_mem (SpecialLinear.conjTranspose_mem_sl X.property)⟩
  invFun X := ⟨-(X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ,
    neg_mem (SpecialLinear.conjTranspose_mem_sl X.property)⟩
  map_add' X Y := Subtype.ext (by simp [add_comm])
  map_smul' r X := Subtype.ext (by simp [conjTranspose_smul])
  map_lie' {X Y} := Subtype.ext (by simp [Ring.lie_def, conjTranspose_mul])
  left_inv X := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)

/-- {name}`slFinTwoNegConjTranspose` sends {lean}`X` to $`-X^*`. -/
@[simp]
theorem coe_slFinTwoNegConjTranspose_apply (X : SpecialLinear.sl (Fin 2) ℂ) :
    (slFinTwoNegConjTranspose X : Matrix (Fin 2) (Fin 2) ℂ) = -(X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  (rfl)

/-- $`X \mapsto -X^*` is conjugate-linear. -/
theorem slFinTwoNegConjTranspose_smul (c : ℂ) (X : SpecialLinear.sl (Fin 2) ℂ) :
    slFinTwoNegConjTranspose (c • X) = (starRingEnd ℂ) c • slFinTwoNegConjTranspose X :=
  Subtype.ext (by simp [conjTranspose_smul])

/-- $`X \mapsto -X^*` is a Cartan involution of $`\mathfrak{sl}_2(\mathbb{C})` viewed as a real Lie
algebra. -/
theorem isCartanInvolution_slFinTwoNegConjTranspose :
    slFinTwoNegConjTranspose.IsCartanInvolution := by
  refine LieEquiv.isCartanInvolution_of_re_killingForm_neg
    (fun X ↦ Subtype.ext (by simp)) fun X hX ↦ ?_
  have hpos := trace_mul_conjTranspose_self_pos fun h ↦ hX (Subtype.ext h)
  rw [killingForm_slFinTwo_apply, coe_slFinTwoNegConjTranspose_apply, mul_neg, trace_neg,
    show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, re_ofReal_mul, neg_re]
  linarith [(pos_iff.1 hpos).1]

/-- The fixed subalgebra of $`X \mapsto -X^*` is $`\mathfrak{su}(2)`: the skew-Hermitian matrices.
-/
theorem mem_fixedSubalgebra_slFinTwoNegConjTranspose_iff {X : SpecialLinear.sl (Fin 2) ℂ} :
    X ∈ slFinTwoNegConjTranspose.toLieHom.fixedSubalgebra ↔
      (X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = -(X : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [LieHom.mem_fixedSubalgebra, LieEquiv.coe_toLieHom, ← Subtype.coe_inj,
    coe_slFinTwoNegConjTranspose_apply, neg_eq_iff_eq_neg]

/-- The $`-1`-eigenspace of $`X \mapsto -X^*` is $`i\,\mathfrak{su}(2)`: the Hermitian matrices. -/
theorem mem_cartanP_slFinTwoNegConjTranspose_iff {X : SpecialLinear.sl (Fin 2) ℂ} :
    X ∈ slFinTwoNegConjTranspose.cartanP ↔
      (X : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = (X : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [LieEquiv.mem_cartanP, ← Subtype.coe_inj, coe_slFinTwoNegConjTranspose_apply,
    NegMemClass.coe_neg, neg_inj]

/-- `𝔭 = i 𝔨` for `X ↦ -X*`: `X` is Hermitian exactly when `i X` is skew-Hermitian. -/
example {X : SpecialLinear.sl (Fin 2) ℂ} :
    X ∈ slFinTwoNegConjTranspose.cartanP ↔
      I • X ∈ slFinTwoNegConjTranspose.toLieHom.fixedSubalgebra :=
  LieEquiv.mem_cartanP_iff_I_smul_mem_fixedSubalgebra slFinTwoNegConjTranspose_smul

end TauCeti
