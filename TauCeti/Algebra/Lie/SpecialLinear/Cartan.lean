/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.GeneralLinear.Radical
public import TauCeti.Algebra.Lie.SpecialLinear.ConjTranspose
public import TauCeti.Algebra.Lie.SpecialLinear.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of $`\mathfrak{sl}_n(\mathbb{R})`

The special linear Lie algebra $`\mathfrak{sl}_{r+1}(\mathbb{R})` is closed under transpose, which
over $`\mathbb{R}` is the conjugate transpose, and it has trivial radical. So the matrix Cartan
criterion {name}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose` makes $`\theta X = -X^T`
a Cartan involution of $`\mathfrak{sl}_{r+1}(\mathbb{R})` (Knapp, Prop. 6.28). It acts by $`-1` on
the trace-zero diagonal matrices.

## Main results

* {forward}`TauCeti.specialLinearNegTranspose`: the involution $`X \mapsto -X^T` of
  $`\mathfrak{sl}_{r+1}(\mathbb{R})`.
* {forward}`TauCeti.isCartanInvolution_specialLinearNegTranspose`: it is a Cartan involution.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2, Proposition 6.28.
-/

public section

open LieAlgebra.SpecialLinear Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

variable (r : ℕ)

/-- The Cartan involution $`X \mapsto -X^T` of $`\mathfrak{sl}_{r+1}(\mathbb{R})`. -/
noncomputable def specialLinearNegTranspose : sl (Fin (r + 1)) ℝ ≃ₗ⁅ℝ⁆ sl (Fin (r + 1)) ℝ :=
  (sl (Fin (r + 1)) ℝ).restrictNegConjTranspose fun _ ↦ conjTranspose_mem_sl

variable {r}

/-- The Cartan involution {name}`specialLinearNegTranspose` is $`X \mapsto -X^T` on the underlying
matrices. -/
@[simp]
theorem coe_specialLinearNegTranspose_apply (X : sl (Fin (r + 1)) ℝ) :
    ((specialLinearNegTranspose r X : sl (Fin (r + 1)) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) =
      -(X : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)ᵀ := by
  rw [specialLinearNegTranspose, LieSubalgebra.coe_restrictNegConjTranspose_apply,
    conjTranspose_eq_transpose_of_trivial]

variable (r) in
/-- $`X \mapsto -X^T` is a Cartan involution of $`\mathfrak{sl}_{r+1}(\mathbb{R})`. -/
theorem isCartanInvolution_specialLinearNegTranspose :
    (specialLinearNegTranspose r).IsCartanInvolution :=
  LieSubalgebra.isCartanInvolution_restrictNegConjTranspose _ _

/-- The Cartan involution acts on the trace-zero diagonal matrices by $`-1`. -/
theorem specialLinearNegTranspose_apply_of_mem_specialLinearDiagonal {X : sl (Fin (r + 1)) ℝ}
    (hX : X ∈ specialLinearDiagonal r ℝ) : specialLinearNegTranspose r X = -X := by
  ext : 1
  rw [coe_specialLinearNegTranspose_apply, ((mem_specialLinearDiagonal_iff r ℝ X).mp hX).isSymm.eq,
    NegMemClass.coe_neg]

end TauCeti
