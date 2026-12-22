/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Matrix
public import TauCeti.Algebra.Lie.Orthogonal.Basic
import TauCeti.Algebra.Lie.Orthogonal.Killing
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of the indefinite orthogonal Lie algebras

The indefinite orthogonal Lie algebra $`\mathfrak{so}(p, q)` is closed under transpose, which over
$`\mathbb{R}` is the conjugate transpose, and it has trivial radical for $`p + q \ge 3`. So the
matrix Cartan criterion {name}`LieSubalgebra.isCartanInvolution_restrictNegConjTranspose` makes
$`\theta X = -X^T` a Cartan involution of $`\mathfrak{so}(p, q)` (Knapp, Prop. 6.28). On the
definite $`\mathfrak{so}(n)` this involution is the identity, so the Killing form of
$`\mathfrak{so}(n)` is negative definite: $`\mathfrak{so}(n)` is compact.

## Main results

* {forward}`LieAlgebra.Orthogonal.isCartanInvolution_restrictNegConjTranspose_so'`:
  $`X \mapsto -X^T` is a Cartan involution of $`\mathfrak{so}(p, q)` for $`p + q \ge 3`.
* {forward}`LieAlgebra.Orthogonal.killingForm_so_self_neg`: the Killing form of $`\mathfrak{so}(n)`,
  $`n \ge 3`, is negative definite.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §2, Proposition 6.28.
-/

public section

namespace LieAlgebra.Orthogonal

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]

/-- *$`X \mapsto -X^T` is a Cartan involution of $`\mathfrak{so}(p, q)`* for $`p + q \ge 3`. -/
theorem isCartanInvolution_restrictNegConjTranspose_so'
    (hpq : 3 ≤ Fintype.card p + Fintype.card q) :
    ((so' p q ℝ).restrictNegConjTranspose fun _ ↦ conjTranspose_mem_so').IsCartanInvolution :=
  have := TauCeti.hasTrivialRadical_so' ℝ hpq
  LieSubalgebra.isCartanInvolution_restrictNegConjTranspose _ _

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The Killing form of $`\mathfrak{so}(n)`, $`n \ge 3`, is negative definite: $`X \mapsto -X^T` is
a Cartan involution of $`\mathfrak{so}(n)` (Knapp, Prop. 6.28) fixing every {lean}`X`, since
$`X^T = -X`. -/
theorem killingForm_so_self_neg (hl : 3 ≤ Fintype.card l) (X : so l ℝ) (hX : X ≠ 0) :
    killingForm ℝ (so l ℝ) X X < 0 := by
  have := TauCeti.hasTrivialRadical_so ℝ hl
  have hθ := (so l ℝ).isCartanInvolution_restrictNegConjTranspose fun _ ↦ conjTranspose_mem_so
  refine hθ.killingForm_apply_self_neg_of_mem_fixedSubalgebra ?_ hX
  rw [LieHom.mem_fixedSubalgebra]
  ext : 1
  simp [LieSubalgebra.coe_restrictNegConjTranspose_apply, (mem_so _ _ _).mp X.property]

end LieAlgebra.Orthogonal
