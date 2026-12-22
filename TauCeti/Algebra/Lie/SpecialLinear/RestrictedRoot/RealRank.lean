/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.RestrictedRoot.ComplexRank
public import TauCeti.Algebra.Lie.SpecialLinear.RestrictedRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The real rank of $`\mathfrak{sl}_n(\mathbb{R})`

For the Cartan involution $`\theta X = -X^T` of $`\mathfrak{sl}_{r+1}(\mathbb{R})`, the trace-zero
diagonal matrices $`\mathfrak{a}` are a maximal abelian subspace of $`\mathfrak{p}` with
$`\mathfrak{m} = 0`
({name}`TauCeti.restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal`). So
$`\mathfrak{a}` attains the real rank
({name}`LieEquiv.IsMaximalAbelianInP.finrank_eq_realRank_of_eq_bot`), and the real rank of
$`\mathfrak{sl}_{r+1}(\mathbb{R})` is $`\dim \mathfrak{a} = r`.

## Main results

* {forward}`TauCeti.realRank_sl`: the real rank of $`\mathfrak{sl}_{r+1}(\mathbb{R})` is $`r`.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Chapter VI, §4, and Appendix C.
-/

public section

open LieAlgebra LieAlgebra.SpecialLinear Module

namespace TauCeti

/-- *The real rank of $`\mathfrak{sl}_{r+1}(\mathbb{R})` is {lean}`r`*: the trace-zero diagonal
matrices are a maximal abelian subspace of $`\mathfrak{p}` of dimension {lean}`r` with
$`\mathfrak{m} = 0`. -/
theorem realRank_sl (r : ℕ) : realRank (sl (Fin (r + 1)) ℝ) = r := by
  rw [← isMaximalAbelianInP_specialLinearDiagonal.finrank_eq_realRank_of_eq_bot
      (isCartanInvolution_specialLinearNegTranspose r)
      restrictedRootSpace_zero_inf_fixedSubalgebra_specialLinearDiagonal,
    finrank_eq_card_basis (specialLinearCorootBasis r ℝ), Fintype.card_fin]

end TauCeti
