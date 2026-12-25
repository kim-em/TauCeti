/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Folding.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The folded Cartan matrix of a diagram automorphism is of finite type

Let {forward_lean}`(B : Matrix I I ℤ)` be positive definite with diagonal entries $`2` and
nonpositive off-diagonal entries, the Cartan matrix of a simply laced Dynkin diagram, possibly
disconnected, and let {forward_lean}`(σ : Equiv.Perm I)` be a diagram automorphism,
{forward_lean}`(B : Matrix I I ℤ).reindex (σ : Equiv.Perm I) σ = B`. The folded Cartan matrix $`C` =
{forward_lean}`Matrix.foldedCartanMatrix (B : Matrix I I ℤ) (σ : Equiv.Perm I)`, indexed by the
$`\sigma`-orbits of vertices with $`H` rows and $`E` columns, is the Cartan matrix of the Lie
algebra fixed by the pinned action of $`\sigma`.

This file shows that $`C` is of finite type in the sense of {name}`TauCeti.IsFiniteType`
({forward}`Matrix.isFiniteType_foldedCartanMatrix`), so that the classification of finite-type
Cartan matrices applies to it. The symmetrization is explicit: multiplying row $`O` of $`C` by the
positive folding symmetrizer $`\delta_O` ({name}`Matrix.foldingSymmetrizer`) gives the positive
definite Gram matrix of the folded simple roots ({name}`Matrix.foldedGramMatrix`), both from
{module}`TauCeti.LinearAlgebra.Matrix.Cartan.Folding.Basic`.

## Main results

* {forward}`Matrix.isFiniteType_foldedCartanMatrix`: the folded Cartan matrix is of finite type.

## References

* V. G. Kac, _Infinite dimensional Lie algebras_, third edition, Cambridge University Press (1990),
  §7.9, for the fixed points of a diagram automorphism and the folded Cartan matrix.
-/

public section

namespace Matrix

variable {I : Type*} [Fintype I] [DecidableEq I] {B : Matrix I I ℤ} {σ : Equiv.Perm I}

/-- *The folded Cartan matrix is of finite type.* For a positive definite {lean}`σ`-invariant
{lean}`B` with diagonal entries $`2` and nonpositive off-diagonal entries, the folded Cartan matrix
is a generalized Cartan matrix with positive symmetrizer $`\delta_O`, the value of
{lean}`Matrix.foldingSymmetrizer B σ` at the orbit $`O`, whose symmetrization is the positive
definite folded Gram matrix. -/
theorem isFiniteType_foldedCartanMatrix (hB : B.PosDef) (hdiag : ∀ i, B i i = 2)
    (hoff : ∀ i j, i ≠ j → B i j ≤ 0) (hσ : B.reindex σ σ = B) :
    TauCeti.IsFiniteType (B.foldedCartanMatrix σ) := by
  refine TauCeti.isFiniteType_of (foldedCartanMatrix_apply_self hB hdiag hoff hσ)
    (fun _ _ ↦ foldedCartanMatrix_nonpos hB hdiag hoff hσ)
    (foldingSymmetrizer_pos hB hdiag hoff hσ) ?_
  convert posDef_foldedGramMatrix σ hB using 1
  ext O P
  exact foldingSymmetrizer_mul_foldedCartanMatrix hB hdiag hoff hσ O P

end Matrix
