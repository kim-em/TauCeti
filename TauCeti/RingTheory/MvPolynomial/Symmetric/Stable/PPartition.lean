/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PPartition
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.PPartition
import scripts.DocRoles

set_option doc.verso true

/-!
# Schur functions as P-partition enumerators

Label the cells of a Young diagram $`\mu` by any $`\gamma` that increases from left to right along
each row and decreases from top to bottom down each column. Then the Schur function $`s_{\mu}`,
viewed as a quasisymmetric function, is the P-partition enumerator of the poset of cells of $`\mu`.
This is the identity {name}`TauCeti.diagramSchurPoly_eq_pPartitionEnumerator` of polynomials, in all
finite alphabets at once.

The linear extensions of the poset of cells are the standard Young tableaux of shape $`\mu`
({name (scope := "TauCeti.Combinatorics.Young.CellPoset")}`TauCeti.StandardYoungTableau.linearExtensionEquiv`).
So, for an injective $`\gamma` with values in a linear order, the expansion of the P-partition
enumerator over linear extensions
({name}`TauCeti.stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp`) is an expansion
of $`s_{\mu}` over these tableaux.

## Main results

* {forward}`TauCeti.stableSymmetricToQuasisymmetric_stableSchur_eq_stablePPartitionEnumerator`: as a
  quasisymmetric function, $`s_{\mu}` is the P-partition enumerator of the cells of $`\mu`.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19, the proof of Theorem 7.19.7.
-/

public section

namespace TauCeti

/-- *A Schur function is a P-partition enumerator*: for a labelling {lean}`γ` of the cells of
{lean}`μ` that increases from left to right along each row and decreases from top to bottom down
each column, the Schur function $`s_{\mu}`, as a quasisymmetric function, is the P-partition
enumerator $`K_{P,\gamma}` of the poset $`P` of cells of {lean}`μ`, ordered componentwise. -/
theorem stableSymmetricToQuasisymmetric_stableSchur_eq_stablePPartitionEnumerator (R : Type*)
    [CommSemiring R] {μ : YoungDiagram} {L : Type*} [Preorder L] {γ : ↥μ.cells → L}
    (hrow : ∀ c d : ↥μ.cells, c.val.1 = d.val.1 → c.val.2 < d.val.2 → γ c < γ d)
    (hcol : ∀ c d : ↥μ.cells, c.val.2 = d.val.2 → c.val.1 < d.val.1 → γ d < γ c) :
    stableSymmetricToQuasisymmetric R μ.card (stableSchur R (shapePartition μ)) =
      stablePPartitionEnumerator R γ (Fintype.card_coe μ.cells) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [diagramSchurPoly_eq_pPartitionEnumerator d R hrow hcol]

end TauCeti
