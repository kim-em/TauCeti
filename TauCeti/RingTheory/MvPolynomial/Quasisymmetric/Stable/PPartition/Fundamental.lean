/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.PPartition
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental theorem of P-partitions in the quasisymmetric functions

The P-partition enumerator of the chain {forward_lean}`Fin n` labelled by a word $`u`, as a
quasisymmetric function of degree $`n`, is the fundamental quasisymmetric function $`F_{\alpha}` of
the descent composition $`\alpha` of $`u`, the composition of $`n` whose interior partial sums are
the $`i + 1` for the descents $`i` of $`u` ({forward}`TauCeti.stablePPartitionEnumerator_fin`). With
the expansion of $`K_{P,\gamma}` over the linear extensions of $`P` this is the fundamental theorem
of P-partitions in $`\operatorname{QSym}^n`: for a poset $`P` with $`n` elements and an injective
labelling $`\gamma` in a linear order,

$`K_{P,\gamma} = \sum_w F_{\operatorname{comp}(\gamma \circ w)}`,

the sum over the linear extensions {forward_lean}`(w : Fin n ≃ P)` of $`P`, where
$`\operatorname{comp}(\gamma \circ w)` is the descent composition of the word $`\gamma \circ w`.
Reading off coordinates in the fundamental basis, the coordinate of $`K_{P,\gamma}` at $`F_{\alpha}`
is the number of linear extensions $`w` whose word $`\gamma \circ w` has descent composition
$`\alpha`.

These are the statements {name}`TauCeti.pPartitionEnumerator_fin` and
{name}`TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric` in each finite alphabet,
assembled over all alphabets at once.

## Main results

* {forward}`TauCeti.stablePPartitionEnumerator_fin`: the P-partition enumerator of a labelled chain
  is a fundamental quasisymmetric function.
* {forward}`TauCeti.stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric`: the
  expansion of $`K_{P,\gamma}` in the fundamental quasisymmetric functions.
* {forward}`TauCeti.stableFundamentalQuasisymmetricBasis_repr_stablePPartitionEnumerator`: the
  coordinates of $`K_{P,\gamma}` in the fundamental basis count linear extensions by descent
  composition.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, Theorem 5.2.11.
-/

public section

namespace TauCeti

open Function

variable {L : Type*} [LinearOrder L] {P : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- *The P-partition enumerator of a labelled chain is a fundamental quasisymmetric function*: for
the chain {lean}`Fin n` labelled by a word {lean}`u`, $`K_{\operatorname{Fin}(n), u}` is the
$`F_{\alpha}` of the descent composition $`\alpha` of {lean}`u`. -/
@[simp]
theorem stablePPartitionEnumerator_fin (u : Fin n → L) (hn : Fintype.card (Fin n) = n) :
    stablePPartitionEnumerator R u hn =
      stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet u)) :=
  stableQuasisymmetricSubmodule_ext fun d => by simp

/-- *The fundamental theorem of P-partitions*: for a poset {lean}`P` with {lean}`n` elements and an
injective labelling {lean}`γ`, the P-partition enumerator $`K_{P,\gamma}` is the sum, over the
linear extensions {forward_lean}`(w : Fin n ≃ P)` of {lean}`P` (the bijections with
{name}`Equiv.symm` of $`w` strictly monotone), of the fundamental quasisymmetric functions
$`F_{\alpha}` of the descent compositions $`\alpha` of the words $`\gamma \circ w`. -/
theorem stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) [Fintype {w : Fin n ≃ P // StrictMono w.symm}] :
    stablePPartitionEnumerator R γ hn =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        stableFundamentalQuasisymmetric R (Composition.ofDescentSet n (descentSet (γ ∘ w.val))) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric hγ hn]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- *The fundamental coordinates of the P-partition enumerator*: for an injective labelling
{lean}`γ` of a poset {lean}`P` with {lean}`n` elements, the coordinate of $`K_{P,\gamma}` at
$`F_{\alpha}` is the number of linear extensions {forward_lean}`(w : Fin n ≃ P)` of {lean}`P` such
that the word $`\gamma \circ w` has descent composition {lean}`α`, a natural number cast into
{lean}`R`. -/
theorem stableFundamentalQuasisymmetricBasis_repr_stablePPartitionEnumerator {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) [Fintype {w : Fin n ≃ P // StrictMono w.symm}]
    (α : Composition n) :
    (stableFundamentalQuasisymmetricBasis R n).repr (stablePPartitionEnumerator R γ hn) α =
      (Finset.univ.filter fun w : {w : Fin n ≃ P // StrictMono w.symm} =>
        Composition.ofDescentSet n (descentSet (γ ∘ w.val)) = α).card := by
  simp [stablePPartitionEnumerator_eq_sum_stableFundamentalQuasisymmetric hγ hn,
    Finsupp.single_apply, eq_comm]

end CommRing

end TauCeti
