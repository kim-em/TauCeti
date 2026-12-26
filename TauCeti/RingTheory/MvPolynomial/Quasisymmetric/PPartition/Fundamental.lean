/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Fundamental
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
import scripts.DocRoles

set_option doc.verso true

/-!
# P-partition enumerators in the fundamental quasisymmetric polynomials

The P-partition enumerator of the chain {forward_lean}`Fin n` labelled by a word $`u` is the
fundamental quasisymmetric polynomial $`F_{\alpha}` of the descent composition $`\alpha` of $`u`,
the composition of $`n` whose interior partial sums are the $`i + 1` for the descents $`i` of $`u`
({forward}`TauCeti.pPartitionEnumerator_fin`). The expansion of a P-partition enumerator over the
linear extensions of the poset is therefore an expansion in fundamental quasisymmetric polynomials:
for a poset $`P` with $`n` elements and an injective labelling $`\gamma`, $`K_{P,\gamma}` is the sum
of the $`F` of the descent compositions of the words $`\gamma \circ w`, over the linear extensions
$`w` in {forward_lean}`Fin n ≃ P` of $`P`
({forward}`TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric`).

For the disjoint union of two chains this is the product rule for the fundamental quasisymmetric
polynomials ({forward}`TauCeti.fundamentalQuasisymmetric_mul`). Let $`u` and $`v` be words of
lengths $`m` and $`n` such that the letters of $`u` and of $`v` together are distinct. The linear
extensions $`w` in {forward_lean}`Fin (m + n) ≃ Fin m ⊕ Fin n` of the disjoint union are the ways to
shuffle the $`m` positions of $`u` with the $`n` positions of $`v`, keeping the order within each
word, and {forward_lean}`Sum.elim u v ∘ w` is the shuffled word. The product of the $`F` of the
descent compositions of $`u` and $`v` is the sum of the $`F` of the descent compositions of the
shuffles.

## Main results

* {forward}`TauCeti.pPartitionEnumerator_fin`: the P-partition enumerator of a labelled chain.
* {forward}`TauCeti.pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric`: the expansion of
  $`K_{P,\gamma}` in fundamental quasisymmetric polynomials.
* {forward}`TauCeti.fundamentalQuasisymmetric_mul`: the product of two fundamental
  quasisymmetric polynomials is a sum over shuffles.

## References

* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984).
* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

open Function MvPolynomial

variable {σ R L : Type*} [Fintype σ] [LinearOrder σ] [CommSemiring R] [LinearOrder L]

/-- *The P-partition enumerator of a labelled chain is a fundamental quasisymmetric polynomial*: for
the chain {lean}`Fin n` labelled by a word {lean}`u`, it is the $`F_{\alpha}` of the descent
composition $`\alpha` of {lean}`u`. -/
@[simp]
theorem pPartitionEnumerator_fin {n : ℕ} (u : Fin n → L) :
    pPartitionEnumerator σ R u =
      fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet u)) := by
  rw [pPartitionEnumerator_def, fundamentalQuasisymmetric_ofDescentSet]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPPartition_fin_iff_monotone_descentSet]

/-- *P-partition enumerators expand in fundamental quasisymmetric polynomials*: for a poset
{lean}`P` with {lean}`n` elements and an injective labelling {lean}`γ`, $`K_{P,\gamma}` is the sum,
over the linear extensions $`w` in {forward_lean}`Fin n ≃ P` of {lean}`P` (the bijections with
$`w^{-1}` ({name}`Equiv.symm` of $`w`) strictly monotone), of the $`F_{\alpha}` of the descent
composition $`\alpha` of the word $`\gamma \circ w`.
-/
theorem pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric {P : Type*} [Fintype P]
    [PartialOrder P] {γ : P → L} (hγ : Injective γ) {n : ℕ} (hn : Fintype.card P = n)
    [Fintype {w : Fin n ≃ P // StrictMono w.symm}] :
    pPartitionEnumerator σ R γ =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet (γ ∘ w.val))) := by
  subst hn
  rw [pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ]
  -- The `Fintype` instance of the statement may differ from the one of the expansion.
  exact Finset.sum_congr (Finset.ext fun w => by simp only [Finset.mem_univ]) fun w _ =>
    pPartitionEnumerator_fin _

open Classical in
/-- *The product of two fundamental quasisymmetric polynomials is a sum over shuffles*: for words
{lean}`u` and {lean}`v` whose letters are all distinct, the product of the $`F` of their descent
compositions is the sum of the $`F` of the descent compositions of the shuffles of {lean}`u` and
{lean}`v`. A shuffle is given by a bijection $`w` in {forward_lean}`Fin (m + n) ≃ Fin m ⊕ Fin n`
that lists the positions of {lean}`u`, and those of {lean}`v`, in increasing order; its word is
{forward_lean}`Sum.elim u v ∘ w`.

Every composition is the descent composition of a permutation, by
{name}`Composition.exists_perm_ofDescentSet_descentSet_eq`, and shifting the letters of {lean}`v`
past those of {lean}`u` does not change its descent set ({name}`StrictMono.descentSet_comp`), so
this computes every product of two fundamental quasisymmetric polynomials. -/
theorem fundamentalQuasisymmetric_mul {m n : ℕ} {u : Fin m → L}
    {v : Fin n → L} (h : Injective (Sum.elim u v)) :
    fundamentalQuasisymmetric σ R (Composition.ofDescentSet m (descentSet u)) *
        fundamentalQuasisymmetric σ R (Composition.ofDescentSet n (descentSet v)) =
      ∑ w : {w : Fin (m + n) ≃ Fin m ⊕ Fin n // StrictMono w.symm},
        fundamentalQuasisymmetric σ R
          (Composition.ofDescentSet (m + n) (descentSet (Sum.elim u v ∘ w.val))) := by
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [← pPartitionEnumerator_fin, ← pPartitionEnumerator_fin, ← pPartitionEnumerator_sumElim,
    pPartitionEnumerator_eq_sum_fundamentalQuasisymmetric h hcard]

end TauCeti
