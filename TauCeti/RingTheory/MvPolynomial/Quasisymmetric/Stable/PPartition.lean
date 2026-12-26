/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.PPartition
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Basis
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Stable.Reverse
import scripts.DocRoles

set_option doc.verso true

/-!
# The P-partition enumerator as a quasisymmetric function

Let $`P` be a finite poset with $`n` elements and a labelling $`\gamma : P \to L`. The P-partition
enumerators $`K_{P,\gamma}` in the alphabets {forward_lean}`Fin d`
({name}`TauCeti.pPartitionEnumerator`) are quasisymmetric, homogeneous of degree $`n` and compatible
under setting the last variable to zero, so they form a quasisymmetric function of degree $`n`,
{forward}`TauCeti.stablePPartitionEnumerator` of $`R`, $`\gamma` and a proof $`hn` that
$`\operatorname{card} P = n`. This proof records the degree, so that enumerators of different
posets with $`n` elements lie in the same module.

Its coordinate at the monomial quasisymmetric function $`M_{\alpha}`, for a composition
$`\alpha = (a_0, \ldots, a_{k-1})` of $`n`, is the number of $`(P, \gamma)`-partitions
{forward_lean}`P → Fin k` that take each value $`i` exactly $`a_i` times, a natural number cast into
$`R` ({forward}`TauCeti.stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator`).

The properties of the enumerators in finite alphabets hold for these quasisymmetric functions: for
an injective labelling $`\gamma` in a linear order, $`K_{P,\gamma}` is the sum, over the linear
extensions $`w` of $`P`, of the enumerators of the chains {forward_lean}`Fin n` labelled by
$`\gamma \circ w`; the enumerator of a disjoint union is the product of the enumerators in the ring
$`\mathrm{QSym}_R`; and, for labels in a linear order, $`K_{P,\gamma}` depends on $`\gamma` only
through the covering pairs it labels decreasingly. The reversal $`\rho` of $`\mathrm{QSym}_R` turns
the enumerator of $`P` into that of the dual poset, with the labels compared in the reversed order.

## Main definitions

* {forward}`TauCeti.stablePPartitionEnumerator` (of $`R`, $`\gamma` and $`hn`): the P-partition
  enumerator $`K_{P,\gamma}` as a quasisymmetric function of degree $`n`.

## Main results

* {forward}`TauCeti.stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator`: the monomial
  coordinates of $`K_{P,\gamma}`.
* {forward}`TauCeti.stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp`: the
  expansion of $`K_{P,\gamma}` over the linear extensions of $`P`.
* {forward}`TauCeti.of_stablePPartitionEnumerator_sumElim`: the enumerator of a disjoint union is
  the product.
* {forward}`TauCeti.stablePPartitionEnumerator_congr_label`: the dependence on the labelling.
* {forward}`TauCeti.stableQuasisymmetricReverse_stablePPartitionEnumerator`: the reversal of
  $`K_{P,\gamma}`.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

open MvPolynomial Function

variable {R : Type*} [CommSemiring R] {P L : Type*} [Fintype P] [PartialOrder P] {n : ℕ}

section LT

variable [LT L]

variable (R) in
/-- *The P-partition enumerator* $`K_{P,\gamma}` of a poset {lean}`P` with {lean}`n` elements and a
labelling {lean}`γ`, as a quasisymmetric function of degree {lean}`n`: the compatible family of the
P-partition enumerators {lean}`fun d : ℕ => TauCeti.pPartitionEnumerator (Fin d) R γ` in all finite
alphabets. -/
noncomputable def stablePPartitionEnumerator (γ : P → L) (hn : Fintype.card P = n) :
    stableQuasisymmetricSubmodule R n :=
  ⟨fun d => pPartitionEnumerator (Fin d) R γ, mem_stableQuasisymmetricSubmodule.mpr fun d =>
    ⟨isQuasisymmetric_pPartitionEnumerator γ, hn ▸ isHomogeneous_pPartitionEnumerator γ,
      aeval_snoc_zero_pPartitionEnumerator d γ⟩⟩

/-- The projection of $`K_{P,\gamma}` to {lean}`d` variables is the P-partition enumerator in the
alphabet {lean}`Fin d`. -/
@[simp]
theorem stableQuasisymmetricProj_stablePPartitionEnumerator (d : ℕ) (γ : P → L)
    (hn : Fintype.card P = n) :
    stableQuasisymmetricProj R n d (stablePPartitionEnumerator R γ hn) =
      pPartitionEnumerator (Fin d) R γ := by
  rw [stablePPartitionEnumerator, stableQuasisymmetricProj_mk]

open Classical in
/-- *The monomial coordinates of the P-partition enumerator*: for a composition
$`\alpha = (a_0, \ldots, a_{k-1})` of {lean}`n`, the coordinate of $`K_{P,\gamma}` at $`M_{\alpha}`
is the number of $`(P, \gamma)`-partitions $`f : P \to \operatorname{Fin}(k)` that take each value
$`i` exactly $`a_i` times, a natural number cast into {lean}`R`. -/
@[simp]
theorem stableMonomialQuasisymmetricBasis_repr_stablePPartitionEnumerator (γ : P → L)
    (hn : Fintype.card P = n) (α : Composition n) :
    (stableMonomialQuasisymmetricBasis R n).repr (stablePPartitionEnumerator R γ hn) α =
      (Finset.univ.filter fun f : P → Fin α.length =>
        IsPPartition γ f ∧ ∀ i, (Finset.univ.filter (f · = i)).card = α.blocksFun i).card := by
  rw [stableMonomialQuasisymmetricBasis_repr_apply _ α strictMono_id,
    stableQuasisymmetricProj_stablePPartitionEnumerator, coeff_pPartitionEnumerator,
    Finset.filter_filter]
  simp [Finsupp.ext_iff, Finsupp.single_apply, eq_comm]

/-- The P-partition enumerator of the empty poset is the quasisymmetric function $`1`. -/
@[simp]
theorem of_stablePPartitionEnumerator_of_isEmpty [IsEmpty P] (γ : P → L)
    (hn : Fintype.card P = n) :
    DirectSum.of _ n (stablePPartitionEnumerator R γ hn) = (1 : QuasisymmetricFunction R) :=
  QuasisymmetricFunction.ext_specialization fun d => by simp

/-- *The P-partition enumerator of a disjoint union is the product of the enumerators* in the ring
of quasisymmetric functions: for the disjoint union $`P \oplus Q`, with no relations between the two
parts, labelled by {lean}`Sum.elim γ δ`,
$`K_{P \oplus Q, \operatorname{elim}(\gamma, \delta)} = K_{P,\gamma} K_{Q,\delta}`. -/
theorem of_stablePPartitionEnumerator_sumElim {Q : Type*} [Fintype Q] [PartialOrder Q] {k m : ℕ}
    (γ : P → L) (δ : Q → L) (hk : Fintype.card (P ⊕ Q) = k) (hn : Fintype.card P = n)
    (hm : Fintype.card Q = m) :
    (DirectSum.of _ k (stablePPartitionEnumerator R (Sum.elim γ δ) hk) :
        QuasisymmetricFunction R) =
      DirectSum.of _ n (stablePPartitionEnumerator R γ hn) *
        DirectSum.of _ m (stablePPartitionEnumerator R δ hm) :=
  QuasisymmetricFunction.ext_specialization fun d => by simp

/-- *The reversal passes to the dual poset*: the reversal $`\rho` of the order of the variables
sends $`K_{P,\gamma}` to the P-partition enumerator of the dual poset $`P^{od}`, with the labels
compared in the reversed order. -/
@[simp]
theorem stableQuasisymmetricReverse_stablePPartitionEnumerator (γ : P → L)
    (hn : Fintype.card P = n) :
    stableQuasisymmetricReverse R n (stablePPartitionEnumerator R γ hn) =
      stablePPartitionEnumerator R (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ)
        ((Fintype.card_orderDual P).trans hn) :=
  stableQuasisymmetricSubmodule_ext fun d => by
    simp [rename_pPartitionEnumerator_of_strictAnti Fin.rev_strictAnti Fin.rev_surjective]

end LT

section LinearOrder

variable [LinearOrder L]

/-- *The P-partition enumerator depends on the labelling only through its descents along covering
pairs*: if two labellings {lean}`γ` and {lean}`γ'` label the same covering pairs $`s \lessdot t`
decreasingly, then $`K_{P,\gamma} = K_{P,\gamma'}`. -/
theorem stablePPartitionEnumerator_congr_label {L' : Type*} [LinearOrder L'] {γ : P → L}
    {γ' : P → L'} (hn : Fintype.card P = n) (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    stablePPartitionEnumerator R γ hn = stablePPartitionEnumerator R γ' hn :=
  stableQuasisymmetricSubmodule_ext fun d => by simp [pPartitionEnumerator_congr_label h]

open Classical in
/-- *The expansion of the P-partition enumerator over linear extensions*: for an injective labelling
{lean}`γ` of a poset {lean}`P` with {lean}`n` elements, $`K_{P,\gamma}` is the sum, over the linear
extensions $`w : \operatorname{Fin}(n) \simeq P` of {lean}`P` (the bijections with
{name}`Equiv.symm` of $`w` strictly monotone), of the enumerators
$`K_{\operatorname{Fin}(n), \gamma \circ w}` of the labelled chains. -/
theorem stablePPartitionEnumerator_eq_sum_stablePPartitionEnumerator_comp {γ : P → L}
    (hγ : Injective γ) (hn : Fintype.card P = n) :
    stablePPartitionEnumerator R γ hn =
      ∑ w : {w : Fin n ≃ P // StrictMono w.symm},
        stablePPartitionEnumerator R (γ ∘ w.val) (Fintype.card_fin n) := by
  subst hn
  exact stableQuasisymmetricSubmodule_ext fun d => by
    simp [pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp hγ]

end LinearOrder

end TauCeti
