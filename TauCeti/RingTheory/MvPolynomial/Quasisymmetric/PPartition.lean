/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Polynomial.Basic
public import TauCeti.Combinatorics.Enumerative.PPartition.GeneratingFunction
public import TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Basic
import Mathlib.Algebra.Polynomial.Coeff
import TauCeti.RingTheory.MvPolynomial.PrincipalSpecialization
import scripts.DocRoles

set_option doc.verso true

/-!
# The P-partition enumerator

For a finite poset $`P` with a labelling $`\gamma : P \to L` and a finite preordered alphabet
$`\sigma` (typically linearly ordered), the _P-partition enumerator_ $`K_{P,\gamma}` is the sum of
the monomials $`\prod_{s \in P} x_{f s}` over the $`(P, \gamma)`-partitions $`f : P \to \sigma`
({forward}`TauCeti.pPartitionEnumerator`). Its coefficient at an exponent vector $`t` is the number
of $`(P, \gamma)`-partitions taking each letter $`i` exactly $`t(i)` times, a natural number cast
into the coefficient semiring $`R` ({forward}`TauCeti.coeff_pPartitionEnumerator`).

Discarding the letters outside the range of an order embedding of alphabets
$`\tau \hookrightarrow o \sigma` turns $`K_{P,\gamma}` over $`\sigma` into $`K_{P,\gamma}` over
$`\tau` ({forward}`TauCeti.killCompl_pPartitionEnumerator`). So, for linearly ordered alphabets,
$`K_{P,\gamma}` is quasisymmetric, and the $`K_{P,\gamma}` in the alphabets {forward_lean}`Fin d`
are compatible under setting the last variable to zero; $`K_{P,\gamma}` is also homogeneous of
degree $`|P|`, as the components of a quasisymmetric function of degree $`|P|` must be.

The finite-alphabet API here (alphabet restriction, quasisymmetry, setting the last variable to
zero, homogeneity and change of coefficients) follows the pattern of the monomial quasisymmetric
polynomials in {module -checked}`TauCeti.RingTheory.MvPolynomial.Quasisymmetric.Monomial`.

The fundamental theorem of P-partitions, {name}`TauCeti.existsUnique_isPPartition_comp`, gives the
expansion $`K_{P,\gamma} = \sum_w K_{\operatorname{Fin} n, \gamma \circ w}` over the linear
extensions $`w` of $`P`, for an injective labelling
({forward}`TauCeti.pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp`); each summand is the
enumerator of the chain {forward_lean}`Fin n` labelled by the word $`\gamma \circ w`. The enumerator
of a disjoint union is the product of the enumerators
({forward}`TauCeti.pPartitionEnumerator_sumElim`), the enumerator of the empty poset is $`1`, and
the enumerator depends on the labelling only through the covering pairs it labels decreasingly
({forward}`TauCeti.pPartitionEnumerator_congr_label`).

The principal specialization $`x_i = q^i` of $`K_{P,\gamma}` in the alphabet {forward_lean}`Fin d`
agrees in the degrees below $`d` with the generating function $`\sum_f q^{|f|}` of the
natural-number valued $`(P, \gamma)`-partitions
({forward}`TauCeti.coeff_aeval_pow_pPartitionEnumerator`), whose product with
$`\prod_{k=1}^{|P|} (1 - q^k)` Stanley's theorem
{name}`TauCeti.pPartitionGenFun_mul_prod_one_sub_X_pow` computes.

## Main definitions

* {forward}`TauCeti.pPartitionEnumerator`: the P-partition enumerator $`K_{P,\gamma}` in the
  alphabet $`\sigma` with coefficients in $`R`.

## Main results

* {forward}`TauCeti.pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp`: the expansion over
  linear extensions.
* {forward}`TauCeti.isQuasisymmetric_pPartitionEnumerator`: $`K_{P,\gamma}` is quasisymmetric.
* {forward}`TauCeti.aeval_snoc_zero_pPartitionEnumerator`: setting the last variable to zero
  preserves $`K_{P,\gamma}`.
* {forward}`TauCeti.pPartitionEnumerator_sumElim`: the enumerator of a disjoint union is the
  product.
* {forward}`TauCeti.rename_pPartitionEnumerator_of_strictAnti`: reversing the alphabet turns the
  enumerator of $`P` into that of the dual poset.
* {forward}`TauCeti.coeff_aeval_pow_pPartitionEnumerator`: the principal specializations of
  $`K_{P,\gamma}` converge coefficientwise to the generating function of the P-partitions.
* {forward}`TauCeti.pPartitionGenFun_orderDual_of_isSymmetric`: if the enumerators of $`P` are
  symmetric, then $`P` and its dual have the same generating function of P-partitions.

## References

* R. P. Stanley, _Enumerative Combinatorics_, Volume 2, §7.19.
* I. M. Gessel, _Multipartite P-partitions and inner products of skew Schur functions_,
  Contemporary Mathematics 34 (1984), Theorem 1.
* D. Grinberg and V. Reiner, _Hopf algebras in combinatorics_, §5.2.
-/

public section

namespace TauCeti

open Finsupp MvPolynomial Function

variable (σ R : Type*) [Fintype σ] [CommSemiring R]
  {P L : Type*} [Fintype P] [PartialOrder P]

/-- The *P-partition enumerator* $`K_{P,\gamma}` of a finite poset {lean}`P` with labelling
{lean}`γ`, in the alphabet {lean}`σ`: the sum of the monomials $`\prod_{s \in P} x_{f s}` over the
$`(P, \gamma)`-partitions $`f : P \to \sigma`. -/
noncomputable def pPartitionEnumerator [Preorder σ] [LT L] (γ : P → L) : MvPolynomial σ R :=
  open Classical in
  ∑ f ∈ (Finset.univ : Finset (P → σ)).filter (IsPPartition γ), ∏ s, X (f s)

variable {σ R}

section Preorder

variable [Preorder σ]

section LT

variable [LT L]

open Classical in
/-- The P-partition enumerator is the sum of the monomials $`\prod_{s \in P} x_{f s}` over the
$`(P, \gamma)`-partitions $`f : P \to \sigma`. -/
theorem pPartitionEnumerator_def (γ : P → L) :
    pPartitionEnumerator σ R γ =
      ∑ f ∈ (Finset.univ : Finset (P → σ)).filter (IsPPartition γ), ∏ s, X (f s) := by
  rw [pPartitionEnumerator]

open Classical in
/-- *The coefficients of the P-partition enumerator*: the coefficient of $`K_{P,\gamma}` at an
exponent vector {lean}`t` is the number of $`(P, \gamma)`-partitions $`f : P \to \sigma` taking each
letter $`i` exactly $`t(i)` times, a natural number cast into {lean}`R`. -/
theorem coeff_pPartitionEnumerator (γ : P → L) (t : σ →₀ ℕ) :
    (pPartitionEnumerator σ R γ).coeff t =
      ((Finset.univ.filter (IsPPartition γ)).filter
        fun f : P → σ => ∑ s, single (f s) 1 = t).card := by
  simp only [pPartitionEnumerator_def, coeff_sum, X, ← monomial_sum_one, coeff_monomial,
    Finset.sum_boole, @eq_comm _ t]

/-- The P-partition enumerator of the empty poset is $`1`. -/
@[simp]
theorem pPartitionEnumerator_of_isEmpty [IsEmpty P] (γ : P → L) :
    pPartitionEnumerator σ R γ = 1 := by
  classical
  rw [pPartitionEnumerator_def, Finset.filter_true_of_mem fun f _ =>
      ⟨fun s => isEmptyElim s, fun s => isEmptyElim s⟩,
    Finset.univ_eq_empty (α := P)]
  simp only [Finset.prod_empty, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]

/-- *Discarding letters preserves the P-partition enumerator*: for an order embedding of finite
alphabets $`e : \tau \hookrightarrow o \sigma`, discarding the letters outside the range of
{lean}`e`, and renaming $`x_{e j}` to $`x_j`, turns $`K_{P,\gamma}` over {lean}`σ` into
$`K_{P,\gamma}` over {lean}`τ`. -/
theorem killCompl_pPartitionEnumerator {τ : Type*} [Fintype τ] [Preorder τ] (e : τ ↪o σ)
    (γ : P → L) :
    killCompl e.injective (pPartitionEnumerator σ R γ) = pPartitionEnumerator τ R γ := by
  classical
  simp only [pPartitionEnumerator_def, map_sum, map_prod]
  -- The partitions with values in the range of `e` are those of the form `e ∘ g`, for a partition
  -- `g` with values in `τ`; every other monomial contains a variable outside the range of `e`.
  symm
  calc ∑ g ∈ Finset.univ.filter (IsPPartition γ), ∏ s, (X (g s) : MvPolynomial τ R)
      = ∑ f ∈ (Finset.univ.filter (IsPPartition γ)).image (e ∘ ·),
          ∏ s, killCompl e.injective (X (f s) : MvPolynomial σ R) := by
        rw [Finset.sum_image fun g _ g' _ h => e.injective.comp_left h]
        simp only [comp_apply, killCompl_X]
    _ = _ := by
        refine Finset.sum_subset (fun f hf => ?_) fun f hf hnot => ?_
        · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (isPPartition_comp_iff e).mpr (Finset.mem_filter.mp hg).2⟩
        · obtain ⟨s, hs⟩ : ∃ s, f s ∉ Set.range e := by
            by_contra! h
            obtain ⟨g, rfl⟩ : f ∈ Set.range (Pi.map fun _ : P => e) := by
              rw [Set.range_piMap]
              exact Set.mem_univ_pi.mpr h
            exact hnot (Finset.mem_image.mpr ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (isPPartition_comp_iff e).mp (Finset.mem_filter.mp hf).2⟩, rfl⟩)
          exact Finset.prod_eq_zero (Finset.mem_univ s) (killCompl_X_of_notMem_range _ hs)

/-- The P-partition enumerator is homogeneous of degree $`|P|`. -/
theorem isHomogeneous_pPartitionEnumerator (γ : P → L) :
    (pPartitionEnumerator σ R γ).IsHomogeneous (Fintype.card P) := by
  classical
  rw [pPartitionEnumerator_def]
  exact IsHomogeneous.sum _ _ _ fun f _ => by
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] using
      IsHomogeneous.prod Finset.univ (fun s => (X (f s) : MvPolynomial σ R)) (fun _ => 1)
        fun s _ => isHomogeneous_X R (f s)

/-- Mapping the coefficients along a semiring homomorphism {lean}`f : R →+* S` sends the P-partition
enumerator over {lean}`R` to the P-partition enumerator over {lean}`S`. -/
@[simp]
theorem map_pPartitionEnumerator {S : Type*} [CommSemiring S] (f : R →+* S) (γ : P → L) :
    map f (pPartitionEnumerator σ R γ) = pPartitionEnumerator σ S γ := by
  simp only [pPartitionEnumerator_def, map_sum, map_prod, map_X]

/-- *The P-partition enumerator of a disjoint union is the product of the enumerators*: for the
disjoint union $`P \oplus Q`, with no relations between the two parts, labelled by
{lean}`Sum.elim γ δ`,
$`K_{P \oplus Q, \operatorname{elim}(\gamma, \delta)} = K_{P,\gamma} K_{Q,\delta}`. -/
@[simp]
theorem pPartitionEnumerator_sumElim {Q : Type*} [Fintype Q] [PartialOrder Q] (γ : P → L)
    (δ : Q → L) :
    pPartitionEnumerator σ R (Sum.elim γ δ) =
      pPartitionEnumerator σ R γ * pPartitionEnumerator σ R δ := by
  classical
  simp only [pPartitionEnumerator_def, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (Equiv.sumArrowEquivProdArrow P Q σ) (fun f => ?_) fun f _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    exact isPPartition_sumElim_iff
  · simp only [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow_apply_fst,
      Equiv.sumArrowEquivProdArrow_apply_snd]

end LT

/-- *The P-partition enumerator depends on the labelling only through its descents along covering
pairs*: if two labellings {lean}`γ` and {lean}`γ'` label the same covering pairs $`s \lessdot t`
decreasingly, then $`K_{P,\gamma} = K_{P,\gamma'}`. -/
theorem pPartitionEnumerator_congr_label [LinearOrder L] {L' : Type*} [LinearOrder L']
    {γ : P → L} {γ' : P → L'} (h : ∀ ⦃s t⦄, s ⋖ t → (γ t < γ s ↔ γ' t < γ' s)) :
    pPartitionEnumerator σ R γ = pPartitionEnumerator σ R γ' := by
  classical
  let := Fintype.toLocallyFiniteOrder (α := P)
  simp only [pPartitionEnumerator_def, isPPartition_congr_label (σ := σ) h]

end Preorder

section LinearOrder

variable [LinearOrder σ]

section LT

variable [LT L]

/-- The P-partition enumerator in a linearly ordered alphabet is quasisymmetric. -/
theorem isQuasisymmetric_pPartitionEnumerator (γ : P → L) :
    (pPartitionEnumerator σ R γ).IsQuasisymmetric :=
  isQuasisymmetric_iff_killCompl.mpr fun _ φ ψ =>
    (killCompl_pPartitionEnumerator φ γ).trans (killCompl_pPartitionEnumerator ψ γ).symm

/-- *Setting the last variable to zero preserves the P-partition enumerator*: evaluating
$`K_{P,\gamma}` in $`d + 1` variables at $`x_0, \ldots, x_{d-1}, 0` gives $`K_{P,\gamma}` in
{lean}`d` variables. -/
@[simp]
theorem aeval_snoc_zero_pPartitionEnumerator (d : ℕ) (γ : P → L) :
    aeval (Fin.snoc (X : Fin d → MvPolynomial (Fin d) R) 0)
        (pPartitionEnumerator (Fin (d + 1)) R γ) =
      pPartitionEnumerator (Fin d) R γ := by
  rw [aeval_snoc_X_zero_eq_killCompl]
  exact killCompl_pPartitionEnumerator Fin.castSuccOrderEmb γ

/-- *Reversing the alphabet passes to the dual poset*: for a strictly antitone surjection
$`f : \sigma \to \tau` of finite linearly ordered alphabets, renaming $`x_a` to $`x_{f a}` turns
$`K_{P,\gamma}` over {lean}`σ` into the P-partition enumerator over {lean}`τ` of the dual poset
$`P^{od}`, with the labels compared in the reversed order. In particular, this applies to
{name}`Fin.rev` on the variables {forward_lean}`Fin d`. -/
theorem rename_pPartitionEnumerator_of_strictAnti {τ : Type*} [Fintype τ] [LinearOrder τ]
    {f : σ → τ} (hf : StrictAnti f) (hf' : Surjective f) (γ : P → L) :
    rename f (pPartitionEnumerator σ R γ) =
      pPartitionEnumerator τ R (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ) := by
  classical
  let e : σᵒᵈ ↪o τ := OrderEmbedding.ofStrictMono (f ∘ OrderDual.ofDual) hf.dual_left
  simp only [pPartitionEnumerator_def, map_sum, map_prod, rename_X]
  refine Finset.sum_equiv (OrderDual.ofDual.symm.arrowCongr (.ofBijective f ⟨hf.injective, hf'⟩))
    (fun g => ?_) fun g _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact isPPartition_orderDual_iff.symm.trans (isPPartition_comp_iff e).symm
  · exact (Equiv.prod_comp OrderDual.ofDual fun s => (X (f (g s)) : MvPolynomial τ R)).symm

end LT

variable [LinearOrder L]

open Classical in
/-- *The expansion of the P-partition enumerator over linear extensions*: for an injective labelling
{lean}`γ`, $`K_{P,\gamma}` is the sum, over the linear extensions
$`w : \operatorname{Fin} n \simeq P` of {lean}`P` (the bijections with {name}`Equiv.symm` of $`w`
strictly monotone, where $`n` = {lean}`Fintype.card P`), of the enumerators
$`K_{\operatorname{Fin} n, \gamma \circ w}` of the labelled chains. -/
theorem pPartitionEnumerator_eq_sum_pPartitionEnumerator_comp {γ : P → L} (hγ : Injective γ) :
    pPartitionEnumerator σ R γ =
      ∑ w : {w : Fin (Fintype.card P) ≃ P // StrictMono w.symm},
        pPartitionEnumerator σ R (γ ∘ w.val) := by
  -- The enumerator of the chain of `w` sums over the `f : P → σ` with `f ∘ w` a partition.
  have hterm (w : Fin (Fintype.card P) ≃ P) : pPartitionEnumerator σ R (γ ∘ w) =
      ∑ f ∈ Finset.univ.filter fun f : P → σ => IsPPartition (γ ∘ w) (f ∘ w), ∏ s, X (f s) := by
    rw [pPartitionEnumerator_def]
    refine Finset.sum_equiv (w.arrowCongr (Equiv.refl σ)) (fun g => ?_) fun g _ => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.arrowCongr_apply,
        Equiv.coe_refl, comp_def, id_eq, Equiv.symm_apply_apply]
    · simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, comp_apply, id_eq]
      exact (Equiv.prod_comp w.symm fun i => X (g i)).symm
  rw [pPartitionEnumerator_def, sum_filter_isPPartition_eq_sum_comp hγ]
  exact Finset.sum_congr rfl fun w _ => (hterm w.val).symm

end LinearOrder

/-- *The principal specialization of the P-partition enumerator*: for $`k < d`, the coefficient of
$`q^k` in $`K_{P,\gamma}(1, q, \ldots, q^{d-1})` is the number of $`(P, \gamma)`-partitions
$`f : P \to \mathbb{N}` of size {lean}`k`, which is the coefficient of $`q^k` in the generating
function $`\sum_f q^{|f|}` ({name}`TauCeti.pPartitionGenFun`). So, as {lean}`d` grows, these
principal specializations converge coefficientwise to $`\sum_f q^{|f|}`. -/
theorem coeff_aeval_pow_pPartitionEnumerator [LT L] (γ : P → L) {d k : ℕ} (hk : k < d) :
    (aeval (fun i : Fin d => (Polynomial.X : Polynomial R) ^ (i : ℕ))
        (pPartitionEnumerator (Fin d) R γ)).coeff k =
      PowerSeries.coeff k (pPartitionGenFun R γ) := by
  classical
  have hcomp (g : P → Fin d) : IsPPartition γ (Fin.val ∘ g) ↔ IsPPartition γ g :=
    isPPartition_comp_iff (Fin.valOrderEmb d)
  rw [coeff_pPartitionGenFun, ← coeff_aeval_pow_sum_prod_X _ hk, pPartitionEnumerator_def]
  simp only [hcomp]

/-- *The generating function of the dual poset*: if the P-partition enumerators $`K_{P,\gamma}` in
the alphabets {forward_lean}`Fin d` are symmetric polynomials, then the generating function
$`\sum_f q^{|f|}` of the $`(P, \gamma)`-partitions is also that of the partitions of the dual poset
$`P^{od}`, with the labels compared in the reversed order. -/
theorem pPartitionGenFun_orderDual_of_isSymmetric [LT L] {γ : P → L}
    (hγ : ∀ d, (pPartitionEnumerator (Fin d) R γ).IsSymmetric) :
    pPartitionGenFun R (OrderDual.toDual ∘ γ ∘ OrderDual.ofDual : Pᵒᵈ → Lᵒᵈ) =
      pPartitionGenFun R γ := by
  ext k
  have hrev : ⇑(Fin.revPerm (n := k + 1)) = Fin.rev := funext Fin.revPerm_apply
  have h := hγ (k + 1) Fin.revPerm
  rw [hrev, rename_pPartitionEnumerator_of_strictAnti Fin.rev_strictAnti Fin.rev_surjective] at h
  rw [← coeff_aeval_pow_pPartitionEnumerator _ k.lt_succ_self, h,
    coeff_aeval_pow_pPartitionEnumerator _ k.lt_succ_self]

end TauCeti
