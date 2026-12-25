/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.LinearAlgebra.RootSystem.Positive
import Mathlib.Algebra.Regular.Pow
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.LinearAlgebra.RootSystem.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Weyl denominator

The *Weyl denominator* of a base of a root pairing is the element
$`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})` of the integral group algebra $`\mathbb{Z}[M]` of
the weight space. It is one of the two universal elements that the Weyl character formula compares,
the other being the Weyl numerator
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator")}`TauCeti.weylNumerator`; the
formula is the identity $`\operatorname{ch} L(\lambda) \cdot \Delta = N(\lambda)` in
$`\mathbb{Z}[M]`.

This normalization is the one all of whose exponents lie in the weight lattice $`M`. The symmetric
form $`\prod_{\alpha>0} (e^{\alpha/2} - e^{-\alpha/2})` is $`e^{\rho}` times this one and needs the
half-roots $`\alpha/2`, which need not belong to $`M` — nothing in the hypotheses below makes a root
divisible by two.

Only the positive roots of the base enter, so the denominator asks for far less than the numerator
does: neither the crystallographic nor the reduced hypothesis, nor an invertible $`2`, only what
{name}`TauCeti.posRootsFinset` needs. That is why it lives in this file rather than beside the
numerator, whose Weyl-group combinatorics is a much later dependency.

## Main definitions

* {forward}`TauCeti.weylDenominator`: $`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})`, an element
  of $`\mathbb{Z}[M]`.

## Main results

* {forward}`TauCeti.weylDenominator_eq_sum_powerset`: expanding the product, $`\Delta` is the signed
  sum $`\sum_{T \subseteq \Phi^+} (-1)^{|T|} e^{-\sum_{\alpha \in T} \alpha}` over the subsets of
  the positive roots; hence
* {forward}`TauCeti.coeff_weylDenominator_eq_zero`: $`\Delta` is supported on the negatives of the
  sums of sets of positive roots, which is the statement that it lives in the negative cone, and
  {forward}`TauCeti.neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero`, that statement read
  against {name}`TauCeti.posRootCone`; and
* {forward}`TauCeti.coeff_weylDenominator_zero`: the constant term of $`\Delta` is $`1`, the empty
  set being the only set of positive roots summing to $`0`.
* {forward}`RootPairing.isRegular_one_sub_single_neg_root`: each factor $`1 - e^{-\alpha}` is
  regular, because a root has infinite additive order; hence
* {forward}`TauCeti.isRegular_weylDenominator`: $`\Delta` is a regular element of $`\mathbb{Z}[M]`.
  So a character identity $`f \cdot \Delta = g \cdot \Delta` can be cancelled to $`f = g`.

## References

For a semisimple Lie algebra the Weyl denominator lives on {name}`Module.Dual` $`K` $`H`, for the
root system of a Cartan subalgebra $`H`. As with
{name (scope := "TauCeti.LinearAlgebra.RootSystem.Weyl.Vector")}`TauCeti.weylVector`, the
combinatorics lives at the level of an abstract root pairing, so the Lie-algebra version is a
specialization rather than a rebuild.

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, Ch. VI, §24.
* J.-P. Serre, _Complex Semisimple Lie Algebras_, Ch. VII.
-/

public section

namespace RootPairing

/-- *A root factor $`1 - e^{-\alpha}` is regular* in $`\mathbb{Z}[M]`, in characteristic zero:
$`-\alpha` has infinite additive order, so $`e^{-\alpha} - 1` is regular, and $`1 - e^{-\alpha}` is
its negative. -/
theorem isRegular_one_sub_single_neg_root {ι R M N : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [CharZero R] (P : RootPairing ι R M N) (i : ι) :
    IsRegular (1 - AddMonoidAlgebra.single (-P.root i) 1 : AddMonoidAlgebra ℤ M) := by
  have h := (isUnit_one.neg.isRegular).mul (TauCeti.isRegular_single_sub_one_of_not_isOfFinAddOrder
    (R := ℤ) (isOfFinAddOrder_neg_iff.not.mpr (P.not_isOfFinAddOrder_root i)))
  rwa [neg_one_mul, neg_sub] at h

end RootPairing

namespace TauCeti

universe u v w x

variable {ι : Type u} {R : Type v} {M : Type w} {N : Type x}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : _root_.RootPairing ι R M N) [Finite ι] [CharZero R] (b : P.Base)

/-- *The Weyl denominator* $`\Delta = \prod_{\alpha > 0} (1 - e^{-\alpha})` of a base, an element of
the integral group algebra of the weight space.

This is the normalization all of whose exponents lie in the weight lattice; the symmetric form
$`\prod_{\alpha>0} (e^{\alpha/2} - e^{-\alpha/2})` is $`e^{\rho}` times this one and needs the
half-roots $`\alpha/2`, which need not lie in {lean}`M`. -/
noncomputable def weylDenominator : AddMonoidAlgebra ℤ M :=
  ∏ i ∈ posRootsFinset P b, (1 - AddMonoidAlgebra.single (-P.root i) 1)

/-- $`\Delta` is the product of $`1 - e^{-\alpha}` over the positive roots, by definition. -/
lemma weylDenominator_def : weylDenominator P b =
    ∏ i ∈ posRootsFinset P b, (1 - AddMonoidAlgebra.single (-P.root i) 1) := by
  rw [weylDenominator]

/-- *The Weyl denominator, expanded.* Multiplying out $`\prod_{\alpha>0} (1 - e^{-\alpha})` indexes
the terms by the subsets $`T` of the positive roots, the term of $`T` being
$`(-1)^{|T|} e^{-\sum_{\alpha \in T} \alpha}`.

Every exponent occurring is therefore minus a sum of positive roots, which is the statement that
$`\Delta` lives in the negative cone; {forward}`TauCeti.coeff_weylDenominator_eq_zero` reads that
off. -/
theorem weylDenominator_eq_sum_powerset :
    weylDenominator P b =
      ∑ T ∈ (posRootsFinset P b).powerset,
        AddMonoidAlgebra.single (-∑ i ∈ T, P.root i) ((-1) ^ T.card) := by
  classical
  rw [weylDenominator_def, Finset.prod_sub]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hpow : (-1 : AddMonoidAlgebra ℤ M) ^ T.card
      = AddMonoidAlgebra.single 0 ((-1) ^ T.card) := by
    rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_neg, AddMonoidAlgebra.single_pow,
      smul_zero]
  simp [hpow, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_mul_single]

/-- *The Weyl denominator is supported on the negative cone*: a coefficient of $`\Delta` at a weight
that is not minus the sum of a set of positive roots vanishes. -/
theorem coeff_weylDenominator_eq_zero {x : M}
    (hx : ∀ T ⊆ posRootsFinset P b, x ≠ -∑ i ∈ T, P.root i) :
    (weylDenominator P b).coeff x = 0 := by
  simp only [weylDenominator_eq_sum_powerset, AddMonoidAlgebra.coeff_sum, sum_apply,
    AddMonoidAlgebra.coeff_single]
  exact Finset.sum_eq_zero fun T hT ↦ Finsupp.single_apply_eq_zero.mpr fun h ↦
    absurd h (hx T (Finset.mem_powerset.mp hT))

/-- *The constant term of the Weyl denominator is $`1`.* Expanding
$`\prod_{\alpha>0}(1 - e^{-\alpha})` indexes the terms by the sets of positive roots, and the empty
set is the only one whose sum vanishes. -/
@[simp]
theorem coeff_weylDenominator_zero : (weylDenominator P b).coeff 0 = 1 := by
  classical
  simp only [weylDenominator_eq_sum_powerset, AddMonoidAlgebra.coeff_sum, sum_apply,
    AddMonoidAlgebra.coeff_single]
  refine (Finset.sum_eq_single_of_mem (∅ : Finset ι) (Finset.empty_mem_powerset _) ?_).trans ?_
  · intro T hT hTne
    have hsum : ∑ i ∈ T, P.root i ≠ 0 :=
      (sum_root_eq_zero_iff_of_subset P b (Finset.mem_powerset.mp hT)).not.mpr hTne
    exact Finsupp.single_eq_of_ne (Ne.symm (neg_ne_zero.mpr hsum))
  · simp

/-- *The Weyl denominator is supported on the negative of the positive root cone*: a weight carrying
a nonzero coefficient of $`\Delta` is minus a nonnegative integer combination of the simple roots.
This is {name}`TauCeti.coeff_weylDenominator_eq_zero` read against {name}`TauCeti.posRootCone`, in
the form the weight-cone arguments of the highest weight theory consume. -/
theorem neg_mem_posRootCone_of_coeff_weylDenominator_ne_zero {x : M}
    (hx : (weylDenominator P b).coeff x ≠ 0) : -x ∈ posRootCone P b := by
  by_contra hcone
  refine hx (coeff_weylDenominator_eq_zero P b fun T hT hxT ↦ hcone ?_)
  rw [hxT, neg_neg]
  exact sum_root_mem_posRootCone_of_subset P b hT

/-- *The Weyl denominator is regular*: multiplication by
$`\Delta = \prod_{\alpha>0} (1 - e^{-\alpha})` is injective on $`\mathbb{Z}[M]`, each factor being
regular because a root has infinite additive order. -/
theorem isRegular_weylDenominator : IsRegular (weylDenominator P b) := by
  rw [weylDenominator_def]
  exact IsRegular.prod fun i _ ↦ P.isRegular_one_sub_single_neg_root i

end TauCeti
