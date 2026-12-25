/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Poincare
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.Height
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Identity
import TauCeti.LinearAlgebra.RootSystem.Weyl.HalfSystem
import scripts.DocRoles

set_option doc.verso true

/-!
# Macdonald's formula for the Poincaré polynomial of a Weyl group

Let $`P` be a finite reduced crystallographic root system over a linearly ordered ring in which $`2`
is invertible, with a base, Weyl group $`W` and length function $`\mathcal{l}`. This file proves
*Macdonald's product formula*

$`\sum_{w \in W} t^{\mathcal{l}(w)} = \prod_{\alpha > 0} (1 - t^{ht(\alpha) + 1}) / (1 - t^{ht(\alpha)})`,

in the division-free form
$`\operatorname{poincarePolynomial}(\operatorname{weylCoxeterSystem}(P, b)) \cdot \prod_{\alpha>0} (1 - X^{\operatorname{ht}(\alpha)}) = \prod_{\alpha>0} (1 - X^{\operatorname{ht}(\alpha) + 1})`
of polynomials over $`\mathbb{Z}`
({forward}`RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`).

Together with the factorization $`\sum_w t^{\ell(w)} = \prod_i (1 + t + \cdots + t^{d_i - 1})`
through the degrees $`d_i` of the basic invariants, a separate theorem not proved here, it
determines the number of positive roots of each height: both sides are products of integer powers of
the polynomials $`1 - t^k`, and such an expression is unique.

## The argument

It is Macdonald's. The first step is a lemma on the Weyl numerators
$`N(\lambda) = \sum_w \operatorname{sgn}(w) e^{w \cdot \lambda}` of the weights
$`-\sum_{\alpha \in S} \alpha`, $`S` a set of positive roots:

* $`N(-\sum_{\alpha \in S} \alpha) = \operatorname{sgn}(w) \Delta` if $`S` is the inversion set of
  $`w` ({forward}`RootPairing.weylNumerator_neg_sum_inversionsFinset`), where
  $`\Delta = \prod_{\alpha>0}(1 - e^{-\alpha})` is the Weyl denominator;
* $`N(-\sum_{\alpha \in S} \alpha) = 0` if $`S` is not an inversion set
  ({forward}`RootPairing.weylNumerator_neg_sum_eq_zero`).

The first is the Weyl denominator identity, since $`-\sum_{\alpha \in S} \alpha = w^{-1} \cdot 0`.
For the second, the whole dot orbit of $`-\sum_{\alpha \in S} \alpha` consists of weights
$`-\sum_{\alpha \in A} \alpha`, $`A` a set of positive roots
({name}`RootPairing.exists_dotAction_sub_sum_root`). Such a weight lies in the open chamber of the
dot action only if it is $`0`, because the only antidominant member of the positive root cone is
$`0`; and the translate by $`w` is $`0` only when $`S` is the inversion set of $`w`. The Weyl
numerator is alternating, and an alternating element vanishing on the open dot chamber is zero.
(Macdonald reaches the same two facts through the length of $`\rho - \sum_{\alpha \in S} \alpha` for
an invariant inner product, which is not needed here.)

Expanding the product then gives *Macdonald's identity*
$`\sum_w \operatorname{sgn}(w) e^{w \cdot 0} \prod_{\alpha>0}(1 - t e^{-w \alpha}) = (\sum_w t^{\mathcal{l}(w)}) \Delta`,
proved here after any ring homomorphism out of $`\mathbb{Z}[M]` and for any value of $`t`
({forward}`RootPairing.sum_weylSign_smul_map_mul_prod_eq`). For the product formula specialize
$`e^x` to $`q^{-ht(x)}` and $`t` to $`q`, where $`\operatorname{ht}` is the height functional
({name}`TauCeti.heightLinearMap`). For $`w \ne 1` some positive root $`\beta` has
$`w \beta = -\alpha_i` for a simple root $`\alpha_i`, so the factor $`1 - q \cdot q^{-ht(\alpha_i)}`
of the term of $`w` vanishes, and only the term of $`w = 1` survives.

## Main results

* {forward}`RootPairing.weylNumerator_neg_sum_inversionsFinset` and
  {forward}`RootPairing.weylNumerator_neg_sum_eq_zero`: the Weyl numerator of minus a sum of
  positive roots.
* {forward}`RootPairing.sum_weylSign_smul_map_mul_prod_eq`: Macdonald's identity.
* {forward}`RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`: Macdonald's product
  formula for the Poincaré polynomial of the Weyl group.

## References

* I. G. Macdonald, _The Poincaré series of a Coxeter group_, Math. Ann. *199* (1972), 161–174,
  Theorem (2.4), Corollary (2.5) and the proof in §2, (2.8)–(2.14).
-/

public section

namespace RootPairing

open TauCeti AddMonoidAlgebra

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [Finite ι] (b : P.Base)

/-! ### The Weyl numerator of minus a sum of positive roots -/

section Numerator

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced]

/-- *The dot orbit of minus a sum of positive roots meets the open dot chamber only through the
elements inverting exactly that set.* -/
private lemma eq_inversionsFinset_of_dotAction_mem [P.IsRootSystem] (w : P.weylGroup)
    {S : Finset ι} (hS : S ⊆ posRootsFinset P b)
    (h : dotAction P b w (-∑ i ∈ S, P.root i) ∈ openDotDominantChamber P b) :
    S = inversionsFinset P b w := by
  obtain ⟨A, hA, hSA, hA₀⟩ := exists_dotAction_sub_sum_root P b w hS
  rw [← zero_sub, hSA, smul_zero, zero_sub] at h
  -- Minus a member of the positive root cone in the open dot chamber is `0`.
  have hzero : ∑ i ∈ A, P.root i = 0 := by
    simpa using eq_zero_of_neg_mem_posRootCone_of_mem_openDotDominantChamber P b
      (by simpa using sum_root_mem_posRootCone_of_subset P b hA) h
  exact hA₀.mp ((sum_root_eq_zero_iff_of_subset P b hA).mp hzero)

variable [P.IsRootSystem] [Fintype P.weylGroup]

/-- *The Weyl numerator of minus the sum of an inversion set* is the Weyl denominator times the
sign: $`N(-\sum_{\alpha > 0, w \alpha < 0} \alpha) = \operatorname{sgn}(w) \Delta`. -/
theorem weylNumerator_neg_sum_inversionsFinset (w : P.weylGroup) :
    weylNumerator P b (-∑ i ∈ inversionsFinset P b w, P.root i) =
      (weylSign P b w : ℤ) • weylDenominator P b := by
  rw [← dotAction_inv_zero, weylNumerator_dotAction, ← weylDenominator_eq_weylNumerator_zero,
    map_inv, Int.units_inv_eq_self]

/-- *The Weyl numerator of minus the sum of a set of positive roots vanishes unless that set is
an inversion set.* -/
theorem weylNumerator_neg_sum_eq_zero {S : Finset ι} (hS : S ⊆ posRootsFinset P b)
    (h : ∀ w : P.weylGroup, inversionsFinset P b w ≠ S) :
    weylNumerator P b (-∑ i ∈ S, P.root i) = 0 := by
  refine (isDotAlternating_weylNumerator P b _).eq_of_coeff_openDotDominantChamber_eq
    (Submodule.zero_mem _) fun x hx ↦ ?_
  rw [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
  refine coeff_weylNumerator_eq_zero P b fun w hw ↦ h w ?_
  exact (eq_inversionsFinset_of_dotAction_mem P b w hS (hw ▸ hx)).symm

end Numerator

/-! ### Macdonald's identity and the product formula -/

/-- The expansion
$`\prod_{\alpha>0}(1 - t e^{-w \alpha}) = \sum_{S} (-t)^{|S|} e^{-w \sum_{\alpha \in S} \alpha}`
over the sets of positive roots, after a ring homomorphism. -/
private lemma prod_one_sub_mul_map_single [CharZero R] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) (w : P.weylGroup) :
    ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1)) =
      ∑ S ∈ (posRootsFinset P b).powerset,
        (-q) ^ S.card * φ (single (-(w • ∑ i ∈ S, P.root i)) 1) := by
  classical
  simp_rw [sub_eq_neg_add (1 : A), ← neg_mul]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, ← map_prod,
    prod_single]
  simp [Finset.smul_sum]

section Macdonald

variable [LinearOrder R] [IsStrictOrderedRing R] [Invertible (2 : R)] [P.IsCrystallographic]
  [P.IsReduced] [P.IsRootSystem]

/-- *Macdonald's identity*: for every ring homomorphism {lean}`φ` out of $`\mathbb{Z}[M]` and every
{lean}`q`,

$`\sum_{w \in W} \operatorname{sgn}(w) \varphi(e^{w \cdot 0}) \prod_{\alpha > 0} (1 - q \varphi(e^{-w \alpha})) = (\sum_{w \in W} q^{\mathcal{l}(w)}) \varphi(\Delta)`,

where $`\mathcal{l}` is the length of the Coxeter system of the Weyl group and $`\Delta` the Weyl
denominator. Taking for {lean}`φ` the inclusion of $`\mathbb{Z}[M]` in the fraction field of
$`\mathbb{Z}[M][q]`, on which $`W` acts through {lean}`M`, and dividing by $`\Delta`, it reads
$`\sum_w w(\prod_{\alpha>0} (1 - q e^{-\alpha}) / (1 - e^{-\alpha})) = \sum_w q^{\mathcal{l}(w)}`.
-/
theorem sum_weylSign_smul_map_mul_prod_eq [Fintype P.weylGroup] {A : Type*} [CommRing A]
    (φ : AddMonoidAlgebra ℤ M →+* A) (q : A) :
    ∑ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
        ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
      (∑ w : P.weylGroup, q ^ (weylCoxeterSystem P b).length w) * φ (weylDenominator P b) := by
  classical
  -- Expand the products and collect the Weyl numerators of the weights `-∑_{α ∈ S} α`.
  have hexpand : ∀ w : P.weylGroup, (weylSign P b w : ℤ) • (φ (single (dotAction P b w 0) 1) *
      ∏ i ∈ posRootsFinset P b, (1 - q * φ (single (-(w • P.root i)) 1))) =
        ∑ S ∈ (posRootsFinset P b).powerset, (-q) ^ S.card *
          φ (single (dotAction P b w (-∑ i ∈ S, P.root i)) (weylSign P b w : ℤ)) := by
    intro w
    rw [prod_one_sub_mul_map_single, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hdot : dotAction P b w 0 + -(w • ∑ i ∈ S, P.root i) =
        dotAction P b w (-∑ i ∈ S, P.root i) := by
      rw [dotAction_def, dotAction_def, zero_add, smul_add, smul_neg]
      abel
    rw [mul_left_comm, ← mul_smul_comm, ← map_mul, ← map_zsmul, single_mul_single, hdot]
    simp [smul_single]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← map_sum, ← weylNumerator_def]
  -- Only the inversion sets contribute.
  have hsub : Finset.univ.image (fun w ↦ inversionsFinset P b w) ⊆
      (posRootsFinset P b).powerset := by
    intro S hS
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.mem_powerset.mpr (inversionsFinset_subset_posRootsFinset P b w)
  have hzero : ∀ S ∈ (posRootsFinset P b).powerset,
      S ∉ Finset.univ.image (fun w ↦ inversionsFinset P b w) →
      (-q) ^ S.card * φ (weylNumerator P b (-∑ i ∈ S, P.root i)) = 0 := by
    intro S hS hS'
    rw [weylNumerator_neg_sum_eq_zero P b (Finset.mem_powerset.mp hS)
      fun w hw ↦ hS' (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, hw⟩), map_zero, mul_zero]
  have := P.flip_isReduced
  rw [← Finset.sum_subset hsub hzero,
    Finset.sum_image (g := fun w ↦ inversionsFinset P b w)
      (inversionsFinset_injective P b).injOn, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weylNumerator_neg_sum_inversionsFinset, map_zsmul, weylSign_apply,
    length_weylCoxeterSystem_eq, card_inversionsFinset]
  simp only [zsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_neg_one, neg_neg]

/-- *Macdonald's product formula* for the Poincaré polynomial of a Weyl group: with
$`\operatorname{ht}` the height relative to the base,

$`(\sum_{w \in W} X^{\mathcal{l}(w)}) \prod_{\alpha > 0} (1 - X^{ht \alpha}) = \prod_{\alpha > 0} (1 - X^{ht \alpha + 1})`,

that is,
$`\sum_w X^{\mathcal{l}(w)} = \prod_{\alpha>0} (1 - X^{ht \alpha + 1}) / (1 - X^{ht \alpha})`. The
Weyl group is finite by {name}`RootPairing.finite_weylGroup_of_base`. -/
theorem poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) *
        ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ (b.height i).toNat) =
      ∏ i ∈ posRootsFinset P b, (1 - Polynomial.X ^ ((b.height i).toNat + 1)) := by
  classical
  have := P.finite_weylGroup_of_base b
  have := Fintype.ofFinite P.weylGroup
  let := P.indexNeg
  -- Specialize `e^x ↦ q^{-ht x}` and `t ↦ q`, with `q = e^1` in `ℤ[R]`. Polynomials over `ℤ` are
  -- `ℤ[ℕ]`, which embeds in `ℤ[R]`.
  let φ : AddMonoidAlgebra ℤ M →+* AddMonoidAlgebra ℤ R :=
    mapDomainRingHom ℤ (-(heightLinearMap P b).toAddMonoidHom)
  let ψ : Polynomial ℤ →+* AddMonoidAlgebra ℤ R := mapDomainRingHom ℤ (Nat.castAddMonoidHom R)
  have hφ (x : M) : φ (single x 1) = single (-heightLinearMap P b x) 1 := by
    simp [φ]
  have hψ (n : ℕ) : ψ (1 - Polynomial.X ^ n) = 1 - single (n : R) 1 := by
    rw [map_sub, map_one, map_pow, Polynomial.X_eq_single]
    simp [ψ, single_pow]
  have hht (i : ι) (hi : i ∈ posRootsFinset P b) :
      heightLinearMap P b (P.root i) = ((b.height i).toNat : R) := by
    have hpos : 0 < b.height i := b.isPos_iff.mp (by simpa using hi)
    rw [heightLinearMap_root, ← Int.cast_natCast, Int.toNat_of_nonneg hpos.le]
  have key := sum_weylSign_smul_map_mul_prod_eq P b φ (single (1 : R) 1)
  -- Every term but that of the identity has a vanishing factor.
  rw [Finset.sum_eq_single (1 : P.weylGroup) (fun w _ hw ↦ ?_) (by simp)] at key
  · -- `ψ` is `mapDomain` along the injective cast `ℕ → R`.
    have hψinj : Function.Injective ψ := mapDomain_injective (Nat.cast_injective (R := R))
    refine hψinj ?_
    have hW : ψ (poincarePolynomial (weylCoxeterSystem P b)) =
        ∑ w : P.weylGroup, single (1 : R) 1 ^ (weylCoxeterSystem P b).length w := by
      rw [poincarePolynomial_eq_sum, map_sum]
      simp [ψ, Polynomial.X_eq_single]
    rw [map_mul, map_prod, map_prod, hW]
    simp only [map_one, Units.val_one, one_smul, dotAction_one, hφ, ← one_def, one_mul,
      weylDenominator_def, map_prod, map_sub, map_neg, neg_neg, single_mul_single, mul_one] at key
    rw [Finset.prod_congr rfl fun i hi ↦ by rw [hψ, ← hht i hi]]
    rw [← key]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [hψ, Nat.cast_add, Nat.cast_one, hht i hi, add_comm]
  · -- `w⁻¹` inverts a simple root `αᵢ`, and then `β = -w⁻¹ αᵢ` is positive with `w β = -αᵢ`.
    obtain ⟨i, hi, hinv⟩ :=
      exists_mem_support_mem_inversions_of_ne_one (P := P) (b := b) (inv_ne_one.mpr hw)
    rw [mem_inversions] at hinv
    refine smul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.prod_eq_zero
      (i := -P.weylGroupToPerm w⁻¹ i) ?_ ?_))
    · rw [mem_posRootsFinset, mem_posRoots, RootPairing.Base.IsPos.neg_iff_not]
      exact hinv.2
    · rw [root_neg_index, ← weylGroup_apply_root, smul_neg, smul_inv_smul, neg_neg, hφ]
      simp [single_mul_single, heightLinearMap_root, b.height_one_of_mem_support hi, ← one_def]

end Macdonald

end RootPairing
