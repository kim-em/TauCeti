/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer
public import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.Algebra.BigOperators.Finprod
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of the simple transfer

Let $`F' / F` be a field extension, not necessarily finite or algebraic, and let $`\pi` be a monic
irreducible polynomial over $`F`. Over $`F'` it factors as $`\pi = \prod_i \pi_i^{e_i}` with
distinct monic irreducible $`\pi_i`, indexed by {name}`Polynomial.Factors`. The transfer
$`N_\pi : K_n^M(F[t]/(\pi)) \to K_n^M(F)` at the place $`\pi` of $`F(t)`
({name}`TauCeti.MilnorK.ratFuncPlaceTransfer`) satisfies the *base change formula*

$`\operatorname{res}_{F'/F} \circ N_\pi = \sum_i e_i \cdot N_{\pi_i} \circ \operatorname{res}_i`,

where $`\operatorname{res}_{F'/F}` is the map $`K_n^M(F) \to K_n^M(F')` and $`\operatorname{res}_i`
is induced by the map $`F[t]/(\pi) \to F'[t]/(\pi_i)` applying $`F \to F'` to the coefficients
({forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`). When $`\pi` stays
irreducible over $`F'` there is a single term,
$`\operatorname{res}_{F'/F} \circ N_\pi = N_\pi \circ \operatorname{res}`
({forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible`). When $`\pi`
is separable, as it always is in characteristic zero, the multiplicities $`e_i` are all one, over
every extension $`F'`, such as a completion of $`F`
({forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable`).

For a finite simple extension $`F(a) / F` with minimal polynomial $`\pi`, the field $`F'[t]/(\pi_i)`
is $`F'(a_i)` for the root $`a_i` of $`\pi_i` given by the class of $`t`, and the formula reads
$`\operatorname{res}_{F'/F} \circ N_{a/F} = \sum_i e_i \cdot N_{a_i/F'} \circ \operatorname{res}_i`,
with $`\operatorname{res}_i` induced by the $`F`-embedding $`F(a) \to F'(a_i)` sending $`a` to
$`a_i` ({forward}`TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer`).

The proof goes through Weil's formula. Choose $`y \in K_{n+1}^M(F(t))` with residue $`x` at $`\pi`
and zero at the other finite places, so that $`N_\pi(x) = -\partial_\infty(y)`. The image of $`y` in
$`K_{n+1}^M(F'(t))` has residue at infinity the image of $`\partial_\infty(y)`, residue
$`e_i \operatorname{res}_i(x)` at $`\pi_i`, and residue zero at every other monic irreducible $`q`
over $`F'`: the monic irreducible polynomials over $`F` whose images $`q` divides all differ from
$`\pi`, so $`y` has residue zero at each of them
({name}`TauCeti.MilnorK.ratFuncInftyResidue_map_ratFuncMapRingHom`,
{name}`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom` and
{name}`TauCeti.MilnorK.ratFuncResidue_map_ratFuncMapRingHom_eq_zero`). Weil's formula over $`F'`
({name}`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`) then expresses the image of
$`N_{\pi}(x)` as the sum of the terms $`e_i N_{\pi_i}(\operatorname{res}_i(x))`.

## Main results

* {forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer`: the base change formula
  $`\operatorname{res}_{F'/F} \circ N_\pi = \sum_i e_i \cdot N_{\pi_i} \circ \operatorname{res}_i`
  for the transfer at a finite place of $`F(t)`.
* {forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible`: the case
  where $`\pi` stays irreducible over $`F'`.
* {forward}`TauCeti.MilnorK.degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable`: the case where
  $`\pi` is separable, so that all the multiplicities $`e_i` are one.
* {forward}`TauCeti.MilnorK.degreeMap_algebraMap_simpleTransfer`: the base change formula
  $`\operatorname{res}_{F'/F} \circ N_{a/F} = \sum_i e_i \cdot N_{a_i/F'} \circ \operatorname{res}_i`
  for the simple transfer.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-Theory_, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.7.
-/

public section

open Polynomial
open scoped IntermediateField

namespace TauCeti.MilnorK

variable {F F' : Type*} [Field F] [Field F'] [Algebra F F']

/-- *Base change of the transfer at a finite place.* Let $`F' / F` be a field extension, not
necessarily finite or algebraic, and {lean}`π` a monic irreducible polynomial over {lean}`F`, with
factorization $`\pi = \prod_i \pi_i^{e_i}` over {lean}`F'` into distinct monic irreducible $`\pi_i`.
Then for $`x \in K_n^M(F[t]/(\pi))` the image of $`N_{\pi}(x)` in $`K_n^M(F')` is
$`\sum_i e_i N_{\pi_i}(\operatorname{res}_i(x))`, where $`\operatorname{res}_i(x)` is the image of
{lean}`x` under the map $`F[t]/(\pi) \to F'[t]/(\pi_i)` induced by $`F \to F'`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ q : ((π : F[X]).map (algebraMap F F')).Factors,
        multiplicity (q : F'[X]) ((π : F[X]).map (algebraMap F F')) •
          ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
            (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
              (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x) := by
  classical
  have := Factors.finite ((Polynomial.map_ne_zero_iff (algebraMap F F').injective).2
    π.property.2.ne_zero)
  let _ := Fintype.ofFinite ((π : F[X]).map (algebraMap F F')).Factors
  -- A class `y` with residue `x` at `π` and zero at the other finite places.
  obtain ⟨y, hπ, hp⟩ := exists_ratFuncResidue_eq_and_eq_zero π x
  -- Weil's formula over `F'` for the image `y'` of `y`.
  apply Subtype.ext
  rw [coe_degreeMap, coe_ratFuncPlaceTransfer_eq_neg_ratFuncInftyResidue hπ hp, map_neg,
    ← ratFuncInftyResidue_map_ratFuncMapRingHom, ← coe_degreeMap, neg_ratFuncInftyResidue_eq_finsum]
  set y' := degreeMap (ratFuncMapRingHom F F') (n + 1) y
  -- The factors `q` of `π` over `F'`, as places of `F'(t)`.
  let ι (q : ((π : F[X]).map (algebraMap F F')).Factors) :
      {π : F'[X] // π.Monic ∧ Irreducible π} := ⟨q, q.monic, q.irreducible⟩
  have hι : Function.Injective ι := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  -- Away from the `ι q` the residue of `y'` vanishes: such a place divides the image of no monic
  -- irreducible polynomial over `F` at which `y` has nonzero residue.
  have hzero (q' : {π : F'[X] // π.Monic ∧ Irreducible π}) (hq' : q' ∉ Set.range ι) :
      (ratFuncPlaceTransfer F' n q' (ratFuncTotalResidue F' n y' q') : MilnorK F') = 0 := by
    have hdvd : ¬(q' : F'[X]) ∣ (π : F[X]).map (algebraMap F F') :=
      fun h ↦ hq' ⟨⟨q', q'.property.2, q'.property.1, h⟩, rfl⟩
    have h0 : ratFuncTotalResidue F' n y' q' = 0 :=
      Subtype.ext (by
        rw [coe_ratFuncTotalResidue_apply, coe_degreeMap, ZeroMemClass.coe_zero]
        exact ratFuncResidue_map_ratFuncMapRingHom_eq_zero q'.property.2 fun p hqp ↦
          hp p (by rintro rfl; exact hdvd hqp))
    rw [h0, map_zero, ZeroMemClass.coe_zero]
  -- So Weil's sum runs over the `ι q`, where the residue of `y'` is `e_q res_q(x)`.
  rw [← finsum_comp_eq_of_injective hι _ hzero, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hres : ratFuncTotalResidue F' n y' (ι q) =
      multiplicity (q : F'[X]) ((π : F[X]).map (algebraMap F F')) •
        degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x :=
    Subtype.ext (by
      rw [coe_ratFuncTotalResidue_apply, coe_degreeMap, ratFuncResidue_map_ratFuncMapRingHom
        π.property.2 q.irreducible q.dvd, hπ, Submodule.coe_smul_of_tower, coe_degreeMap])
  rw [hres, map_nsmul, Submodule.coe_smul_of_tower]

/-- *Base change of the transfer at a place that stays irreducible.* If the monic irreducible
polynomial {lean}`π` over {lean}`F` stays irreducible over {lean}`F'`, then
$`\operatorname{res}_{F'/F} \circ N_\pi = N_\pi \circ \operatorname{res}`, where
$`\operatorname{res}` is induced by the map $`F[t]/(\pi) \to F'[t]/(\pi)` applying $`F \to F'` to
the coefficients. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_irreducible {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π})
    (hπ : Irreducible ((π : F[X]).map (algebraMap F F')))
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ratFuncPlaceTransfer F' n ⟨(π : F[X]).map (algebraMap F F'), π.property.1.map _, hπ⟩
        (degreeMap (Ideal.quotientMap (Ideal.span {(π : F[X]).map (algebraMap F F')})
          (mapRingHom (algebraMap F F'))
          (Ideal.span_singleton_le_comap_span_singleton_iff.2 dvd_rfl)) n x) := by
  -- The image of `π` is its own unique factor over `F'`, with multiplicity one.
  let q₀ : ((π : F[X]).map (algebraMap F F')).Factors := ⟨_, hπ, π.property.1.map _, dvd_rfl⟩
  have huniq (q : ((π : F[X]).map (algebraMap F F')).Factors) : q = q₀ :=
    Subtype.ext (eq_of_monic_of_associated q.monic q₀.monic
      (q.irreducible.associated_of_dvd hπ q.dvd))
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer,
    finsum_eq_single _ q₀ fun q hq ↦ (hq (huniq q)).elim,
    multiplicity_self (.of_not_isUnit hπ.not_isUnit hπ.ne_zero), one_smul]

/-- *Base change of the transfer at a separable place.* If the monic irreducible polynomial
{lean}`π` over {lean}`F` is separable, its monic irreducible factors $`\pi_i` over {lean}`F'` all
have multiplicity one, so that
$`\operatorname{res}_{F'/F} \circ N_\pi = \sum_i N_{\pi_i} \circ \operatorname{res}_i`. -/
theorem degreeMap_algebraMap_ratFuncPlaceTransfer_of_separable {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (hπ : (π : F[X]).Separable)
    (x : degree (F[X] ⧸ Ideal.span {(π : F[X])}) n) :
    degreeMap (algebraMap F F') n (ratFuncPlaceTransfer F n π x) =
      ∑ᶠ q : ((π : F[X]).map (algebraMap F F')).Factors,
        ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
          (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
            (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n x) := by
  rw [degreeMap_algebraMap_ratFuncPlaceTransfer]
  refine finsum_congr fun q ↦ ?_
  -- The image of `π` is separable, hence squarefree, so `q ^ 2` does not divide it.
  have hsq : ¬(q : F'[X]) ^ (1 + 1) ∣ (π : F[X]).map (algebraMap F F') := fun h ↦
    q.irreducible.not_isUnit (hπ.map.squarefree _ (by rwa [← sq]))
  rw [multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact q.dvd) hsq, one_smul]

/-- *Base change of the simple transfer* (Weibel, _K-book_, Exercise III.7.7). Let $`F' / F` be a
field extension, {lean}`a` integral over {lean}`F` with minimal polynomial $`\pi`, and
$`\pi = \prod_i \pi_i^{e_i}` the factorization over {lean}`F'` into distinct monic irreducible
$`\pi_i`. Let $`a_i` be the class of $`t` in $`F'[t]/(\pi_i)`, a root of $`\pi_i`, so that
$`N_{\pi_i}` is the simple transfer $`N_{a_i/F'}`. Then
$`\operatorname{res}_{F'/F} \circ N_{a/F} = \sum_i e_i \cdot N_{a_i/F'} \circ \operatorname{res}_i`
on $`K_n^M(F(a))`, where $`\operatorname{res}_i` is induced by the {lean}`F`-embedding
$`F(a) \to F'[t]/(\pi_i)` sending {lean}`a` to $`a_i`: the identification $`F(a) \simeq F[t]/(\pi)`
followed by the map $`F[t]/(\pi) \to F'[t]/(\pi_i)` applying $`F \to F'` to the coefficients. As in
{name}`TauCeti.MilnorK.simpleTransfer`, the identification lands in
$`\operatorname{AdjoinRoot}(\pi)`, which is by definition $`F[t]/(\pi)`. -/
theorem degreeMap_algebraMap_simpleTransfer {E : Type*} [Field E] [Algebra F E] {a : E}
    (h : IsIntegral F a) {n : ℕ} (x : degree F⟮a⟯ n) :
    degreeMap (algebraMap F F') n (simpleTransfer h n x) =
      ∑ᶠ q : ((minpoly F a).map (algebraMap F F')).Factors,
        multiplicity (q : F'[X]) ((minpoly F a).map (algebraMap F F')) •
          ratFuncPlaceTransfer F' n ⟨q, q.monic, q.irreducible⟩
            (degreeMap (Ideal.quotientMap (Ideal.span {(q : F'[X])}) (mapRingHom (algebraMap F F'))
              (Ideal.span_singleton_le_comap_span_singleton_iff.2 q.dvd)) n
              (degreeMap ((IntermediateField.adjoinRootEquivAdjoin F h).symm :
                F⟮a⟯ →+* AdjoinRoot (minpoly F a)) n x)) := by
  rw [simpleTransfer_apply]
  exact degreeMap_algebraMap_ratFuncPlaceTransfer (minpolyPlace h) _

end TauCeti.MilnorK
