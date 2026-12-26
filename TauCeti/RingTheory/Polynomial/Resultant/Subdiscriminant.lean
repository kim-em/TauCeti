/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import TauCeti.Data.Multiset.Powerset
import scripts.DocRoles

set_option doc.verso true

/-!
# Subdiscriminants of a multiset of roots

For a multiset $`s = \{x_1, \ldots, x_m\}` of elements of a commutative ring and $`d : \mathbb{N}`,
the $`d`-th subdiscriminant (in root form) is

$`\operatorname{subdiscr}(d, s) = \sum_{I \subseteq \{1, \ldots, m\}, \#I = d} \prod_{i < j \in I} (x_i - x_j)^2`,

the sum of the discriminants of $`\prod_{i \in I} (X - x_i)` over the sub-multisets of $`d` elements
of $`s`, counted with multiplicity ({forward}`Multiset.subdiscr`). For $`d = m` it is the
discriminant of $`\prod_{w \in s} (X - w)` ({forward}`Multiset.subdiscr_card`).

The subdiscriminants detect the number of distinct elements of $`s`. A sub-multiset with a repeated
element has discriminant zero ({name}`Multiset.discr_prod_X_sub_C_eq_zero_of_not_nodup`), so
$`\operatorname{subdiscr}(d, s) = 0` when $`s` has fewer than $`d` distinct elements
({forward}`Multiset.subdiscr_eq_zero_of_card_toFinset_lt`). When $`s` has exactly $`d` distinct
elements, the only sub-multisets of $`d` elements without repetition are copies of the set of
distinct elements, one for each choice of a copy of every element, so

$`\operatorname{subdiscr}(d, s) = \left(\prod_{a} \operatorname{count}(a, s)\right) \cdot \operatorname{discr} \prod_{a \in \operatorname{toFinset}(s)} (X - a)`

({forward}`Multiset.subdiscr_map_card_toFinset`, stated more generally for the image of a multiset
under a map, which need not be injective). The count of the choices is
{name}`Multiset.count_powersetCard_of_nodup`. Over a domain of characteristic zero this is nonzero,
so the number of distinct elements of $`s` is the largest $`d` with
$`\operatorname{subdiscr}(d, s) \ne 0` ({forward}`Multiset.subdiscr_ne_zero_iff`).

The subdiscriminant is a symmetric function of the elements of $`s`, so for multisets of a fixed
cardinality $`m` it is a universal polynomial with integer coefficients in the elementary symmetric
functions $`e_1(s), \ldots, e_m(s)` ({forward}`Multiset.exists_subdiscr_eq_aeval_esymm`), by the
fundamental theorem of symmetric polynomials ({name}`MvPolynomial.esymmAlgEquiv`). Thus, like the
discriminant, it is a polynomial in the coefficients of $`\prod_{w \in s} (X - w)`, and the number
of distinct roots of a monic polynomial is read off polynomial functions of its coefficients.

## Main definitions

* {forward}`Multiset.subdiscr` $`d` $`s`: the $`d`-th subdiscriminant of the multiset $`s`.

## Main results

* {forward}`Multiset.subdiscr_map_card_toFinset`: the subdiscriminant at the number of distinct
  elements.
* {forward}`Multiset.subdiscr_ne_zero_iff`: below or at the number of distinct elements, the
  subdiscriminant is nonzero exactly at that number.
* {forward}`Multiset.exists_subdiscr_eq_aeval_esymm`: the subdiscriminant is a polynomial in the
  elementary symmetric functions.

## References

* S. Basu, R. Pollack, M.-F. Roy, _Algorithms in Real Algebraic Geometry_, second edition,
  Section 4.2 (subdiscriminants, defined through the roots).
-/

public section

open Polynomial

namespace Multiset

variable {K : Type*} [CommRing K]

/-- The *{lean}`d`-th subdiscriminant* of a multiset {lean}`s`: the sum of the discriminants of
$`\prod_{w \in t} (X - w)` over the sub-multisets $`t \le s` of cardinality {lean}`d`, counted with
multiplicity. For $`s = \{x_1, \ldots, x_m\}` it is
$`\sum_{\#I = d} \prod_{i < j \in I} (x_i - x_j)^2`. -/
noncomputable def subdiscr (d : ℕ) (s : Multiset K) : K :=
  ((s.powersetCard d).map fun t ↦ (t.map fun w ↦ X - C w).prod.discr).sum

theorem subdiscr_def (d : ℕ) (s : Multiset K) :
    s.subdiscr d = ((s.powersetCard d).map fun t ↦ (t.map fun w ↦ X - C w).prod.discr).sum :=
  (rfl)

/-- The top subdiscriminant is the discriminant. -/
@[simp]
theorem subdiscr_card (s : Multiset K) :
    s.subdiscr (card s) = (s.map fun w ↦ X - C w).prod.discr := by
  simp [subdiscr, powersetCard_self]

/-- The subdiscriminants commute with ring homomorphisms. -/
theorem map_subdiscr {L : Type*} [CommRing L] (φ : K →+* L) (d : ℕ) (s : Multiset K) :
    φ (s.subdiscr d) = (s.map φ).subdiscr d := by
  rw [subdiscr, subdiscr, map_multiset_sum, powersetCard_map, map_map, map_map]
  refine congrArg sum (map_congr rfl fun t _ ↦ ?_)
  simp only [Function.comp_apply, map_map]
  rw [← (monic_multisetProd_X_sub_C t).discr_map, Polynomial.map_multiset_prod, map_map]
  simp

/-- The {lean}`d`-th subdiscriminant vanishes when {lean}`s` has fewer than {lean}`d` distinct
elements. -/
theorem subdiscr_eq_zero_of_card_toFinset_lt [DecidableEq K] {d : ℕ} {s : Multiset K}
    (h : s.toFinset.card < d) : s.subdiscr d = 0 := by
  refine sum_eq_zero fun x hx ↦ ?_
  obtain ⟨t, ht, rfl⟩ := mem_map.1 hx
  obtain ⟨hts, rfl⟩ := mem_powersetCard.1 ht
  refine discr_prod_X_sub_C_eq_zero_of_not_nodup fun hnd ↦ h.not_ge ?_
  rw [← toFinset_card_of_nodup hnd]
  exact Finset.card_le_card (toFinset_subset.2 (subset_of_le hts))

/-- *The subdiscriminant at the number of distinct elements.* If {lean}`s` has $`d` distinct
elements, then for every map {lean}`f`,

$`\operatorname{subdiscr}(d, \operatorname{map}(f, s)) = \left(\prod_{a \in \operatorname{toFinset}(s)} \operatorname{count}(a, s)\right) \cdot \operatorname{discr} \prod_{a \in \operatorname{toFinset}(s)} (X - f(a))`.

The image {lean}`s.map f` may have fewer than $`d` distinct elements, and then both sides vanish. -/
theorem subdiscr_map_card_toFinset {ι : Type*} [DecidableEq ι] (s : Multiset ι) (f : ι → K) :
    (s.map f).subdiscr s.toFinset.card =
      (∏ a ∈ s.toFinset, s.count a : ℕ) * (∏ a ∈ s.toFinset, (X - C (f a))).discr := by
  set G := (∏ a ∈ s.toFinset, (X - C (f a))).discr
  -- A sub-multiset of `s` of `#s.toFinset` elements without repetition is `s.dedup`; one with a
  -- repetition has a repeated image, hence discriminant zero.
  have hterm : ∀ u ∈ s.powersetCard s.toFinset.card,
      ((u.map f).map fun w ↦ X - C w).prod.discr = if u = s.dedup then G else 0 := by
    intro u hu
    obtain ⟨hus, hcard⟩ := mem_powersetCard.1 hu
    split_ifs with h
    · subst h
      simp [G, Finset.prod_eq_multiset_prod, map_map]
    · refine discr_prod_X_sub_C_eq_zero_of_not_nodup fun hnd ↦ h ?_
      refine eq_of_le_of_card_le (le_dedup.2 ⟨hus, hnd.of_map f⟩) ?_
      rw [hcard, ← toFinset_val, Finset.card_val]
  rw [subdiscr, powersetCard_map, map_map, Function.comp_def, map_congr rfl hterm]
  rw [sum_map_eq_nsmul_single s.dedup fun u hu _ ↦ ite_eq_right hu, ite_eq_left rfl, nsmul_eq_mul,
    show s.toFinset.card = card s.dedup by rw [← toFinset_val, Finset.card_val],
    count_powersetCard_of_nodup (nodup_dedup s), Finset.prod_eq_multiset_prod, toFinset_val,
    Nat.cast_multiset_prod, map_map]

/-- The subdiscriminant at the number of distinct elements does not vanish, over a domain of
characteristic zero. -/
theorem subdiscr_card_toFinset_ne_zero [DecidableEq K] [IsDomain K] [CharZero K] (s : Multiset K) :
    s.subdiscr s.toFinset.card ≠ 0 := by
  have h := subdiscr_map_card_toFinset s id
  rw [map_id] at h
  rw [h]
  refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun a ha ↦
    (count_pos.2 (mem_toFinset.1 ha)).ne')) ?_
  have hnd := (discr_prod_X_sub_C_ne_zero_iff s.toFinset.val).2 s.toFinset.nodup
  simpa [Finset.prod_eq_multiset_prod] using hnd

/-- *The subdiscriminants count the distinct elements.* Over a domain of characteristic zero, if
{lean}`s` has at most {lean}`d` distinct elements, then {lean}`subdiscr d s ≠ 0` exactly when it has
{lean}`d` of them. -/
theorem subdiscr_ne_zero_iff [DecidableEq K] [IsDomain K] [CharZero K] {d : ℕ} {s : Multiset K}
    (h : s.toFinset.card ≤ d) : s.subdiscr d ≠ 0 ↔ s.toFinset.card = d := by
  refine ⟨fun h0 ↦ h.eq_of_not_lt fun hlt ↦ h0 (subdiscr_eq_zero_of_card_toFinset_lt hlt), ?_⟩
  rintro rfl
  exact subdiscr_card_toFinset_ne_zero s

/-- *The subdiscriminant is a polynomial in the elementary symmetric functions.* For all {lean}`m`
and {lean}`d` there is a polynomial $`q` in {lean}`m` variables with integer coefficients such that
every multiset $`s` of {lean}`m` elements has
$`\operatorname{subdiscr}(d, s) = q(e_1(s), \ldots, e_m(s))`. -/
theorem exists_subdiscr_eq_aeval_esymm (K : Type*) [CommRing K] (m d : ℕ) :
    ∃ q : MvPolynomial (Fin m) ℤ, ∀ s : Multiset K, card s = m →
      s.subdiscr d = MvPolynomial.aeval (fun i : Fin m ↦ s.esymm (i + 1)) q := by
  -- The subdiscriminant `P` of the variables is symmetric, so it is a polynomial `q` in their
  -- elementary symmetric functions.
  set P : MvPolynomial (Fin m) ℤ := (Finset.univ.val.map MvPolynomial.X).subdiscr d
  have hP : P.IsSymmetric := fun e ↦ by
    rw [← AlgHom.coe_toRingHom, map_subdiscr, map_map]
    simp only [Function.comp_def, AlgHom.coe_toRingHom, MvPolynomial.rename_X]
    rw [← Function.comp_def MvPolynomial.X e, ← map_map, Multiset.map_univ_val_equiv]
  obtain ⟨q, hq⟩ := (MvPolynomial.esymmAlgEquiv (Fin m) ℤ (Fintype.card_fin m)).surjective ⟨P, hP⟩
  have hq' : MvPolynomial.aeval (fun i : Fin m ↦ MvPolynomial.esymm (Fin m) ℤ (i + 1)) q = P := by
    rw [← MvPolynomial.esymmAlgHom_apply]
    exact congrArg Subtype.val hq
  refine ⟨q, fun s hs ↦ ?_⟩
  classical
  -- Enumerate `s` as `f : Fin m → K` and evaluate the identity `q(e(X)) = P` at `f`.
  have hcard : Fintype.card (Fin m) = Fintype.card s.ToType := by simp [hs]
  set f : Fin m → K := fun i ↦ ((Fintype.equivOfCardEq hcard i : s.ToType) : K)
  have hf : Finset.univ.val.map f = s := by
    rw [← Multiset.map_univ_coe s, ← Multiset.map_univ_val_equiv (Fintype.equivOfCardEq hcard),
      map_map, Function.comp_def]
  have h := congrArg (MvPolynomial.aeval (R := ℤ) f) hq'
  rw [MvPolynomial.comp_aeval_apply] at h
  simp only [MvPolynomial.aeval_esymm_eq_multiset_esymm, hf] at h
  rw [h, ← AlgHom.coe_toRingHom, map_subdiscr, map_map]
  simp only [Function.comp_def, AlgHom.coe_toRingHom, MvPolynomial.aeval_X]
  exact congrArg _ hf.symm

end Multiset
