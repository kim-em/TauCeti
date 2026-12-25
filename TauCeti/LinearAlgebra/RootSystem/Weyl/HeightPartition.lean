/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Weyl.PoincarePolynomial
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Polynomial.XPow.Regular
import TauCeti.Data.Multiset.CountLE
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights of roots and factorizations of the Poincaré polynomial

Let $`P` be a finite reduced crystallographic root system over a linearly ordered ring in which $`2`
is invertible, with a base, Weyl group $`W` and length function $`\mathcal{l}`. For a family
$`d_1, \ldots, d_n` of positive integers, this file proves that the Poincaré polynomial factors as

$`\sum_{w \in W} t^{\ell(w)} = \prod_i (1 + t + \cdots + t^{d_i - 1})`

if and only if, for every $`j \ge 1`, the number of roots of height $`j` is the number of $`i` with
$`d_i > j` ({forward}`RootPairing.poincarePolynomial_weylCoxeterSystem_eq_prod_iff`).

When the $`d_i` are the degrees of a system of basic invariants of $`W`, the factorization is a
theorem of Chevalley and Solomon, not proved here. Given it, the forward direction
({forward}`RootPairing.card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod`) is
Kostant's theorem that the partition of the positive roots by height is dual to the partition formed
by the exponents $`d_i - 1`: there are $`\#\{i : d_i - 1 \ge j\}` positive roots of height $`j`. In
the other direction, the heights of the roots determine the factorization.

## The argument

It is Macdonald's. His product formula
({name}`RootPairing.poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod`) reads
$`\sum_w t^{\mathcal{l}(w)} = \prod_{\alpha > 0} (1 - t^{ht(\alpha) + 1}) / (1 - t^{ht(\alpha)})`,
and $`\prod_i (1 + \cdots + t^{d_i - 1}) = \prod_i (1 - t^{d_i}) / (1 - t)`. Clearing denominators,
the two agree exactly when the multisets $`\{d_i\} + \{\operatorname{ht}(\alpha)\}` and
$`\{1, \ldots, 1\} + \{\operatorname{ht}(\alpha) + 1\}` (with $`n` ones) are equal, since a product
of the polynomials $`1 - t^k`, $`k \ge 1`, determines the multiset of the $`k`
({name}`Multiset.eq_of_prod_map_one_sub_X_pow_eq`, applied in the power series ring
$`\mathbb{Z}[[t]]`). Comparing multiplicities, this says that the number of roots of height $`j`
minus the number of height $`j + 1` is the number of $`d_i` equal to $`j + 1`, for every $`j \ge 1`,
and that the number of roots of height $`1` is the number of $`d_i > 1`; this telescopes to the
count above.

## Main results

* {forward}`RootPairing.poincarePolynomial_weylCoxeterSystem_eq_prod_iff`: for positive integers
  $`d_i`, $`\sum_w t^{\ell(w)} = \prod_i (1 + \cdots + t^{d_i - 1})` if and only if every $`j \ge 1`
  is the height of exactly $`\#\{i : j < d_i\}` roots.
* {forward}`RootPairing.card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod`: the
  forward direction, where positivity of the $`d_i` is automatic.

## References

* I. G. Macdonald, _The Poincaré series of a Coxeter group_, Math. Ann. *199* (1972), 161–174,
  Corollary (2.7) and the remark following it, p. 164.
* B. Kostant, *The principal three-dimensional subgroup and the Betti numbers of a complex simple
  Lie group*, Amer. J. Math. *81* (1959), 973–1032.
-/

public section

namespace RootPairing

open Polynomial TauCeti

variable {ι R M N : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) [Finite ι]
  (b : P.Base)

/-- The multiset of the heights of the positive roots. -/
private noncomputable def posRootHeights : Multiset ℕ :=
  (posRootsFinset P b).val.map fun i ↦ (b.height i).toNat

/-- Positive roots have positive height. -/
private lemma zero_notMem_posRootHeights : 0 ∉ posRootHeights P b := by
  simp only [posRootHeights, Multiset.mem_map, Finset.mem_val, mem_posRootsFinset, mem_posRoots,
    b.isPos_iff, not_exists, not_and]
  intro i hi
  omega

/-- The number of roots of height $`j \ge 1` is the multiplicity of {lean}`j` among the heights of
the positive roots. -/
private lemma natCard_height_eq_count {j : ℕ} (hj : 1 ≤ j) :
    Nat.card {i : ι // b.height i = j} = (posRootHeights P b).count j := by
  classical
  have := Fintype.ofFinite ι
  rw [posRootHeights, Nat.card_eq_fintype_card, Fintype.card_subtype, Multiset.count_map,
    ← Finset.filter_val, Finset.card_val]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_posRootsFinset, mem_posRoots,
    b.isPos_iff]
  omega

variable [Invertible (2 : R)] [P.IsCrystallographic] [P.IsReduced] [P.IsRootSystem]

/-- Macdonald's product formula, written with the multiset of the heights of the positive roots. -/
private lemma poincarePolynomial_mul_prod_posRootHeights :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) *
        ((posRootHeights P b).map fun a ↦ (1 - X ^ a : ℤ[X])).prod =
      (((posRootHeights P b).map (· + 1)).map fun a ↦ (1 - X ^ a : ℤ[X])).prod := by
  have := poincarePolynomial_weylCoxeterSystem_mul_prod_eq_prod P b
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod] at this
  simpa only [posRootHeights, Multiset.map_map, Function.comp_def] using this

/-- *Heights of roots and factorizations of the Poincaré polynomial.* For positive integers $`d_k`,
the Poincaré polynomial $`\sum_{w \in W} t^{\mathcal{l}(w)}` of the Weyl group is
$`\prod_k (1 + t + \cdots + t^{d_k - 1})` if and only if, for every $`j \ge 1`, exactly
$`\#\{k : j < d_k\}` roots have height $`j`, that is, as many as there are $`k` with
$`d_k - 1 \ge j`. -/
theorem poincarePolynomial_weylCoxeterSystem_eq_prod_iff {κ : Type*} [Fintype κ] (d : κ → ℕ)
    (hd : ∀ k, 0 < d k) :
    letI := P.finite_weylGroup_of_base b
    poincarePolynomial (weylCoxeterSystem P b) = ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i ↔
      ∀ j : ℕ, 1 ≤ j →
        Nat.card {i : ι // b.height i = j} = (Finset.univ.filter fun k ↦ j < d k).card := by
  classical
  have := P.finite_weylGroup_of_base b
  -- The multisets of the heights of the positive roots and of the `dₖ`, and the products
  -- `Q s = ∏_{a ∈ s} (1 - X ^ a)`.
  set H := posRootHeights P b
  set D : Multiset ℕ := Finset.univ.val.map d with hDdef
  set n := Fintype.card κ with hn
  let Q : Multiset ℕ → ℤ[X] := fun s ↦ (s.map fun a ↦ (1 - X ^ a : ℤ[X])).prod
  have hQadd (s t : Multiset ℕ) : Q (s + t) = Q s * Q t := by
    simp [Q, Multiset.map_add, Multiset.prod_add]
  have hH : 0 ∉ H := zero_notMem_posRootHeights P b
  have hD : 0 ∉ D := by
    simp only [hDdef, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, not_exists]
    exact fun k ↦ (hd k).ne'
  have hQH : Q H ≠ 0 := Multiset.prod_ne_zero fun h ↦ by
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
    exact (isRegular_one_sub_X_pow (R := ℤ) (ne_of_mem_of_not_mem ha hH)).ne_zero h0
  have hX : (1 - X : ℤ[X]) ^ n ≠ 0 :=
    pow_ne_zero _ (by simpa using (isRegular_one_sub_X_pow (R := ℤ) one_ne_zero).ne_zero)
  -- Macdonald's formula, and the product of the `q`-integers with denominators cleared.
  have hmac : poincarePolynomial (weylCoxeterSystem P b) * Q H = Q (H.map (· + 1)) := by
    simpa only [Q] using poincarePolynomial_mul_prod_posRootHeights P b
  have hgeom : (∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i) * (1 - X) ^ n = Q D := by
    rw [hn, ← Finset.card_univ, Finset.prod_mul_pow_card]
    simp only [geom_sum_mul_neg]
    rw [Finset.prod_eq_multiset_prod]
    simp only [Q, hDdef, Multiset.map_map, Function.comp_def]
  have hrep : Q (Multiset.replicate n 1) = (1 - X) ^ n := by simp [Q]
  have hcardD : Multiset.card D = n := by simp [hDdef, n]
  have hD' : 0 ∉ D + H := by simpa using ⟨hD, hH⟩
  have hH' : 0 ∉ H.map (· + 1) + Multiset.replicate n 1 := by simp [Multiset.mem_replicate]
  -- Multiplying both sides of the factorization by `Q H * (1 - X) ^ n` gives an equation
  -- `Q (H.map (· + 1) + replicate n 1) = Q (D + H)`, which in `ℤ⟦X⟧` determines the multisets.
  have hlhs : poincarePolynomial (weylCoxeterSystem P b) * (Q H * (1 - X) ^ n) =
      Q (H.map (· + 1) + Multiset.replicate n 1) := by
    rw [hQadd, hrep, ← hmac]; ring
  have hrhs : (∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i) * (Q H * (1 - X) ^ n) =
      Q (D + H) := by
    rw [hQadd, ← hgeom]; ring
  have hinj : Q (H.map (· + 1) + Multiset.replicate n 1) = Q (D + H) ↔
      H.map (· + 1) + Multiset.replicate n 1 = D + H := by
    refine ⟨fun h ↦ Multiset.eq_of_prod_map_one_sub_X_pow_eq (R := ℤ) hH' hD' ?_, fun h ↦ h ▸ rfl⟩
    simpa only [Q, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub, map_one,
      map_pow, coeToPowerSeries.ringHom_apply, coe_X] using
      congrArg (coeToPowerSeries.ringHom (R := ℤ)) h
  rw [← mul_left_inj' (mul_ne_zero hQH hX), hlhs, hrhs, hinj, eq_comm, add_comm (H.map _),
    ← hcardD, Multiset.add_eq_replicate_one_add_map_add_one_iff hD hH]
  refine forall₂_congr fun j hj ↦ ?_
  rw [← natCard_height_eq_count P b hj, hDdef, Multiset.countP_map, ← Finset.filter_val,
    Finset.card_val]

/-- *Kostant's height partition, from the Poincaré polynomial.* If the Poincaré polynomial of the
Weyl group is $`\prod_k (1 + t + \cdots + t^{d_k - 1})` for some natural numbers $`d_k`, then for
every $`j \ge 1` the number of roots of height {lean}`j` is the number of $`k` with
$`d_k - 1 \ge j`. For the degrees $`d_k` of a system of basic invariants of the Weyl group this is
Kostant's theorem. -/
theorem card_height_eq_card_of_poincarePolynomial_weylCoxeterSystem_eq_prod {κ : Type*}
    [Fintype κ] (d : κ → ℕ)
    (h : letI := P.finite_weylGroup_of_base b
      poincarePolynomial (weylCoxeterSystem P b) = ∏ k, ∑ i ∈ Finset.range (d k), (X : ℤ[X]) ^ i)
    (j : ℕ) (hj : 1 ≤ j) :
    Nat.card {i : ι // b.height i = j} = (Finset.univ.filter fun k ↦ j < d k).card := by
  have := P.finite_weylGroup_of_base b
  have hd (k : κ) : 0 < d k := Nat.pos_of_ne_zero fun hk ↦ poincarePolynomial_ne_zero
    (weylCoxeterSystem P b) (h.trans (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])))
  exact (poincarePolynomial_weylCoxeterSystem_eq_prod_iff P b d hd).mp h j hj

end RootPairing
