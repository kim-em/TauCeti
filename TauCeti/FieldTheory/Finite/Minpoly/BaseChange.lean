/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Minpoly.Field
public import TauCeti.FieldTheory.Minpoly.BaseChange
import TauCeti.Data.Nat.GCD
import TauCeti.FieldTheory.Finite.Minpoly.Orbit
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of irreducible polynomials over finite fields

Let $`k \subseteq k'` be finite fields of degree $`l = [k' : k]`, and let $`P \in k[X]` be
irreducible of degree $`m` with a root $`x` in an extension field $`K` of $`k'`. Put
$`d = \gcd(m, l)`.

Over $`k'`, the minimal polynomial of $`x` has degree $`m / d`
({forward}`Irreducible.natDegree_minpoly_baseChange`), the $`d` polynomials
$`\operatorname{minpoly}(k', x^{|k|^i})` ($`0 \le i < d`) are pairwise distinct
({forward}`Irreducible.minpoly_pow_card_pow_injective`), their product multiplied by
$`C(\operatorname{leadingCoeff}(P))` is $`\operatorname{map}(\operatorname{algebraMap}(k, k'), P)`
({forward}`Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow`, and
{forward}`Irreducible.map_eq_prod_minpoly_pow_card_pow` for monic $`P`), and each generates a field
of cardinality $`|k'|^{m / d} = |k|^{\operatorname{lcm}(m, l)}`
({forward}`Irreducible.card_pow_natDegree_minpoly`).

## Main results

* {forward}`Irreducible.natDegree_dvd_iff_of_aeval_eq_zero`,
  {forward}`Irreducible.natDegree_eq_div_gcd_of_aeval_eq_zero`:
  any irreducible $`Q \in k'[X]` with a root in common with $`P` in a nontrivial ring has
  $`\deg Q \mid n \leftrightarrow m \mid l \cdot n` and $`\deg Q = m / \gcd(m, l)`.
* {forward}`Irreducible.natDegree_minpoly_baseChange`:
  $`\operatorname{natDegree}(\operatorname{minpoly}(k', x)) = \operatorname{natDegree}(P) / \gcd(m, l)`.
* {forward}`Irreducible.minpoly_pow_card_pow_injective`:
  $`i \mapsto \operatorname{minpoly}(k', x^{|k|^i})` is injective on
  $`\operatorname{Fin}(\gcd(m, l))`.
* {forward}`Irreducible.map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow` and
  {forward}`Irreducible.map_eq_prod_minpoly_pow_card_pow`: factorization of
  $`\operatorname{map}(\operatorname{algebraMap}(k, k'), P)` into the $`\gcd(m, l)` minimal
  polynomials $`\operatorname{minpoly}(k', x^{|k|^i})`.
* {forward}`Irreducible.card_pow_natDegree_minpoly`:
  $`|k'|^{\deg(\operatorname{minpoly}(k', x))} = |k|^{\operatorname{lcm}(m, l)}`.
* {forward}`Irreducible.card_pow_natDegree_minpoly_eq_of_dvd`:
  $`|k'|^{\deg(\operatorname{minpoly}(k', x))} = |k|^m` when
  $`\operatorname{finrank}(k, k') \mid \operatorname{natDegree}(P)`.
* {forward}`Irreducible.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`,
  {forward}`Irreducible.bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`: if every root of $`P`
  is conjugate over $`k'` to some $`x^{|k|^{a(j)}}` by an exponent $`|k'|^v` with $`v < f`, and
  $`l \cdot f = m \cdot s`, the powers $`F^{a(j) + m \cdot i}` ($`i < s`) of the Frobenius $`F` of
  $`k'/k` exhaust $`\operatorname{Gal}(k'/k)`, once each when $`g \cdot f = m`. They are used to
  compare the irreducible factors of $`P` over $`k'` with the cosets of $`\langle F^m\rangle` in
  $`\operatorname{Gal}(k'/k)`.

## References

* R. Lidl and H. Niederreiter, _Finite Fields_, 2nd ed., Cambridge University Press (1997),
  Theorem 3.46.
* The common-root degree lemmas and the Frobenius coset lemmas are adapted from the source's
  common-root degree lemma New.natDegree\_eq\_div\_gcd\_of\_common\_root in the source file
  grh/src/Lib/General/NumberTheory/FrobeniusOrbits.lean, and from the source's common-root
  divisibility lemma New.natDegree\_dvd\_iff\_of\_common\_root and the Frobenius lemmas of the
  source's lemma New.exists\_isChar\_descendsTo\_labelChar in the source file
  grh/src/Lib/LocalGL/Shintani/LiftingGreenCharacters.lean, of lsernau/grh-lean (commit 72fead1,
  Apache 2.0, Copyright 2026 Anthropic PBC). There the degree $`[k'(x) : k']` appears in the root
  hypothesis; here it is any $`f`.
-/

public section

open Polynomial TauCeti.FiniteField
open scoped BigOperators

namespace Irreducible

section CommonRoot

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Algebra k k']
  [Ring K] [Nontrivial K] [Algebra k K] [Algebra k' K]

/-- For irreducible {lean}`P` over {lean}`k` and {lean}`Q` over {lean}`k'` with a common root,
$`\deg Q \mid n \leftrightarrow \deg P \mid [k' : k] \cdot n`: both say that the root is fixed by
$`y \mapsto y^{|k'|^n}`. -/
theorem natDegree_dvd_iff_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {Q : k'[X]}
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) (n : ℕ) :
    Q.natDegree ∣ n ↔ P.natDegree ∣ Module.finrank k k' * n := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  rw [← pow_card_pow_eq_self_iff hQ hxQ, Module.card_eq_pow_finrank (K := k) (V := k'),
    ← pow_mul, pow_card_pow_eq_self_iff hP hxP]

/-- Irreducible {lean}`P` over {lean}`k` and {lean}`Q` over {lean}`k'` with a common root have
$`\deg Q = \deg P / \gcd(\deg P, [k' : k])`. -/
theorem natDegree_eq_div_gcd_of_aeval_eq_zero {P : k[X]} (hP : Irreducible P) {Q : k'[X]}
    (hQ : Irreducible Q) {x : K} (hxP : aeval x P = 0) (hxQ : aeval x Q = 0) :
    Q.natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') := by
  have hiff (n : ℕ) :
      Q.natDegree ∣ n ↔ P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') ∣ n := by
    rw [hP.natDegree_dvd_iff_of_aeval_eq_zero hQ hxP hxQ,
      Nat.dvd_mul_left_iff_div_gcd_dvd hP.natDegree_pos.ne']
  exact Nat.dvd_antisymm ((hiff _).mpr dvd_rfl) ((hiff _).mp dvd_rfl)

end CommonRoot

section MinimalPolynomial

variable {k k' K : Type*} [Field k] [Finite k] [Field k'] [Finite k'] [Algebra k k']
  [Field K] [Algebra k K] [Algebra k' K] [IsScalarTower k k' K]

/-- Over a finite field extension $`k'/k`, a root $`x \in K` of an irreducible polynomial
$`P \in k[X]` has {lean}`k'`-minimal polynomial of degree
{lean}`P.natDegree / Nat.gcd P.natDegree (Module.finrank k k')`. -/
theorem natDegree_minpoly_baseChange {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    (minpoly k' x).natDegree = P.natDegree / Nat.gcd P.natDegree (Module.finrank k k') :=
  hP.natDegree_eq_div_gcd_of_aeval_eq_zero (irreducible_minpoly_of_aeval_eq_zero hP.ne_zero hx) hx
    (minpoly.aeval k' x)

/-- For an irreducible polynomial $`P \in k[X]` with root $`x \in K`, the map
$`i \mapsto \operatorname{minpoly}(k', x^{|k|^i})` is injective on
$`\operatorname{Fin}(\gcd(\deg P, [k' : k]))`. -/
theorem minpoly_pow_card_pow_injective {P : k[X]} (hP : Irreducible P) {x : K}
    (hx : aeval x P = 0) :
    Function.Injective fun i : Fin (Nat.gcd P.natDegree (Module.finrank k k')) ↦
      minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have := Fintype.ofFinite k
  have := Fintype.ofFinite k'
  have : Module.Finite k k' := Module.Finite.of_finite
  intro i j hij
  dsimp only at hij
  have hQ_i : Irreducible (minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))) :=
    irreducible_minpoly_of_aeval_eq_zero hP.ne_zero (aeval_pow_card_pow_eq_zero hx i)
  have hmem : x ^ (Nat.card k ^ (j : ℕ)) ∈
      (minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))).aroots K := by
    rw [mem_aroots]
    refine ⟨hQ_i.ne_zero, ?_⟩
    rw [hij]
    exact minpoly.aeval k' _
  rw [aroots_eq_map_pow_card_pow hQ_i (minpoly.aeval k' _), Multiset.mem_map] at hmem
  obtain ⟨r, -, hr⟩ := hmem
  rw [Module.card_eq_pow_finrank (K := k) (V := k'), Nat.card_eq_fintype_card, ← pow_mul,
    ← pow_mul, ← pow_add, pow_card_pow_eq_pow_card_pow_iff hP hx] at hr
  have hmod : (i : ℕ) ≡ (j : ℕ) [MOD Nat.gcd P.natDegree (Module.finrank k k')] := by
    have h1 := hr.of_dvd (Nat.gcd_dvd_left P.natDegree (Module.finrank k k'))
    have h2 : Module.finrank k k' * r ≡ 0 [MOD Nat.gcd P.natDegree (Module.finrank k k')] :=
      Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (Nat.gcd_dvd_right P.natDegree (Module.finrank k k')) r)
    simpa using (Nat.ModEq.add_left (i : ℕ) h2).symm.trans h1
  exact Fin.ext (by
    rw [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod
    exact hmod)

/-- Over a finite field extension $`k'/k`, a monic irreducible polynomial $`P \in k[X]` with root
$`x \in K` factors in $`k'[X]` as the product of the $`\gcd(\deg P, [k' : k])` distinct minimal
polynomials $`\operatorname{minpoly}(k', x^{|k|^i})`. -/
theorem map_eq_prod_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P) (hPm : P.Monic) {x : K}
    (hx : aeval x P = 0) :
    P.map (algebraMap k k') =
      ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
        minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have : Module.Finite k k' := Module.Finite.of_finite
  set d := Nat.gcd P.natDegree (Module.finrank k k')
  let Q : Fin d → k'[X] := fun i ↦ minpoly k' (x ^ (Nat.card k ^ (i : ℕ)))
  have hQ_int (i : Fin d) : IsIntegral k' (x ^ (Nat.card k ^ (i : ℕ))) :=
    isIntegral_tower_top_of_aeval_eq_zero hP.ne_zero (aeval_pow_card_pow_eq_zero hx i)
  have hQ_irr (i : Fin d) : Irreducible (Q i) := minpoly.irreducible (hQ_int i)
  have hQ_monic (i : Fin d) : (Q i).Monic := minpoly.monic (hQ_int i)
  have hQ_dvd (i : Fin d) : Q i ∣ P.map (algebraMap k k') :=
    minpoly.dvd k' _ (by rw [aeval_map_algebraMap]; exact aeval_pow_card_pow_eq_zero hx i)
  have hprod_dvd : (∏ i : Fin d, Q i) ∣ P.map (algebraMap k k') := by
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij ↦ ?_) (fun i _ ↦ hQ_dvd i)
    refine (hQ_irr i).coprime_iff_not_dvd.mpr fun h ↦ hij ?_
    have hassoc := (hQ_irr i).associated_of_dvd (hQ_irr j) h
    exact hP.minpoly_pow_card_pow_injective hx
      (eq_of_monic_of_associated (hQ_monic i) (hQ_monic j) hassoc)
  have hdeg : (∏ i : Fin d, Q i).natDegree = (P.map (algebraMap k k')).natDegree := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ hQ_monic i),
      natDegree_map_eq_of_injective (algebraMap k k').injective]
    simp only [Q, hP.natDegree_minpoly_baseChange (aeval_pow_card_pow_eq_zero hx _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  exact eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun i _ ↦ hQ_monic i)
    (hPm.map _) hprod_dvd hdeg.ge

/-- Non-monic version of {name}`Irreducible.map_eq_prod_minpoly_pow_card_pow`: any irreducible
$`P \in k[X]` with root $`x \in K` factors over {lean}`k'` as {lean}`C P.leadingCoeff` times the
product of the $`\gcd(\deg P, [k' : k])` distinct minimal polynomials
$`\operatorname{minpoly}(k', x^{|k|^i})`. -/
theorem map_eq_C_leadingCoeff_mul_prod_minpoly_pow_card_pow {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) :
    P.map (algebraMap k k') =
      C (algebraMap k k' P.leadingCoeff) *
        ∏ i : Fin (Nat.gcd P.natDegree (Module.finrank k k')),
          minpoly k' (x ^ (Nat.card k ^ (i : ℕ))) := by
  have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP.ne_zero
  have hQ_aeval : aeval x (P * C P.leadingCoeff⁻¹) = 0 := by rw [map_mul, hx, zero_mul]
  have hmap := (irreducible_mul_leadingCoeff_inv.mpr hP).map_eq_prod_minpoly_pow_card_pow (k' := k')
    (monic_mul_leadingCoeff_inv hP.ne_zero) hQ_aeval
  rw [natDegree_mul_leadingCoeff_inv P hP.ne_zero] at hmap
  rw [← hmap, Polynomial.map_mul, Polynomial.map_C, mul_left_comm, ← C_mul, ← map_mul,
    mul_inv_cancel₀ hlc, map_one, C_1, mul_one]

/-- For any root $`x \in K` of an irreducible $`P \in k[X]`, {lean}`minpoly k' x` generates a field
of cardinality $`|k|^{\operatorname{lcm}(\deg P, [k' : k])}`. -/
theorem card_pow_natDegree_minpoly {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    Nat.card k' ^ (minpoly k' x).natDegree =
      Nat.card k ^ Nat.lcm P.natDegree (Module.finrank k k') := by
  have : Module.Finite k k' := Module.Finite.of_finite
  rw [hP.natDegree_minpoly_baseChange hx, Module.natCard_eq_pow_finrank (K := k) (V := k'),
    ← pow_mul, Nat.gcd_comm, Nat.mul_div_gcd_eq_lcm, Nat.lcm_comm]

/-- When $`[k' : k] \mid \deg P`, for any root $`x \in K` of {lean}`P`, {lean}`minpoly k' x`
generates a field of the same cardinality $`|k|^{\deg P}`. -/
theorem card_pow_natDegree_minpoly_eq_of_dvd {P : k[X]} (hP : Irreducible P)
    (hdvd : Module.finrank k k' ∣ P.natDegree) {x : K} (hx : aeval x P = 0) :
    Nat.card k' ^ (minpoly k' x).natDegree = Nat.card k ^ P.natDegree := by
  rw [hP.card_pow_natDegree_minpoly hx, Nat.lcm_eq_left hdvd]

end MinimalPolynomial

section FrobeniusCoset

variable {k k' K : Type*} [Field k] [Fintype k] [Field k'] [Fintype k'] [Algebra k k']
  [CommRing K] [Nontrivial K] [Algebra k K]

/-- Let {lean}`x` be a root of the irreducible {lean}`P` over {lean}`k`, and let every root of
{lean}`P` be conjugate over {lean}`k'` to some $`x^{|k|^{a(j)}}` ($`a(j) < \deg P`) by an exponent
$`|k'|^v` with $`v < f`. If $`[k' : k] \cdot f = \deg P \cdot s`, the powers
$`F^{a(j) + \deg P \cdot i}`, $`i < s`, of the Frobenius $`F` of {lean}`k'` over {lean}`k` exhaust
$`\operatorname{Gal}(k'/k)`. -/
theorem surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z P = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧ z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hs : Module.finrank k k' * f = P.natDegree * s) :
    Function.Surjective fun i : Fin g × Fin s ↦
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  refine (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow k k').2.forall.mpr fun u ↦ ?_
  -- The root `x ^ q ^ u` of `P` is conjugate over `k'` to some `x ^ q ^ a j`.
  have h_root : aeval (x ^ Fintype.card k ^ (u : ℕ)) P = 0 := by
    simpa only [Nat.card_eq_fintype_card] using aeval_pow_card_pow_eq_zero hx (u : ℕ)
  obtain ⟨j, v, hv, a_lt, h_conj⟩ := roots _ h_root
  have h_mod : ((u : ℕ) + Module.finrank k k' * v) % P.natDegree = a j := by
    rw [Module.card_eq_pow_finrank (K := k) (V := k'), ← pow_mul, ← pow_mul, ← pow_add,
      pow_card_pow_eq_pow_card_pow_iff hP hx] at h_conj
    exact Nat.mod_eq_of_modEq h_conj a_lt
  have h_bound : (u : ℕ) + Module.finrank k k' * v < P.natDegree * s := by
    have := u.isLt
    nlinarith
  have h_exp : a j + P.natDegree * (((u : ℕ) + Module.finrank k k' * v) / P.natDegree) =
      u + Module.finrank k k' * v := by
    rw [← h_mod, Nat.mod_add_div]
  refine ⟨(j, ⟨_, Nat.div_lt_of_lt_mul h_bound⟩), ?_⟩
  -- `F ^ [k' : k] = 1`, so `F ^ (u + [k' : k] * v) = F ^ u`
  have hF : FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ Module.finrank k k' = 1 := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
    exact pow_orderOf_eq_one _
  dsimp only
  rw [h_exp, pow_add, pow_mul, hF, one_pow, mul_one]

/-- Under the hypotheses of
{name}`Irreducible.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots`, if moreover
$`g \cdot f = \deg P`, the powers $`F^{a(j) + \deg P \cdot i}` run through
$`\operatorname{Gal}(k'/k)` exactly once. -/
theorem bijective_frobeniusAlgEquivOfAlgebraic_pow_of_roots {P : k[X]} (hP : Irreducible P)
    {x : K} (hx : aeval x P = 0) {g s f : ℕ} {a : Fin g → ℕ}
    (roots : ∀ z : K, aeval z P = 0 →
      ∃ j : Fin g, ∃ v < f, a j < P.natDegree ∧ z ^ Fintype.card k' ^ v = x ^ Fintype.card k ^ a j)
    (hg : g * f = P.natDegree) (hs : Module.finrank k k' * f = P.natDegree * s) :
    Function.Bijective fun i : Fin g × Fin s ↦
      FiniteField.frobeniusAlgEquivOfAlgebraic k k' ^ (a i.1 + P.natDegree * i.2) := by
  refine (hP.surjective_frobeniusAlgEquivOfAlgebraic_pow_of_roots hx roots
    hs).bijective_of_nat_card_le ?_
  rw [IsGalois.card_aut_eq_finrank, Nat.card_prod, Nat.card_fin, Nat.card_fin]
  have hf : 0 < f := Nat.pos_of_ne_zero fun h ↦ hP.natDegree_pos.ne' (by simp [← hg, h])
  -- `[k' : k] * f = deg P * s = g * s * f`, and `f > 0` cancels
  refine (Nat.eq_of_mul_eq_mul_right hf ?_).le
  rw [hs, ← hg]
  ring

end FrobeniusCoset

end Irreducible
