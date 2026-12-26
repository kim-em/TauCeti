/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Nonarchimedean
public import TauCeti.RingTheory.MvPolynomial.Abv.Eval
public import TauCeti.RingTheory.MvPolynomial.WeightedIndex

import TauCeti.Algebra.MvPolynomial.Degrees
import scripts.DocRoles

set_option doc.verso true

/-!
# The value of a polynomial at one absolute value

Let $`P` be a polynomial over a commutative ring $`R` with partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients of absolute value at most $`B` under an
absolute value $`v : \operatorname{AbsoluteValue}(R, \mathbb{R})`. This file bounds $`v(P(x))` at a
point $`x`, in two ways.

* *Trivially.* $`P(x)` is a sum of at most $`\prod_i (L(i) + 1)` terms, each at most
  $`B \prod_i \max(v(x_i), 1)^{L(i)}`. At a nonarchimedean $`v` the count disappears. These bounds,
  {name}`AbsoluteValue.apply_eval_le` and {name}`IsNonarchimedean.apply_eval_le`, are in
  {module}`TauCeti.RingTheory.MvPolynomial.Abv.Eval`; here they give the trivial bound for the jets.
* *Through the Taylor expansion at a point $`a` where $`P` has weighted index at least $`t`* with
  respect to the weights $`L`. Then $`P(x) = \sum_d (\partial^d P)(a) (x - a)^d` involves only
  multi-indices $`d \le L` of weight $`\sum_i d(i) / L(i) \ge t`. If every such $`d` has
  $`\prod_i v(x_i - a_i)^{d(i)} \le E`, then
  $`v(P(x)) \le B \left(\prod_i (L(i) + 1)\right)^2 \prod_i (2 \max(v(a_i), 1))^{L(i)} \cdot E`, and
  at a nonarchimedean $`v` simply $`v(P(x)) \le B \prod_i \max(v(a_i), 1)^{L(i)} \cdot E`.

In the proof of Roth's theorem over a number field $`K` an auxiliary polynomial $`P` over $`K`
vanishes to a high index at a point $`a` with coordinates in a finite extension $`F`, and is
evaluated at a point $`x \in K^n` close to $`a` at the places of a finite set $`S`. The Taylor bound
is the upper estimate for $`P(x)` at a place of $`S`; the trivial bound is the upper estimate at
every other place, where the nonarchimedean form is needed because there are infinitely many of
them. The comparison of the product of these bounds with the product formula is the contradiction
that proves the theorem. The forms
{forward}`AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex` and
{forward}`AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex_of_isNonarchimedean` state the
Taylor bound for $`P` over $`K` at an absolute value $`w` of $`F` lying over an absolute value $`v`
of $`K`, so that the targets $`a` need not lie in $`K`.

## Main results

* {forward}`AbsoluteValue.apply_eval_hasseDeriv_le`: the trivial bound for the jets
  $`(\partial^d P)(a)`, whose coefficients carry an extra factor $`2^{\sum_i L(i)}`.
* {forward}`AbsoluteValue.apply_eval_le_of_le_weightedIndex`,
  {forward}`IsNonarchimedean.apply_eval_le_of_le_weightedIndex`: the bounds through the Taylor
  expansion at a point of weighted index at least $`t`.
* {forward}`AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex`,
  {forward}`AbsoluteValue.LiesOver.apply_eval_le_of_le_weightedIndex_of_isNonarchimedean`: the same
  for a polynomial over $`K` and a point $`a` over an extension $`F`.

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press
  (2006), §6.4, the proof of Theorem 6.4.1.
* L. Pottmeyer, _Diophantine Approximation_, lecture notes (2022), §3.5.3.
-/

public section

open Finset MvPolynomial

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- The Taylor coefficients of a polynomial with partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and weighted index at least {lean}`t` at {lean}`a` are
supported on multi-indices $`d \le L` of weight at least {lean}`t`, and $`P(x)` is the sum of the
terms $`(\partial^d P)(a) (x - a)^d` over them. -/
private theorem eval_eq_sum_taylor {P : MvPolynomial ι R} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) {a : ι → R} {t : ℝ}
    (ht : ENNReal.ofReal t ≤ weightedIndex L a P) (x : ι → R) :
    (eval x P = ∑ d ∈ (taylor a P).support,
      eval a (hasseDeriv d P) * ∏ i, (x i - a i) ^ d i) ∧
    ∀ d ∈ (taylor a P).support, (∀ i, d i ≤ L i) ∧ t ≤ ∑ i, (d i : ℝ) / L i := by
  refine ⟨?_, fun d hd ↦ ?_⟩
  · have hx : x = (fun i ↦ x i - a i) + a := by
      ext i
      simp
    conv_lhs => rw [hx, ← eval_taylor, eval_eq']
    simp only [coeff_taylor]
  · rw [mem_support_iff, coeff_taylor] at hd
    exact le_sum_div_of_le_weightedIndex hL ht hd

variable [Nontrivial R]

namespace AbsoluteValue

omit [Nontrivial R] in
/-- *The jets of a polynomial.* If {lean}`P` has partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients of absolute value at most {lean}`B`, then
every Hasse derivative of {lean}`P` satisfies
$`v((\partial^d P)(a)) \le B \prod_i (L(i) + 1) \prod_i (2 \max(v(a_i), 1))^{L(i)}`. -/
theorem apply_eval_hasseDeriv_le (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R}
    {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B)
    (a : ι → R) (d : ι →₀ ℕ) :
    v (eval a (hasseDeriv d P)) ≤
      B * (∏ i, ((L i : ℝ) + 1)) * ∏ i, (2 * max (v (a i)) 1) ^ L i := by
  refine (v.apply_eval_le (degreeOf_hasseDeriv_le_of_le hL d)
    (abv_coeff_hasseDeriv_le_two_pow_mul v hL hB d) a).trans_eq ?_
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  ring

/-- *The value of a polynomial near a point of high index.* Let {lean}`P` have partial degrees
$`\operatorname{degreeOf}(i, P) \le L(i)`, coefficients of absolute value at most {lean}`B`, and
weighted index at least {lean}`t` at {lean}`a` with respect to the weights {lean}`L`. If $`0 \le E`
and $`\prod_i v(x_i - a_i)^{d(i)} \le E` for every multi-index $`d \le L` of weight
$`\sum_i d(i) / L(i) \ge t`, then
$`v(P(x)) \le B \left(\prod_i (L(i) + 1)\right)^2 \prod_i (2 \max(v(a_i), 1))^{L(i)} \cdot E`. -/
theorem apply_eval_le_of_le_weightedIndex (v : AbsoluteValue R ℝ) {P : MvPolynomial ι R}
    {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B)
    {a : ι → R} {t : ℝ} (ht : ENNReal.ofReal t ≤ weightedIndex L a P) (x : ι → R) {E : ℝ}
    (hE0 : 0 ≤ E)
    (hE : ∀ d : ι →₀ ℕ, (∀ i, d i ≤ L i) → t ≤ ∑ i, (d i : ℝ) / L i →
      ∏ i, v (x i - a i) ^ d i ≤ E) :
    v (eval x P) ≤
      B * (∏ i, ((L i : ℝ) + 1)) ^ 2 * (∏ i, (2 * max (v (a i)) 1) ^ L i) * E := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  obtain ⟨heval, hT⟩ := eval_eq_sum_taylor hL ht x
  rw [heval]
  refine (v.sum_le _ _).trans <| (Finsupp.sum_le_prod_mul_of_forall_le (fun d hd ↦ (hT d hd).1)
    (C := B * (∏ i, ((L i : ℝ) + 1)) * (∏ i, (2 * max (v (a i)) 1) ^ L i) * E) (fun d hd ↦ ?_)
    (by positivity)).trans_eq (by ring)
  rw [v.map_mul, map_prod]
  simp only [v.map_pow]
  exact mul_le_mul (v.apply_eval_hasseDeriv_le hL hB a d) (hE d (hT d hd).1 (hT d hd).2)
    (by positivity) (by positivity)

omit [Fintype ι] in
/-- Along an absolute value {lean}`w` of {lean}`F` lying over {lean}`v`, the value $`v(P(x))` of a
polynomial over {lean}`K` is the {lean}`w`-value of its image over {lean}`F` at the image of
{lean}`x`, and that image keeps the partial degree bounds and coefficient bounds of {lean}`P`. -/
private theorem LiesOver.apply_eval_eq_map {K F : Type*} [CommRing K] [CommRing F]
    [Algebra K F] [FaithfulSMul K F] (w : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [w.LiesOver v] {P : MvPolynomial ι K} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B) (x : ι → K) :
    v (eval x P) = w (eval (algebraMap K F ∘ x) (P.map (algebraMap K F))) ∧
      (∀ i, (P.map (algebraMap K F)).degreeOf i ≤ L i) ∧
      ∀ s, w ((P.map (algebraMap K F)).coeff s) ≤ B := by
  refine ⟨?_, fun i ↦ (degreeOf_map_le _ P i).trans (hL i), fun s ↦ ?_⟩
  · rw [← LiesOver.apply_algebraMap (w := w) v, eval₂_comp, ← eval_map]
  · rw [coeff_map, LiesOver.apply_algebraMap v]
    exact hB s

/-- *The value of a polynomial over {lean}`K` near a point over an extension {lean}`F`.* Let
{lean}`w` be an absolute value of {lean}`F` lying over the absolute value {lean}`v` of {lean}`K`,
and let {lean}`P` over {lean}`K` have partial degrees $`\operatorname{degreeOf}(i, P) \le L(i)` and
coefficients with {lean}`v`-value at most {lean}`B`. If the image of {lean}`P` in {lean}`F` has
weighted index at least {lean}`t` at $`a : \iota \to F`, and $`\prod_i w(x_i - a_i)^{d(i)} \le E`
with $`0 \le E` for every multi-index $`d \le L` of weight at least {lean}`t`, then
$`v(P(x)) \le B \left(\prod_i (L(i) + 1)\right)^2 \prod_i (2 \max(w(a_i), 1))^{L(i)} \cdot E` for
$`x : \iota \to K`. -/
theorem LiesOver.apply_eval_le_of_le_weightedIndex {K F : Type*} [CommRing K] [CommRing F]
    [Nontrivial F] [Algebra K F] [FaithfulSMul K F] (w : AbsoluteValue F ℝ)
    (v : AbsoluteValue K ℝ) [w.LiesOver v] {P : MvPolynomial ι K} {L : ι → ℕ}
    (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B) {a : ι → F} {t : ℝ}
    (ht : ENNReal.ofReal t ≤ weightedIndex L a (P.map (algebraMap K F))) (x : ι → K) {E : ℝ}
    (hE0 : 0 ≤ E)
    (hE : ∀ d : ι →₀ ℕ, (∀ i, d i ≤ L i) → t ≤ ∑ i, (d i : ℝ) / L i →
      ∏ i, w (algebraMap K F (x i) - a i) ^ d i ≤ E) :
    v (eval x P) ≤
      B * (∏ i, ((L i : ℝ) + 1)) ^ 2 * (∏ i, (2 * max (w (a i)) 1) ^ L i) * E := by
  obtain ⟨heval, hL', hB'⟩ := LiesOver.apply_eval_eq_map w v hL hB x
  rw [heval]
  exact w.apply_eval_le_of_le_weightedIndex hL' hB' ht _ hE0 hE

end AbsoluteValue

namespace IsNonarchimedean

/-- *The value of a polynomial near a point of high index, at a nonarchimedean absolute value.* Let
{lean}`P` have partial degrees $`\operatorname{degreeOf}(i, P) \le L(i)`, coefficients of absolute
value at most {lean}`B`, and weighted index at least {lean}`t` at {lean}`a` with respect to the
weights {lean}`L`. If $`0 \le E` and $`\prod_i v(x_i - a_i)^{d(i)} \le E` for every multi-index
$`d \le L` of weight $`\sum_i d(i) / L(i) \ge t`, then
$`v(P(x)) \le B \prod_i \max(v(a_i), 1)^{L(i)} \cdot E`. -/
theorem apply_eval_le_of_le_weightedIndex {v : AbsoluteValue R ℝ} (hv : IsNonarchimedean v)
    {P : MvPolynomial ι R} {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ}
    (hB : ∀ s, v (P.coeff s) ≤ B) {a : ι → R} {t : ℝ}
    (ht : ENNReal.ofReal t ≤ weightedIndex L a P) (x : ι → R) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ d : ι →₀ ℕ, (∀ i, d i ≤ L i) → t ≤ ∑ i, (d i : ℝ) / L i →
      ∏ i, v (x i - a i) ^ d i ≤ E) :
    v (eval x P) ≤ B * (∏ i, max (v (a i)) 1 ^ L i) * E := by
  have hB0 : 0 ≤ B := (v.nonneg _).trans (hB 0)
  obtain ⟨heval, hT⟩ := eval_eq_sum_taylor hL ht x
  rw [heval]
  rcases (taylor a P).support.eq_empty_or_nonempty with hP | hP
  · rw [hP, sum_empty, v.map_zero]
    positivity
  refine (hv.apply_sum_le_sup hP).trans <| sup'_le _ _ fun d hd ↦ ?_
  rw [v.map_mul, map_prod]
  simp only [v.map_pow]
  refine mul_le_mul ?_ (hE d (hT d hd).1 (hT d hd).2) (by positivity) (by positivity)
  exact hv.apply_eval_le (degreeOf_hasseDeriv_le_of_le hL d)
    (fun s ↦ (abv_coeff_hasseDeriv_le_of_isNonarchimedean hv d s P).trans (hB _)) a

end IsNonarchimedean

namespace AbsoluteValue

/-- *The value of a polynomial over {lean}`K` near a point over an extension {lean}`F`, at a
nonarchimedean absolute value.* Let {lean}`w` be a nonarchimedean absolute value of {lean}`F` lying
over the absolute value {lean}`v` of {lean}`K`, and let {lean}`P` over {lean}`K` have partial
degrees $`\operatorname{degreeOf}(i, P) \le L(i)` and coefficients with {lean}`v`-value at most
{lean}`B`. If the image of {lean}`P` in {lean}`F` has weighted index at least {lean}`t` at
$`a : \iota \to F`, and $`\prod_i w(x_i - a_i)^{d(i)} \le E` with $`0 \le E` for every multi-index
$`d \le L` of weight at least {lean}`t`, then
$`v(P(x)) \le B \prod_i \max(w(a_i), 1)^{L(i)} \cdot E` for $`x : \iota \to K`. -/
theorem LiesOver.apply_eval_le_of_le_weightedIndex_of_isNonarchimedean {K F : Type*} [CommRing K]
    [CommRing F] [Nontrivial F] [Algebra K F] [FaithfulSMul K F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (v : AbsoluteValue K ℝ) [w.LiesOver v] {P : MvPolynomial ι K}
    {L : ι → ℕ} (hL : ∀ i, P.degreeOf i ≤ L i) {B : ℝ} (hB : ∀ s, v (P.coeff s) ≤ B)
    {a : ι → F} {t : ℝ} (ht : ENNReal.ofReal t ≤ weightedIndex L a (P.map (algebraMap K F)))
    (x : ι → K) {E : ℝ} (hE0 : 0 ≤ E)
    (hE : ∀ d : ι →₀ ℕ, (∀ i, d i ≤ L i) → t ≤ ∑ i, (d i : ℝ) / L i →
      ∏ i, w (algebraMap K F (x i) - a i) ^ d i ≤ E) :
    v (eval x P) ≤ B * (∏ i, max (w (a i)) 1 ^ L i) * E := by
  obtain ⟨heval, hL', hB'⟩ := LiesOver.apply_eval_eq_map w v hL hB x
  rw [heval]
  exact hw.apply_eval_le_of_le_weightedIndex hL' hB' ht _ hE0 hE

end AbsoluteValue
