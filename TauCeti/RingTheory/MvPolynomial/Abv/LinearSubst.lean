/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Abv.Coeff
public import TauCeti.RingTheory.MvPolynomial.Block.Subst
import TauCeti.Algebra.MvPolynomial.Support
import scripts.DocRoles

set_option doc.verso true

/-!
# Coefficient bounds for linear and block-linear substitutions

Let $`v` be an absolute value on a commutative semiring $`R`. Substituting linear forms whose
supports have size at most $`k` and whose coefficients are bounded by $`B` into a monomial $`a X^s`
produces a product of $`\operatorname{degree}(s)` linear factors, so
{name}`MvPolynomial.abv_coeff_aeval_monomial_le` (in
{module}`TauCeti.RingTheory.MvPolynomial.Abv.Coeff`) bounds every coefficient of the result by
$`(k \cdot B)^{\operatorname{degree}(s)} \cdot v(a)`, and at a nonarchimedean absolute value the
ultrametric inequality removes the factor $`k`.

For a homogeneous polynomial $`p` of degree $`n` in $`\operatorname{card} \sigma` variables, the
exponent vectors have cardinality at most
$`\operatorname{multichoose}(\operatorname{card} \sigma, n) \le \operatorname{card} \sigma^n`,
giving the coefficient bound $`(\operatorname{card} \sigma^2 \cdot B)^n \cdot C` under
{name}`MvPolynomial.linearSubst`. For a multihomogeneous polynomial $`P` of multidegree
$`d : \kappa \to \mathbb{N}` under {name}`MvPolynomial.blockSubst` applied to $`A`, each block
variable expands into a sum over $`\iota` alone rather than $`\kappa \times \iota`, so the base
depends only on $`\operatorname{card} \iota` and not on the number of blocks: every coefficient of
$`\operatorname{blockSubst}(A, P)` is bounded by
$`(\operatorname{card} \iota^2 \cdot B)^{\sum_h d(h)} \cdot C` in general and by
$`B^{\sum_h d(h)} \cdot C` at nonarchimedean absolute values.

## Main results

* {forward}`MvPolynomial.abv_coeff_linearSubst_monomial_le`,
  {forward}`MvPolynomial.abv_coeff_linearSubst_le_of_isHomogeneous`, and their nonarchimedean
  companions.
* {forward}`MvPolynomial.abv_coeff_blockSubst_monomial_le`,
  {forward}`MvPolynomial.abv_coeff_blockSubst_le_of_isMultiHomogeneous`, and their nonarchimedean
  companions ({forward}`MvPolynomial.abv_coeff_blockSubst_monomial_le_of_isNonarchimedean` and
  {forward}`MvPolynomial.abv_coeff_blockSubst_le_of_isHomogeneous_of_isNonarchimedean`).

## References

* E. Bombieri and W. Gubler, _Heights in Diophantine Geometry_, Cambridge University Press (2006),
  Lemma 1.6.11 and §7.5.14.
-/

public section

open Finset

namespace MvPolynomial

section AbsoluteValue

variable {σ κ ι R S : Type*} [CommSemiring R]

private theorem card_support_blockLinearForm_le [Fintype ι] (A : ι → ι → R) (p : κ × ι) :
    #(blockLinearForm (fun _ ↦ A) p).support ≤ Fintype.card ι := by
  simpa only [blockLinearForm_apply] using
    (card_support_sum_C_mul_X_le univ (A p.2) (Prod.mk p.1)).trans_eq card_univ

private theorem abv_coeff_blockLinearForm_le [Fintype ι] [Semiring S] [PartialOrder S]
    {v : AbsoluteValue R S} {A : ι → ι → R} {B : S}
    (hB0 : 0 ≤ B) (hA : ∀ i j, v (A i j) ≤ B) (p : κ × ι) (m : κ × ι →₀ ℕ) :
    v ((blockLinearForm (fun _ ↦ A) p).coeff m) ≤ B := by
  simpa only [blockLinearForm_apply] using
    abv_coeff_sum_C_mul_X_le (Prod.mk_right_injective p.1).injOn hB0 (fun j _ ↦ hA p.2 j) m

variable [Nontrivial R]

/-- Each coefficient of {lean}`linearSubst M (monomial s a)` is bounded under {lean}`v` by
{lean}`(Fintype.card σ * B) ^ s.degree * v a` when the entries of {lean}`M` are bounded by
{lean}`B`. -/
theorem abv_coeff_linearSubst_monomial_le [Fintype σ] [CommSemiring S] [PartialOrder S]
    [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S} {M : Matrix σ σ R} {B : S}
    (hM : ∀ i j, v (M i j) ≤ B) (s : σ →₀ ℕ) (a : R) (t : σ →₀ ℕ) :
    v ((linearSubst M (monomial s a)).coeff t) ≤ (Fintype.card σ * B) ^ s.degree * v a := by
  rw [linearSubst_eq_aeval]
  exact abv_coeff_aeval_monomial_le (fun i _ ↦ card_support_linearForm_le (M i))
    (fun i _ ↦ abv_coeff_linearForm_le ((v.nonneg _).trans (hM i i)) (hM i)) a t

/-- Nonarchimedean companion to {name}`abv_coeff_linearSubst_monomial_le`. -/
theorem abv_coeff_linearSubst_monomial_le_of_isNonarchimedean [Fintype σ] [CommSemiring S]
    [LinearOrder S] [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S}
    (hv : IsNonarchimedean v) {M : Matrix σ σ R} {B : S} (hM : ∀ i j, v (M i j) ≤ B)
    (s : σ →₀ ℕ) (a : R) (t : σ →₀ ℕ) :
    v ((linearSubst M (monomial s a)).coeff t) ≤ B ^ s.degree * v a := by
  rw [linearSubst_eq_aeval]
  exact abv_coeff_aeval_monomial_le_of_isNonarchimedean hv
    (fun i _ ↦ abv_coeff_linearForm_le ((v.nonneg _).trans (hM i i)) (hM i)) a t

/-- For a homogeneous polynomial {lean}`p` of degree {lean}`n`, if the entries of {lean}`M` are
bounded by {lean}`B` and the coefficients of {lean}`p` are bounded by {name}`C` under {lean}`v`,
then every coefficient of {lean}`linearSubst M p` is bounded by
$`(\operatorname{card} \sigma^2 \cdot B)^n \cdot C`. -/
theorem abv_coeff_linearSubst_le_of_isHomogeneous [Fintype σ] [CommSemiring S] [PartialOrder S]
    [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S} {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) {M : Matrix σ σ R} {B C : S} (hM : ∀ i j, v (M i j) ≤ B)
    (hpC : ∀ a, v (p.coeff a) ≤ C) (t : σ →₀ ℕ) :
    v ((linearSubst M p).coeff t) ≤ (Fintype.card σ ^ 2 * B) ^ n * C := by
  rw [linearSubst_eq_aeval]
  exact abv_coeff_aeval_le_of_isHomogeneous_of_card_support_le hp
    (card_support_le_pow_of_isHomogeneous hp) (fun i _ ↦ card_support_linearForm_le (M i))
    (fun h ↦ let ⟨i⟩ := Fintype.card_pos_iff.1 h; (v.nonneg _).trans (hM i i))
    (fun i _ ↦ abv_coeff_linearForm_le ((v.nonneg _).trans (hM i i)) (hM i)) hpC t

/-- Nonarchimedean companion to {name}`abv_coeff_linearSubst_le_of_isHomogeneous`. -/
theorem abv_coeff_linearSubst_le_of_isHomogeneous_of_isNonarchimedean [Fintype σ] [CommSemiring S]
    [LinearOrder S] [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S}
    (hv : IsNonarchimedean v) {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n)
    {M : Matrix σ σ R} {B C : S} (hB0 : 0 ≤ B) (hM : ∀ i j, v (M i j) ≤ B)
    (hpC : ∀ a, v (p.coeff a) ≤ C) (t : σ →₀ ℕ) :
    v ((linearSubst M p).coeff t) ≤ B ^ n * C := by
  rw [linearSubst_eq_aeval]
  exact abv_coeff_aeval_le_of_isHomogeneous_of_isNonarchimedean hv hp hB0
    (fun i _ ↦ abv_coeff_linearForm_le hB0 (hM i)) hpC t

/-- Each coefficient of {lean}`blockSubst A (monomial s a)` is bounded under {lean}`v` by
{lean}`(Fintype.card ι * B) ^ s.degree * v a` when the entries of {lean}`A` are bounded by
{lean}`B`. The bound depends on $`\operatorname{card} \iota` rather than on the block index type
{lean}`κ`. -/
theorem abv_coeff_blockSubst_monomial_le [Fintype ι] [CommSemiring S] [PartialOrder S]
    [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S} {A : Matrix ι ι R} {B : S}
    (hA : ∀ i j, v (A i j) ≤ B) (s : κ × ι →₀ ℕ) (a : R) (t : κ × ι →₀ ℕ) :
    v ((blockSubst A (monomial s a)).coeff t) ≤ (Fintype.card ι * B) ^ s.degree * v a := by
  rw [blockSubst_eq_aeval]
  exact abv_coeff_aeval_monomial_le (fun p _ ↦ card_support_blockLinearForm_le A p)
    (fun p _ ↦ abv_coeff_blockLinearForm_le ((v.nonneg _).trans (hA p.2 p.2)) hA p) a t

/-- Nonarchimedean companion to {name}`abv_coeff_blockSubst_monomial_le`. -/
theorem abv_coeff_blockSubst_monomial_le_of_isNonarchimedean [Fintype ι] [CommSemiring S]
    [LinearOrder S] [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S}
    (hv : IsNonarchimedean v) {A : Matrix ι ι R} {B : S} (hA : ∀ i j, v (A i j) ≤ B)
    (s : κ × ι →₀ ℕ) (a : R) (t : κ × ι →₀ ℕ) :
    v ((blockSubst A (monomial s a)).coeff t) ≤ B ^ s.degree * v a := by
  rw [blockSubst_eq_aeval]
  exact abv_coeff_aeval_monomial_le_of_isNonarchimedean hv
    (fun p _ ↦ abv_coeff_blockLinearForm_le ((v.nonneg _).trans (hA p.2 p.2)) hA p) a t

/-- For a multihomogeneous polynomial {lean}`P` of multidegree {lean}`d`, if the entries of
{lean}`A` are bounded by {lean}`B` and the coefficients of {lean}`P` are bounded by {name}`C` under
{lean}`v`, then every coefficient of {lean}`blockSubst A P` is bounded by
$`(\operatorname{card} \iota^2 \cdot B)^{\sum_h d(h)} \cdot C`. -/
theorem abv_coeff_blockSubst_le_of_isMultiHomogeneous [Fintype κ] [DecidableEq κ] [Fintype ι]
    [CommSemiring S] [PartialOrder S] [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S}
    {P : MvPolynomial (κ × ι) R} {d : κ → ℕ} (hP : IsMultiHomogeneous d P) {A : Matrix ι ι R}
    {B C : S} (hA : ∀ i j, v (A i j) ≤ B) (hPC : ∀ a, v (P.coeff a) ≤ C) (t : κ × ι →₀ ℕ) :
    v ((blockSubst A P).coeff t) ≤ (Fintype.card ι ^ 2 * B) ^ (∑ h, d h) * C := by
  rw [blockSubst_eq_aeval]
  exact abv_coeff_aeval_le_of_isHomogeneous_of_card_support_le hP.isHomogeneous
    (card_support_le_pow_of_isMultiHomogeneous hP) (fun p _ ↦ card_support_blockLinearForm_le A p)
    (fun h ↦ let ⟨i⟩ := Fintype.card_pos_iff.1 h; (v.nonneg _).trans (hA i i))
    (fun p _ ↦ abv_coeff_blockLinearForm_le ((v.nonneg _).trans (hA p.2 p.2)) hA p) hPC t

/-- For a homogeneous polynomial {lean}`P` of degree {lean}`n` under a nonarchimedean absolute value
{lean}`v`, if the entries of {lean}`A` are bounded by $`B \ge 0` and the coefficients of {lean}`P`
are bounded by {name}`C`, then every coefficient of {lean}`blockSubst A P` is bounded by
$`B^n \cdot C`. -/
theorem abv_coeff_blockSubst_le_of_isHomogeneous_of_isNonarchimedean [Fintype ι] [CommSemiring S]
    [LinearOrder S] [IsOrderedRing S] [IsDomain S] {v : AbsoluteValue R S}
    (hv : IsNonarchimedean v) {P : MvPolynomial (κ × ι) R} {n : ℕ} (hp : P.IsHomogeneous n)
    {A : Matrix ι ι R} {B C : S} (hB0 : 0 ≤ B) (hA : ∀ i j, v (A i j) ≤ B)
    (hPC : ∀ a, v (P.coeff a) ≤ C) (t : κ × ι →₀ ℕ) :
    v ((blockSubst A P).coeff t) ≤ B ^ n * C := by
  rw [blockSubst_eq_aeval]
  exact abv_coeff_aeval_le_of_isHomogeneous_of_isNonarchimedean hv hp hB0
    (fun p _ ↦ abv_coeff_blockLinearForm_le hB0 hA p) hPC t

end AbsoluteValue

/-- `0 ≤ B` cannot be dropped in `abv_coeff_linearSubst_le_of_isHomogeneous_of_isNonarchimedean`:
over `σ = Empty`, the entry bound `∀ i j, v (M i j) ≤ B` is vacuous, so taking `p = 0`, `n = 1`,
`B = -1`, and `C = 1` gives `0 = v 0 > (-1) ^ 1 * 1`. -/
example :
    let v : AbsoluteValue ℤ ℤ := AbsoluteValue.trivial
    IsNonarchimedean v ∧ (0 : MvPolynomial Empty ℤ).IsHomogeneous 1 ∧
      (∀ i j : Empty, v ((0 : Matrix Empty Empty ℤ) i j) ≤ -1) ∧
      (∀ a, v ((0 : MvPolynomial Empty ℤ).coeff a) ≤ 1) ∧
      ¬ v ((linearSubst (0 : Matrix Empty Empty ℤ) 0).coeff 0) ≤ (-1 : ℤ) ^ 1 * 1 := by
  refine ⟨fun x y ↦ ?_, isHomogeneous_zero Empty ℤ 1, fun i ↦ i.elim, ?_, by simp⟩
  · by_cases hxy : x + y = 0 <;> by_cases hx : x = 0 <;>
      simp [AbsoluteValue.trivial_apply, hxy, hx]
  · intro a
    simp [Subsingleton.elim a 0]

end MvPolynomial
