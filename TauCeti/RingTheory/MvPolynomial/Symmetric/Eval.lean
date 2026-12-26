/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import scripts.DocRoles

set_option doc.verso true

/-!
# Evaluating symmetric polynomials at the roots of $`Z^n - X`

By the fundamental theorem of symmetric polynomials ({name}`MvPolynomial.esymmAlgEquiv`), every
symmetric polynomial $`P` in a finite alphabet $`\sigma` of cardinality $`n` over a commutative ring
$`R` is uniquely a polynomial in the elementary symmetric polynomials $`e_1, \ldots, e_n`. If $`P`
is homogeneous of degree $`m`, that polynomial in $`e_1, \ldots, e_n` is weighted homogeneous of
weight $`m` when the variable standing for $`e_{i+1}` is given weight $`i + 1`
({name}`MvPolynomial.isWeightedHomogeneous_esymmAlgEquiv_symm`).

Specialising $`e_1, \ldots, e_{n-1}` to $`0` and, when $`0 < n`, $`e_n` to $`(-1)^{n - 1} \cdot X`
defines an $`R`-algebra homomorphism $`\operatorname{evalTopEsymm}` from
$`\operatorname{symmetricSubalgebra}(\sigma, R)` to $`R[X]` (when $`n = 0`,
$`\operatorname{symmetricSubalgebra}(\sigma, R)` consists of constants and
{forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` is the canonical
inclusion of $`R`-algebras from $`R` to $`R[X]`). When $`0 < n` and
$`Z^n - X = \prod_{j=1}^n (Z - \zeta_j)` splits, Vieta's formulas give
$`e_k(\zeta_1, \ldots, \zeta_n) = 0` for $`1 \le k < n` and
$`e_n(\zeta_1, \ldots, \zeta_n) = (-1)^{n - 1} \cdot X`, so
{forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` is the algebraic
specialisation $`P(\zeta_1, \ldots, \zeta_n) \in R[X]` defined without adjoining $`n`-th roots to
$`R`.

On a homogeneous symmetric polynomial of degree $`m` (with $`\sigma` nonempty),
{forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` vanishes unless
$`n \mid m`, and in degree $`k \cdot n` it produces a scalar multiple of $`X^k`. By Newton's
identities ({name}`MvPolynomial.psum_eq_mul_esymm_sub_sum`), on the power sums $`p_m = \sum_i X_i^m`
it evaluates to $`n \cdot X^{m / n}` when $`n \mid m` and $`0` otherwise. Passing to homogeneous
components of symmetric multivariate power series, this evaluation constructs Cartier's Frobenius
operators $`f_n` on curves of formal group laws over arbitrary commutative rings.

## Main definitions

* {forward}`MvPolynomial.symmetricSubalgebra.evalTopEsymm`: the $`R`-algebra homomorphism from
  $`\operatorname{symmetricSubalgebra}(\sigma, R)` to $`R[X]` sending $`e_k` ($`1 \le k < n`) to
  $`0` and, when $`0 < n`, $`e_n` to $`(-1)^{n - 1} \cdot X`, where
  $`n = \operatorname{card}(\sigma)`.

## Main results

* {forward}`MvPolynomial.symmetricSubalgebra.coeff_evalTopEsymm_eq_zero`: for $`P` homogeneous of
  degree $`m`, $`\operatorname{coeff}(\operatorname{evalTopEsymm}(\sigma, R, P), k) = 0` whenever
  $`k \cdot \operatorname{card}(\sigma) \ne m`.
* {forward}`MvPolynomial.symmetricSubalgebra.evalTopEsymm_eq_zero_of_not_dvd` and
  {forward}`MvPolynomial.symmetricSubalgebra.evalTopEsymm_eq_C_mul_X_pow`:
  {forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` vanishes in
  degrees not divisible by $`\operatorname{card}(\sigma)` and produces a monomial of degree $`k` in
  degree $`k \cdot \operatorname{card}(\sigma)`.
* {forward}`MvPolynomial.symmetricSubalgebra.evalTopEsymm_psum`:
  {forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` maps $`p_m` to
  $`n \cdot X^{m / n}` if $`n \mid m` and $`0` otherwise.
* {forward}`MvPolynomial.symmetricSubalgebra.map_evalTopEsymm`:
  {forward (full := MvPolynomial.symmetricSubalgebra.evalTopEsymm)}`evalTopEsymm` commutes with ring
  homomorphisms.

## References

* P. Cartier, _Modules associés à un groupe formel commutatif. Courbes typiques_, C. R. Acad. Sci.
  Paris Sér. A-B 265 (1967), A129–A132.
* {cite "hazewinkel1978"}[M. Hazewinkel, _Formal Groups and Applications_], Chapter III, §16.2.
-/

public section

open Finset

namespace MvPolynomial

namespace symmetricSubalgebra

section EvalTopEsymm

variable (σ R : Type*) [Fintype σ] [CommRing R]

/-- The {lean}`R`-algebra homomorphism {lean}`symmetricSubalgebra σ R →ₐ[R] Polynomial R` sending
$`e_k` to $`0` for $`1 \le k < \operatorname{card}(\sigma)` and, when {lean}`σ` is nonempty,
$`e_{\operatorname{card}(\sigma)}` to
{lean}`(-1 : Polynomial R) ^ (Fintype.card σ - 1) * Polynomial.X`. For nonempty {lean}`σ`, this is
the algebraic evaluation of symmetric polynomials at the roots of
$`Z^{\operatorname{card}(\sigma)} - X`. -/
noncomputable def evalTopEsymm : symmetricSubalgebra σ R →ₐ[R] Polynomial R :=
  (aeval fun i : Fin (Fintype.card σ) ↦
    if (i : ℕ) + 1 = Fintype.card σ then (-1 : Polynomial R) ^ (i : ℕ) * Polynomial.X else 0).comp
    (esymmAlgEquiv σ R rfl).symm

variable {σ R}

theorem evalTopEsymm_apply (p : symmetricSubalgebra σ R) :
    evalTopEsymm σ R p = aeval (fun i : Fin (Fintype.card σ) ↦
      if (i : ℕ) + 1 = Fintype.card σ then (-1 : Polynomial R) ^ (i : ℕ) * Polynomial.X else 0)
      ((esymmAlgEquiv σ R rfl).symm p) := (rfl)

/-- {name}`evalTopEsymm` commutes with coefficient ring homomorphisms {lean}`f : R →+* S`. -/
theorem map_evalTopEsymm {S : Type*} [CommRing S] (f : R →+* S) (p : symmetricSubalgebra σ R) :
    Polynomial.map f (evalTopEsymm σ R p) = evalTopEsymm σ S ⟨MvPolynomial.map f p,
        p.property.map f⟩ := by
  rw [evalTopEsymm_apply, evalTopEsymm_apply, ← map_esymmAlgEquiv_symm rfl f p, aeval_def,
    aeval_def, eval₂_map, ← Polynomial.coe_mapRingHom,
    hom_eval₂ ((esymmAlgEquiv σ R rfl).symm p) (algebraMap R (Polynomial R))
      (Polynomial.mapRingHom f) _]
  exact congrFun (congrArg₂ eval₂ (RingHom.ext fun _ ↦ by simp)
    (funext fun i ↦ by split_ifs <;> simp)) _

/-- For $`k > 0`, {name}`evalTopEsymm` maps the {lean}`k`-th elementary symmetric polynomial to
$`(-1)^{n - 1} \cdot X` when $`k = n` ($`n = \operatorname{card}(\sigma)`) and $`0` otherwise. -/
theorem evalTopEsymm_esymm_of_pos {k : ℕ} (hk : 0 < k) :
    evalTopEsymm σ R ⟨esymm σ R k, esymm_isSymmetric σ R k⟩ =
      if k = Fintype.card σ then (-1 : Polynomial R) ^ (Fintype.card σ - 1) * Polynomial.X
      else 0 := by
  rcases le_or_gt k (Fintype.card σ) with hle | hgt
  · let i : Fin (Fintype.card σ) := ⟨k - 1, by omega⟩
    have hi : (i : ℕ) + 1 = k := by simp [i]; omega
    have hsub : (⟨esymm σ R k, esymm_isSymmetric σ R k⟩ : symmetricSubalgebra σ R) =
        ⟨esymm σ R ((i : ℕ) + 1), esymm_isSymmetric σ R _⟩ := Subtype.ext (by rw [hi])
    rw [hsub, evalTopEsymm_apply, esymmAlgEquiv_symm_apply, aeval_X, hi]
    split_ifs with hk' <;> simp [i, hk']
  · have hzero : esymm σ R k = 0 := by
      rw [esymm_eq_sum_subtype]
      exact Finset.sum_eq_zero fun t _ ↦
        absurd (t.property ▸ Finset.card_le_univ (t : Finset σ)) hgt.not_ge
    have hsub : (⟨esymm σ R k, esymm_isSymmetric σ R k⟩ : symmetricSubalgebra σ R) = 0 :=
        Subtype.ext hzero
    simp [hsub, hgt.ne']

/-- Any product in {lean}`symmetricSubalgebra σ R` containing $`e_a` with $`0 < a` and
{lean}`a ≠ Fintype.card σ` is killed by {name}`evalTopEsymm`. -/
private theorem evalTopEsymm_mul_esymm_mul_eq_zero {a : ℕ} (ha0 : 0 < a)
    (hane : a ≠ Fintype.card σ) (x y : symmetricSubalgebra σ R) :
    evalTopEsymm σ R (x * ⟨esymm σ R a, esymm_isSymmetric σ R a⟩ * y) = 0 := by
  rw [map_mul, map_mul, evalTopEsymm_esymm_of_pos ha0, ite_eq_right hane, mul_zero, zero_mul]

/-- Newton's identity $`p_m = (-1)^{m+1} m e_m - \sum_{0 < a_1 < m} (-1)^a_1 e_{a_1} p_{a_2}` for
$`m > 0`, evaluated by {name}`evalTopEsymm`, with {forward_lean}`evalTopEsymm eₘ` computed. -/
private theorem evalTopEsymm_psum_eq_sub_sum {m : ℕ} (hm : 0 < m) :
    evalTopEsymm σ R ⟨psum σ R m, psum_isSymmetric σ R m⟩ =
      (-1) ^ (m + 1) * (m : Polynomial R) *
          (if m = Fintype.card σ then (-1 : Polynomial R) ^ (Fintype.card σ - 1) * Polynomial.X
            else 0) -
        ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
          evalTopEsymm σ R ((-1) ^ a.1 * ⟨esymm σ R a.1, esymm_isSymmetric σ R a.1⟩ *
            ⟨psum σ R a.2, psum_isSymmetric σ R a.2⟩) := by
  have hnewton : (⟨psum σ R m, psum_isSymmetric σ R m⟩ : symmetricSubalgebra σ R) =
      (-1) ^ (m + 1) * (m : symmetricSubalgebra σ R) * ⟨esymm σ R m, esymm_isSymmetric σ R m⟩ -
        ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
          (-1) ^ a.1 * ⟨esymm σ R a.1, esymm_isSymmetric σ R a.1⟩ *
            ⟨psum σ R a.2, psum_isSymmetric σ R a.2⟩ :=
    Subtype.ext (by simpa using psum_eq_mul_esymm_sub_sum σ R m hm)
  rw [hnewton, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    evalTopEsymm_esymm_of_pos hm]

/-- For $`m \le n`, every summand $`(-1)^a_1 e_{a_1} p_{a_2}` with $`0 < a_1 < m` of Newton's
identity for $`p_m` contains $`e_{a_1}` with $`0 < a_1 < n`, so {name}`evalTopEsymm` sends the whole
sum to $`0`. -/
private theorem evalTopEsymm_sum_esymm_mul_psum_eq_zero {m : ℕ} (hm : m ≤ Fintype.card σ) :
    ∑ a ∈ antidiagonal m with a.1 ∈ Set.Ioo 0 m,
      evalTopEsymm σ R ((-1) ^ a.1 * ⟨esymm σ R a.1, esymm_isSymmetric σ R a.1⟩ *
        ⟨psum σ R a.2, psum_isSymmetric σ R a.2⟩) = 0 :=
  Finset.sum_eq_zero fun a ha ↦ by
    rw [mem_filter, Set.mem_Ioo] at ha
    exact evalTopEsymm_mul_esymm_mul_eq_zero ha.2.1 (ha.2.2.trans_le hm).ne _ _

section Nonempty

variable [Nonempty σ]

/-- On a polynomial {lean}`φ` weighted homogeneous of weight {lean}`m` for $`i \mapsto i + 1`, the
specialisation of {name}`evalTopEsymm` has zero {lean}`k`-th coefficient whenever
{lean}`k * Fintype.card σ ≠ m`. -/
private theorem coeff_aeval_topEsymm_eq_zero {φ : MvPolynomial (Fin (Fintype.card σ)) R} {m k : ℕ}
    (hφ : φ.IsWeightedHomogeneous (fun i : Fin (Fintype.card σ) ↦ (i : ℕ) + 1) m)
    (hk : k * Fintype.card σ ≠ m) :
    (aeval (fun i : Fin (Fintype.card σ) ↦
      if (i : ℕ) + 1 = Fintype.card σ then
        (-1 : Polynomial R) ^ (i : ℕ) * Polynomial.X
      else 0) φ).coeff k = 0 := by
  induction hφ using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add p q _ _ ihp ihq => simp [ihp, ihq]
  | monomial d r hr =>
    have hn : 0 < Fintype.card σ := Fintype.card_pos
    let last : Fin (Fintype.card σ) := ⟨Fintype.card σ - 1, by omega⟩
    -- Either `d` involves some variable below `last` (which evaluates to `0`), or `d` is supported
    -- solely on `last` so its weight `d last * card σ = m` forces `k ≠ d last`.
    by_cases hsupp : ∃ i : Fin (Fintype.card σ), i ≠ last ∧ d i ≠ 0
    · obtain ⟨i, hilast, hdi⟩ := hsupp
      have hi_ne : (i : ℕ) + 1 ≠ Fintype.card σ := fun h ↦ hilast (Fin.ext (by simp [last]; omega))
      have heval : aeval (fun j : Fin (Fintype.card σ) ↦
          if (j : ℕ) + 1 = Fintype.card σ then (-1 : Polynomial R) ^ (j : ℕ) * Polynomial.X else 0)
          (monomial d r) = 0 := by
        rw [aeval_monomial, Finsupp.prod]
        refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdi) ?_)
        rw [ite_eq_right hi_ne, zero_pow hdi]
      simp [heval]
    · push Not at hsupp
      have hd : d = Finsupp.single last (d last) := Finsupp.ext fun i ↦ by
        by_cases hi : i = last <;> simp [hi, hsupp]
      have hlast : (last : ℕ) + 1 = Fintype.card σ := Nat.sub_add_cancel hn
      have hm_eq : d last * Fintype.card σ = m := by
        rw [← hr, hd, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, hlast,
          Finsupp.single_eq_same]
      have hkd : k ≠ d last := fun h ↦ hk (h ▸ hm_eq)
      rw [hd, aeval_monomial, Finsupp.prod_single_index (by simp)]
      simp only [hlast, ↓reduceIte, mul_pow, ← pow_mul, Polynomial.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [show Polynomial.C r * ((-1 : Polynomial R) ^ ((last : ℕ) * d last) *
          Polynomial.X ^ d last) =
          Polynomial.C (r * (-1 : R) ^ ((last : ℕ) * d last)) * Polynomial.X ^ d last by
            simp [mul_assoc],
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hkd, mul_zero]

/-- If $`p \in \operatorname{symmetricSubalgebra}(\sigma, R)` is homogeneous of degree {lean}`m` and
{lean}`k * Fintype.card σ ≠ m`, then the coefficient of $`X^k` in {lean}`evalTopEsymm σ R p`
vanishes. -/
theorem coeff_evalTopEsymm_eq_zero {p : symmetricSubalgebra σ R} {m k : ℕ}
    (hp : (p : MvPolynomial σ R).IsHomogeneous m) (hk : k * Fintype.card σ ≠ m) :
    (evalTopEsymm σ R p).coeff k = 0 :=
  coeff_aeval_topEsymm_eq_zero (isWeightedHomogeneous_esymmAlgEquiv_symm rfl hp) hk

/-- If $`p \in \operatorname{symmetricSubalgebra}(\sigma, R)` is homogeneous of degree {lean}`m` and
{lean}`Fintype.card σ` does not divide {lean}`m`, then {lean}`evalTopEsymm σ R p = 0`. -/
theorem evalTopEsymm_eq_zero_of_not_dvd {p : symmetricSubalgebra σ R} {m : ℕ}
    (hp : (p : MvPolynomial σ R).IsHomogeneous m) (hm : ¬ Fintype.card σ ∣ m) :
    evalTopEsymm σ R p = 0 := by
  ext k
  rw [Polynomial.coeff_zero]
  exact coeff_evalTopEsymm_eq_zero hp fun h ↦ hm ⟨k, by rw [mul_comm, h]⟩

/-- If $`p \in \operatorname{symmetricSubalgebra}(\sigma, R)` is homogeneous of degree
{lean}`k * Fintype.card σ`, then {lean}`evalTopEsymm σ R p` is a scalar multiple of $`X^k`. -/
theorem evalTopEsymm_eq_C_mul_X_pow {p : symmetricSubalgebra σ R} {k : ℕ}
    (hp : (p : MvPolynomial σ R).IsHomogeneous (k * Fintype.card σ)) :
    evalTopEsymm σ R p = Polynomial.C ((evalTopEsymm σ R p).coeff k) * Polynomial.X ^ k := by
  ext j
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · have hmul : j * Fintype.card σ ≠ k * Fintype.card σ := fun h ↦
      hjk (Nat.mul_right_cancel Fintype.card_pos h)
    simp [hjk, coeff_evalTopEsymm_eq_zero hp hmul]

end Nonempty

/-- *Newton's formula for {name}`evalTopEsymm` on power sums*: evaluating the power sum
$`p_m = \sum_i X_i^m` at the roots of $`Z^n - X` ($`n = \operatorname{card}(\sigma)`) yields
$`n \cdot X^{m / n}` if $`n \mid m` and $`0` otherwise. For $`m = 0` both sides are the constant
$`n`, and for an empty alphabet both are $`0`. -/
theorem evalTopEsymm_psum (m : ℕ) :
    evalTopEsymm σ R ⟨psum σ R m, psum_isSymmetric σ R m⟩ =
      if Fintype.card σ ∣ m then
        (Fintype.card σ : Polynomial R) * Polynomial.X ^ (m / Fintype.card σ)
      else 0 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · -- Over an empty alphabet `pₘ = 0` and `n = 0`, so both sides vanish.
    have hp : (⟨psum σ R m, psum_isSymmetric σ R m⟩ : symmetricSubalgebra σ R) = 0 :=
      Subtype.ext (by simp [psum])
    simp [hp]
  have hn : 0 < Fintype.card σ := Fintype.card_pos
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- `p₀ = n` is a constant, and `n ∣ 0`.
      have hp0 : (⟨psum σ R 0, psum_isSymmetric σ R 0⟩ : symmetricSubalgebra σ R) =
          (Fintype.card σ : symmetricSubalgebra σ R) := Subtype.ext (by simp [psum_zero])
      rw [hp0, map_natCast, ite_eq_left (dvd_zero _), Nat.zero_div, pow_zero, mul_one]
    -- Expand `pₘ` by Newton's identity and split into the cases `m < n`, `m = n` and `m > n`.
    rw [evalTopEsymm_psum_eq_sub_sum hm]
    rcases lt_trichotomy m (Fintype.card σ) with hlt | heq | hgt
    · -- Case `m < n`: both `eₘ` and every `e_{a₁}` (`0 < a₁ < m < n`) vanish under `evalTopEsymm`.
      rw [ite_eq_right hlt.ne, ite_eq_right (Nat.not_dvd_of_pos_of_lt hm hlt), mul_zero, zero_sub,
        neg_eq_zero]
      exact evalTopEsymm_sum_esymm_mul_psum_eq_zero hlt.le
    · -- Case `m = n`: every `e_{a₁}` (`0 < a₁ < n`) vanishes, leaving `(-1)^(n+1) n eₙ = n X`.
      subst heq
      rw [ite_eq_left rfl, ite_eq_left dvd_rfl, Nat.div_self hn, pow_one,
        evalTopEsymm_sum_esymm_mul_psum_eq_zero le_rfl, sub_zero, mul_mul_mul_comm, ← pow_add,
        Even.neg_one_pow ⟨Fintype.card σ, by omega⟩, one_mul]
    · -- Case `m > n`: `eₘ = 0` and only the `a = (n, m - n)` summand survives, reducing to
      -- `p_{m-n}` by strong induction.
      rw [ite_eq_right hgt.ne', mul_zero, zero_sub]
      have hmem : (Fintype.card σ, m - Fintype.card σ) ∈
          {a ∈ antidiagonal m | a.1 ∈ Set.Ioo 0 m} := by
        simpa [mem_filter, mem_antidiagonal, Set.mem_Ioo] using ⟨by omega, hn, hgt⟩
      rw [Finset.sum_eq_single (Fintype.card σ, m - Fintype.card σ)]
      · rw [map_mul, map_mul, map_pow, map_neg, map_one, evalTopEsymm_esymm_of_pos hn,
          ite_eq_left rfl, ih (m - Fintype.card σ) (by omega)]
        have hdvd : Fintype.card σ ∣ m - Fintype.card σ ↔ Fintype.card σ ∣ m :=
          Nat.dvd_sub_self_right.trans (or_iff_left hgt.not_ge)
        by_cases h₁ : Fintype.card σ ∣ m - Fintype.card σ
        · rw [ite_eq_left h₁, ite_eq_left (hdvd.mp h₁), Nat.div_eq_sub_div hn hgt.le, pow_succ,
            ← mul_assoc ((-1 : Polynomial R) ^ Fintype.card σ), ← pow_add,
            Odd.neg_one_pow ⟨Fintype.card σ - 1, by omega⟩]
          ring
        · simp [h₁, mt hdvd.mpr h₁]
      · intro a ha hne
        rw [mem_filter, mem_antidiagonal, Set.mem_Ioo] at ha
        exact evalTopEsymm_mul_esymm_mul_eq_zero ha.2.1 (fun h ↦ hne (Prod.ext h (by omega))) _ _
      · exact fun hnot ↦ absurd hmem hnot

end EvalTopEsymm

end symmetricSubalgebra

end MvPolynomial
