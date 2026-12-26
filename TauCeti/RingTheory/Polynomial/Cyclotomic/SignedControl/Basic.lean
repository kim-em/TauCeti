/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Separable
public import TauCeti.RingTheory.Polynomial.Cyclotomic.PrimePow
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Polynomial.Distinguished
import scripts.DocRoles

set_option doc.verso true

/-!
# The signed control polynomials

Fix a prime $`p` and $`n : \mathbb{N}`. The polynomial $`X^{p^n} - 1` is the product of the
cyclotomic polynomials $`\Phi_{p^k}` for $`k \le n`. Splitting these factors into two halves
according to the parity of a conductor exponent gives the two *signed control polynomials*

```
ω_n⁺ = ∏_{1 ≤ k ≤ n, k even} Φ_{p ^ k},        ω_n⁻ = (X - 1) · ∏_{1 ≤ k ≤ n, k odd} Φ_{p ^ k},
```

with $`\omega_n^+ \omega_n^- = X^{p^n} - 1`.

In plus/minus Iwasawa theory along a $`\mathbb{Z}_p`-extension with Galois group $`\Gamma` and
topological generator $`\gamma`, these are evaluated at $`\gamma` in the Iwasawa algebra
$`\Lambda = O[[\Gamma]]`. A finite character $`\chi` of $`\Gamma` of exact order $`p^k` sends
$`\gamma` to a primitive $`p^k`-th root of unity, and its conductor exponent is $`0` for $`k = 0`
and $`k + 1` for $`k \ge 1`. Hence $`\omega_n^+(\chi(\gamma)) = 0` exactly when $`\chi` factors
through $`\Gamma / \Gamma^{p^n}` and has odd conductor exponent, and $`\omega_n^-(\chi(\gamma)) = 0`
exactly when it factors through that quotient and has even conductor exponent, the trivial character
included ({forward}`Polynomial.isRoot_signedControlPlus_iff`,
{forward}`Polynomial.isRoot_signedControlMinus_iff`). The finite-level modules of the tower are
killed by $`\gamma^{p^n} - 1 = \omega_n^+(\gamma) \omega_n^-(\gamma)`, and the two factors separate
the characters of the two conductor parities.

Conventions in the literature differ in where the factor $`X - 1` of the trivial character goes.
Here it is placed by its conductor exponent $`0`, in $`\omega_n^-`, so that
$`\omega_n^+ \omega_n^- = X^{p^n} - 1` holds exactly.

The file records the characteristic API: the product formula, the recursion in $`n`, monicity and
degrees, compatibility with ring homomorphisms, the zero sets at $`p`-power roots of unity,
coprimality once $`p` is invertible, and that $`\omega_n^\pm(1 + X)` is distinguished at every ideal
containing $`p`, so that Weierstrass division by $`\omega_n^\pm(1 + T)` is available in $`O[[T]]`.

## Main definitions

* {forward}`Polynomial.signedControlPlus` applied to $`R`, $`p` and $`n`: $`\omega_n^+`, the product
  of $`\Phi_{p^k}` over even $`k` with $`1 \le k \le n`.
* {forward}`Polynomial.signedControlMinus` applied to $`R`, $`p` and $`n`: $`\omega_n^-`, the
  product of $`\Phi_{p^k}` over $`k = 0` and odd $`k \le n`.

## Main results

* {forward}`Polynomial.signedControlPlus_mul_signedControlMinus`:
  $`\omega_n^+ \omega_n^- = X^{p^n} - 1`.
* {forward}`Polynomial.signedControlMinus_eq_X_sub_one_mul`: the displayed form of $`\omega_n^-`.
* {forward}`Polynomial.isRoot_signedControlPlus_iff`,
  {forward}`Polynomial.isRoot_signedControlMinus_iff`: the zero sets at primitive $`p^k`-th roots of
  unity.
* {forward}`Polynomial.isCoprime_signedControlPlus_signedControlMinus`: when $`p` is a unit,
  $`\omega_n^+` and $`\omega_n^-` are coprime.
* {forward}`Polynomial.isCoprime_signedControlPlus_signedControlMinus_of_ne_one`: over a
  $`\mathbb{Q}`-algebra, coprimality also holds for composite bases and $`p = 0`.
* {forward}`Polynomial.natDegree_signedControlPlus_add_natDegree_signedControlMinus`: the degrees
  add up to $`p^n`.
* {forward}`Polynomial.signedControlPlus_dvd_signedControlPlus`,
  {forward}`Polynomial.signedControlMinus_dvd_signedControlMinus`: $`\omega_m^\pm \mid \omega_n^\pm`
  for $`m \le n`, and {forward}`Polynomial.signedControlPlus_dvd_X_pow_sub_one`,
  {forward}`Polynomial.signedControlMinus_dvd_X_pow_sub_one`: both divide $`X^{p^n} - 1`.
* {forward}`Polynomial.isDistinguishedAt_signedControlPlus_comp_X_add_one` and its minus
  counterpart.

## References

* A. Agboola and B. Howard, _Anticyclotomic Iwasawa theory of CM elliptic curves II_,
  Math. Res. Lett. 12 (2005), 611–621, §5, p.618, definitions and (5.1).
* R. Pollack, _On the $`p`-adic $`L`-function of a modular form at a supersingular prime_,
  Duke Math. J. 118 (2003), 523–558, for the analogous half products of $`(1 + X)^{p^n} - 1`.
-/

public section

noncomputable section

namespace Polynomial

open Finset

variable (R : Type*) [CommRing R] (p : ℕ)

/-- The *plus signed control polynomial*
$`\omega_n^+ = \prod_{1 \le k \le n,\ k \text{ even}} \Phi_{p^k}`. Its factors are those
$`\Phi_{p^k}`, $`k \le n`, whose roots, read as characters of exact order $`p^k`, have odd conductor
exponent $`k + 1`. -/
def signedControlPlus (n : ℕ) : R[X] :=
  ∏ k ∈ (range (n + 1)).filter (fun k ↦ k ≠ 0 ∧ Even k), cyclotomic (p ^ k) R

/-- The *minus signed control polynomial*
$`\omega_n^- = (X - 1) \cdot \prod_{1 \le k \le n,\ k \text{ odd}} \Phi_{p^k}`. Its factors are
those $`\Phi_{p^k}`, $`k \le n`, whose roots, read as characters of exact order $`p^k`, have even
conductor exponent: $`0` for $`k = 0` and $`k + 1` for odd $`k`. -/
def signedControlMinus (n : ℕ) : R[X] :=
  ∏ k ∈ (range (n + 1)).filter (fun k ↦ ¬(k ≠ 0 ∧ Even k)), cyclotomic (p ^ k) R

variable {R}

/-- $`\omega_n^+` is the product of $`\Phi_{p^k}` over the even $`k` with $`1 \le k \le n`. -/
theorem signedControlPlus_eq_prod (n : ℕ) :
    signedControlPlus R p n = ∏ k ∈ (Icc 1 n).filter Even, cyclotomic (p ^ k) R := by
  refine prod_congr (ext fun k ↦ ?_) fun _ _ ↦ rfl
  simp only [mem_filter, mem_range, mem_Icc, Nat.even_iff]
  omega

/-- *The displayed form of $`\omega_n^-`*: it is $`X - 1` times the product of $`\Phi_{p^k}` over
the odd $`k` with $`1 \le k \le n`. -/
theorem signedControlMinus_eq_X_sub_one_mul (n : ℕ) :
    signedControlMinus R p n = (X - 1) * ∏ k ∈ (Icc 1 n).filter Odd, cyclotomic (p ^ k) R := by
  have hs : (range (n + 1)).filter (fun k ↦ ¬(k ≠ 0 ∧ Even k)) =
      insert 0 ((Icc 1 n).filter Odd) := by
    ext k
    simp only [mem_filter, mem_range, mem_insert, mem_Icc, Nat.odd_iff, Nat.even_iff]
    omega
  rw [signedControlMinus, hs, prod_insert (by simp), pow_zero, cyclotomic_one]

/-- $`\omega_0^+ = 1`: no character of level $`0` has odd conductor exponent. -/
@[simp]
theorem signedControlPlus_zero : signedControlPlus R p 0 = 1 := by
  simp [signedControlPlus_eq_prod]

/-- $`\omega_0^- = X - 1`: the trivial character has conductor exponent $`0`. -/
@[simp]
theorem signedControlMinus_zero : signedControlMinus R p 0 = X - 1 := by
  simp [signedControlMinus_eq_X_sub_one_mul]

/-- The recursion for $`\omega_n^+`: passing from level {lean}`n` to $`n + 1` multiplies by
$`\Phi_{p^{n + 1}}` when $`n + 1` is even. -/
theorem signedControlPlus_succ (n : ℕ) :
    signedControlPlus R p (n + 1) =
      if Even (n + 1) then signedControlPlus R p n * cyclotomic (p ^ (n + 1)) R
      else signedControlPlus R p n := by
  rw [signedControlPlus, signedControlPlus, prod_filter, prod_filter, prod_range_succ]
  by_cases h : Even (n + 1) <;> simp [h]

/-- The recursion for $`\omega_n^-`: passing from level {lean}`n` to $`n + 1` multiplies by
$`\Phi_{p^{n + 1}}` when $`n + 1` is odd. -/
theorem signedControlMinus_succ (n : ℕ) :
    signedControlMinus R p (n + 1) =
      if Even (n + 1) then signedControlMinus R p n
      else signedControlMinus R p n * cyclotomic (p ^ (n + 1)) R := by
  rw [signedControlMinus, signedControlMinus, prod_filter, prod_filter, prod_range_succ]
  by_cases h : Even (n + 1) <;> simp [h]

/-- The signed control polynomials are monic. -/
theorem monic_signedControlPlus (n : ℕ) : (signedControlPlus R p n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ R

/-- The signed control polynomials are monic. -/
theorem monic_signedControlMinus (n : ℕ) : (signedControlMinus R p n).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ R

/-- The degree of $`\omega_n^+` is the sum of $`\varphi(p^k)` over the even $`k` with
$`1 \le k \le n`. -/
theorem natDegree_signedControlPlus [Nontrivial R] (n : ℕ) :
    (signedControlPlus R p n).natDegree = ∑ k ∈ (Icc 1 n).filter Even, (p ^ k).totient := by
  rw [signedControlPlus_eq_prod, natDegree_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ R]
  simp [natDegree_cyclotomic]

/-- The degree of $`\omega_n^-` is $`1` plus the sum of $`\varphi(p^k)` over the odd $`k` with
$`1 \le k \le n`. -/
theorem natDegree_signedControlMinus [Nontrivial R] (n : ℕ) :
    (signedControlMinus R p n).natDegree = 1 + ∑ k ∈ (Icc 1 n).filter Odd, (p ^ k).totient := by
  rw [signedControlMinus_eq_X_sub_one_mul, ← C_1,
    (monic_X_sub_C 1).natDegree_mul (monic_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ R),
    natDegree_X_sub_C, natDegree_prod_of_monic _ _ fun _ _ ↦ cyclotomic.monic _ R]
  simp [natDegree_cyclotomic]

/-- The plus signed control polynomials form a divisibility chain: $`\omega_m^+ \mid \omega_n^+` for
$`m \le n`. -/
theorem signedControlPlus_dvd_signedControlPlus {m n : ℕ} (h : m ≤ n) :
    signedControlPlus R p m ∣ signedControlPlus R p n :=
  prod_dvd_prod_of_subset _ _ _ <| filter_subset_filter _ <| range_subset_range.2 (by omega)

/-- The minus signed control polynomials form a divisibility chain: $`\omega_m^- \mid \omega_n^-`
for $`m \le n`. -/
theorem signedControlMinus_dvd_signedControlMinus {m n : ℕ} (h : m ≤ n) :
    signedControlMinus R p m ∣ signedControlMinus R p n :=
  prod_dvd_prod_of_subset _ _ _ <| filter_subset_filter _ <| range_subset_range.2 (by omega)

/-- The signed control polynomials are compatible with ring homomorphisms, in particular with
extension of the coefficients. -/
@[simp]
theorem map_signedControlPlus {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (signedControlPlus R p n).map f = signedControlPlus S p n := by
  simp [signedControlPlus, Polynomial.map_prod]

/-- The signed control polynomials are compatible with ring homomorphisms, in particular with
extension of the coefficients. -/
@[simp]
theorem map_signedControlMinus {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (signedControlMinus R p n).map f = signedControlMinus S p n := by
  simp [signedControlMinus, Polynomial.map_prod]

section Prime

variable [Fact p.Prime]

/-- *The product formula* $`\omega_n^+ \omega_n^- = X^{p^n} - 1`. -/
theorem signedControlPlus_mul_signedControlMinus (n : ℕ) :
    signedControlPlus R p n * signedControlMinus R p n = X ^ p ^ n - 1 := by
  rw [signedControlPlus, signedControlMinus, prod_filter_mul_prod_filter_not]
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, mul_comm, cyclotomic_prime_pow_mul_X_pow_sub_one]

/-- $`\omega_n^+` divides $`X^{p^n} - 1`. -/
theorem signedControlPlus_dvd_X_pow_sub_one (n : ℕ) :
    signedControlPlus R p n ∣ X ^ p ^ n - 1 :=
  Dvd.intro _ (signedControlPlus_mul_signedControlMinus p n)

/-- $`\omega_n^-` divides $`X^{p^n} - 1`. -/
theorem signedControlMinus_dvd_X_pow_sub_one (n : ℕ) :
    signedControlMinus R p n ∣ X ^ p ^ n - 1 :=
  Dvd.intro_left _ (signedControlPlus_mul_signedControlMinus p n)

/-- The degrees of $`\omega_n^+` and $`\omega_n^-` add up to $`p^n`. -/
theorem natDegree_signedControlPlus_add_natDegree_signedControlMinus [Nontrivial R] (n : ℕ) :
    (signedControlPlus R p n).natDegree + (signedControlMinus R p n).natDegree = p ^ n := by
  rw [← (monic_signedControlPlus p n).natDegree_mul (monic_signedControlMinus p n),
    signedControlPlus_mul_signedControlMinus, ← C_1, natDegree_X_pow_sub_C]

/-- When {lean}`p` is a unit, for instance over a field of characteristic other than {lean}`p`, the
signed control polynomials $`\omega_n^+` and $`\omega_n^-` are coprime: their product $`X^{p^n} - 1`
is separable. -/
theorem isCoprime_signedControlPlus_signedControlMinus (hpR : IsUnit (p : R)) (n : ℕ) :
    IsCoprime (signedControlPlus R p n) (signedControlMinus R p n) := by
  refine Separable.isCoprime ?_
  rw [signedControlPlus_mul_signedControlMinus, ← C_1, ← Units.val_one]
  exact separable_X_pow_sub_C_unit 1 (by simpa using hpR.pow n)

/-- $`\omega_n^+(1 + X)` is distinguished at every ideal containing {lean}`p`. -/
theorem isDistinguishedAt_signedControlPlus_comp_X_add_one {I : Ideal R} (hI : (p : R) ∈ I)
    (n : ℕ) : ((signedControlPlus R p n).comp (X + 1)).IsDistinguishedAt I := by
  rw [signedControlPlus, prod_comp]
  exact isDistinguishedAt_prod fun k _ ↦
    cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI k

/-- $`\omega_n^-(1 + X)` is distinguished at every ideal containing {lean}`p`. -/
theorem isDistinguishedAt_signedControlMinus_comp_X_add_one {I : Ideal R} (hI : (p : R) ∈ I)
    (n : ℕ) : ((signedControlMinus R p n).comp (X + 1)).IsDistinguishedAt I := by
  rw [signedControlMinus, prod_comp]
  exact isDistinguishedAt_prod fun k _ ↦
    cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p hI k

end Prime

/-- Over a $`\mathbb{Q}`-algebra the signed control polynomials are coprime for every base
$`p \ne 1`, including composite bases and $`p = 0`, since distinct cyclotomic polynomials are
coprime. -/
theorem isCoprime_signedControlPlus_signedControlMinus_of_ne_one [Algebra ℚ R]
    (hp : p ≠ 1) (n : ℕ) :
    IsCoprime (signedControlPlus R p n) (signedControlMinus R p n) := by
  rw [signedControlPlus_eq_prod, signedControlMinus_eq_X_sub_one_mul]
  rcases eq_or_ne p 0 with rfl | hp₀
  · refine IsCoprime.prod_left fun k hk ↦ ?_
    have hk : k ≠ 0 := by grind
    simp [zero_pow hk, isCoprime_one_left]
  have hinj : Function.Injective (p ^ · : ℕ → ℕ) := Nat.pow_right_injective (by omega)
  have hX : ∀ k ∈ Finset.Icc 1 n, IsCoprime (cyclotomic (p ^ k) R) (X - 1) := by
    intro k hk
    simpa using isCoprime_cyclotomic (R := R)
      (m := p ^ k) (n := p ^ 0) (hinj.ne (by grind))
  refine IsCoprime.prod_left fun k hk ↦ ?_
  rw [Finset.mem_filter] at hk
  refine (hX k hk.1).mul_right (IsCoprime.prod_right fun j hj ↦ ?_)
  rw [Finset.mem_filter] at hj
  exact isCoprime_cyclotomic (hinj.ne (by grind))

section Roots

variable [IsDomain R] [NeZero (p : R)] {ζ : R} {k : ℕ}

/-- *The zero set of $`\omega_n^+`*: a primitive $`p^k`-th root of unity is a root of $`\omega_n^+`
exactly when $`1 \le k \le n` and {lean}`k` is even, that is, when the characters of exact order
$`p^k` factor through level {lean}`n` and have odd conductor exponent $`k + 1`. -/
theorem isRoot_signedControlPlus_iff (hp : p ≠ 1) (hζ : IsPrimitiveRoot ζ (p ^ k)) (n : ℕ) :
    (signedControlPlus R p n).IsRoot ζ ↔ k ≠ 0 ∧ Even k ∧ k ≤ n := by
  rw [signedControlPlus, isRoot_prod_cyclotomic_pow_iff p hp hζ, mem_filter, mem_range,
    Nat.even_iff]
  omega

/-- *The zero set of $`\omega_n^-`*: a primitive $`p^k`-th root of unity is a root of $`\omega_n^-`
exactly when $`k \le n` and {lean}`k` is $`0` or odd, that is, when the characters of exact order
$`p^k` factor through level {lean}`n` and have even conductor exponent, $`0` for $`k = 0` and
$`k + 1` for odd {lean}`k`. -/
theorem isRoot_signedControlMinus_iff (hp : p ≠ 1) (hζ : IsPrimitiveRoot ζ (p ^ k)) (n : ℕ) :
    (signedControlMinus R p n).IsRoot ζ ↔ (k = 0 ∨ Odd k) ∧ k ≤ n := by
  rw [signedControlMinus, isRoot_prod_cyclotomic_pow_iff p hp hζ, mem_filter, mem_range,
    Nat.even_iff, Nat.odd_iff]
  omega

end Roots

end Polynomial
