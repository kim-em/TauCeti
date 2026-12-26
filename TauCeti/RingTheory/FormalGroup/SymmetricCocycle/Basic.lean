/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
-- Proof-only: coefficients of `(X + Y)ⁿ` and of differences.
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
-- Proof-only: substitution commutes with change of coefficients.
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.LinearCombination
-- Proof-only: Fermat's little theorem, for `d_(n+1) ∣ k^(n + 1) - k`.
import Mathlib.FieldTheory.Finite.Basic
-- Proof-only: Bézout's identity and faithfulness of scalars, for uniqueness of the multiple.
import TauCeti.Algebra.GCDMonoid.Finset
import TauCeti.Algebra.MvPolynomial.Coeff
-- Proof-only: the coefficients of `C_n` sum to `(2ⁿ - 2) / d_n`.
import TauCeti.Data.Nat.Choose.Basic
-- Proof-only: the coefficients of the four terms of the cocycle identity.
import TauCeti.Algebra.MvPolynomial.Fin.Three
-- Proof-only: rescaling the values of the homogeneous `C_n`, and computing them over `ℤ`.
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lazard symmetric 2-cocycles $`C_n(X, Y)`

A two-variable polynomial $`f(X, Y)` over a commutative ring $`R` is an _additive 2-cocycle_ if

  $`f(X, Y) + f(X + Y, Z) = f(X, Y + Z) + f(Y, Z)`.

Symmetric additive 2-cocycles are the first-order deformations of the additive formal group law
$`X + Y`: if $`F(X, Y) \equiv X + Y + f(X, Y)` modulo terms of degree $`> n` and $`f` is homogeneous
of degree $`n`, then commutativity and associativity of $`F` modulo terms of degree $`> n` say
exactly that $`f` is a symmetric additive 2-cocycle. This is why they govern the degree-by-degree
construction of formal group laws and Lazard's theorem that the Lazard ring is polynomial.

For $`n \ge 2` the basic example is $`(X + Y)^n - X^n - Y^n`. Its coefficients $`\binom{n}{i}`,
$`0 < i < n`, have greatest common divisor $`d_n`, which is the prime $`p` when $`n` is a power of
$`p` and $`1` otherwise ({name}`Choose.gcd_choose_eq_minFac_of_isPrimePow`,
{name}`Choose.gcd_choose_eq_one_of_not_isPrimePow`). Dividing by it gives the integral polynomial
$`C_n(X, Y)` with $`d_n \cdot C_n = (X + Y)^n - X^n - Y^n`, defined here over every commutative ring
by casting its natural-number coefficients $`\binom{n}{i} / d_n`. It is a homogeneous symmetric
additive 2-cocycle of degree $`n`, compatible with every change of coefficients, and its
coefficients generate the unit ideal of $`\mathbb{Z}`. Consequently $`r \cdot C_n = 0` forces
$`r = 0` in _every_ commutative ring $`R`, including rings with torsion: the multiple of $`C_n`
representing a cocycle is unique. The converse, existence, is the symmetric 2-cocycle lemma: every
homogeneous symmetric additive 2-cocycle of degree $`n` is a multiple of $`C_n`
({name (scope := "TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Classification")}`TauCeti.exists_eq_smul_lazardCocycle`,
in {module -checked}`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Classification`).

## Main definitions

* {forward}`MvPolynomial.IsAddCocycle₂`: $`f(X, Y) + f(X + Y, Z) = f(X, Y + Z) + f(Y, Z)`.
* {forward_lean}`TauCeti.lazardGcd n`: the greatest common divisor $`d_n` of the $`\binom{n}{i}`,
  $`0 < i < n`.
* {forward}`TauCeti.lazardCocycle` applied to $`n` and $`R`: the polynomial $`C_n(X, Y)` over $`R`.

## Main results

* {forward}`MvPolynomial.IsAddCocycle₂.coeff_eq`: the cocycle identity at the coefficient of
  $`X^iY^jZ^k`,
  $`[k = 0]\, c_{i,j} + \binom{i+j}{i} c_{i+j,k} = \binom{j+k}{j} c_{i,j+k} + [i = 0]\, c_{j,k}`
  where $`c_{a,b}` is the coefficient of $`X^aY^b` in $`f`.
* {forward}`MvPolynomial.IsAddCocycle₂.coeff_single_one_eq_zero`: the coefficient of $`Y^n` in an
  additive 2-cocycle vanishes for $`n \ne 0`.
* {forward}`TauCeti.lazardGcd_eq_minFac_of_isPrimePow`,
  {forward}`TauCeti.lazardGcd_eq_one_of_not_isPrimePow`: $`d_n` is $`p` for $`n = p^k`, and $`1` for
  $`n \ge 2` not a prime power.
* {forward}`TauCeti.prime_dvd_lazardGcd_iff`: for $`n \ne 0` and a prime $`p`, $`p \mid d_n` exactly
  when $`n` is a power of $`p`. In particular $`d_n` is odd unless $`n` is a power of two.
* {forward}`TauCeti.isUnit_lazardGcd`: if $`p = 0` in $`A` and $`n \ne 0` is not a power of $`p`,
  then $`d_n` is a unit in $`A`.
* {forward}`Nat.Prime.exists_not_dvd_choose`: if $`n \ne 0` is not a power of the prime $`p`, then
  $`p` does not divide some $`\binom{n}{i}` with $`0 < i < n`.
* {forward}`Nat.Prime.exists_not_sq_dvd_choose`: if $`n \ge 2`, then $`p^2` does not divide some
  $`\binom{n}{i}` with $`0 < i < n`.
* {forward}`TauCeti.lazardGcd_dvd_pow_succ_sub`: $`d_{n+1}` divides $`k^{n + 1} - k`.
* {forward}`TauCeti.gcd_choose_div_lazardGcd_eq_one`: for $`n \ge 2`, the coefficients
  $`\binom{n}{i} / d_n` have greatest common divisor $`1`.
* {forward}`TauCeti.coeff_lazardCocycle`: the coefficient of $`X^iY^j` in $`C_n` is
  $`\binom{n}{i} / d_n` when $`i + j = n` and $`i, j \ne 0`, and $`0` otherwise.
* {forward}`TauCeti.lazardGcd_nsmul_lazardCocycle`: $`d_n \cdot C_n = (X + Y)^n - X^n - Y^n` for
  $`n \ne 0`.
* {forward}`TauCeti.aeval_diag_lazardCocycle`: the diagonal $`C_n(a, a)` is
  $`((2^n - 2) / d_n) \cdot a^n`.
* {forward}`TauCeti.sum_aeval_natCast_mul_lazardCocycle`: if $`p = 0`, then
  $`\sum_{j < p} C_n(j t, t) = -t^n` for $`n = p^k`, $`k \ge 1`.
* {forward}`TauCeti.map_lazardCocycle`: $`C_n` is compatible with ring homomorphisms.
* {forward}`TauCeti.isHomogeneous_lazardCocycle`, {forward}`TauCeti.isSymmetric_lazardCocycle`,
  {forward}`TauCeti.isAddCocycle₂_lazardCocycle`: $`C_n` is a homogeneous symmetric additive
  2-cocycle of degree $`n`.
* {forward}`TauCeti.smul_lazardCocycle_injective`,
  {forward}`TauCeti.smul_lazardCocycle_eq_zero_iff`: for $`n \ge 2`, $`r \mapsto r \cdot C_n` is
  injective, so $`r \cdot C_n = 0 \leftrightarrow r = 0`.

## References

* M. Lazard, _Sur les groupes de Lie formels à un paramètre_, Bull. Soc. Math. France 83 (1955).
* D. C. Ravenel, _Complex Cobordism and Stable Homotopy Groups of Spheres_, Appendix A2.1
  (the symmetric 2-cocycle lemma).
-/

public section

open Finset

namespace MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

section IsAddCocycle₂

/-- A two-variable polynomial $`f(X, Y)` is an _additive 2-cocycle_ if
$`f(X, Y) + f(X + Y, Z) = f(X, Y + Z) + f(Y, Z)` in $`R[X, Y, Z]`. -/
def IsAddCocycle₂ (f : MvPolynomial (Fin 2) R) : Prop :=
  (aeval ![X 0, X 1] f + aeval ![X 0 + X 1, X 2] f : MvPolynomial (Fin 3) R) =
    aeval ![X 0, X 1 + X 2] f + aeval ![X 1, X 2] f

/-- Unfolding {name}`MvPolynomial.IsAddCocycle₂`. -/
theorem isAddCocycle₂_iff {f : MvPolynomial (Fin 2) R} :
    f.IsAddCocycle₂ ↔
      (aeval ![X 0, X 1] f + aeval ![X 0 + X 1, X 2] f : MvPolynomial (Fin 3) R) =
        aeval ![X 0, X 1 + X 2] f + aeval ![X 1, X 2] f :=
  Iff.rfl

namespace IsAddCocycle₂

variable {f g : MvPolynomial (Fin 2) R}

/-- The zero polynomial is an additive 2-cocycle. -/
@[simp]
theorem zero : (0 : MvPolynomial (Fin 2) R).IsAddCocycle₂ := by
  simp [isAddCocycle₂_iff]

/-- Additive 2-cocycles are closed under addition. -/
theorem add (hf : f.IsAddCocycle₂) (hg : g.IsAddCocycle₂) : (f + g).IsAddCocycle₂ := by
  rw [isAddCocycle₂_iff] at *
  simp only [map_add]
  linear_combination hf + hg

/-- Additive 2-cocycles are closed under scalar multiplication. -/
theorem smul (r : R) (hf : f.IsAddCocycle₂) : (r • f).IsAddCocycle₂ := by
  rw [isAddCocycle₂_iff] at *
  simp only [map_smul, ← smul_add, hf]

/-- Additive 2-cocycles are preserved by a change of coefficients. -/
theorem map (hf : f.IsAddCocycle₂) (φ : R →+* S) : (MvPolynomial.map φ f).IsAddCocycle₂ := by
  -- `map φ (aeval g f) = aeval (map φ ∘ g) (map φ f)`, by `map_aeval_eq_aeval_map_map`.
  have hmap (a b : MvPolynomial (Fin 3) R) :
      MvPolynomial.map φ (aeval ![a, b] f) =
        aeval ![MvPolynomial.map φ a, MvPolynomial.map φ b] (MvPolynomial.map φ f) := by
    rw [map_aeval_eq_aeval_map_map]
    congr 2
    funext i
    fin_cases i <;> simp
  have h := congrArg (MvPolynomial.map φ) hf
  rw [isAddCocycle₂_iff]
  simpa only [map_add, hmap, map_X] using h

/-- The cocycle identity at the coefficient of $`X^iY^jZ^k`. -/
theorem coeff_eq (hf : f.IsAddCocycle₂) (i j k : ℕ) :
    (if k = 0 then f.coeff (Finsupp.single 0 i + Finsupp.single 1 j) else 0) +
        (i + j).choose i * f.coeff (Finsupp.single 0 (i + j) + Finsupp.single 1 k) =
      (j + k).choose j * f.coeff (Finsupp.single 0 i + Finsupp.single 1 (j + k)) +
        if i = 0 then f.coeff (Finsupp.single 0 j + Finsupp.single 1 k) else 0 := by
  have h := congrArg (fun p : MvPolynomial (Fin 3) R =>
    p.coeff (Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 k)) (isAddCocycle₂_iff.1 hf)
  simpa [coeff_aeval_X_add_X_X, coeff_aeval_X_X_add_X, coeff_aeval_X_zero_X_one,
    coeff_aeval_X_one_X_two, Finsupp.single_apply] using h

/-- The coefficient of $`Y^n` in an additive 2-cocycle vanishes for $`n \ne 0`. -/
theorem coeff_single_one_eq_zero (hf : f.IsAddCocycle₂) {n : ℕ} (hn : n ≠ 0) :
    f.coeff (Finsupp.single 1 n) = 0 := by
  simpa [hn] using hf.coeff_eq 0 0 n

end IsAddCocycle₂

end IsAddCocycle₂

end MvPolynomial

namespace TauCeti

open MvPolynomial

variable {R S : Type*} [CommRing R] [CommRing S]

section lazardGcd

/-- The greatest common divisor $`d_n` of the binomial coefficients $`\binom{n}{i}`, $`0 < i < n`.
For $`n \ge 2` it is the prime $`p` if {lean}`n` is a power of $`p`, and $`1` otherwise
({forward}`lazardGcd_eq_minFac_of_isPrimePow`, {forward}`lazardGcd_eq_one_of_not_isPrimePow`); for
$`n < 2` the range is empty and $`d_n = 0` ({forward}`lazardGcd_eq_zero_of_lt_two`). -/
def lazardGcd (n : ℕ) : ℕ :=
  (Icc 1 (n - 1)).gcd n.choose

/-- If $`n = p^k` with $`k \ge 1`, then $`d_n = p`. -/
theorem lazardGcd_eq_minFac_of_isPrimePow {n : ℕ} (h : IsPrimePow n) : lazardGcd n = n.minFac :=
  Choose.gcd_choose_eq_minFac_of_isPrimePow h

/-- If $`n \ge 2` is not a prime power, then $`d_n = 1`. -/
theorem lazardGcd_eq_one_of_not_isPrimePow {n : ℕ} (hn : 1 < n) (h : ¬IsPrimePow n) :
    lazardGcd n = 1 :=
  Choose.gcd_choose_eq_one_of_not_isPrimePow hn h

/-- $`d_0 = d_1 = 0`: the range $`0 < i < n` is empty. -/
theorem lazardGcd_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : lazardGcd n = 0 := by
  rw [lazardGcd, Finset.Icc_eq_empty (by omega), Finset.gcd_empty]

/-- For a prime {lean}`p` and $`k \ne 0`, $`d_{p^k} = p`. -/
theorem lazardGcd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) : lazardGcd (p ^ k) = p := by
  rw [lazardGcd_eq_minFac_of_isPrimePow (hp.isPrimePow.pow hk), hp.pow_minFac hk]

/-- For $`n \ne 0` and a prime {lean}`p`, {lean}`p` divides $`d_n` exactly when {lean}`n` is a power
of {lean}`p`. -/
theorem prime_dvd_lazardGcd_iff {n p : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ lazardGcd n ↔ ∃ k, n = p ^ k := by
  -- For `n = 1`, both sides hold: `d_1 = 0` and `1 = p⁰`.
  rcases eq_or_ne n 1 with rfl | hn1
  · exact iff_of_true (by simp [lazardGcd_eq_zero_of_lt_two]) ⟨0, (pow_zero p).symm⟩
  refine ⟨fun h => ?_, ?_⟩
  · by_cases hpp : IsPrimePow n
    · obtain ⟨q, k, hq, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpp
      rw [lazardGcd_prime_pow hq hk.ne', Nat.prime_dvd_prime_iff_eq hp hq] at h
      exact ⟨k, h ▸ rfl⟩
    · rw [lazardGcd_eq_one_of_not_isPrimePow (by omega) hpp, Nat.dvd_one] at h
      exact absurd h hp.one_lt.ne'
  · rintro ⟨k, rfl⟩
    rw [lazardGcd_prime_pow hp]
    rintro rfl
    simp at hn1

/-- If {lean}`p` is a prime with $`p = 0` in {lean}`A` and $`n \ne 0` is not a power of {lean}`p`,
then $`d_n` is a unit in {lean}`A`: it is prime to {lean}`p` ({name}`prime_dvd_lazardGcd_iff`). -/
theorem isUnit_lazardGcd {A : Type*} [CommSemiring A] {n p : ℕ} (hp : p.Prime)
    (hpA : (p : A) = 0) (hn : n ≠ 0) (h : ¬∃ k, n = p ^ k) : IsUnit (lazardGcd n : A) := by
  have hcop : (lazardGcd n).Coprime p := Nat.Coprime.symm <|
    (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hdvd ↦ h ((prime_dvd_lazardGcd_iff hp hn).mp hdvd)
  -- `d_n m = 1 + p q` for some `m` and `q`
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.one_lt
  refine .of_mul_eq_one (m : A) ?_
  rw [← Nat.cast_mul, ← Nat.div_add_mod (lazardGcd n * m) p, hm]
  simp [hpA]

/-- $`d \mid d_n` if and only if {lean}`d` divides every $`\binom{n}{i}`, $`0 < i < n`. -/
theorem dvd_lazardGcd_iff {n d : ℕ} :
    d ∣ lazardGcd n ↔ ∀ i, 0 < i → i < n → d ∣ n.choose i := by
  rw [lazardGcd, Finset.dvd_gcd_iff]
  refine ⟨fun h i hi hin => h i (mem_Icc.2 ⟨hi, by omega⟩), fun h i hi => ?_⟩
  rw [mem_Icc] at hi
  exact h i (by omega) (by omega)

/-- If $`n \ne 0` is not a power of the prime {lean}`p`, some binomial coefficient $`\binom{n}{i}`
with $`0 < i < n` is not divisible by {lean}`p`. This is the converse of
{name}`Nat.Prime.dvd_choose_pow`. -/
theorem _root_.Nat.Prime.exists_not_dvd_choose {p n : ℕ} (hp : p.Prime) (hn0 : n ≠ 0)
    (hn : ∀ k, n ≠ p ^ k) : ∃ i, 0 < i ∧ i < n ∧ ¬p ∣ n.choose i := by
  by_contra! H
  obtain ⟨k, hk⟩ := (prime_dvd_lazardGcd_iff hp hn0).1 (dvd_lazardGcd_iff.2 H)
  exact hn k hk

/-- For $`n \ge 2` and a prime {lean}`p`, some binomial coefficient $`\binom{n}{i}` with
$`0 < i < n` is not divisible by $`p^2`: their greatest common divisor $`d_n` is $`1` or a prime. -/
theorem _root_.Nat.Prime.exists_not_sq_dvd_choose {p n : ℕ} (hp : p.Prime) (hn : 2 ≤ n) :
    ∃ i, 0 < i ∧ i < n ∧ ¬p ^ 2 ∣ n.choose i := by
  by_contra! H
  have h := dvd_lazardGcd_iff.2 H
  have hp1 : p ^ 2 ≠ 1 := by simp [hp.ne_one]
  by_cases hpp : IsPrimePow n
  · rw [lazardGcd_eq_minFac_of_isPrimePow hpp] at h
    have hq := Nat.minFac_prime (by omega : n ≠ 1)
    rcases hq.eq_one_or_self_of_dvd _ h with h1 | h1
    · exact hp1 h1
    · exact Nat.Prime.not_prime_pow' (by decide) (h1 ▸ hq)
  · rw [lazardGcd_eq_one_of_not_isPrimePow (by omega) hpp, Nat.dvd_one] at h
    exact hp1 h

/-- $`d_n` divides {lean}`n.choose i` for $`0 < i < n`. -/
theorem lazardGcd_dvd_choose {n i : ℕ} (hi : 0 < i) (hin : i < n) : lazardGcd n ∣ n.choose i :=
  gcd_dvd (mem_Icc.2 ⟨hi, by omega⟩)

/-- $`d_n \cdot \left(\binom{n}{i} / d_n\right) = \binom{n}{i}` for $`0 < i < n`. -/
theorem lazardGcd_mul_choose_div_lazardGcd {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    lazardGcd n * (n.choose i / lazardGcd n) = n.choose i :=
  Nat.mul_div_cancel' (lazardGcd_dvd_choose hi hin)

/-- $`d_n \ne 0` for $`n \ge 2`. -/
theorem lazardGcd_ne_zero {n : ℕ} (hn : 2 ≤ n) : lazardGcd n ≠ 0 :=
  Finset.gcd_ne_zero_iff.2 ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩, by simp; omega⟩

/-- $`d_{n+1} \ne 0` for $`n \ne 0`. -/
theorem lazardGcd_succ_ne_zero {n : ℕ} (hn : n ≠ 0) : lazardGcd (n + 1) ≠ 0 :=
  lazardGcd_ne_zero (by omega)

/-- $`d_n` divides {lean}`n` for $`n \ne 1`. -/
theorem lazardGcd_dvd_self {n : ℕ} (hn : n ≠ 1) : lazardGcd n ∣ n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 0 := by omega
    exact dvd_zero _
  · simpa using lazardGcd_dvd_choose one_pos h

/-- $`d_{n+1}` divides $`k^{n + 1} - k` for every {lean}`k`: if $`n + 1 = p^j` then $`d_{n+1} = p`
and this is Fermat's little theorem, and otherwise $`d_{n+1} = 1`. -/
theorem lazardGcd_dvd_pow_succ_sub (k : ℕ) (n : ℕ+) :
    (lazardGcd ((n : ℕ) + 1) : ℤ) ∣ (k : ℤ) ^ ((n : ℕ) + 1) - k := by
  by_cases h : IsPrimePow ((n : ℕ) + 1)
  · obtain ⟨p, j, hp, hj, hpj⟩ := (isPrimePow_nat_iff _).1 h
    have := Fact.mk hp
    rw [← hpj, lazardGcd_prime_pow hp hj.ne', ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.pow_card_pow, sub_self]
  · rw [lazardGcd_eq_one_of_not_isPrimePow (by simp) h, Nat.cast_one]
    exact one_dvd _

/-- For $`n \ge 2`, the numbers $`\binom{n}{i} / d_n`, $`0 < i < n`, have greatest common divisor
$`1`.
-/
theorem gcd_choose_div_lazardGcd_eq_one {n : ℕ} (hn : 2 ≤ n) :
    (Icc 1 (n - 1)).gcd (fun i => n.choose i / lazardGcd n) = 1 :=
  Finset.gcd_div_eq_one (i := 1) (mem_Icc.2 ⟨le_rfl, by omega⟩) (by simp; omega)

end lazardGcd

section lazardCocycle

/-- The monomial $`X^iY^j` has exponent {lean}`d` exactly when {lean}`d 0 = i` and {lean}`d 1 = j`.
-/
private theorem single_add_single_eq_iff {i j : ℕ} {d : Fin 2 →₀ ℕ} :
    Finsupp.single 0 i + Finsupp.single 1 j = d ↔ d 0 = i ∧ d 1 = j := by
  simp [Finsupp.ext_iff, Fin.forall_fin_two, eq_comm]

/-- The *Lazard 2-cocycle* $`C_n(X, Y)`, whose coefficient of $`X^iY^{n-i}` is $`\binom{n}{i} / d_n`
for $`0 < i < n`, where $`d_n = \operatorname{lazardGcd}(n)`; thus
$`d_n \cdot C_n = (X + Y)^n - X^n - Y^n` for $`n \ne 0` ({forward}`lazardGcd_nsmul_lazardCocycle`).
Its coefficients are natural numbers, cast into {lean}`R`. For $`n < 2` it is $`0`. -/
noncomputable def lazardCocycle (n : ℕ) (R : Type*) [CommRing R] : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Icc 1 (n - 1), monomial (Finsupp.single 0 i + Finsupp.single 1 (n - i))
    ((n.choose i / lazardGcd n : ℕ) : R)

/-- The coefficient of $`X^iY^j` in $`C_n` is $`\binom{n}{i} / d_n` if $`i + j = n` and
$`i, j \ne 0`, and $`0` otherwise. -/
theorem coeff_lazardCocycle (n : ℕ) (d : Fin 2 →₀ ℕ) :
    (lazardCocycle n R).coeff d =
      if d 0 + d 1 = n ∧ d 0 ≠ 0 ∧ d 1 ≠ 0 then ((n.choose (d 0) / lazardGcd n : ℕ) : R)
      else 0 := by
  classical
  rw [lazardCocycle, coeff_sum]
  simp only [coeff_monomial, @eq_comm _ d, single_add_single_eq_iff]
  split_ifs with h
  · rw [Finset.sum_eq_single (d 0)]
    · rw [ite_eq_left ⟨rfl, by omega⟩]
    · intro i _ hi
      rw [ite_eq_right (by omega)]
    · intro hd
      exact absurd (mem_Icc.2 ⟨by omega, by omega⟩) hd
  · refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
    rw [mem_Icc] at hi
    omega

/-- The coefficient of $`X^iY^{n-i}` in $`C_n`, for $`0 < i < n`, is $`\binom{n}{i} / d_n`. -/
theorem coeff_single_add_single_lazardCocycle {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    (lazardCocycle n R).coeff (Finsupp.single 0 i + Finsupp.single 1 (n - i)) =
      ((n.choose i / lazardGcd n : ℕ) : R) := by
  rw [coeff_lazardCocycle]
  simp only [add_apply, Finsupp.single_apply]
  rw [ite_eq_left ⟨by simp; omega, by simp; omega, by simp; omega⟩]
  simp

/-- $`C_n` is compatible with every change of coefficients. -/
@[simp]
theorem map_lazardCocycle (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map φ (lazardCocycle n R) = lazardCocycle n S := by
  simp [lazardCocycle, map_monomial]

/-- $`C_0 = C_1 = 0`. -/
theorem lazardCocycle_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) : lazardCocycle n R = 0 := by
  rw [lazardCocycle, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- For $`n \ne 0`, $`d_n \cdot C_n = (X + Y)^n - X^n - Y^n`, where
$`d_n = \operatorname{lazardGcd}(n)` is the greatest common divisor of the $`\binom{n}{i}`,
$`0 < i < n`. -/
theorem lazardGcd_nsmul_lazardCocycle {n : ℕ} (hn : n ≠ 0) :
    lazardGcd n • lazardCocycle n R = (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n := by
  classical
  ext d
  have h0 : d = Finsupp.single 0 n ↔ d 0 = n ∧ d 1 = 0 :=
    eq_comm.trans (by simpa using single_add_single_eq_iff (i := n) (j := 0) (d := d))
  have h1 : d = Finsupp.single 1 n ↔ d 0 = 0 ∧ d 1 = n :=
    eq_comm.trans (by simpa using single_add_single_eq_iff (i := 0) (j := n) (d := d))
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_lazardCocycle, AddMonoidAlgebra.coeff_sub_apply,
    AddMonoidAlgebra.coeff_sub_apply, coeff_add_pow, coeff_X_pow, coeff_X_pow]
  simp only [h0, h1, mem_antidiagonal]
  by_cases h : d 0 + d 1 = n ∧ d 0 ≠ 0 ∧ d 1 ≠ 0
  · -- At `XⁱYʲ` with `i + j = n` and `i, j ≠ 0`, both sides are `n.choose i`, as `d_n` divides it.
    obtain ⟨hd, ha, hb⟩ := h
    have hcast : ((lazardGcd n : ℕ) : R) * ((n.choose (d 0) / lazardGcd n : ℕ) : R) =
        n.choose (d 0) := by
      rw [← Nat.cast_mul, lazardGcd_mul_choose_div_lazardGcd (by omega) (by omega)]
    simp [hd, ha, hb, nsmul_eq_mul, hcast]
  · -- At `Xⁿ` and `Yⁿ` the binomial coefficient `1` cancels; all other coefficients vanish.
    rw [ite_eq_right h, smul_zero]
    obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ | hd :
        (d 0 = 0 ∧ d 1 = n) ∨ (d 0 = n ∧ d 1 = 0) ∨ d 0 + d 1 ≠ n := by omega
    · simp [ha, hb, Ne.symm hn]
    · simp [ha, hb, hn]
    · simp [hd, show ¬(d 0 = n ∧ d 1 = 0) by omega, show ¬(d 0 = 0 ∧ d 1 = n) by omega]

/-- $`d_n \cdot C_n(a, b) = (a + b)^n - a^n - b^n` for elements $`a, b` of any commutative
{lean}`R`-algebra. -/
theorem lazardGcd_nsmul_aeval_lazardCocycle {A : Type*} [CommRing A] [Algebra R A] {n : ℕ}
    (hn : n ≠ 0) (a b : A) :
    lazardGcd n • aeval ![a, b] (lazardCocycle n R) = (a + b) ^ n - a ^ n - b ^ n := by
  rw [← map_nsmul, lazardGcd_nsmul_lazardCocycle hn]
  simp

/-- The diagonal $`C_n(a, a)` of the Lazard cocycle, for an element {lean}`a` of any commutative
{lean}`R`-algebra, is $`((2^n - 2) / d_n) \cdot a^n`: the coefficients $`\binom{n}{i}`,
$`0 < i < n`, of $`(X + Y)^n - X^n - Y^n` sum to $`2^n - 2`. For $`n < 2` both sides vanish. -/
@[simp]
theorem aeval_diag_lazardCocycle {A : Type*} [CommRing A] [Algebra R A] (n : ℕ) (a : A) :
    aeval ![a, a] (lazardCocycle n R) = ((2 ^ n - 2) / lazardGcd n) • a ^ n := by
  -- The coefficient is the sum of the coefficients `n.choose i / d_n` of `C_n`.
  have hsum : (2 ^ n - 2) / lazardGcd n = ∑ i ∈ Icc 1 (n - 1), n.choose i / lazardGcd n := by
    rw [← Nat.sum_Icc_choose_eq_two_pow_sub_two]
    refine Nat.sum_div fun i hi => ?_
    rw [mem_Icc] at hi
    exact lazardGcd_dvd_choose (by omega) (by omega)
  rw [hsum, Finset.sum_smul, lazardCocycle, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  simp [aeval_monomial, Finsupp.prod_add_index', ← pow_add, Nat.add_sub_cancel' (by omega : i ≤ n)]

/-- $`C_n` is homogeneous of degree {lean}`n`. -/
theorem isHomogeneous_lazardCocycle (n : ℕ) : (lazardCocycle n R).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ fun i hi => isHomogeneous_monomial _ <| by
    rw [mem_Icc] at hi
    simp only [map_add, Finsupp.degree_single]
    omega

/-- *The values $`C_n(j t, t)`, $`j < p`, sum to $`-t^n` in characteristic {lean}`p`* for
$`n = p^k`, $`k \ge 1`. Over the integers $`p C_n(j, 1) = (j + 1)^n - j^n - 1`, which telescopes to
$`p \sum_{j < p} C_n(j, 1) = p^n - p`, and $`p^{n-1} - 1 = -1` when $`p = 0`. This is the
degree-$`n` part of the {lean}`p`-series $`[p](X)` of a formal group law
$`X + Y + c C_n(X, Y) + \cdots`. -/
theorem sum_aeval_natCast_mul_lazardCocycle {p : ℕ} (hp : p.Prime) {A : Type*} [CommRing A]
    [Algebra R A] (hpA : (p : A) = 0) {k : ℕ} (hk : k ≠ 0) (t : A) :
    ∑ j ∈ range p, aeval ![(j : A) * t, t] (lazardCocycle (p ^ k) R) = -t ^ p ^ k := by
  set n := p ^ k with hn
  have hn0 : n ≠ 0 := pow_ne_zero k hp.ne_zero
  have hn₁ : 1 ≤ n - 1 := by
    have := Nat.one_lt_pow hk hp.one_lt
    omega
  -- `C_n(j t, t) = C_n(j, 1) tⁿ` by homogeneity, with `C_n(j, 1)` computed over the integers
  set m : ℕ → ℤ := fun j ↦ aeval ![(j : ℤ), 1] (lazardCocycle n ℤ)
  have hm (j : ℕ) : aeval ![(j : A) * t, t] (lazardCocycle n R) = (m j : A) * t ^ n := by
    have hx : ![(j : A) * t, t] = t • ![(j : A), 1] := by
      ext i
      fin_cases i <;> simp [mul_comm]
    have hy : ![(j : A), 1] = algebraMap ℤ A ∘ ![(j : ℤ), 1] := by
      ext i
      fin_cases i <;> simp
    rw [hx, (isHomogeneous_lazardCocycle (R := R) n).aeval_smul_of_algebra,
      ← map_lazardCocycle (Int.castRingHom R), ← algebraMap_int_eq, aeval_map_algebraMap, hy,
      aeval_algebraMap_apply, smul_eq_mul, mul_comm, eq_intCast]
  -- `p ∑_{j < p} C_n(j, 1) = pⁿ - p`
  have hsum : (p : ℤ) * ∑ j ∈ range p, m j = p * ((p : ℤ) ^ (n - 1) - 1) := by
    have hpm (j : ℕ) : (p : ℤ) * m j = ((j + 1 : ℕ) : ℤ) ^ n - (j : ℤ) ^ n - 1 := by
      have := lazardGcd_nsmul_aeval_lazardCocycle (R := ℤ) (A := ℤ) hn0 (j : ℤ) 1
      rw [hn, lazardGcd_prime_pow hp hk, nsmul_eq_mul, ← hn] at this
      push_cast
      simpa [m] using this
    have hpn : (p : ℤ) * ((p : ℤ) ^ (n - 1) - 1) = (p : ℤ) ^ n - p := by
      rw [mul_sub, ← pow_succ', Nat.sub_add_cancel (by omega), mul_one]
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ ↦ hpm j, Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j ↦ (j : ℤ) ^ n), hpn]
    simp [zero_pow hn0]
  have hsum' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) hsum
  rw [Finset.sum_congr rfl fun j _ ↦ hm j, ← Finset.sum_mul, ← Int.cast_sum, hsum']
  push_cast
  rw [hpA, zero_pow (by omega)]
  ring

-- Over `ℤ`, multiplication by `d_n ≠ 0` is injective, so identities for `C_n` follow from the
-- corresponding identities for `(X + Y)ⁿ - Xⁿ - Yⁿ`; they then hold over every ring by base change.
private theorem isSymmetric_lazardCocycle_int (n : ℕ) : (lazardCocycle n ℤ).IsSymmetric := by
  obtain hn | hn := lt_or_ge n 2
  · rw [lazardCocycle_eq_zero_of_lt_two hn]
    exact IsSymmetric.zero
  intro e
  apply smul_right_injective _ (lazardGcd_ne_zero hn)
  dsimp only
  rw [← map_nsmul, lazardGcd_nsmul_lazardCocycle (by omega)]
  have hP : (X 0 + X 1) ^ n - X 0 ^ n - X 1 ^ n =
      ((∑ i, X i) ^ n - ∑ i, X i ^ n : MvPolynomial (Fin 2) ℤ) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [hP]
  simp only [map_sub, map_pow, map_sum, rename_X]
  rw [Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℤ)),
    Equiv.sum_comp e (fun i => (X i : MvPolynomial (Fin 2) ℤ) ^ n)]

private theorem isAddCocycle₂_lazardCocycle_int (n : ℕ) : (lazardCocycle n ℤ).IsAddCocycle₂ := by
  obtain hn | hn := lt_or_ge n 2
  · rw [lazardCocycle_eq_zero_of_lt_two hn]
    exact IsAddCocycle₂.zero
  rw [isAddCocycle₂_iff]
  apply smul_right_injective _ (lazardGcd_ne_zero hn)
  dsimp only
  simp only [smul_add, lazardGcd_nsmul_aeval_lazardCocycle (by omega : n ≠ 0)]
  ring

/-- $`C_n(X, Y) = C_n(Y, X)`. -/
theorem isSymmetric_lazardCocycle (n : ℕ) : (lazardCocycle n R).IsSymmetric := by
  rw [← map_lazardCocycle (Int.castRingHom R)]
  exact (isSymmetric_lazardCocycle_int n).map _

/-- $`C_n` is an additive 2-cocycle. -/
theorem isAddCocycle₂_lazardCocycle (n : ℕ) : (lazardCocycle n R).IsAddCocycle₂ := by
  rw [← map_lazardCocycle (Int.castRingHom R)]
  exact (isAddCocycle₂_lazardCocycle_int n).map _

/-- For $`n \ge 2`, $`r \mapsto r \cdot C_n` is injective in every commutative ring {lean}`R`,
including rings with torsion: an integer combination of the coefficients of $`C_n` is $`1`. -/
theorem smul_lazardCocycle_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective fun r : R => r • lazardCocycle n R := by
  obtain ⟨c, hc⟩ :=
    Finset.gcd_eq_one_iff_exists_sum_natCast_mul_eq_one.1 (gcd_choose_div_lazardGcd_eq_one hn)
  refine smul_left_injective_of_sum_coeff_mul_eq_one (Icc 1 (n - 1))
    (fun i => Finsupp.single 0 i + Finsupp.single 1 (n - i)) (fun i => (c i : R)) ?_
  rw [← Int.cast_one, ← hc, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [mem_Icc] at hi
  rw [Int.cast_mul, Int.cast_natCast, coeff_single_add_single_lazardCocycle (by omega) (by omega),
    mul_comm]

/-- For $`n \ge 2`, $`r \cdot C_n = 0 \leftrightarrow r = 0` in every commutative ring {lean}`R`,
including rings with torsion. -/
@[simp]
theorem smul_lazardCocycle_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) {r : R} :
    r • lazardCocycle n R = 0 ↔ r = 0 :=
  (smul_lazardCocycle_injective hn).eq_iff' (zero_smul R _)

end lazardCocycle

end TauCeti
