/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Eisenstein.Distinguished
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.RingTheory.Polynomial.Distinguished
import scripts.DocRoles

set_option doc.verso true

/-!
# The shifted prime-power cyclotomic polynomials

For a prime $`p` and $`n : \mathbb{N}`, write $`\xi_n = \Phi_{p^n}(X + 1)` for the $`p^n`-th
cyclotomic polynomial in the variable $`T = X` with $`1 + T` substituted for $`X`, and
$`\omega_n = (1 + X)^{p^n} - 1`. Thus $`\xi_0 = X` and, for $`n \ge 0`,

```
ξ_{n+1} = ∑_{i < p} (1 + X) ^ (i p ^ n),        ω_n = ξ_0 ξ_1 ⋯ ξ_n.
```

In Iwasawa theory, with $`1 + T` the image of a topological generator of
$`\Gamma \cong \mathbb{Z}_p` in the Iwasawa algebra $`O[\![T]\!]`, $`\omega_n` cuts out the group
ring of $`\Gamma / \Gamma^{p^n}` and the $`\xi_n` are its cyclotomic factors; they are the
polynomials appearing in the growth formula for the quotients $`M / \omega_n M` of a finitely
generated $`O[\![T]\!]`-module $`M`.

This file develops the ring-theoretic facts about the $`\xi_n` that this needs, over an arbitrary
commutative ring $`R` unless stated otherwise. Each $`\xi_n` is monic of degree $`\varphi(p^n)`,
with constant coefficient $`p` for $`n \ge 1`. In characteristic $`p` it is the monomial
$`X^{\varphi}(p^n)`. It is distinguished at every ideal containing $`p`, so that Weierstrass
division by $`\xi_n` is available in $`O[\![T]\!]`. When $`p` is a prime element of a domain $`R`
(for instance $`R = \mathbb{Z}_p`) every $`\xi_n` is irreducible: $`\xi_0 = X`, and for $`n \ge 1`
the polynomial $`\xi_n` is Eisenstein at $`(p)`. The file also records the coefficient below the
leading one of $`\Phi_{p^{m + 1}}` itself, which is $`1` for $`m = 0` and $`0` otherwise; it gives
the trace of a root of unity of $`p`-power order.

Undoing the shift, the congruence $`\xi_{n+1} \equiv X^{\varphi}(p^{n + 1})` modulo $`p` becomes the
integral decomposition $`\Phi_{p^{n + 1}} = p u + (X - 1)^{\varphi}(p^{n + 1})` with $`u(1) = 1`;
for $`n = 0` it reads $`[p]_q = p u + (q - 1)^{p - 1}` for the $`q`-integer
$`[p]_q = 1 + q + \cdots + q^{p - 1}`. Evaluated at an element $`t` of a commutative ring, it shows
that the ideals $`(p, \Phi_{p^{n + 1}}(t))` and $`(p, (t - 1)^{\varphi}(p^{n + 1}))` coincide, so
that $`(p, \Phi_{p^{n + 1}}(t))` and $`(p, t - 1)` have the same radical, and that
$`(t - 1)^{\varphi}(p^{n + 1})` is $`p` times a unit at a root $`t` of $`\Phi_{p^{n + 1}}` with
$`t - 1` in the Jacobson radical. For the $`q`-de Rham prism $`\mathbb{Z}_p[\![q - 1]\!]` with ideal
$`([p]_q)`, the equality of radicals is why completion at $`(p, [p]_q)` agrees with completion at
$`(p, q - 1)`.

## Main results

* {forward}`Polynomial.nextCoeff_cyclotomic_prime_pow`: the coefficient below the leading one of
  $`\Phi_{p^{m + 1}}` is $`1` for $`m = 0` and $`0` otherwise.
* {forward}`Polynomial.prod_range_cyclotomic_prime_pow_comp_X_add_one`:
  $`\omega_n = \prod_{m \le n} \xi_m`.
* {forward}`Polynomial.cyclotomic_prime_pow_comp_X_add_one_eq_X_pow`: in characteristic $`p`,
  $`\xi_n = X^{\varphi}(p^n)`.
* {forward}`Polynomial.cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt`: $`\xi_n` is
  distinguished at every ideal containing $`p`.
* {forward}`Polynomial.irreducible_cyclotomic_prime_pow_comp_X_add_one`: over a domain in which $`p`
  is prime, $`\xi_n` is irreducible.
* {forward}`Polynomial.sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub`: if $`p \mid t^{p^k}` in
  any ring, then $`\xi_{n+1}(t) \equiv p` modulo $`p^2` for every $`n > k`.
* {forward}`Polynomial.IsDistinguishedAt.sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub`: at a
  root $`t` of a polynomial $`F` distinguished at $`I` with $`I^e \subseteq (p)` in any
  $`O`-algebra, $`\xi_{n+1}(t) \equiv p` modulo $`p^2` for $`n > \deg F \cdot e`.
* {forward}`Polynomial.exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow`:
  $`\Phi_{p^{n + 1}} = p u + (X - 1)^{\varphi}(p^{n + 1})` with $`u(1) = 1`, over any ring.
* {forward}`Polynomial.cyclotomic_prime_decomposition`: $`[p]_q = p u + (q - 1)^{p - 1}` in
  $`\mathbb{Z}[q]` with $`u(1) = 1`.
* {forward}`Polynomial.span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow`,
  {forward}`Polynomial.radical_span_natCast_eval_cyclotomic_prime_pow`: $`(p, \Phi_{p^{n + 1}}(t))`
  equals $`(p, (t - 1)^{\varphi}(p^{n + 1}))` and has the same radical as $`(p, t - 1)`.
* {forward}`Polynomial.associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow`: at a root
  $`t` of $`\Phi_{p^{n + 1}}` with $`t - 1` in the Jacobson radical, $`(t - 1)^{\varphi}(p^{n + 1})`
  is associated to $`p`.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, second edition,
  Grundlehren 323, §5.3, (5.3.5) and (5.3.13)–(5.3.18).
* L. Washington, _Introduction to Cyclotomic Fields_, second edition, GTM 83, §7.1.
* B. Bhatt and P. Scholze, _Prisms and prismatic cohomology_, Ann. of Math. 196 (2022), §16: the
  $`q`-de Rham prism $`(\mathbb{Z}_p[\![q - 1]\!], ([p]_q))`.
* F. Wagner, _q-Hodge complexes over the Habiro ring_, arXiv:2510.04782v2, Appendix A: the
  decomposition of $`[p]_q` in the denominator estimates for $`q`-divided powers.
-/

public section

namespace Polynomial

open Finset

/-- $`\xi_{n+1} = \Phi_{p^{n + 1}}(X + 1)` is the geometric sum $`\sum_{i < p} (1 + X)^{i p^n}`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_eq_sum {R : Type*} [Ring R] (p : ℕ) [hp : Fact p.Prime]
    (n : ℕ) :
    (cyclotomic (p ^ (n + 1)) R).comp (X + 1) = ∑ i ∈ range p, (1 + X) ^ (i * p ^ n) := by
  have hZ : (cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1) = ∑ i ∈ range p, (1 + X) ^ (i * p ^ n) := by
    simp [cyclotomic_prime_pow_eq_geom_sum hp.out, ← pow_mul, add_comm, mul_comm]
  simpa [Polynomial.map_comp, Polynomial.map_sum, map_cyclotomic_int] using
    congrArg (Polynomial.map (Int.castRingHom R)) hZ

section CommRing

variable {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

/-- The new cyclotomic factor reduces to {lean}`p` modulo the full relation at level {lean}`n`. -/
theorem X_pow_sub_one_dvd_cyclotomic_prime_pow_sub (n : ℕ) :
    (X ^ p ^ n - 1 : R[X]) ∣ cyclotomic (p ^ (n + 1)) R - p := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp.out]
  have h : (∑ _ ∈ Finset.range p, (1 : R[X])) = p := by simp
  rw [← h, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one _ _

/-- $`\omega_{n+1} = \xi_{n+1} \omega_n`, that is,
$`\Phi_{p^{n + 1}}(X + 1) ((1 + X)^{p^n} - 1) = (1 + X)^{p^{n + 1}} - 1`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_mul (n : ℕ) :
    (cyclotomic (p ^ (n + 1)) R).comp (X + 1) * ((1 + X) ^ p ^ n - 1) =
      (1 + X) ^ p ^ (n + 1) - 1 := by
  have := congr_arg (·.comp (X + 1 : R[X])) (cyclotomic_prime_pow_mul_X_pow_sub_one R p n)
  simpa [mul_comp, add_comm] using this

/-- *$`\omega_n = \xi_0 \xi_1 \cdots \xi_n`*:
$`(1 + X)^{p^n} - 1 = \prod_{m \le n} \Phi_{p^m}(X + 1)`. -/
theorem prod_range_cyclotomic_prime_pow_comp_X_add_one (n : ℕ) :
    ∏ m ∈ range (n + 1), (cyclotomic (p ^ m) R).comp (X + 1) = (1 + X) ^ p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, mul_comm, cyclotomic_prime_pow_comp_X_add_one_mul]

/-- The constant coefficient of $`\xi_{n+1}` is {lean}`p`. -/
@[simp]
theorem coeff_zero_cyclotomic_prime_pow_comp_X_add_one (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).coeff 0 = p := by
  simp [coeff_zero_eq_eval_zero, eval_comp]

/-- In characteristic {lean}`p`, $`\xi_n = \Phi_{p^n}(X + 1)` is the monomial $`X^{\varphi}(p^n)`.
-/
theorem cyclotomic_prime_pow_comp_X_add_one_eq_X_pow [CharP R p] (n : ℕ) :
    (cyclotomic (p ^ n) R).comp (X + 1) = X ^ (p ^ n).totient := by
  rcases n with _ | n
  · simp
  have h := cyclotomic_mul_prime_pow_eq R (p := p) (m := 1) hp.out.not_dvd_one n.succ_pos
  rw [mul_one] at h
  simp [h, Nat.totient_prime_pow_succ hp.out, Nat.mul_sub_one, ← pow_succ]

/-- *$`\xi_n` is distinguished at every ideal containing {lean}`p`*: it is monic and its non-leading
coefficients lie in {lean}`I`. For $`n = 0` this is the statement for $`\xi_0 = X`. For $`n \ge 1`,
over $`\mathbb{Z}` it is the Eisenstein property of $`\Phi_{p^n}(X + 1)` at {lean}`p`, and the
general case is its image. -/
theorem cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt {I : Ideal R} (hI : (p : R) ∈ I)
    (n : ℕ) : ((cyclotomic (p ^ n) R).comp (X + 1)).IsDistinguishedAt I := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, monic_cyclotomic_comp_X_add_one _⟩
  rcases n with _ | n
  · have hX : (cyclotomic (p ^ 0) R).comp (X + 1) = X := by simp
    rw [hX] at hk ⊢
    rcases subsingleton_or_nontrivial R with hR | hR
    · simp [Subsingleton.elim ((X : R[X]).coeff k) 0]
    · rw [natDegree_X, Nat.lt_one_iff] at hk
      simp [hk]
  · have hZ := (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt p n).isWeaklyEisensteinAt.map
      (Int.castRingHom R)
    have hmap : ((cyclotomic (p ^ (n + 1)) ℤ).comp (X + 1)).map (Int.castRingHom R) =
        (cyclotomic (p ^ (n + 1)) R).comp (X + 1) := by
      simp [map_comp]
    rw [hmap] at hZ
    refine Ideal.map_le_iff_le_comap.2 ?_ (hZ.mem hk)
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simpa using hI

/-- Over a domain in which {lean}`p` is a prime element, $`\xi_{n+1} = \Phi_{p^{n + 1}}(X + 1)` is
Eisenstein at $`(p)`. This generalises Mathlib's
{name}`cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt` from $`\mathbb{Z}` to, for instance,
$`\mathbb{Z}_p`. -/
theorem cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime [IsDomain R]
    (hpR : Prime (p : R)) (n : ℕ) :
    ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).IsEisensteinAt (Ideal.span {(p : R)}) := by
  have hD := cyclotomic_prime_pow_comp_X_add_one_isDistinguishedAt p
    (Ideal.mem_span_singleton_self (p : R)) (n + 1)
  refine ⟨?_, hD.mem, ?_⟩
  · rw [hD.monic.leadingCoeff, Ideal.mem_span_singleton]
    exact hpR.not_dvd_one
  · rw [coeff_zero_cyclotomic_prime_pow_comp_X_add_one, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton, pow_two]
    intro h
    exact hpR.not_dvd_one ((mul_dvd_mul_iff_left hpR.ne_zero).1 (by simpa using h))

/-- *$`\xi_n = \Phi_{p^n}(X + 1)` is irreducible* over a domain in which {lean}`p` is a prime
element, such as $`\mathbb{Z}_p`: $`\xi_0 = X`, and for $`n \ge 1` it is Eisenstein at $`(p)`. -/
theorem irreducible_cyclotomic_prime_pow_comp_X_add_one [IsDomain R] (hpR : Prime (p : R))
    (n : ℕ) : Irreducible ((cyclotomic (p ^ n) R).comp (X + 1)) := by
  rcases n with _ | n
  · simpa using irreducible_X
  · exact (cyclotomic_prime_pow_comp_X_add_one_isEisensteinAt_of_prime p hpR n).irreducible
      ((Ideal.span_singleton_prime hpR.ne_zero).2 hpR)
      (monic_cyclotomic_comp_X_add_one _).isPrimitive
      (by simpa using Nat.totient_pos.2 (pow_pos hp.out.pos _))

/-- The coefficient below the leading one of the cyclotomic polynomial of order $`p^{m + 1}`
is $`1` for $`m = 0` and $`0` otherwise. -/
theorem nextCoeff_cyclotomic_prime_pow (m : ℕ) :
    (cyclotomic (p ^ (m + 1)) R).nextCoeff = if m = 0 then 1 else 0 := by
  -- Over the zero ring both sides are `0`.
  nontriviality R
  have hp2 := hp.out.two_le
  have hpos : 0 < p ^ m := pow_pos hp.out.pos m
  have hdeg : (cyclotomic (p ^ (m + 1)) R).natDegree = p ^ m * (p - 1) := by
    rw [natDegree_cyclotomic, Nat.totient_prime_pow_succ hp.out]
  have hdeg0 : p ^ m * (p - 1) ≠ 0 := Nat.mul_ne_zero hpos.ne' (by omega)
  rw [nextCoeff, hdeg, ite_eq_right hdeg0, cyclotomic_prime_pow_eq_geom_sum hp.out, finsetSum_coeff]
  simp_rw [← pow_mul, coeff_X_pow]
  split_ifs with hm
  · subst hm
    simp only [pow_zero, one_mul]
    rw [sum_eq_single (p - 2) (fun b _ hb ↦ ite_eq_right fun h ↦ absurd (by omega) hb)
      (fun h ↦ absurd (mem_range.mpr (by omega)) h), ite_eq_left (by omega)]
  · refine sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ ?_
    -- `p ^ m` divides `p ^ m * i` and `p ^ m * (p - 1)`, hence `1`, but `p ^ m ≥ p ≥ 2`.
    have hpm : 2 ≤ p ^ m := le_trans hp2 (Nat.le_self_pow hm p)
    have h' : p ^ m * (p - 1) = p ^ m * i + 1 := by omega
    have h1 : p ^ m ∣ 1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp (h' ▸ dvd_mul_right _ _)
    exact absurd (Nat.dvd_one.mp h1) (by omega)

end CommRing

open scoped IsMulCommutative in
/-- *$`\xi_{n+1}(t) \equiv p` modulo $`p^2` once $`t^{p^k}` is divisible by {lean}`p` and $`n > k`.*

Holds over any ring {lean}`R`, not necessarily commutative. On a commutative ring in which {lean}`p`
lies in the Jacobson radical, this says that $`\xi_{n+1}(t)` is {lean}`p` times a unit; this is how
the cyclotomic factors act on a finite free quotient $`O[\![T]\!] / (F)` of the Iwasawa algebra by a
distinguished polynomial $`F` (NSW Lemma 5.3.18). -/
theorem sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub {R : Type*} [Ring R] (p : ℕ)
    [hp : Fact p.Prime] {t : R} {k n : ℕ} (ht : (p : R) ∣ t ^ p ^ k) (hkn : k < n) :
    (p : R) ^ 2 ∣ ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).eval t - p := by
  have hk : (p : R) ∣ (1 + t) ^ p ^ k - 1 := by
    simpa using
      (hp.out.dvd_sub_pow_iff_dvd_pow_sub_pow (Commute.one_right (1 + t)) k).1 (by simpa using ht)
  have hn : (p : R) ^ 2 ∣ (1 + t) ^ p ^ n - 1 := by
    obtain ⟨c, hc⟩ := hk
    let c' : Algebra.adjoin ℤ {c} := ⟨c, Algebra.self_mem_adjoin_singleton ℤ c⟩
    have hk1 : (p : R) ^ 2 ∣ (1 + t) ^ p ^ (k + 1) - 1 := by
      have hdvd := dvd_sub_pow_of_dvd_sub (p := p) (a := 1 + (p : Algebra.adjoin ℤ {c}) * c')
        (b := 1) (by simp) 1
      simpa [c', pow_succ p k, pow_mul, eq_add_of_sub_eq' hc] using
        _root_.map_dvd (Algebra.adjoin ℤ {c}).val hdvd
    exact hk1.trans (dvd_pow_sub_one_of_dvd (Nat.pow_dvd_pow p hkn))
  have heval_pow (m : ℕ) : ((1 + X : R[X]) ^ m).eval t = (1 + t) ^ m := by
    simpa [aeval_def, eval₂_eq_eval_map] using map_pow (aeval (R := ℤ) t) (1 + X) m
  have hsum : ((cyclotomic (p ^ (n + 1)) R).comp (X + 1)).eval t - p =
      ∑ i ∈ range p, (((1 + t) ^ p ^ n) ^ i - 1) := by
    rw [cyclotomic_prime_pow_comp_X_add_one_eq_sum, eval_finsetSum]
    simp [heval_pow, sum_sub_distrib, ← pow_mul, mul_comm]
  rw [hsum]
  exact dvd_sum fun i _ ↦ hn.trans (sub_one_dvd_pow_sub_one _ i)

/-! ### The decomposition $`\Phi_{p^{n + 1}} = p u + (X - 1)^{\varphi}(p^{n + 1})` -/

/-- *$`\Phi_{p^{n + 1}}` is {lean}`p` times a polynomial with value $`1` at $`1`, plus
$`(X - 1)^{\varphi}(p^{n + 1})`.* The decomposition and the normalization $`u(1) = 1` hold over
every ring {lean}`R`, including those in which {lean}`p` is a zero divisor, where $`u(1) = 1` does
not follow from evaluating the decomposition at $`1`. Its case $`R = \mathbb{Z}`, $`n = 0` is
{forward}`Polynomial.cyclotomic_prime_decomposition`. -/
theorem exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow {R : Type*} [Ring R] (p : ℕ)
    [hp : Fact p.Prime] (n : ℕ) :
    ∃ u : R[X], cyclotomic (p ^ (n + 1)) R = C (p : R) * u + (X - 1) ^ (p ^ (n + 1)).totient ∧
      u.eval 1 = 1 := by
  -- Over `ℤ`, Habiro's congruence for the orders `p ^ (n + 1)` and `1` gives `v` with
  -- `Φ_{p ^ (n + 1)} - (X - 1) ^ φ(p ^ (n + 1)) = p v`.
  obtain ⟨v, hv⟩ := TauCeti.C_dvd_cyclotomic_prime_pow_mul_sub_pow ℤ hp.out.not_dvd_one (n + 1)
  rw [mul_one, cyclotomic_one] at hv
  -- Evaluating at `1`, where `Φ_{p ^ (n + 1)}(1) = p`, gives `p = p * v(1)`.
  have hv1 : v.eval 1 = 1 := by
    have h := congrArg (eval 1) hv
    simp only [eval_sub, eval_pow, eval_X, eval_one, sub_self,
      zero_pow (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne', sub_zero, eval_mul, eval_C,
      eval_one_cyclotomic_prime_pow] at h
    exact (mul_right_eq_self₀.1 h.symm).resolve_right (by exact_mod_cast hp.out.ne_zero)
  -- Over `R`, take `u` to be the image of `v`, which keeps `u(1) = 1` even when `p` is a zero
  -- divisor in `R`.
  refine ⟨v.map (Int.castRingHom R), ?_, by simp [eval_one_map, hv1]⟩
  simpa [map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    sub_eq_iff_eq_add] using congrArg (Polynomial.map (Int.castRingHom R)) hv

/-- *The integral decomposition $`[p]_q = p u + (q - 1)^{p - 1}` with $`u(1) = 1`*, for the
{lean}`p`-th cyclotomic polynomial $`[p]_q = 1 + q + \cdots + q^{p - 1}` over $`\mathbb{Z}`. For
instance $`u = 1` at $`p = 2`, since $`[2]_q = 2 + (q - 1)`, and $`u = q` at $`p = 3`, since
$`[3]_q = 3 q + (q - 1)^2`. In the $`q`-de Rham prism $`\mathbb{Z}_p[\![q - 1]\!]` with ideal
$`([p]_q)`, it makes $`(q - 1)^{p - 1}` and {lean}`p` differ by a unit modulo $`[p]_q`
({forward}`Polynomial.associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow`), and it
identifies the radicals of $`(p, [p]_q)` and $`(p, q - 1)`
({forward}`Polynomial.radical_span_natCast_eval_cyclotomic_prime_pow`). -/
theorem cyclotomic_prime_decomposition (p : ℕ) [Fact p.Prime] :
    ∃ u : ℤ[X], cyclotomic p ℤ = C (p : ℤ) * u + (X - 1) ^ (p - 1) ∧ u.eval 1 = 1 := by
  simpa [Nat.totient_prime (Fact.out : p.Prime)] using
    exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow (R := ℤ) p 0

section Eval

variable {S : Type*} [CommRing S] (p : ℕ) [hp : Fact p.Prime]

/-- *The decomposition evaluated at an element*: for every {lean}`t` in a commutative ring,
$`\Phi_{p^{n + 1}}(t) = p (1 + (t - 1) w) + (t - 1)^{\varphi}(p^{n + 1})` for some $`w`. -/
theorem exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow (t : S) (n : ℕ) :
    ∃ w : S, (cyclotomic (p ^ (n + 1)) S).eval t =
      p * (1 + (t - 1) * w) + (t - 1) ^ (p ^ (n + 1)).totient := by
  obtain ⟨u, hu, hu1⟩ := exists_cyclotomic_prime_pow_eq_C_mul_add_X_sub_one_pow (R := S) p n
  obtain ⟨v, hv⟩ : X - C 1 ∣ u - 1 := dvd_iff_isRoot.2 (by simp [IsRoot, hu1])
  refine ⟨v.eval t, ?_⟩
  rw [hu, eq_add_of_sub_eq' hv]
  simp

/-- The ideals $`(p, \Phi_{p^{n + 1}}(t))` and $`(p, (t - 1)^{\varphi}(p^{n + 1}))` coincide. For
$`t = q` and $`n = 0` these are $`(p, [p]_q)` and $`(p, (q - 1)^{p - 1})`. -/
theorem span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow (t : S) (n : ℕ) :
    Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t} =
      Ideal.span {(p : S), (t - 1) ^ (p ^ (n + 1)).totient} := by
  obtain ⟨w, hw⟩ := exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p t n
  rw [hw, add_comm, Ideal.span_pair_add_left_mul]

/-- The ideal $`(p, \Phi_{p^{n + 1}}(t))` is contained in $`(p, t - 1)`. -/
theorem span_natCast_eval_cyclotomic_prime_pow_le_span_natCast_sub_one (t : S) (n : ℕ) :
    Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t} ≤ Ideal.span {(p : S), t - 1} := by
  rw [span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow, Ideal.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.subset_span (by simp), Ideal.pow_mem_of_mem _ (Ideal.subset_span (by simp)) _
    (Nat.totient_pos.2 (pow_pos hp.out.pos _))⟩

/-- *The ideals $`(p, \Phi_{p^{n + 1}}(t))` and $`(p, t - 1)` have the same radical.* For $`t = q`
and $`n = 0` this identifies the radicals of $`(p, [p]_q)` and $`(p, q - 1)`. As both ideals are
finitely generated, each then contains a power of the other, so they define the same adic
topology. -/
theorem radical_span_natCast_eval_cyclotomic_prime_pow (t : S) (n : ℕ) :
    (Ideal.span {(p : S), (cyclotomic (p ^ (n + 1)) S).eval t}).radical =
      (Ideal.span {(p : S), t - 1}).radical := by
  refine le_antisymm
    (Ideal.radical_mono (span_natCast_eval_cyclotomic_prime_pow_le_span_natCast_sub_one p t n))
    (Ideal.radical_le_radical_iff.2 ?_)
  rw [span_natCast_eval_cyclotomic_prime_pow_eq_span_natCast_sub_one_pow, Ideal.span_le,
    Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨Ideal.le_radical (Ideal.subset_span (by simp)),
    ⟨(p ^ (n + 1)).totient, Ideal.subset_span (by simp)⟩⟩

/-- *At a root {lean}`t` of $`\Phi_{p^{n + 1}}` with $`t - 1` in the Jacobson radical,
$`(t - 1)^{\varphi}(p^{n + 1})` is {lean}`p` times a unit.* This applies to the image of $`q` in the
quotient $`A[\![q - 1]\!] / ([p]_q)` for any commutative ring $`A`, such as the quotient
$`\mathbb{Z}_p[\![q - 1]\!] / ([p]_q)` of the $`q`-de Rham prism, where $`(q - 1)^{p - 1}` and
{lean}`p` thus differ by a unit. For a primitive root of unity in a domain the Jacobson hypothesis
is not needed
({name (scope := "TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits")}`IsPrimitiveRoot.associated_sub_one_pow_totient_prime_pow`).
-/
theorem associated_sub_one_pow_totient_of_isRoot_cyclotomic_prime_pow {t : S} {n : ℕ}
    (ht : (cyclotomic (p ^ (n + 1)) S).IsRoot t) (hj : t - 1 ∈ Ring.jacobson S) :
    Associated ((t - 1) ^ (p ^ (n + 1)).totient) (p : S) := by
  obtain ⟨w, hw⟩ := exists_eval_cyclotomic_prime_pow_eq_natCast_mul_add_sub_one_pow p t n
  have hunit : IsUnit (-(1 + (t - 1) * w)) := by
    simpa [add_comm] using (Ring.mem_jacobson_iff.1 hj w).neg
  refine Associated.symm ⟨hunit.unit, ?_⟩
  rw [IsUnit.unit_spec]
  linear_combination hw - ht.eq_zero

end Eval

end Polynomial

namespace Polynomial.IsDistinguishedAt

variable {O : Type*} [CommRing O] {I : Ideal O} {F : O[X]} {p e : ℕ} [hp : Fact p.Prime]

/-- If {lean}`F` is distinguished at {lean}`I` and $`I^e \subseteq (p)`, then at every root
{lean}`t` of {lean}`F` in an {lean}`O`-algebra {lean}`S`, not necessarily commutative,
$`\xi_{n+1}(t) = \Phi_{p^{n + 1}}(1 + t)` is congruent to {lean}`p` modulo $`p^2` for every
$`n > \deg F \cdot e`. -/
theorem sq_dvd_aeval_cyclotomic_prime_pow_comp_X_add_one_sub (hF : F.IsDistinguishedAt I)
    (hI : I ^ e ≤ Ideal.span {(p : O)}) {S : Type*} [Ring S] [Algebra O S] {t : S}
    (ht : aeval t F = 0) {n : ℕ} (hn : F.natDegree * e < n) :
    (p : S) ^ 2 ∣ aeval t ((cyclotomic (p ^ (n + 1)) O).comp (X + 1)) - p := by
  have hdvd : (p : S) ∣ t ^ p ^ (F.natDegree * e) :=
    (map_natCast (algebraMap O S) p ▸ hF.algebraMap_dvd_pow_of_aeval_eq_zero hI ht).trans
      (pow_dvd_pow _ (Nat.lt_pow_self hp.out.one_lt).le)
  rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_comp, map_cyclotomic, Polynomial.map_add,
    map_X, Polynomial.map_one]
  exact sq_dvd_eval_cyclotomic_prime_pow_comp_X_add_one_sub p hdvd hn

end Polynomial.IsDistinguishedAt
