/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Finset.CastCard
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SumPrimePow
import scripts.DocRoles

set_option doc.verso true

/-!
# Chebyshev functions in a residue class

For a modulus $`q : \mathbb{N}`, a residue $`a : \operatorname{ZMod}(q)` and a real cutoff $`x`,
this file defines

* {forward_lean}`Chebyshev.psiAP q a x`
  $`= \psi(x; q, a) = \sum_{n \le x,\ n \equiv a \pmod{q}} \Lambda(n)`,
* {forward_lean}`Chebyshev.thetaAP q a x`
  $`= \theta(x; q, a) = \sum_{p \le x \text{ prime},\ p \equiv a \pmod{q}} \log p`,
* {forward_lean}`Chebyshev.primeCountAP q a x` $`= \pi(x; q, a)`, the number of primes
  $`p \le x` with $`p \equiv a(\operatorname{mod}(q))`,

with the cutoffs of Mathlib's {name}`Chebyshev.psi`, {name}`Chebyshev.theta` and
{name}`Nat.primeCounting`: the index runs over $`1 \le n \le \lfloor x\rfloor_+`. These finite sums
need no coprimality of $`a` and $`q`; the asymptotic theorems about them (Dirichlet's theorem,
Siegel–Walfisz) concern the classes with {name}`IsUnit` $`a`, in which a prime power $`n \le x` lies
according to the class of $`n` itself, not of its prime.

Besides the basic API (nonnegativity, monotonicity, dependence on $`\lfloor x\rfloor_+` only,
vanishing below $`2`, comparison with the unrestricted functions, the trivial modulus $`q = 1`, and
summation over all residue classes), the file proves the two facts that let exponential sums over
primes be evaluated class by class:

* the decomposition $`\sum_{n \le x} \Lambda(n) f(n) = \sum_a \psi(x; q, a) f(a)` for any weight
  $`f` on {forward_lean}`ZMod q`;
* the bound $`\sum_{a \text{ not a unit}} \psi(x; q, a) \le \omega(q) \log x` for $`x \ge 1`, since
  a prime power $`p^k` is not coprime to $`q` exactly when $`p \mid q`, and
  $`\psi(x; p, 0) = \lfloor \log_p x \rfloor \log p \le \log x` for a prime $`p` and $`x \ge 1`.

Together they reduce $`\sum_{n \le x} \Lambda(n) f(n)` to the reduced classes with an error at most
$`\omega(q) \log x` for $`x \ge 1` when $`|f| \le 1`, which is how the major arcs of the circle
method pass from the exponential sum $`\sum_{n \le x} \Lambda(n) e(an/q)` to $`\psi(x; q, b)` for
units $`b`.

## Main definitions

* {forward}`Chebyshev.psiAP`, {forward}`Chebyshev.thetaAP`, {forward}`Chebyshev.primeCountAP`.

## Main results

* {forward}`Chebyshev.sum_psiAP`, {forward}`Chebyshev.sum_thetaAP`,
  {forward}`Chebyshev.sum_primeCountAP`: summing over all residue classes modulo $`q \ne 0` recovers
  $`\psi`, $`\theta` and $`\pi`.
* {forward}`Chebyshev.sum_primeCountAP_le_of_castHom_eq`: the counts in distinct classes modulo $`M`
  that reduce to $`a` modulo $`m \mid M` add up to at most $`\pi(x; m, a)`.
* {forward}`Chebyshev.sum_psiAP_smul`:
  $`\sum_a \psi(x; q, a) \bullet f(a) = \sum_{n \le x} \Lambda(n) \bullet f(n)`.
* {forward}`Chebyshev.psiAP_zero_of_prime`, {forward}`Chebyshev.thetaAP_zero_of_prime`,
  {forward}`Chebyshev.primeCountAP_zero_of_prime`: the zero class modulo a prime $`p`.
* {forward}`Chebyshev.sum_psiAP_not_isUnit_le_card_mul_log`: the non-reduced classes carry at most
  $`\omega(q) \log x` for $`x \ge 1`.
* {forward}`Chebyshev.norm_sum_vonMangoldt_smul_sub_sum_psiAP_smul_le`: restricting the
  decomposition to the reduced classes costs at most $`\omega(q) \log x` for $`x \ge 1` and a weight
  bounded by $`1`.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., GTM 74, Chapter 20 (the functions
  $`\psi(x; q, a)`) and Chapter 26 (their use on the major arcs).
-/

public section

open Finset ArithmeticFunction
open scoped Chebyshev Nat.Prime

namespace Chebyshev

/-- The von Mangoldt sum
$`\psi(x; q, a) = \sum_{1 \le n \le x,\ n \equiv a (\operatorname{mod} q)} \Lambda(n)` over a
residue class. -/
noncomputable def psiAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, Λ n

/-- The Chebyshev sum
$`\theta(x; q, a) = \sum_{p \le x \text{ prime},\ p \equiv a (\operatorname{mod} q)} \log p` over a
residue class. -/
noncomputable def thetaAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, Real.log p

/-- The number $`\pi(x; q, a)` of primes $`p \le x` with $`p \equiv a(\operatorname{mod}(q))`. -/
noncomputable def primeCountAP (q : ℕ) (a : ZMod q) (x : ℝ) : ℕ :=
  #{p ∈ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a}

variable {q : ℕ} {a : ZMod q} {x : ℝ}

theorem psiAP_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x = ∑ n ∈ Ioc 0 ⌊x⌋₊ with ((n : ℕ) : ZMod q) = a, Λ n := (rfl)

theorem thetaAP_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaAP q a x = ∑ p ∈ Nat.primesLE ⌊x⌋₊ with ((p : ℕ) : ZMod q) = a, Real.log p := (rfl)

theorem primeCountAP_def (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountAP q a x = #{p ∈ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} := (rfl)

/-- For the residue class of a natural number {lean}`a`, $`\pi(x; q, a)` counts the primes
$`p \le x` with $`p \equiv a(\operatorname{mod}(q))`. -/
theorem primeCountAP_natCast (q a : ℕ) (x : ℝ) :
    primeCountAP q (a : ZMod q) x = #{p ∈ Nat.primesLE ⌊x⌋₊ | p ≡ a [MOD q]} := by
  rw [primeCountAP_def]
  exact congrArg card (filter_congr fun p _ ↦ ZMod.natCast_eq_natCast_iff p a q)

/-! ### Basic properties -/

theorem psiAP_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ psiAP q a x :=
  sum_nonneg fun _ _ ↦ vonMangoldt_nonneg

theorem thetaAP_nonneg (q : ℕ) (a : ZMod q) (x : ℝ) : 0 ≤ thetaAP q a x :=
  sum_nonneg fun p _ ↦ Real.log_natCast_nonneg p

/-- $`\psi(x; q, a)` agrees with Mathlib's restriction
{name}`ArithmeticFunction.vonMangoldt.residueClass` of $`\Lambda` to the class {lean}`a`, summed
over $`1 \le n \le x`. -/
theorem psiAP_eq_sum_residueClass (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x = ∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n := by
  simp [psiAP, sum_filter, Set.indicator_apply]

theorem psiAP_eq_psiAP_coe_floor (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x = psiAP q a ⌊x⌋₊ := by
  simp [psiAP]

theorem thetaAP_eq_thetaAP_coe_floor (q : ℕ) (a : ZMod q) (x : ℝ) :
    thetaAP q a x = thetaAP q a ⌊x⌋₊ := by
  simp [thetaAP]

theorem primeCountAP_eq_primeCountAP_coe_floor (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountAP q a x = primeCountAP q a ⌊x⌋₊ := by
  simp [primeCountAP]

theorem psiAP_mono (q : ℕ) (a : ZMod q) : Monotone (psiAP q a) := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ <| Ioc_subset_Ioc_right <|
    Nat.floor_mono hxy) fun _ _ _ ↦ vonMangoldt_nonneg

theorem thetaAP_mono (q : ℕ) (a : ZMod q) : Monotone (thetaAP q a) := fun _ _ hxy ↦
  sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ <| Nat.primesLE_mono <| Nat.floor_mono hxy)
    fun p _ _ ↦ Real.log_natCast_nonneg p

/-- A strict increase of the Chebyshev prime sum detects a prime in the half-open interval. -/
theorem exists_prime_of_thetaAP_lt {q : ℕ} {a : ZMod q} {x y : ℝ}
    (h : thetaAP q a x < thetaAP q a y) :
    ∃ p : ℕ, p.Prime ∧ (p : ZMod q) = a ∧ (p : ℝ) ∈ Set.Ioc x y := by
  classical
  by_contra! hnone
  apply h.not_ge
  rw [thetaAP_def, thetaAP_def]
  refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ Real.log_natCast_nonneg p
  obtain ⟨⟨hpy, hpP⟩, hpa⟩ := mem_filter.mp hp |>.imp_left Nat.mem_primesLE.mp
  have hy := (Nat.le_floor_iff' hpP.ne_zero).mp hpy
  have hx := le_of_not_gt fun hpx ↦ hnone p hpP hpa ⟨hpx, hy⟩
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff' hpP.ne_zero).mpr hx, hpP⟩, hpa⟩

theorem primeCountAP_mono (q : ℕ) (a : ZMod q) : Monotone (primeCountAP q a) := fun _ _ hxy ↦
  card_le_card <| filter_subset_filter _ <| Nat.primesLE_mono <| Nat.floor_mono hxy

/-- Counting the primes in a residue class in $`(x, y]` amounts to subtracting the endpoint
counts. The cutoffs are rounded down, as in {name}`primeCountAP`. -/
theorem card_filter_primesLE_sdiff_eq_primeCountAP_sub (q : ℕ) (a : ZMod q) {x y : ℝ}
    (hxy : x ≤ y) :
    (#{p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} : ℝ) =
      (primeCountAP q a y : ℝ) - primeCountAP q a x := by
  have hfilter :
      {p ∈ Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} =
        {p ∈ Nat.primesLE ⌊y⌋₊ | ((p : ℕ) : ZMod q) = a} \
        {p ∈ Nat.primesLE ⌊x⌋₊ | ((p : ℕ) : ZMod q) = a} := by
    ext p
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [hfilter, primeCountAP_def, primeCountAP_def]
  exact cast_card_sdiff (filter_subset_filter _ (Nat.primesLE_mono (Nat.floor_mono hxy)))

/-! ### Comparison with the unrestricted functions -/

theorem psiAP_le_psi (q : ℕ) (a : ZMod q) (x : ℝ) : psiAP q a x ≤ ψ x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ vonMangoldt_nonneg

theorem thetaAP_le_theta (q : ℕ) (a : ZMod q) (x : ℝ) : thetaAP q a x ≤ θ x := by
  rw [theta_eq_sum_primesLE]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ ↦ Real.log_natCast_nonneg p

theorem primeCountAP_le_primeCounting (q : ℕ) (a : ZMod q) (x : ℝ) :
    primeCountAP q a x ≤ π ⌊x⌋₊ :=
  (card_le_card (filter_subset _ _)).trans_eq (Nat.primesLE_card_eq_primeCounting _)

/-- In each residue class the primes contribute at most the prime powers:
$`\theta(x; q, a) \le \psi(x; q, a)`.
-/
theorem thetaAP_le_psiAP (q : ℕ) (a : ZMod q) (x : ℝ) : thetaAP q a x ≤ psiAP q a x := by
  rw [thetaAP, psiAP]
  refine (sum_congr rfl fun p hp ↦ ?_).trans_le <| sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ fun p hp ↦ ?_) fun _ _ _ ↦ vonMangoldt_nonneg
  · rw [vonMangoldt_apply_prime (Nat.prime_of_mem_primesLE (mem_filter.1 hp).1)]
  · exact mem_Ioc.2 ⟨(Nat.prime_of_mem_primesLE hp).pos, Nat.le_of_mem_primesLE hp⟩

/-- The mass of higher prime powers in any class is at most their total mass. -/
theorem psiAP_sub_thetaAP_le (q : ℕ) (a : ZMod q) (x : ℝ) :
    psiAP q a x - thetaAP q a x ≤ ψ x - θ x := by
  classical
  set s := (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ZMod q) = a) with hs
  have htheta : thetaAP q a x = ∑ p ∈ s.filter Nat.Prime, Λ p := by
    simp only [thetaAP_def, Nat.primesLE_eq_filter_Ioc_zero, hs, filter_comm Nat.Prime]
    exact sum_congr rfl fun p hp ↦ (vonMangoldt_apply_prime (mem_filter.mp hp).2).symm
  have hAP : psiAP q a x - thetaAP q a x = ∑ n ∈ s.filter (fun n ↦ ¬n.Prime), Λ n := by
    rw [htheta, psiAP_def, ← hs]
    exact sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not s Nat.Prime (fun n ↦ Λ n)).symm
  rw [hAP, psi_sub_theta_eq_sum_not_prime]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun _ _ _ ↦ vonMangoldt_nonneg)

theorem psiAP_eq_zero_of_lt_two (hx : x < 2) : psiAP q a x = 0 :=
  le_antisymm ((psiAP_le_psi q a x).trans_eq (psi_eq_zero_of_lt_two hx)) (psiAP_nonneg q a x)

theorem thetaAP_eq_zero_of_lt_two (hx : x < 2) : thetaAP q a x = 0 :=
  le_antisymm ((thetaAP_le_theta q a x).trans_eq (theta_eq_zero_of_lt_two hx))
    (thetaAP_nonneg q a x)

theorem primeCountAP_eq_zero_of_lt_two (hx : x < 2) : primeCountAP q a x = 0 := by
  have hN : ⌊x⌋₊ < 2 := (Nat.floor_lt' two_ne_zero).2 (mod_cast hx)
  refine card_eq_zero.2 <| filter_eq_empty_iff.2 fun p hp ↦ absurd ?_ hN.not_ge
  exact (Nat.prime_of_mem_primesLE hp).two_le.trans (Nat.le_of_mem_primesLE hp)

/-! ### The trivial modulus and summation over residue classes -/

@[simp]
theorem psiAP_one (a : ZMod 1) (x : ℝ) : psiAP 1 a x = ψ x := by
  rw [psiAP, psi, filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _]

@[simp]
theorem thetaAP_one (a : ZMod 1) (x : ℝ) : thetaAP 1 a x = θ x := by
  rw [thetaAP, theta_eq_sum_primesLE, filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _]

@[simp]
theorem primeCountAP_one (a : ZMod 1) (x : ℝ) : primeCountAP 1 a x = π ⌊x⌋₊ := by
  rw [primeCountAP, filter_true_of_mem fun _ _ ↦ Subsingleton.elim _ _,
    Nat.primesLE_card_eq_primeCounting]

/-- Decomposition of a weighted von Mangoldt sum along the residue classes modulo $`q \ne 0`:
$`\sum_a \psi(x; q, a) \bullet f(a) = \sum_{1 \le n \le x} \Lambda(n) \bullet f(n)` for any weight
{lean}`f` on {lean}`ZMod q`. -/
theorem sum_psiAP_smul [NeZero q] {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : ZMod q → M)
    (x : ℝ) : ∑ a, psiAP q a x • f a = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n • f n := by
  simp_rw [psiAP, sum_smul]
  rw [← sum_fiberwise (Ioc 0 ⌊x⌋₊) (fun n : ℕ ↦ (n : ZMod q))]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun n hn ↦ by rw [(mem_filter.1 hn).2]

/-- Summing $`\psi(x; q, a)` over all residue classes modulo $`q \ne 0` gives $`\psi(x)`. -/
theorem sum_psiAP [NeZero q] (x : ℝ) : ∑ a : ZMod q, psiAP q a x = ψ x :=
  sum_fiberwise _ _ _

/-- Summing $`\theta(x; q, a)` over all residue classes modulo $`q \ne 0` gives $`\theta(x)`. -/
theorem sum_thetaAP [NeZero q] (x : ℝ) : ∑ a : ZMod q, thetaAP q a x = θ x := by
  rw [theta_eq_sum_primesLE]
  exact sum_fiberwise _ _ _

/-- Summing $`\pi(x; q, a)` over all residue classes modulo $`q \ne 0` gives $`\pi(x)`. -/
theorem sum_primeCountAP [NeZero q] (x : ℝ) : ∑ a : ZMod q, primeCountAP q a x = π ⌊x⌋₊ := by
  simp_rw [primeCountAP, card_eq_sum_ones]
  rw [sum_fiberwise, ← card_eq_sum_ones, Nat.primesLE_card_eq_primeCounting]

/-- Counts in any collection of distinct finer classes reducing to {lean}`a` add up to at most the
count in {lean}`a`. This allows restriction to reduced finer classes even if the coarse count
includes primes dividing the finer modulus. -/
theorem sum_primeCountAP_le_of_castHom_eq {m M : ℕ} (hmM : m ∣ M) {a : ZMod m}
    {S : Finset (ZMod M)} (hS : ∀ b ∈ S, ZMod.castHom hmM (ZMod m) b = a) (x : ℝ) :
    (∑ b ∈ S, primeCountAP M b x) ≤ primeCountAP m a x := by
  rw [primeCountAP_def m a x]
  simp_rw [primeCountAP_def M]
  rw [sum_card_fiberwise_eq_card_filter]
  apply card_le_card
  intro p hp
  obtain ⟨hp, hpS⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp, by simpa only [map_natCast] using hS (p : ZMod M) hpS⟩

/-! ### The zero class modulo a prime -/

/-- Modulo a prime {lean}`p`, the zero class contains the single prime {lean}`p`:
$`\theta(x; p, 0) = \log p` for $`x \ge p` and $`0` otherwise. -/
theorem thetaAP_zero_of_prime {p : ℕ} (hp : p.Prime) (x : ℝ) :
    thetaAP p 0 x = if (p : ℝ) ≤ x then Real.log p else 0 := by
  simp_rw [thetaAP, ZMod.natCast_eq_zero_iff, hp.filter_dvd_primesLE]
  by_cases h : (p : ℝ) ≤ x <;> simp [h, Nat.le_floor_iff' hp.ne_zero]

/-- Modulo a prime {lean}`p`, the zero class contains the single prime {lean}`p`:
$`\pi(x; p, 0) = 1` for $`x \ge p` and $`0` otherwise. -/
theorem primeCountAP_zero_of_prime {p : ℕ} (hp : p.Prime) (x : ℝ) :
    primeCountAP p 0 x = if (p : ℝ) ≤ x then 1 else 0 := by
  simp_rw [primeCountAP, ZMod.natCast_eq_zero_iff, hp.filter_dvd_primesLE]
  by_cases h : (p : ℝ) ≤ x <;> simp [h, Nat.le_floor_iff' hp.ne_zero]

/-- Modulo a prime {lean}`p`, the zero class of $`\psi` consists of the powers $`p^k \le x` with
$`k \ge 1`: $`\psi(x; p, 0) = \lfloor \log_p x \rfloor \log p` for $`x \ge 1`, with
{lean}`Nat.log p ⌊x⌋₊` the number of these powers (and $`0` for $`x < 1`). -/
theorem psiAP_zero_of_prime {p : ℕ} (hp : p.Prime) (x : ℝ) :
    psiAP p 0 x = p.log ⌊x⌋₊ * Real.log p := by
  rw [psiAP, sum_filter, ← Icc_add_one_left_eq_Ioc, zero_add,
    Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log fun n hn ↦ by simp [vonMangoldt_eq_zero_iff.2 hn],
    sum_eq_single p (fun r hr hrp ↦ sum_eq_zero fun k _ ↦ ?_) fun hp' ↦ ?_]
  · calc _ = ∑ _ ∈ Icc 1 (p.log ⌊x⌋₊), Real.log p := sum_congr rfl fun k hk ↦ by
          have hk : k ≠ 0 := by simp at hk; lia
          simp [vonMangoldt_apply_pow hk, vonMangoldt_apply_prime hp, hk]
      _ = _ := by simp
  · rw [ite_eq_right_iff, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ absurd ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hr)).1
      (hp.dvd_of_dvd_pow h)).symm hrp
  · rw [Nat.log_of_lt (not_le.1 fun h ↦ hp' (Nat.mem_primesLE.2 ⟨h, hp⟩))]
    simp

/-- The zero class modulo a prime carries at most a logarithm: $`\psi(x; p, 0) \le \log x` for
$`x \ge 1`. -/
theorem psiAP_zero_le_log {p : ℕ} (hp : p.Prime) (hx : 1 ≤ x) : psiAP p 0 x ≤ Real.log x := by
  have hN : 0 < ⌊x⌋₊ := (Nat.one_le_floor_iff x).2 hx
  rw [psiAP_zero_of_prime hp, ← Real.log_pow]
  calc Real.log ((p : ℝ) ^ p.log ⌊x⌋₊) ≤ Real.log ⌊x⌋₊ :=
        Real.log_le_log (by have := hp.pos; positivity) (mod_cast Nat.pow_log_le_self p hN.ne')
    _ ≤ Real.log x := Real.log_le_log (mod_cast hN) (Nat.floor_le (by linarith))

/-! ### The non-reduced residue classes -/

/-- The residue classes modulo $`q \ne 0` that are not units carry no more von Mangoldt mass than
the zero classes modulo the primes dividing {lean}`q`. -/
theorem sum_psiAP_not_isUnit_le [NeZero q] (x : ℝ) :
    ∑ a with ¬IsUnit a, psiAP q a x ≤ ∑ p ∈ q.primeFactors, psiAP p 0 x := by
  have hΛ : ∀ n, 0 ≤ Λ n := fun _ ↦ vonMangoldt_nonneg
  calc ∑ a with ¬IsUnit a, psiAP q a x
      = ∑ n ∈ Ioc 0 ⌊x⌋₊, if IsUnit (n : ZMod q) then 0 else Λ n := by
        have := sum_psiAP_smul (fun a : ZMod q ↦ if IsUnit a then (0 : ℝ) else 1) x
        simp only [smul_eq_mul, mul_ite, mul_zero, mul_one] at this
        rw [sum_filter, ← this]
        exact sum_congr rfl fun a _ ↦ by split_ifs <;> rfl
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, ∑ p ∈ q.primeFactors, if (n : ZMod p) = 0 then Λ n else 0 := by
        refine sum_le_sum fun n _ ↦ ?_
        have hnonneg : ∀ p ∈ q.primeFactors, 0 ≤ if (n : ZMod p) = 0 then Λ n else 0 :=
          fun p _ ↦ by split_ifs <;> simp [hΛ]
        split_ifs with h
        · exact sum_nonneg hnonneg
        · rw [ZMod.isUnit_iff_coprime] at h
          obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.1 h
          have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpq, NeZero.ne q⟩
          refine le_of_eq_of_le ?_ (single_le_sum hnonneg hmem)
          simp [(ZMod.natCast_eq_zero_iff n p).2 hpn]
    _ = ∑ p ∈ q.primeFactors, psiAP p 0 x := by
        rw [sum_comm]
        simp only [psiAP, sum_filter]

/-- The residue classes modulo $`q \ne 0` that are not units carry at most $`\omega(q) \log x` of
the von Mangoldt mass up to $`x \ge 1`: a prime power $`p^k` fails to be coprime to {lean}`q` only
when $`p \mid q`. -/
theorem sum_psiAP_not_isUnit_le_card_mul_log [NeZero q] (hx : 1 ≤ x) :
    ∑ a with ¬IsUnit a, psiAP q a x ≤ #q.primeFactors * Real.log x := by
  refine (sum_psiAP_not_isUnit_le x).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun p hp ↦ psiAP_zero_le_log (Nat.prime_of_mem_primeFactors hp) hx

/-- Restricting the residue-class decomposition
$`\sum_{n \le x} \Lambda(n) \bullet f(n) = \sum_a \psi(x; q, a) \bullet f(a)` to the reduced classes
costs at most $`\omega(q) \log x` for $`x \ge 1` when $`\|f(a)\| \le 1` on the non-reduced classes.
-/
theorem norm_sum_vonMangoldt_smul_sub_sum_psiAP_smul_le [NeZero q] {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : ZMod q → E}
    (hf : ∀ a, ¬IsUnit a → ‖f a‖ ≤ 1) (hx : 1 ≤ x) :
    ‖∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n • f n - ∑ a with IsUnit a, psiAP q a x • f a‖ ≤
      #q.primeFactors * Real.log x := by
  rw [← sum_psiAP_smul, ← sum_filter_add_sum_filter_not univ IsUnit, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans <| (sum_le_sum fun a ha ↦ ?_).trans
    (sum_psiAP_not_isUnit_le_card_mul_log hx)
  rw [norm_smul, Real.norm_of_nonneg (psiAP_nonneg q a x)]
  exact mul_le_of_le_one_right (psiAP_nonneg q a x) (hf a (mem_filter.1 ha).2)

/-! ### Examples

A prime power is filed under its own class, not under the class of its prime:
$`9 \equiv 1 (\operatorname{mod}(4))` enters $`\psi(10; 4, 1)`, while
$`3 \equiv 3 (\operatorname{mod}(4))` does not enter $`\theta(10; 4, 1)`. A non-reduced class holds
only boundedly many primes. -/

example : thetaAP 4 1 10 = Real.log 5 := by
  have : {p ∈ Nat.primesLE ⌊(10 : ℝ)⌋₊ | ((p : ℕ) : ZMod 4) = 1} = {5} := by
    rw [Nat.floor_ofNat]; decide
  rw [thetaAP, this, sum_singleton, Nat.cast_ofNat]

example : psiAP 4 1 10 = Real.log 15 := by
  have : {n ∈ Ioc 0 ⌊(10 : ℝ)⌋₊ | ((n : ℕ) : ZMod 4) = 1} = {1, 5, 9} := by
    rw [Nat.floor_ofNat]; decide
  rw [psiAP, this, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    vonMangoldt_apply_one, vonMangoldt_apply_prime Nat.prime_five, show (9 : ℕ) = 3 ^ 2 from rfl,
    vonMangoldt_apply_pow two_ne_zero, vonMangoldt_apply_prime Nat.prime_three,
    show (15 : ℝ) = 5 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  push_cast; ring

example : psiAP 2 0 4 = 2 * Real.log 2 := by
  rw [psiAP_zero_of_prime Nat.prime_two, Nat.floor_ofNat]
  norm_num [show Nat.log 2 4 = 2 by decide]

example : psiAP 2 0 10 = 3 * Real.log 2 := by
  rw [psiAP_zero_of_prime Nat.prime_two, Nat.floor_ofNat]
  norm_num [show Nat.log 2 10 = 3 by decide]

example : psiAP 1 0 10 = Real.log 2520 := by
  rw [psiAP_one, ← Nat.cast_ofNat, psi_eq_log_lcmUpto,
    show Nat.lcmUpto 10 = 2520 by decide]
  norm_num

example {x : ℝ} (hx : 2 ≤ x) : thetaAP 2 0 x = Real.log 2 := by
  rw [thetaAP_zero_of_prime Nat.prime_two]; simp [hx]

example : primeCountAP 4 3 10 = 2 := by
  rw [primeCountAP, Nat.floor_ofNat]; decide

example : primeCountAP 4 3 7 = 2 := by
  rw [primeCountAP, Nat.floor_ofNat]; decide

example : primeCountAP 4 3 (6.9 : ℝ) = 1 := by
  rw [primeCountAP, show ⌊(6.9 : ℝ)⌋₊ = 6 by norm_num [Nat.floor_eq_iff]]; decide

example : primeCountAP 2 0 100 = 1 := by
  rw [primeCountAP_zero_of_prime Nat.prime_two]; norm_num

end Chebyshev
