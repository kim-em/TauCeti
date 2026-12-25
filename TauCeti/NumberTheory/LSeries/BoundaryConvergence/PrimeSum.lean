/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.HigherPrimePowers
public import TauCeti.NumberTheory.LSeries.BoundaryConvergence.OrderedEulerProduct
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Ordered prime sums at the boundary

Let $`c : \mathbb{N} \to \mathbb{C}` satisfy $`\|c p\| \le 1` at every prime $`p`, and let
$`a : \mathbb{N} \to \mathbb{C}` be the coefficients of the formal logarithm of the Euler product
$`\prod_p (1 - c(p) \cdot p^{-s})^{-1}`: $`a` vanishes off the prime powers and
$`a (p^k) = c p^k / k` for $`k \ge 1`. At $`s = 1` the partial sum
$`\sum_{n \in \operatorname{Icc}(1, N)} a(n) / n` splits into the first powers
$`\sum_{p \le N} c(p) / p` and the higher prime powers. The higher powers form an absolutely
summable family, with sum $`T = \sum_{(p, k)} c(p)^{k + 2} / ((k + 2) \cdot p^{k + 2})`
({name}`TauCeti.LSeries.summable_norm_higher_prime_powers`). Removing them shows that the ordered
partial sums of $`\sum a(n) / n` converge to $`L` exactly when the ordered prime sums
$`\sum_{p \le N} c(p) / p` converge to $`L - T`.

The comparison is made through the local logarithms: $`\log (1 - c p / p)^{-1} - c p / p` is the sum
over $`k \ge 2` of the Taylor terms of the local factor
({name}`TauCeti.LSeries.hasSum_neg_log_one_sub_sub_div`), so its ordered sums over the primes tend
to $`T`, while {name}`TauCeti.LSeries.tendsto_sum_log_one_sub_inv_sub_sum_div` compares the sums of
local logarithms with the partial sums of $`\sum a(n) / n`.

Only the higher-power tail is summed unconditionally: the prime sums are limits of ordered cutoffs,
and no unconditional {name}`HasSum` over the primes is asserted. The specialization to a nontrivial
Dirichlet character is
{name (scope := "TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct")}`DirichletCharacter.exists_tendsto_sum_primesLE_div`.

## Main results

* {forward}`TauCeti.LSeries.tendsto_sum_Icc_div_iff_tendsto_sum_primesLE_div`: the ordered partial
  sums of $`\sum a(n) / n` converge to $`L` if and only if the ordered prime sums
  $`\sum_{p \le N} c(p) / p` converge to $`L - T`.
* {forward}`TauCeti.LSeries.tendsto_prod_primesLE_inv_of_tendsto_sum_primesLE_div`: along any
  cutoffs tending to infinity, convergence of the prime sums $`\sum_{p \le B} c(p) / p` to $`L`
  makes the Euler products $`\prod_{p \le B} (1 - c(p) / p)^{-1}` converge to $`\exp (L + T)`.
-/

public section

open Filter Finset
open scoped Topology

namespace TauCeti.LSeries

variable {a c : ℕ → ℂ}

/-- *Ordered Euler products from ordered prime sums along any cutoffs.* Let $`\|c p\| \le 1` at
every prime $`p` and let the cutoffs $`B(i)` tend to infinity along a filter {lean}`l`. If the prime
sums $`\sum_{p \le B(i)} c(p) / p` converge to {lean}`L` along {lean}`l`, then the Euler products
$`\prod_{p \le B(i)} (1 - c(p) / p)^{-1}` converge to $`\exp (L + T)` along {lean}`l`, where $`T` is
the absolutely convergent sum of the higher-prime-power terms
$`c(p)^{k + 2} / ((k + 2) \cdot p^{k + 2})`. -/
theorem tendsto_prod_primesLE_inv_of_tendsto_sum_primesLE_div {ι : Type*} {l : Filter ι}
    {B : ι → ℕ} (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) (hB : Tendsto B l atTop) {L : ℂ}
    (hL : Tendsto (fun i ↦ ∑ p ∈ Nat.primesLE (B i), c p / p) l (𝓝 L)) :
    Tendsto (fun i ↦ ∏ p ∈ Nat.primesLE (B i), (1 - c p / p)⁻¹) l
      (𝓝 (Complex.exp (L + ∑' q : Nat.Primes × ℕ,
        c q.1 ^ (q.2 + 2) / (((q.2 + 2 : ℕ) : ℂ) * (q.1 : ℂ) ^ (q.2 + 2))))) := by
  have hlog := ((tendsto_sum_primesLE_log_one_sub_inv_sub_div hc).comp hB).add hL
  rw [add_comm] at hlog
  refine ((Complex.continuous_exp.tendsto _).comp hlog).congr fun i ↦ ?_
  simp only [Function.comp_apply, ← sum_add_distrib, sub_add_cancel, Complex.exp_sum]
  refine prod_congr rfl fun p hp ↦ Complex.exp_log (inv_ne_zero ?_)
  have hpp := Nat.prime_of_mem_primesLE hp
  exact Complex.one_sub_div_natCast_ne_zero hpp.one_lt (hc p hpp)

variable (hc : ∀ p, p.Prime → ‖c p‖ ≤ 1) (ha : ∀ n, ¬IsPrimePow n → a n = 0)
  (ha_pow : ∀ p k : ℕ, p.Prime → k ≠ 0 → a (p ^ k) = c p ^ k / k)
include hc ha ha_pow

/-- *Removing the higher prime powers from an ordered Euler logarithm.* Let {lean}`a` be the
coefficients of the logarithm of the Euler product with local coefficients {lean}`c` of modulus at
most one. Then the ordered partial sums $`\sum_{n \in \operatorname{Icc}(1, N)} a(n) / n` converge
to {lean}`L` if and only if the ordered prime sums $`\sum_{p \le N} c(p) / p` converge to $`L - T`,
where $`T` is the absolutely convergent sum of the higher-prime-power terms
$`c(p)^{k + 2} / ((k + 2) \cdot p^{k + 2})`. -/
theorem tendsto_sum_Icc_div_iff_tendsto_sum_primesLE_div {L : ℂ} :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Icc 1 N, a n / n) atTop (𝓝 L) ↔
      Tendsto (fun N : ℕ ↦ ∑ p ∈ Nat.primesLE N, c p / p) atTop
        (𝓝 (L - ∑' q : Nat.Primes × ℕ,
          c q.1 ^ (q.2 + 2) / (((q.2 + 2 : ℕ) : ℂ) * (q.1 : ℂ) ^ (q.2 + 2)))) := by
  set T := ∑' q : Nat.Primes × ℕ,
    c q.1 ^ (q.2 + 2) / (((q.2 + 2 : ℕ) : ℂ) * (q.1 : ℂ) ^ (q.2 + 2))
  -- The difference of the two ordered sums is the difference of two comparisons with the sums
  -- of local logarithms, which tend to `T` and to `0`.
  have hdiff : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Icc 1 N, a n / n - ∑ p ∈ Nat.primesLE N, c p / p) atTop (𝓝 T) := by
    have h := (tendsto_sum_primesLE_log_one_sub_inv_sub_div hc).sub
      (tendsto_sum_log_one_sub_inv_sub_sum_div hc ha ha_pow)
    rw [sub_zero] at h
    refine h.congr fun N ↦ ?_
    rw [sum_sub_distrib]
    ring
  refine ⟨fun h ↦ (h.sub hdiff).congr fun N ↦ by ring, fun h ↦ ?_⟩
  simpa using (h.add hdiff).congr fun N ↦ by ring

end TauCeti.LSeries
