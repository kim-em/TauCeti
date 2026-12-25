/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Combinatorics.NoncrossingPartition.Asymptotic
public import TauCeti.Probability.FreeProbability.FreePoisson.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The free Poisson limit theorem

For all large $`N`, let $`b N 0, \ldots, b N (N - 1)` be freely independent elements of an algebra
$`A(N)` with a normalised linear functional $`\varphi N` over $`\mathbb{k} = \mathbb{R}` or
$`\mathbb{C}`, all with the same moments $`\varphi(N, b(N, j)^k) = m(N, k)` for $`k \ge 1`. If
$`N \cdot m(N, k) \to \kappa(k)` for every $`k \ge 1`, then the moments of the row sums
$`S_N = b N 0 + \cdots + b N (N - 1)` converge to the moments of an element whose free cumulants are
the $`\kappa k`:

$`\varphi(N, S_N^n) \to \sum_{\pi \in \operatorname{NC}(n)} \prod_{B \in \pi} \kappa(\#B)`.

Indeed, the free cumulants of $`S_N` are $`N` times those of a summand, and the $`n`-th free
cumulant of a summand is $`m(N, n)` plus products of at least two moments, each of order $`1 / N`.

The _free Poisson limit theorem_ is the case of summands with the algebraic Bernoulli moments
$`\varphi(N, b(N, j)^k) = r / N \cdot c^k` for $`k \ge 1`: the moments of $`S_N` converge to the
moments $`c^n \cdot \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}` of a free Poisson element of rate
$`r` and jump size $`c`. When $`r` and $`c` are real and $`0 \le r / N \le 1`, these are the moments
of the Bernoulli law $`(1 - r / N) \delta_0 + (r / N) \delta_c`, and those of $`S_N` are the moments
of its $`N`-fold free additive convolution power.

No positivity or traciality of the functionals is assumed, the algebras may depend on $`N`, and the
conclusion is convergence of moments.

## Main results

* {forward}`TauCeti.tendsto_apply_sum_pow_of_tendsto_natCast_mul` — the limit theorem for the row
  sums of a triangular array of free, identically distributed elements.
* {forward}`TauCeti.tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow` — the free Poisson limit
  theorem.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Theorem 13.1 for the
  limit theorem for sums of free, identically distributed elements, and Proposition 12.11 for the
  free Poisson limit theorem.
-/

public section

open Finset Filter Topology IncidenceAlgebra

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

variable {A : ℕ → Type*} [∀ N, Semiring (A N)] [∀ N, Algebra 𝕜 (A N)] {φ : ∀ N, A N →ₗ[𝕜] 𝕜}
  {b : ∀ N, Fin N → A N}

/-- _The limit theorem for sums of free, identically distributed elements_: for all large $`N`, let
$`b N 0, \ldots, b N (N - 1)` be freely independent for a normalised $`\varphi N`, with common
moments $`\varphi(N, b(N, j)^k) = m(N, k)` for $`k \ge 1`. If $`N \cdot m(N, k) \to \kappa(k)` for
every $`k \ge 1`, then the moments of the row sums converge to
$`\sum_{\pi \in \operatorname{NC}(n)} \prod_{B \in \pi} \kappa(\#B)`, the moments of an element
whose free cumulants are the $`\kappa k`. The hypotheses are only needed eventually, so that rows
which cannot be realised for small $`N` may be arbitrary. -/
theorem tendsto_apply_sum_pow_of_tendsto_natCast_mul
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N) (b N))
    (hφ : ∀ᶠ N in atTop, φ N 1 = 1) {m : ℕ → ℕ → 𝕜}
    (hb : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 → φ N (b N j ^ k) = m N k) {κ : ℕ → 𝕜}
    (hm : ∀ k, k ≠ 0 → Tendsto (fun N : ℕ => (N : 𝕜) * m N k) atTop (𝓝 (κ k))) (n : ℕ) :
    Tendsto (fun N => φ N ((∑ j, b N j) ^ n)) atTop
      (𝓝 (∑ π : NoncrossingPartition (univ : Finset (Fin n)), ∏ B ∈ π.val.parts, κ #B)) := by
  -- The free cumulants of the row sum are `N` times the common free cumulants of the summands,
  -- which are given by Möbius inversion of their moments.
  refine (tendsto_finsetSum _ fun π _ => tendsto_finsetProd _ fun B hB =>
    by simpa only [mu_self, one_mul] using
      (tendsto_natCast_mul_sum_mul_prod hm (π.val.nonempty_of_mem_parts hB) (mu 𝕜 · ⊤))).congr' ?_
  filter_upwards [h, hφ, hb] with N hN hφN hbN
  have hκ (j : Fin N) (B : Finset (Fin n)) : freeCumulant (φ N) (fun _ => b N j) B =
      ∑ σ : NoncrossingPartition B, mu 𝕜 σ ⊤ * ∏ D ∈ σ.val.parts, m N #D := by
    refine (freeCumulant_eq_sum_mu_mul_partitionMoment _ _ B).trans (sum_congr rfl fun σ _ => ?_)
    rw [partitionMoment_const]
    exact congrArg _ (prod_congr rfl fun D hD =>
      hbN j _ (σ.val.nonempty_of_mem_parts hD).card_pos.ne')
  rw [hN.apply_sum_pow_eq_sum_prod_sum_freeCumulant hφN]
  simp_rw [hκ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- _The free Poisson limit theorem_: for all large $`N`, let $`b N 0, \ldots, b N (N - 1)` be
freely independent for a normalised $`\varphi N`, each with the algebraic Bernoulli moments
$`\varphi(N, b(N, j)^k) = r / N \cdot c^k`, $`k \ge 1` (for real {lean}`r`, {lean}`c` with
$`0 \le r / N \le 1`, the moments of the Bernoulli law $`(1 - r / N) \delta_0 + (r / N) \delta_c`).
Then the moments of the row sums converge to
$`c^n \cdot \sum_{\pi \in \operatorname{NC}(n)} r^{|\pi|}`, the moments of a free Poisson element of
rate {lean}`r` and jump size {lean}`c`. The hypotheses are only needed eventually: Bernoulli rows
exist only once $`N \ge r`. -/
theorem tendsto_apply_sum_pow_of_apply_pow_eq_div_mul_pow
    (h : ∀ᶠ N in atTop, IsFreelyIndependentElements (φ N) (b N))
    (hφ : ∀ᶠ N in atTop, φ N 1 = 1) {r c : 𝕜}
    (hb : ∀ᶠ N in atTop, ∀ j k, k ≠ 0 → φ N (b N j ^ k) = r / N * c ^ k) (n : ℕ) :
    Tendsto (fun N => φ N ((∑ j, b N j) ^ n)) atTop
      (𝓝 (c ^ n * ∑ π : NoncrossingPartition (univ : Finset (Fin n)), r ^ #π.val.parts)) := by
  have hm (k : ℕ) (_ : k ≠ 0) :
      Tendsto (fun N : ℕ => (N : 𝕜) * (r / N * c ^ k)) atTop (𝓝 (r * c ^ k)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    field_simp [Nat.cast_ne_zero.2 hN]
  have := tendsto_apply_sum_pow_of_tendsto_natCast_mul h hφ hb hm n
  rwa [NoncrossingPartition.sum_prod_mul_pow_card, card_univ, Fintype.card_fin] at this

end TauCeti
