/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Complex
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import TauCeti.Analysis.SpecificLimits.GeomSumProduct
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.LSeries.EulerProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Ramanujan's four-shift identity

For $`\alpha, \beta \in \mathbb{C}` and
$`\operatorname{Re} s > \max(1, 1 + \operatorname{Re} \alpha, 1 + \operatorname{Re} \beta, 1 + \operatorname{Re}(\alpha + \beta))`,
the Dirichlet series of $`\sigma_{\alpha}(n) \sigma_{\beta}(n)` converges absolutely and

$`\sum_n \sigma_\alpha(n) \sigma_\beta(n) n^{-s} = \zeta(s) \zeta(s - \alpha) \zeta(s - \beta) \zeta(s - \alpha - \beta) / \zeta(2s - \alpha - \beta)`.

Absolute convergence follows from
$`\|\sigma_\nu(n)\| \le \tau(n) n^{\max(\operatorname{Re} \nu, 0)}` and the divisor bound
$`\tau(n) = O(n^{\varepsilon})`. Both sides are Euler products. With $`X = p^{-s}`,
$`a = p^{\alpha}` and $`b = p^{\beta}`, the local factor of the left side at $`p` is
$`\sum_k S_a(k) S_b(k) X^k`, where $`S_a(k) = \sum_{i \le k} a^i`, and
{name}`TauCeti.hasSum_geom_sum_mul_geom_sum_mul_geometric` evaluates it as
$`(1 - a b X^2) / ((1 - X) (1 - a X) (1 - b X) (1 - a b X))`; here $`a X = p^{-(s - \alpha)}`,
$`b X = p^{-(s - \beta)}`, $`a b X = p^{-(s - \alpha - \beta)}` and
$`a b X^2 = p^{-(2s - \alpha - \beta)}`.

At $`\alpha = \beta = 0` this is $`\sum_n \tau(n)^2 n^{-s} = \zeta(s)^4 / \zeta(2s)`,
{name (scope := "TauCeti.NumberTheory.LSeries.Divisor.Basic")}`TauCeti.LSeriesHasSum_card_divisors_sq`.

## Main results

* {forward}`TauCeti.LSeries.LSeries_sigmaC_mul_sigmaC`: Ramanujan's identity, with absolute
  convergence.

## References

* H. Iwaniec and E. Kowalski, _Analytic Number Theory_, (1.28).
* E. C. Titchmarsh, _The Theory of the Riemann Zeta-Function_, Chapter I.
* Alex Kontorovich, Terence Tao and contributors, [Prime Number Theorem and More][PNTRamanujan],
  [IwaniecKowalskiCh1.lean][IwaniecKowalskiCh1], the project's four-zeta product lemma.

[PNTRamanujan]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/301f8be/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean

[IwaniecKowalskiCh1]: https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/301f8be6c9860d0bf99f15670986593695abc95f/PrimeNumberTheoremAnd/IwaniecKowalskiCh1.lean
-/

public section

open ArithmeticFunction TauCeti.ArithmeticFunction

namespace TauCeti.LSeries

/-- The series of $`\sigma_{\alpha}(n) \sigma_{\beta}(n)` converges absolutely on the half-plane of
Ramanujan's identity: there $`\operatorname{Re} s > 1 + \rho` with
$`\rho = \max(\operatorname{Re} \alpha, 0) + \max(\operatorname{Re} \beta, 0)`, and the coefficients
are $`O(n^{\rho + 2\varepsilon})` for every $`\varepsilon > 0`. -/
private theorem LSeriesSummable_sigmaC_mul_sigmaC {α β s : ℂ} (hs : 1 < s.re)
    (hα : 1 + α.re < s.re) (hβ : 1 + β.re < s.re) (hαβ : 1 + (α + β).re < s.re) :
    LSeriesSummable (fun n ↦ sigmaC α n * sigmaC β n) s := by
  set ρ := max α.re 0 + max β.re 0
  have hρ : 1 + ρ < s.re := by
    rw [Complex.add_re] at hαβ
    rcases le_total α.re 0 with ha | ha <;> rcases le_total β.re 0 with hb | hb <;>
      simp only [ρ, max_eq_left, max_eq_right, ha, hb] <;> linarith
  set ε := (s.re - 1 - ρ) / 4
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨C, hC0, hC⟩ := exists_pos_card_divisors_le_rpow hε
  refine LSeriesSummable_of_le_const_mul_rpow (x := 1 + ρ + 2 * ε) (by simp only [ε]; linarith)
    ⟨C ^ 2, fun n hn ↦ ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hτ (ν : ℂ) : ‖sigmaC ν n‖ ≤ C * (n : ℝ) ^ ε * (n : ℝ) ^ max ν.re 0 :=
    (norm_sigmaC_le ν n).trans (by gcongr; exact hC n)
  rw [norm_mul]
  refine (mul_le_mul (hτ α) (hτ β) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show 1 + ρ + 2 * ε - 1 = ε + max α.re 0 + (ε + max β.re 0) by ring,
    Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
  ring

/-- The local factor of Ramanujan's identity at a prime {lean}`p`. -/
private theorem tsum_term_sigmaC_mul_sigmaC_prime_pow {α β s : ℂ} (hs : 0 < s.re)
    (hα : 0 < (s - α).re) (hβ : 0 < (s - β).re) (hαβ : 0 < (s - α - β).re) (p : Nat.Primes) :
    ∑' k : ℕ, _root_.LSeries.term (fun n ↦ sigmaC α n * sigmaC β n) s (p.val ^ k) =
      (1 - (p : ℂ) ^ (-(2 * s - α - β))) / ((1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) ^ (-(s - α))) *
        (1 - (p : ℂ) ^ (-(s - β))) * (1 - (p : ℂ) ^ (-(s - α - β)))) := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have hcpow (u v w : ℂ) (h : u + v = w) : (p : ℂ) ^ u * (p : ℂ) ^ v = (p : ℂ) ^ w := by
    rw [← Complex.cpow_add _ _ hp0, h]
  have hnorm {w : ℂ} (hw : 0 < w.re) : ‖(p : ℂ) ^ (-w)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (neg_neg_of_pos hw)
  have ha := hcpow α (-s) (-(s - α)) (by ring)
  have hb := hcpow β (-s) (-(s - β)) (by ring)
  have hab : (p : ℂ) ^ α * (p : ℂ) ^ β * (p : ℂ) ^ (-s) = (p : ℂ) ^ (-(s - α - β)) := by
    rw [mul_assoc, hb, hcpow]
    ring
  have habx : (p : ℂ) ^ α * (p : ℂ) ^ β * ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s - α - β)) := by
    rw [sq, ← mul_assoc, hab, hcpow]
    ring
  have h := hasSum_geom_sum_mul_geom_sum_mul_geometric (hnorm hs) (ha ▸ hnorm hα)
    (hb ▸ hnorm hβ) (hab ▸ hnorm hαβ)
  rw [ha, hb, hab, habx] at h
  refine Eq.trans (tsum_congr fun k ↦ ?_) h.tsum_eq
  rw [term_pow _ p.prop.ne_zero, sigmaC_apply_prime_pow _ p.prop, sigmaC_apply_prime_pow _ p.prop]

/-- *Ramanujan's four-shift identity.* For $`\alpha, \beta \in \mathbb{C}` and
$`\operatorname{Re} s > \max(1, 1 + \operatorname{Re} \alpha, 1 + \operatorname{Re} \beta, 1 + \operatorname{Re}(\alpha + \beta))`,
the series $`\sum_n \sigma_\alpha(n) \sigma_\beta(n) n^{-s}` converges absolutely and equals
$`\zeta(s) \zeta(s - \alpha) \zeta(s - \beta) \zeta(s - \alpha - \beta) / \zeta(2s - \alpha - \beta)`.
-/
theorem LSeries_sigmaC_mul_sigmaC {α β s : ℂ} (hs : 1 < s.re) (hα : 1 + α.re < s.re)
    (hβ : 1 + β.re < s.re) (hαβ : 1 + (α + β).re < s.re) :
    LSeriesSummable (fun n ↦ sigmaC α n * sigmaC β n) s ∧
      LSeries (fun n ↦ sigmaC α n * sigmaC β n) s =
        riemannZeta s * riemannZeta (s - α) * riemannZeta (s - β) * riemannZeta (s - α - β) /
          riemannZeta (2 * s - α - β) := by
  have hsum := LSeriesSummable_sigmaC_mul_sigmaC hs hα hβ hαβ
  refine ⟨hsum, ?_⟩
  simp only [Complex.add_re] at hαβ
  have h1 : 1 < (s - α).re := by rw [Complex.sub_re]; linarith
  have h2 : 1 < (s - β).re := by rw [Complex.sub_re]; linarith
  have h3 : 1 < (s - α - β).re := by simp only [Complex.sub_re]; linarith
  have h4 : 1 < (2 * s - α - β).re := by 
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]
    linarith
  have hmul {m n : ℕ} (_ : m ≠ 0) (_ : n ≠ 0) (hmn : m.Coprime n) :
      sigmaC α (m * n) * sigmaC β (m * n) =
        sigmaC α m * sigmaC β m * (sigmaC α n * sigmaC β n) := by
    rw [(isMultiplicative_sigmaC α).map_mul_of_coprime hmn,
      (isMultiplicative_sigmaC β).map_mul_of_coprime hmn]
    ring
  have hL := EulerProduct.eulerProduct_hasProd (by simp) (term_mul_of_coprime hmul) hsum.norm
    (_root_.LSeries.term_zero _ s)
  have hζ := (((riemannZeta_eulerProduct_hasProd hs).mul (riemannZeta_eulerProduct_hasProd h1)).mul
    (riemannZeta_eulerProduct_hasProd h2)).mul (riemannZeta_eulerProduct_hasProd h3)
  rw [eq_div_iff (riemannZeta_ne_zero_of_one_lt_re h4), mul_comm]
  refine ((riemannZeta_eulerProduct_hasProd h4).mul hL).unique (hζ.congr_fun fun p ↦ ?_)
  rw [tsum_term_sigmaC_mul_sigmaC_prime_pow (by linarith) (by linarith) (by linarith)
      (by linarith),
    ← mul_div_assoc, inv_mul_cancel₀ (Complex.one_sub_prime_cpow_ne_zero p.prop h4)]
  simp only [one_div, mul_inv]

end TauCeti.LSeries
