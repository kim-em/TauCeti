/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Appell.Basic
public import TauCeti.Analysis.SpecialFunctions.Appell.Domains
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Data.Nat.Choose.Bounds
import TauCeti.Topology.Algebra.Order.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# Absolute convergence of the four Appell series

For all complex parameters, the regularized Appell series $`\sum_{m,n} c_{m,n} x^m y^n` (DLMF
16.13.1–16.13.4) converge absolutely on their domains: the series of $`\mathbf{F}_1` and
$`\mathbf{F}_3` on the bidisc $`\max(\|x\|, \|y\|) < 1`, that of $`\mathbf{F}_2` on the simplex
$`\|x\| + \|y\| < 1`, and that of $`\mathbf{F}_4` on $`\sqrt{\|}x\| + \sqrt{\|}y\| < 1`. Each
reciprocal Gamma factor is defined for every bottom parameter and vanishes when its shifted argument
is a nonpositive integer, so no hypothesis on the parameters is needed.

The proof bounds the coefficients. For every $`\sigma > 1`, $`\|(a)_k\| \le C \sigma^k k!`
({name}`Complex.exists_norm_ascPochhammer_eval_le`) and $`\|1 / \Gamma(c + k)\| \le C \sigma^k / k!`
({name}`Complex.exists_norm_inv_Gamma_add_natCast_le`), so that the coefficient of $`\mathbf{F}_1`
is at most $`C \sigma^{3(m+n)}`, that of $`\mathbf{F}_3` too, that of $`\mathbf{F}_2` at most
$`C \sigma^{3(m+n)} \binom{m+n}{m}` and that of $`\mathbf{F}_4` at most
$`C \sigma^{3(m+n)} \binom{m+n}{m}^2`. The binomial factors are absorbed by
$`\binom{m+n}{m} u^m v^n \le (u + v)^{m+n}`, with $`u = \|x\|`, $`v = \|y\|` for $`\mathbf{F}_2`
and, after squaring, $`u = \sqrt{\|}x\|`, $`v = \sqrt{\|}y\|` for $`\mathbf{F}_4`; a geometric
series in both indices dominates what remains.

## Main results

* {forward}`Complex.exists_norm_appellF1Coeff_le`, {forward}`Complex.exists_norm_appellF2Coeff_le`,
  {forward}`Complex.exists_norm_appellF3Coeff_le`, {forward}`Complex.exists_norm_appellF4Coeff_le`:
  the coefficient bounds.
* {forward}`Complex.summable_norm_mul_pow_mul_pow_of_forall_norm_le`: a double series with
  coefficients $`\|c_{m,n}\| \le C \sigma^{k(m+n)}` for every $`\sigma > 1` converges absolutely on
  the bidisc.
* {forward}`Complex.summable_norm_appellF1Coeff`, {forward}`Complex.summable_norm_appellF2Coeff`,
  {forward}`Complex.summable_norm_appellF3Coeff`, {forward}`Complex.summable_norm_appellF4Coeff`:
  absolute convergence on the domains.

## Attribution

The coefficient bounds follow the classical ones of B. Braams,
[bjbraams/lean-DLMF](https://github.com/bjbraams/lean-DLMF)
({url}`https://github.com/bjbraams/lean-DLMF`), the file
DLMF/GeneralizedHypergeometric/Appell/Series.lean
({forward (full := Complex.exists_norm_appellF1Coeff_le)}`exists_norm_appellF1Coeff_le` …
{forward (full := Complex.exists_norm_appellF4Coeff_le)}`exists_norm_appellF4Coeff_le`), here for
the regularized coefficients at all parameters.

## References

* NIST _Digital Library of Mathematical Functions_, 16.13.1–16.13.4,
  {url}`https://dlmf.nist.gov/16.13`.
* K. Matsumoto, _Appell and Lauricella hypergeometric functions_, Chapter 3 of T. H. Koornwinder
  and J. V. Stokman (eds.), _Encyclopedia of Special Functions: The Askey–Bateman Project_,
  Vol. II, _Multivariable Special Functions_, Cambridge University Press, 2020,
  Def. 3.2.1, p. 80.
* K. Iwasaki, H. Kimura, S. Shimomura and M. Yoshida, *From Gauss to Painlevé: A Modern Theory
  of Special Functions*, Aspects of Mathematics E16, Vieweg, 1991, Prop. 9.1.1, p. 246.
-/

public section

open scoped Nat

namespace Complex

/-! ### Coefficient bounds -/

/-- For every $`\sigma > 1`, the coefficients of $`\mathbf{F}_1` satisfy
$`\|c_{m,n}\| \le C \sigma^{3(m+n)}`. -/
theorem exists_norm_appellF1Coeff_le (a b b' c : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ, ‖appellF1Coeff a b b' c m n‖ ≤ C * σ ^ (3 * (m + n)) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  refine ⟨A * B * B' * G, by positivity, fun m n => ?_⟩
  have hΓ := hG' (m + n)
  rw [appellF1Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ (m + n) / (m + n)!) := by gcongr <;> simp only [hA', hB', hB'']
    _ = A * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) := by field_simp; ring

/-- For every $`\sigma > 1`, the coefficients of $`\mathbf{F}_2` satisfy
$`\|c_{m,n}\| \le C \sigma^{3(m+n)} \binom{m+n}{m}`. -/
theorem exists_norm_appellF2Coeff_le (a b b' c c' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖appellF2Coeff a b b' c c' m n‖ ≤ C * σ ^ (3 * (m + n)) * (m + n).choose m := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  obtain ⟨G', hG'0, hG''⟩ := exists_norm_inv_Gamma_add_natCast_le c' hσ
  refine ⟨A * B * B' * G * G', by positivity, fun m n => ?_⟩
  have hΓ := hG' m
  have hΓ' := hG'' n
  rw [appellF2Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ m / m !) * (G' * σ ^ n / n !) := by gcongr <;> simp only [hA', hB', hB'']
    _ = A * B * B' * G * G' * σ ^ (3 * (m + n)) * (m + n)! := by field_simp; ring
    _ = _ := by rw [Nat.cast_add_choose]; field_simp

/-- For every $`\sigma > 1`, the coefficients of $`\mathbf{F}_3` satisfy
$`\|c_{m,n}\| \le C \sigma^{3(m+n)}`. -/
theorem exists_norm_appellF3Coeff_le (a a' b b' c : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ, ‖appellF3Coeff a a' b b' c m n‖ ≤ C * σ ^ (3 * (m + n)) := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨A', hA'0, hA''⟩ := exists_norm_ascPochhammer_eval_le a' hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨B', hB'0, hB''⟩ := exists_norm_ascPochhammer_eval_le b' hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  refine ⟨A * A' * B * B' * G, by positivity, fun m n => ?_⟩
  have hk : (0 : ℝ) < (m + n)! := by positivity
  have hΓ := hG' (m + n)
  have hf : (m ! * n ! : ℝ) ≤ (m + n)! := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  rw [appellF3Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ m * m ! * (A' * σ ^ n * n !) * (B * σ ^ m * m !) * (B' * σ ^ n * n !) *
        (G * σ ^ (m + n) / (m + n)!) := by gcongr <;> simp only [hA', hA'', hB', hB'']
    _ = A * A' * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) * ((m ! * n !) / (m + n)!) := by
        field_simp; ring
    _ ≤ A * A' * B * B' * G * σ ^ (3 * (m + n)) * (m ! * n !) * 1 := by
        gcongr
        exact div_le_one_of_le₀ hf hk.le
    _ = _ := by ring

/-- For every $`\sigma > 1`, the coefficients of $`\mathbf{F}_4` satisfy
$`\|c_{m,n}\| \le C \sigma^{3(m+n)} \binom{m+n}{m}^2`. -/
theorem exists_norm_appellF4Coeff_le (a b c c' : ℂ) {σ : ℝ} (hσ : 1 < σ) :
    ∃ C, 0 ≤ C ∧ ∀ m n : ℕ,
      ‖appellF4Coeff a b c c' m n‖ ≤ C * σ ^ (3 * (m + n)) * ((m + n).choose m) ^ 2 := by
  obtain ⟨A, hA, hA'⟩ := exists_norm_ascPochhammer_eval_le a hσ
  obtain ⟨B, hB, hB'⟩ := exists_norm_ascPochhammer_eval_le b hσ
  obtain ⟨G, hG, hG'⟩ := exists_norm_inv_Gamma_add_natCast_le c hσ
  obtain ⟨G', hG'0, hG''⟩ := exists_norm_inv_Gamma_add_natCast_le c' hσ
  refine ⟨A * B * G * G', by positivity, fun m n => ?_⟩
  have hΓ := hG' m
  have hΓ' := hG'' n
  rw [appellF4Coeff_def, norm_div]
  simp only [norm_mul, norm_natCast]
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ A * σ ^ (m + n) * (m + n)! * (B * σ ^ (m + n) * (m + n)!) *
        (G * σ ^ m / m !) * (G' * σ ^ n / n !) := by gcongr <;> simp only [hA', hB']
    _ = A * B * G * G' * σ ^ (3 * (m + n)) * ((m + n)! * (m + n)!) / (m ! * n !) := by
        field_simp; ring
    _ = _ := by rw [Nat.cast_add_choose]; field_simp

/-! ### Absolute convergence -/

/-- A double series whose coefficients satisfy $`\|c_{m,n}\| \le C \sigma^{k(m+n)}` for every
$`\sigma > 1` (with $`C` depending on $`\sigma`) converges absolutely on the bidisc
$`\max(\|x\|, \|y\|) < 1`. -/
theorem summable_norm_mul_pow_mul_pow_of_forall_norm_le (c : ℕ → ℕ → ℂ) (k : ℕ)
    (hc : ∀ σ : ℝ, 1 < σ → ∃ C, ∀ m n : ℕ, ‖c m n‖ ≤ C * σ ^ (k * (m + n))) {x y : ℂ}
    (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖c p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellBidisc] at h
  obtain ⟨σ, hσ, hσt⟩ := TauCeti.exists_one_lt_pow_mul_lt (max_lt h.1 h.2) k
  obtain ⟨C, hC⟩ := hc σ hσ
  have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 0)
  have h0 : 0 ≤ σ ^ k * max ‖x‖ ‖y‖ := by positivity
  refine TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow (C := C) h0 hσt h0 hσt
    fun m n => ?_
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (k * (m + n)) * max ‖x‖ ‖y‖ ^ m * max ‖x‖ ‖y‖ ^ n := by
        gcongr
        exacts [hC m n, le_max_left _ _, le_max_right _ _]
    _ = _ := by ring

/-- DLMF 16.13.1: for all parameters, the series of $`\mathbf{F}_1` converges absolutely on the
bidisc $`\max(\|x\|, \|y\|) < 1`. -/
theorem summable_norm_appellF1Coeff (a b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖appellF1Coeff a b b' c p.1 p.2 * x ^ p.1 * y ^ p.2‖ :=
  summable_norm_mul_pow_mul_pow_of_forall_norm_le _ 3
    (fun _ hσ => (exists_norm_appellF1Coeff_le a b b' c hσ).imp fun _ hC => hC.2) h

/-- DLMF 16.13.2: for all parameters, the series of $`\mathbf{F}_2` converges absolutely on the
simplex $`\|x\| + \|y\| < 1`. -/
theorem summable_norm_appellF2Coeff (a b b' c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellSimplex) :
    Summable fun p : ℕ × ℕ => ‖appellF2Coeff a b b' c c' p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellSimplex] at h
  obtain ⟨σ, hσ, hσt⟩ := TauCeti.exists_one_lt_pow_mul_lt h 3
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF2Coeff_le a b b' c c' hσ
  have h0 : 0 ≤ σ ^ 3 * (‖x‖ + ‖y‖) := by positivity
  refine TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow (C := C) h0 hσt h0 hσt
    fun m n => ?_
  have hb := TauCeti.choose_mul_pow_mul_pow_le_add_pow (u := σ ^ 3 * ‖x‖) (v := σ ^ 3 * ‖y‖)
    (by positivity) (by positivity) m n
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * (m + n).choose m * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exact hC' m n
    _ = C * ((m + n).choose m * (σ ^ 3 * ‖x‖) ^ m * (σ ^ 3 * ‖y‖) ^ n) := by ring
    _ ≤ C * (σ ^ 3 * ‖x‖ + σ ^ 3 * ‖y‖) ^ (m + n) := by gcongr
    _ = _ := by ring

/-- DLMF 16.13.3: for all parameters, the series of $`\mathbf{F}_3` converges absolutely on the
bidisc $`\max(\|x\|, \|y\|) < 1`. -/
theorem summable_norm_appellF3Coeff (a a' b b' c : ℂ) {x y : ℂ} (h : (x, y) ∈ appellBidisc) :
    Summable fun p : ℕ × ℕ => ‖appellF3Coeff a a' b b' c p.1 p.2 * x ^ p.1 * y ^ p.2‖ :=
  summable_norm_mul_pow_mul_pow_of_forall_norm_le _ 3
    (fun _ hσ => (exists_norm_appellF3Coeff_le a a' b b' c hσ).imp fun _ hC => hC.2) h

/-- DLMF 16.13.4: for all parameters, the series of $`\mathbf{F}_4` converges absolutely on
$`\sqrt{\|}x\| + \sqrt{\|}y\| < 1`. -/
theorem summable_norm_appellF4Coeff (a b c c' : ℂ) {x y : ℂ} (h : (x, y) ∈ appellF4Domain) :
    Summable fun p : ℕ × ℕ => ‖appellF4Coeff a b c c' p.1 p.2 * x ^ p.1 * y ^ p.2‖ := by
  rw [mem_appellF4Domain] at h
  set u := √‖x‖
  set v := √‖y‖
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have ht : (u + v) ^ 2 < 1 := by nlinarith
  obtain ⟨σ, hσ, hσt⟩ := TauCeti.exists_one_lt_pow_mul_lt ht 4
  obtain ⟨C, hC, hC'⟩ := exists_norm_appellF4Coeff_le a b c c' hσ
  have h0 : 0 ≤ σ ^ 4 * (u + v) ^ 2 := by positivity
  refine TauCeti.summable_norm_of_norm_le_mul_pow_mul_pow (C := C) h0 hσt h0 hσt
    fun m n => ?_
  have hb := TauCeti.choose_mul_pow_mul_pow_le_add_pow (u := σ ^ 2 * u) (v := σ ^ 2 * v)
    (by positivity) (by positivity) m n
  have hsq : (σ ^ 2 * u + σ ^ 2 * v) ^ 2 = σ ^ 4 * (u + v) ^ 2 := by ring
  have hx : ‖x‖ = u ^ 2 := (Real.sq_sqrt (norm_nonneg x)).symm
  have hy : ‖y‖ = v ^ 2 := (Real.sq_sqrt (norm_nonneg y)).symm
  simp only [norm_mul, norm_pow]
  calc _ ≤ C * σ ^ (3 * (m + n)) * ((m + n).choose m) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exact hC' m n
    _ ≤ C * σ ^ (4 * (m + n)) * ((m + n).choose m) ^ 2 * ‖x‖ ^ m * ‖y‖ ^ n := by
        gcongr
        exacts [hσ.le, by omega]
    _ = C * ((m + n).choose m * (σ ^ 2 * u) ^ m * (σ ^ 2 * v) ^ n) ^ 2 := by
        rw [hx, hy]
        ring
    _ ≤ C * ((σ ^ 2 * u + σ ^ 2 * v) ^ (m + n)) ^ 2 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm (m + n), pow_mul, hsq, pow_add]

/-! ### Sharpness of the simplex on the diagonal -/

/-- The simplex is sharp for $`\mathbf{F}_2` on the diagonal: at
$`\alpha = \beta = \beta' = \gamma = \gamma' = 1` and $`x = y`, the terms are
$`\binom{m+n}{m} x^{m+n}`, and their norms are summable exactly when $`\|x\| < 1/2`. -/
theorem summable_norm_appellF2Coeff_one_iff {x : ℂ} :
    (Summable fun p : ℕ × ℕ => ‖appellF2Coeff 1 1 1 1 1 p.1 p.2 * x ^ p.1 * x ^ p.2‖) ↔
      ‖x‖ < 2⁻¹ := by
  refine ⟨fun h => ?_, fun h => summable_norm_appellF2Coeff 1 1 1 1 1 (by
    rw [mem_appellSimplex]; linarith)⟩
  -- Summing over the antidiagonals `m + n = k` gives the terms `(2‖x‖)ᵏ`, which tend to `0`.
  have hk := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.2 h).sigma' fun k =>
    (hasSum_fintype _).summable
  simp only [tsum_fintype (L := .unconditional _),
    Function.comp_def, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply] at hk
  have hterm (k : ℕ) : ∑ q : Finset.antidiagonal k,
      ‖appellF2Coeff 1 1 1 1 1 (q : ℕ × ℕ).1 (q : ℕ × ℕ).2 * x ^ (q : ℕ × ℕ).1 *
        x ^ (q : ℕ × ℕ).2‖ = (2 * ‖x‖) ^ k := by
    rw [Finset.sum_coe_sort (Finset.antidiagonal k) fun q : ℕ × ℕ =>
      ‖appellF2Coeff 1 1 1 1 1 q.1 q.2 * x ^ q.1 * x ^ q.2‖, two_mul, add_pow']
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mem_antidiagonal] at hq
    simp only [appellF2Coeff_one, norm_mul, norm_natCast, norm_pow, nsmul_eq_mul, hq]
    ring
  simp only [hterm] at hk
  have ht := summable_geometric_iff_norm_lt_one.mp hk
  rw [Real.norm_of_nonneg (by positivity)] at ht
  linarith

end Complex
