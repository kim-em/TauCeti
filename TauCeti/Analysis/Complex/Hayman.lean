/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.OfScalars
public import TauCeti.Analysis.Complex.PowerSeries.Moments
import TauCeti.Analysis.Complex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hayman's saddle-point quantities

For a function $`G` on the complex plane, Hayman's saddle-point quantities on the positive axis are
$`a(r) = r G'(r)/G(r)` ({forward}`TauCeti.haymanA`, the real part of that quotient) and
$`b(r) = r a'(r)` ({forward}`TauCeti.haymanB`); {forward_lean}`TauCeti.leftNhdsRadius ρ` is the
filter of real $`r \to \rho^-` for a radius $`\rho \in (0, \infty]`, equal to {name}`Filter.atTop`
for $`\rho = \infty` ({forward}`TauCeti.leftNhdsRadius_top`) and to $`\mathcal{N}[<] R` at a
positive finite radius $`R` ({forward}`TauCeti.leftNhdsRadius_ofReal`,
{forward}`TauCeti.leftNhdsRadius_coe`); the intervals $`R < r < \rho` with $`0 \le R < \rho` form a
basis of it ({forward}`TauCeti.hasBasis_leftNhdsRadius`).

When $`G(z) = \sum a_n z^n` on the disc of radius $`\rho` with real $`a_n`, $`G` is real at the real
points $`r` of the disc, with $`r G'(r) = \sum n a_n r^n` by termwise differentiation
({name}`TauCeti.ofReal_mul_deriv_eq_tsum` in {module}`TauCeti.Analysis.Analytic.OfScalars`). For
$`a_n \ge 0`, $`r \ge 0` and $`G(r) \ne 0`, $`a(r)` is the mean of the Boltzmann law
$`n \mapsto a_n r^n / G(r)` ({forward}`TauCeti.haymanA_eq_tsum_div`). If $`a_n \ge 0` and two
coefficients are nonzero, $`a` is strictly increasing on $`(0, \rho)`
({forward}`TauCeti.haymanA_strictMonoOn`): for $`r < s`, the difference
$`(\sum n a_n s^n)(\sum a_m r^m) - (\sum n a_n r^n)(\sum a_m s^m)` is a double series whose
symmetrization $`\frac{1}{2} \sum a_n a_m (n - m)(s^n r^m - r^n s^m)` has nonnegative terms,
positive at the two nonzero coefficients ({name}`TauCeti.tsum_natCast_mul_mul_pow_mul_tsum_lt`). For
$`a_n \ge 0`, the saddle-point bound is $`a_n \le G(r)/r^n` at every $`r > 0` where the series
converges ({name}`TauCeti.le_div_pow_of_hasSum` in
{module}`TauCeti.Analysis.Complex.PowerSeries.Moments`).

## Main definitions

* {forward}`TauCeti.leftNhdsRadius`: the filter of $`r \to \rho^-`.
* {forward}`TauCeti.haymanA`: Hayman's $`a(r) = \operatorname{Re} (r G'(r)/G(r))`.
* {forward}`TauCeti.haymanB`: Hayman's $`b(r) = r a'(r)`.

## Main results

* {forward}`TauCeti.hasBasis_leftNhdsRadius`, {forward}`TauCeti.mem_leftNhdsRadius_iff`: basis and
  membership for the filter $`r \to \rho^-`.
* {forward}`TauCeti.haymanA_eq_tsum_div`: $`a(r) = (\sum n a_n r^n)/G(r)` for a power series with
  real coefficients.
* {forward}`TauCeti.haymanA_strictMonoOn`: $`a` is strictly increasing on $`(0, \rho)` for
  $`a_n \ge 0` with at least two nonzero coefficients.

## References

* P. Flajolet and R. Sedgewick, _Analytic Combinatorics_, Cambridge University Press, 2009,
  Chapter VIII: (47)–(48), p. 564; Note VIII.4, p. 550.
* R. Wong, _Asymptotic Approximations of Integrals_, Academic Press, 1989, Chapter II, § 7.
-/

public section

noncomputable section

open Filter Topology Metric
open scoped ENNReal NNReal

namespace TauCeti

/-- The filter of real $`r` tending to {lean}`ρ` from below, for $`\rho \in (0, \infty]`; it is
{name}`atTop` when $`\rho = \infty` ({forward}`TauCeti.leftNhdsRadius_top`). -/
def leftNhdsRadius (ρ : ℝ≥0∞) : Filter ℝ :=
  comap ENNReal.ofReal (𝓝[<] ρ)

/-- Hayman's $`a(r) = r G'(r)/G(r)` on the positive axis (its real part). -/
def haymanA (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  ((r : ℂ) * deriv G r / G r).re

/-- Hayman's $`b(r) = r a'(r)`. -/
def haymanB (G : ℂ → ℂ) (r : ℝ) : ℝ :=
  r * deriv (haymanA G) r

/-- Defining equation of {name}`TauCeti.leftNhdsRadius`. -/
theorem leftNhdsRadius_def (ρ : ℝ≥0∞) :
    leftNhdsRadius ρ = comap ENNReal.ofReal (𝓝[<] ρ) := (rfl)

/-- Defining equation of {name}`TauCeti.haymanA`. -/
theorem haymanA_def (G : ℂ → ℂ) (r : ℝ) : haymanA G r = ((r : ℂ) * deriv G r / G r).re := (rfl)

/-- Defining equation of {name}`TauCeti.haymanB`. -/
theorem haymanB_def (G : ℂ → ℂ) (r : ℝ) : haymanB G r = r * deriv (haymanA G) r := (rfl)

/-- For $`\rho = \infty`, $`r \to \rho^-` is $`r \to \infty`. -/
@[simp] theorem leftNhdsRadius_top : leftNhdsRadius ⊤ = atTop := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨ENNReal.tendsto_ofReal_atTop, .of_forall fun _ ↦ ENNReal.ofReal_lt_top⟩))
  obtain ⟨c, hc⟩ := mem_atTop_sets.1 ht
  refine ⟨Set.Ioi (ENNReal.ofReal (max c 0)), mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds ENNReal.ofReal_lt_top), fun x hx ↦ hc x ?_⟩
  have hx' : max c 0 < x := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx
  exact (le_max_left _ _).trans hx'.le

/-- At a positive finite radius the filter is the ordinary left neighbourhood. -/
@[simp] theorem leftNhdsRadius_ofReal {R : ℝ} (hR : 0 < R) :
    leftNhdsRadius (ENNReal.ofReal R) = 𝓝[<] R := by
  refine le_antisymm (fun t ht ↦ ?_) (tendsto_iff_comap.1 (tendsto_nhdsWithin_iff.2
    ⟨ENNReal.continuous_ofReal.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩))
  · obtain ⟨c, hc, hct⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
    refine ⟨Set.Ioo (ENNReal.ofReal (max c 0)) (ENNReal.ofReal R),
      Ioo_mem_nhdsLT ((ENNReal.ofReal_lt_ofReal_iff hR).2 (max_lt hc hR)), fun x hx ↦ hct ?_⟩
    exact ⟨(le_max_left _ _).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right _ _)).1 hx.1),
      (ENNReal.ofReal_lt_ofReal_iff hR).1 hx.2⟩
  · exact eventually_mem_nhdsWithin.mono fun _ hx ↦ (ENNReal.ofReal_lt_ofReal_iff hR).2 hx

/-- At a positive finite radius $`R : \mathbb{R}\ge0` the filter is the ordinary left neighbourhood.
-/
@[simp] theorem leftNhdsRadius_coe {R : ℝ≥0} (hR : 0 < R) :
    leftNhdsRadius R = 𝓝[<] (R : ℝ) := by
  rw [← ENNReal.ofReal_coe_nnreal, leftNhdsRadius_ofReal (NNReal.coe_pos.2 hR)]

/-- For $`\rho = 1`, $`r \to \rho^-` is the left neighbourhood of $`1`. -/
@[simp] theorem leftNhdsRadius_one : leftNhdsRadius 1 = 𝓝[<] 1 := by
  simpa using leftNhdsRadius_coe one_pos

/-- At radius $`0` there is no real $`r` with $`0 \le r < 0` to approach from, so the filter is
{lean}`(⊥ : Filter ℝ)`.
-/
@[simp] theorem leftNhdsRadius_zero : leftNhdsRadius 0 = ⊥ := by
  simp [leftNhdsRadius]

/-- Approaching a nonzero radius from below gives a nontrivial filter. -/
instance leftNhdsRadius_neBot {ρ : ℝ≥0∞} [NeZero ρ] : (leftNhdsRadius ρ).NeBot := by
  by_cases ht : ρ = ⊤
  · rw [ht, leftNhdsRadius_top]; infer_instance
  rw [← ENNReal.ofReal_toReal ht, leftNhdsRadius_ofReal (ENNReal.toReal_pos NeZero.out ht)]
  infer_instance

/-- For $`\rho \ne 0`, the sets $`\{r \mid R < r < \rho\}` with $`0 \le R < \rho` form a basis of
$`r \to \rho^-`. -/
theorem hasBasis_leftNhdsRadius {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) :
    (leftNhdsRadius ρ).HasBasis (fun R : ℝ ↦ 0 ≤ R ∧ ENNReal.ofReal R < ρ)
      fun R ↦ {r | R < r ∧ ENNReal.ofReal r < ρ} := by
  refine ((nhdsLT_basis_of_exists_lt ⟨0, pos_of_ne_zero hρ⟩).comap ENNReal.ofReal).to_hasBasis
    (fun x hx ↦ ?_) fun R hR ↦ ⟨ENNReal.ofReal R, hR.2, fun r hr ↦
      ⟨(ENNReal.ofReal_lt_ofReal_iff_of_nonneg hR.1).1 hr.1, hr.2⟩⟩
  have hx' : ENNReal.ofReal x.toReal = x := ENNReal.ofReal_toReal (ne_top_of_lt hx)
  refine ⟨x.toReal, ⟨ENNReal.toReal_nonneg, hx'.trans_lt hx⟩, fun r hr ↦ ⟨?_, hr.2⟩⟩
  exact hx'.symm.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).2 hr.1)

/-- Membership in the filter $`r \to \rho^-`, for $`\rho \ne 0`: a set belongs to it exactly when it
contains all real $`r` with $`R < r < \rho`, for some real $`0 \le R < \rho`. -/
theorem mem_leftNhdsRadius_iff {ρ : ℝ≥0∞} (hρ : ρ ≠ 0) {t : Set ℝ} :
    t ∈ leftNhdsRadius ρ ↔ ∃ R : ℝ, 0 ≤ R ∧ ENNReal.ofReal R < ρ ∧
      ∀ r, R < r → ENNReal.ofReal r < ρ → r ∈ t := by
  simp only [(hasBasis_leftNhdsRadius hρ).mem_iff, Set.subset_def, Set.mem_ofPred_eq,
    and_imp, and_assoc]

/-- Eventually, as $`r \to \rho^-`, the real argument is positive and inside the disc of radius
{lean}`ρ`. At $`\rho = 0` the filter is trivial and the statement is vacuous. -/
theorem eventually_pos_and_ofReal_lt_leftNhdsRadius (ρ : ℝ≥0∞) :
    ∀ᶠ r in leftNhdsRadius ρ, 0 < r ∧ ENNReal.ofReal r < ρ := by
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · exact (hasBasis_leftNhdsRadius hρ).mem_of_mem
      ⟨le_rfl, ENNReal.ofReal_zero.trans_lt (pos_of_ne_zero hρ)⟩

variable {a : ℕ → ℝ} {ρ : ℝ≥0∞} {G : ℂ → ℂ}

/-- For a power series with real coefficients, $`a(r) = (\sum n a_n r^n)/G(r)` at every real
{lean}`r` in the disc of radius {lean}`ρ`; for $`a_n \ge 0`, $`r \ge 0` and $`G(r) \ne 0` this is
the mean of the Boltzmann law $`n \mapsto a_n r^n/G(r)`. -/
theorem haymanA_eq_tsum_div
    (hG : ∀ z ∈ eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) {r : ℝ}
    (hz : (r : ℂ) ∈ eball (0 : ℂ) ρ) :
    haymanA G r = (∑' n : ℕ, (n : ℝ) * a n * r ^ n) / (G r).re := by
  rw [haymanA, ofReal_mul_deriv_eq_tsum hG hz, ← (hG r hz).ofReal_re_eq_of_mul_pow,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.ofReal_re]

/-- *Hayman's $`a(r)` is strictly increasing* on $`(0, \rho)` for coefficients $`a_n \ge 0`, at
least two of them nonzero (Flajolet–Sedgewick, Note VIII.4). So the saddle-point equation
$`a(r) = x` has at most one root in $`(0, \rho)`, and the roots, when they exist, increase with
$`x`. -/
theorem haymanA_strictMonoOn {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hmono : ∃ m n, m ≠ n ∧ a m ≠ 0 ∧ a n ≠ 0) {ρ : ℝ≥0∞} {G : ℂ → ℂ}
    (hG : ∀ z ∈ Metric.eball (0 : ℂ) ρ, HasSum (fun n ↦ (a n : ℂ) * z ^ n) (G z)) :
    StrictMonoOn (haymanA G) {r | 0 < r ∧ ENNReal.ofReal r < ρ} := by
  obtain ⟨m₀, n₀, hmn, hm, hn⟩ := hmono
  intro r hr s hs hrs
  have hmem {x : ℝ} (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) : (x : ℂ) ∈ eball (0 : ℂ) ρ :=
    (ofReal_mem_eball_zero_iff hx.1.le).2 hx.2
  have hS (x : ℝ) (hx : x ∈ {r | 0 < r ∧ ENNReal.ofReal r < ρ}) :
      HasSum (fun n ↦ a n * x ^ n) (G x).re ∧ 0 < (G x).re := by
    have h := (hG x (hmem hx)).re_mul_pow_ofReal
    refine ⟨h, h.tsum_eq ▸ h.summable.tsum_pos (fun n ↦ by have := ha n; have := hx.1; positivity)
      m₀ (mul_pos ((ha m₀).lt_of_ne' hm) (pow_pos hx.1 m₀))⟩
  obtain ⟨hSr, hr0⟩ := hS r hr
  obtain ⟨hSs, hs0⟩ := hS s hs
  rw [haymanA_eq_tsum_div hG (hmem hr), haymanA_eq_tsum_div hG (hmem hs),
    div_lt_div_iff₀ hr0 hs0, ← hSr.tsum_eq, ← hSs.tsum_eq]
  have hsρ := mem_eball_zero_iff.mp (hmem hs)
  have hrad := hsρ.trans_le
    (hasFPowerSeriesOnBall_of_hasSum_mul_pow (zero_le.trans_lt hsρ) hG).r_le
  exact tsum_natCast_mul_mul_pow_mul_tsum_lt ha hr.1 hrs
    (by simpa only [pow_one, Complex.norm_real, Real.norm_of_nonneg hs.1.le,
      Real.norm_of_nonneg (ha _)] using
      FormalMultilinearSeries.summable_pow_mul_norm_mul_pow_of_lt_radius _ 1 hrad) hmn hm hn

end TauCeti

end
