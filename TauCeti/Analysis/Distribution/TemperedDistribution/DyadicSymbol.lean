/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.LittlewoodPaley
import TauCeti.Analysis.Distribution.SchwartzSpace.DyadicSymbol
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Data.Nat.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Fourier multipliers of order $`m` on Littlewood–Paley blocks

A Fourier multiplier $`g(D) = \mathcal{F}^- g \mathcal{F}` whose symbol satisfies the symbol
estimates $`\|D^i g \xi\| \le C_i (1 + \|\xi\|^2)^{(m - i) / 2}` of order $`m` acts on a function
whose Fourier transform lives at frequencies $`\|\xi\| \sim R` essentially as multiplication by
$`R^m`. The main example is the Bessel potential
$`J^s = \mathcal{F}^- (1 + \|\xi\|^2)^{s / 2} \mathcal{F}` of order $`s`. This file makes that
precise at the level of convolution kernels, and deduces the localized estimates

$`\|g(D) \Delta_j u\|_p \le C 2^{jm} \|\Delta_j u\|_p`, $`1 \le p \le \infty`,

for the inhomogeneous Littlewood–Paley blocks $`\Delta_j` with a constant independent of $`j` and
$`p`. These estimates compare the Bessel-potential spaces $`H^{s,p}` with the Besov spaces
$`B^s_{p,q}`, whose norms are weighted sequence norms of the $`\|\Delta_j u\|_p`, and they make
$`g(D)` lower the Besov smoothness by $`m`.

* {forward}`ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq`: the symbol-level statement.
  There is $`C` such that for every $`j` some Schwartz function $`\sigma_j` agrees with $`g` on the
  support of the piece $`\psi_j`, $`\sigma_j \psi_j = g \psi_j`, with
  $`\|\mathcal{F}^- \sigma_j\|_1 \le C W 2^{jm}`; for the Bessel symbol this is
  {forward}`ContDiffBump.exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul`. Being
  a statement about symbols, it also applies to Fourier series, where the symbols are sampled at the
  integer points.
* {forward}`TemperedDistribution.exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq`: there
  is $`C` such that for every $`j` the operator $`g(D) \Delta_j` factors as
  $`T_{\sigma_j} \Delta_j`, where $`T_{\sigma_j}` is the Fourier multiplier by a Schwartz symbol
  $`\sigma_j` whose kernel satisfies $`\|\mathcal{F}^- \sigma_j\|_1 \le C W 2^{jm}` when $`W` is a
  constant in the symbol estimates of $`g` of order at most $`\dim E + 1`; $`C` depends neither on
  $`g` nor on $`W`. The symbol is $`\sigma_j = \Psi_j g` for the enlarged cutoff $`\Psi_j`
  ({name}`ContDiffBump.enlargedLittlewoodPaley`), which equals $`1` on the support of the piece
  $`\psi_j`. The kernel bound is {name}`TauCeti.exists_integral_norm_fourierInv_cutoff_smul_le`
  applied at the scale $`R = 2^j`.
* {forward}`TemperedDistribution.exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le`:
  the localized estimates themselves. A Fourier multiplier with Schwartz symbol $`\sigma` is the
  convolution with $`\mathcal{F}^- \sigma`, so Young's inequality bounds it on every $`L^p` by
  $`\|\mathcal{F}^- \sigma\|_1`; applied to $`\Delta_j u`, the factorization gives
  $`\|g(D) \Delta_j u\|_p \le C W 2^{jm} \|\Delta_j u\|_p` whenever $`\Delta_j u` is an $`L^p`
  function. Summing over the finite window $`[j + 1 - L, j + L)` gives the corresponding $`L^p`
  estimate on enlarged Littlewood–Paley blocks
  ({forward}`TemperedDistribution.exists_fourierMultiplierCLM_enlargedLittlewoodPaleyBlock_eq_and_norm_le`).
* {forward}`TemperedDistribution.exists_besselPotential_compL_littlewoodPaleyBlock_eq`,
  {forward}`TemperedDistribution.exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le`, and
  {forward}`TemperedDistribution.exists_besselPotential_enlargedLittlewoodPaleyBlock_eq_and_norm_le`:
  the corresponding statements for the Bessel potential $`J^s`, whose symbol is of order $`s`
  ({name}`TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le`).
* {forward}`TemperedDistribution.exists_besselPotential_eq_and_norm_le_of_isVanishingOn`: the same
  estimate $`\|J^s v\|_p \le C 2^{js} \|v\|_p` for any $`v \in L^p` whose Fourier transform lives in
  a dyadic annulus $`2^j a \le \|\xi\| \le 2^j b` (in the ball of radius $`b` when $`j = 0`). Such a
  $`v` is the sum of boundedly many of its blocks, of index near $`j`, so this follows from the
  block estimate.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces: An Introduction_, Lemma 6.2.1.
* H. Bahouri, J.-Y. Chemin and R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Lemma 2.2 and Proposition 2.78.
-/

public section

open scoped FourierTransform SchwartzMap LineDeriv ContDiff ENNReal
open FourierTransform MeasureTheory Metric Module

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The symbol $`(1 + \|\xi\|^2)^{s / 2}` of the Bessel potential of order {lean}`s` has temperate
growth and the symbol estimates of order {lean}`s` up to order {lean}`finrank ℝ E + 1`, with a
common constant. -/
private theorem hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (s : ℝ) :
    (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth ∧
      ∃ W, ∀ i ≤ finrank ℝ E + 1, ∀ ξ : E,
        ‖iteratedFDeriv ℝ i (fun ξ : E ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) ξ‖ ≤
          W * (1 + ‖ξ‖ ^ 2) ^ ((s - i) / 2) :=
  ⟨TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _,
    TauCeti.exists_forall_norm_iteratedFDeriv_le_mul_one_add_norm_sq_rpow fun i _ ↦
      TauCeti.exists_norm_iteratedFDeriv_ofReal_one_add_norm_sq_rpow_half_le s i⟩

namespace ContDiffBump

variable (φ : ContDiffBump (0 : E))

/-- *Symbols on the Littlewood–Paley pieces.* For every real {lean}`m` there is a constant $`C` with
the following property. Let $`g` be a smooth function with the symbol estimates
$`\|D^i g \xi\| \le W (1 + \|\xi\|^2)^{(m - i) / 2}` of order {lean}`m` for $`i \le n + 1`, where
$`n = \dim E`. For every $`j` there is a Schwartz function $`\sigma_j` that agrees with $`g` on the
support of the piece $`\psi_j`, $`\sigma_j \psi_j = g \psi_j`, and whose kernel satisfies

$`\int \|\mathcal{F}^- \sigma_j(x)\| \, dx \le C W 2^{jm}`.

The symbol is $`\sigma_j = \Psi_j g` for the enlarged cutoff $`\Psi_j`
({name}`ContDiffBump.enlargedLittlewoodPaley`), which equals $`1` on the support of $`\psi_j`. -/
theorem exists_mul_inhomogeneousLittlewoodPaley_eq (m : ℝ) :
    ∃ C, ∀ {g : E → ℂ} {W : ℝ}, ContDiff ℝ ∞ g →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
        (∀ ξ, σ ξ * φ.inhomogeneousLittlewoodPaley j ξ =
          g ξ * φ.inhomogeneousLittlewoodPaley j ξ) ∧
          ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * W * (2 ^ j) ^ m := by
  obtain ⟨L, hL⟩ := φ.exists_inhomogeneousLittlewoodPaley_mul_eq_zero φ
  choose B _ hB using fun k : ℕ ↦ φ.exists_norm_iteratedFDeriv_enlargedLittlewoodPaley_le L k
  obtain ⟨a, b, ha, hab⟩ := φ.exists_one_add_norm_sq_le_of_mem_tsupport_enlargedLittlewoodPaley L
  obtain ⟨C, hC⟩ := TauCeti.exists_integral_norm_fourierInv_cutoff_smul_le (E := E) (H := ℂ) m
    (N := finrank ℝ E + 1) (by omega) (b := b) ha B
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  -- The symbol `σⱼ = Ψⱼ g`.
  set χ : E → ℝ := φ.enlargedLittlewoodPaley L j
  have hχ : ContDiff ℝ ∞ χ := φ.contDiff_enlargedLittlewoodPaley L j
  set σ : 𝓢(E, ℂ) :=
    ((φ.hasCompactSupport_enlargedLittlewoodPaley L j).smul_right (f' := g)).toSchwartzMap
      (hχ.smul hg)
  have hσ : ⇑σ = fun ξ ↦ χ ξ • g ξ := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  refine ⟨σ, fun ξ ↦ ?_, ?_⟩
  · -- `Ψⱼ ψⱼ = ψⱼ`.
    have h : (χ ξ : ℂ) * φ.inhomogeneousLittlewoodPaley j ξ = φ.inhomogeneousLittlewoodPaley j ξ :=
      mod_cast φ.enlargedLittlewoodPaley_mul_inhomogeneousLittlewoodPaley hL j ξ
    simp only [hσ, Complex.real_smul]
    linear_combination g ξ * h
  · rw [hσ]
    exact hC g W hg hgW (2 ^ j) χ (by positivity) hχ (hab j) fun k _ ξ ↦ hB k j ξ

/-- *The Bessel symbol on the Littlewood–Paley pieces.* For every real {lean}`s` there is a constant
$`C` such that for every $`j` some Schwartz function $`\sigma_j` agrees with the symbol
$`(1 + \|\xi\|^2)^{s / 2}` of the Bessel potential $`J^s` on the support of the piece $`\psi_j`,
$`\sigma_j \psi_j = (1 + \|\xi\|^2)^{s / 2} \psi_j`, and has kernel bounded by

$`\int \|\mathcal{F}^- \sigma_j(x)\| \, dx \le C 2^{js}`. -/
theorem exists_mul_inhomogeneousLittlewoodPaley_eq_one_add_norm_sq_rpow_mul (s : ℝ) :
    ∃ C, ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
      (∀ ξ, σ ξ * φ.inhomogeneousLittlewoodPaley j ξ =
        (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) * φ.inhomogeneousLittlewoodPaley j ξ) ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * (2 ^ j) ^ s := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  exact ⟨C * W, hC hg.1 hW⟩

end ContDiffBump

namespace TemperedDistribution

variable [NormedSpace ℂ F] (φ : ContDiffBump (0 : E))

/-- *Fourier multipliers on Littlewood–Paley blocks.* For every real {lean}`m` there is a constant
$`C` with the following property. Let $`g` be a function of temperate growth with the symbol
estimates $`\|D^i g \xi\| \le W (1 + \|\xi\|^2)^{(m - i) / 2}` of order {lean}`m` for
$`i \le n + 1`, where $`n = \dim E`. For every $`j` the Fourier multiplier $`g(D)`, applied after
the Littlewood–Paley block $`\Delta_j`, is the Fourier multiplier by a Schwartz symbol $`\sigma_j`
applied after $`\Delta_j`, where the kernel of $`\sigma_j` satisfies

$`\int \|\mathcal{F}^- \sigma_j(x)\| \, dx \le C W 2^{jm}`.

The symbol $`\sigma_j` is $`g` cut off to the frequencies of $`\Delta_j` by the enlarged cutoff
$`\Psi_j`, and the factorization $`g(D) \Delta_j = T_{\sigma_j} \Delta_j` holds because
$`\Psi_j \psi_j = \psi_j`. -/
theorem exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (m : ℝ) :
    ∃ C, ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
        fourierMultiplierCLM F g ∘L littlewoodPaleyBlock F φ j =
            fourierMultiplierCLM F σ ∘L littlewoodPaleyBlock F φ j ∧
          ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * W * (2 ^ j) ^ m := by
  obtain ⟨C, hC⟩ := φ.exists_mul_inhomogeneousLittlewoodPaley_eq m
  refine ⟨C, fun {g W} hg hgW j ↦ ?_⟩
  obtain ⟨σ, hσ, hσC⟩ := hC hg.1 hgW j
  refine ⟨σ, ?_, hσC⟩
  -- Both sides are Fourier multipliers; their symbols agree since `σⱼ ψⱼ = g ψⱼ`.
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) hg,
    fourierMultiplierCLM_compL_fourierMultiplierCLM
      (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) σ.hasTemperateGrowth]
  congr 1
  funext ξ
  simp only [Pi.mul_apply]
  linear_combination -(hσ ξ)

/-- *Fourier multipliers of Littlewood–Paley blocks in $`L^p`.* For every real {lean}`m` there is a
constant $`C \ge 0`, depending only on {lean}`m` and {lean}`φ`, with the following property. Let
$`g` be a function of temperate growth with the symbol estimates
$`\|D^i g \xi\| \le W (1 + \|\xi\|^2)^{(m - i) / 2}` of order {lean}`m` for $`i \le n + 1`, where
$`n = \dim E`, and let $`1 \le p \le \infty`. If the block $`\Delta_j u` of a tempered distribution
$`u` is an $`L^p` function $`f`, then $`g(D) \Delta_j u` is an $`L^p` function $`h` with

$`\|h\|_p \le C W 2^{jm} \|f\|_p`. -/
theorem exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ j u = f →
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (littlewoodPaleyBlock F φ j u) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (F := F) φ m
  refine ⟨max C 0, le_max_right _ _, fun {g W} hg hgW {p} _ j u f hf ↦ ?_⟩
  have hW : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgW 0 (Nat.zero_le _))
  obtain ⟨σ, hσ, hσC⟩ := hC hg hgW j
  obtain ⟨h, hh, hhf⟩ := exists_fourierMultiplierCLM_eq_and_norm_le σ f
  refine ⟨h, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_apply, hσ, ContinuousLinearMap.comp_apply, hf, hh]
  · have h2 : ((2 : ℝ) ^ j) ^ m = 2 ^ (m * j) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    calc ‖h‖ ≤ (∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖) * ‖f‖ := hhf
      _ ≤ max C 0 * W * 2 ^ (m * j) * ‖f‖ := by
        rw [← h2]
        gcongr
        exact hσC.trans (by gcongr; exact le_max_left _ _)

/-- *Fourier multipliers of enlarged Littlewood–Paley blocks in $`L^p`.* For every width {lean}`L`
and every real {lean}`m` there is a constant $`C \ge 0`, depending only on {lean}`m`, {lean}`φ`, and
{lean}`L`, with the following property. Let $`g` be a function of temperate growth with the symbol
estimates $`\|D^i g \xi\| \le W (1 + \|\xi\|^2)^{(m - i) / 2}` of order {lean}`m` for
$`i \le n + 1`, where $`n = \dim E`. For every $`1 \le p \le \infty`, every $`j`, and every
$`f \in L^p`, the distribution $`g(D) \Delta'_j f` is an $`L^p` function $`h` with

$`\|h\|_p \le C W 2^{jm} \|f\|_p`. -/
theorem exists_fourierMultiplierCLM_enlargedLittlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (L : ℕ) (m : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g : E → ℂ} {W : ℝ}, g.HasTemperateGrowth →
      (∀ i ≤ finrank ℝ E + 1, ∀ ξ,
        ‖iteratedFDeriv ℝ i g ξ‖ ≤ W * (1 + ‖ξ‖ ^ 2) ^ ((m - i) / 2)) →
      ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ h : Lp F p (volume : Measure E),
        fourierMultiplierCLM F g (enlargedLittlewoodPaleyBlock F φ L j (f : 𝓢'(E, F))) = h ∧
          ‖h‖ ≤ C * W * 2 ^ (m * j) * ‖f‖ := by
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₁, hC₁, hJ⟩ :=
    exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ m
  set K : ℝ := C₁ * 2 ^ (|m| * L) * max C₀ 0
  refine ⟨2 * L * K, by positivity, fun {g W} hg hgW {p} _ j f ↦ ?_⟩
  have hW : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hgW 0 (Nat.zero_le _))
  choose u hu huC using fun k ↦ hC₀ (p := p) k f
  choose h hh hhC using fun k ↦ hJ hg hgW (p := p) k (f : 𝓢'(E, F)) (u k) (hu k)
  refine ⟨∑ k ∈ Finset.Ico (j + 1 - L) (j + L), h k, ?_, ?_⟩
  · rw [enlargedLittlewoodPaleyBlock_eq_sum_Ico, _root_.sum_apply, map_sum,
      Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hh k
  · have hhk (k : ℕ) (hk : k ∈ Finset.Ico (j + 1 - L) (j + L)) :
        ‖h k‖ ≤ K * W * 2 ^ (m * j) * ‖f‖ := by
      have hk' : k ∈ Finset.Ico (j - L) (j + L) :=
        Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hk).1; omega, (Finset.mem_Ico.1 hk).2⟩
      calc ‖h k‖ ≤ C₁ * W * 2 ^ (m * k) * ‖u k‖ := hhC k
        _ ≤ C₁ * W * (2 ^ (|m| * L) * 2 ^ (m * j)) * (max C₀ 0 * ‖f‖) := by
          gcongr
          · exact Real.rpow_mul_natCast_le_of_mem_Ico one_le_two m hk'
          · exact (huC k).trans (by gcongr; exact le_max_left _ _)
        _ = K * W * 2 ^ (m * j) * ‖f‖ := by ring
    calc ‖∑ k ∈ Finset.Ico (j + 1 - L) (j + L), h k‖
        ≤ ∑ _ ∈ Finset.Ico (j + 1 - L) (j + L), K * W * 2 ^ (m * j) * ‖f‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hhk)
      _ = (Finset.Ico (j + 1 - L) (j + L)).card * (K * W * 2 ^ (m * j) * ‖f‖) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * L * (K * W * 2 ^ (m * j) * ‖f‖) := by
          gcongr
          exact_mod_cast Nat.card_Ico_add_le_two_mul_of_sub_le j L
            (Nat.sub_le_sub_right (Nat.le_add_right j 1) L)
      _ = 2 * L * K * W * 2 ^ (m * j) * ‖f‖ := by ring

/-- *Bessel potentials on Littlewood–Paley blocks.* There is a constant $`C` such that for every
$`j` the Bessel potential $`J^s` of order {lean}`s`, applied after the Littlewood–Paley block
$`\Delta_j`, is the Fourier multiplier by a Schwartz symbol $`\sigma_j` applied after $`\Delta_j`,
where the kernel of $`\sigma_j` satisfies

$`\int \|\mathcal{F}^- \sigma_j(x)\| \, dx \le C 2^{js}`. -/
theorem exists_besselPotential_compL_littlewoodPaleyBlock_eq (s : ℝ) :
    ∃ C, ∀ j : ℕ, ∃ σ : 𝓢(E, ℂ),
      besselPotential E F s ∘L littlewoodPaleyBlock F φ j =
          fourierMultiplierCLM F σ ∘L littlewoodPaleyBlock F φ j ∧
        ∫ x, ‖𝓕⁻ (σ : E → ℂ) x‖ ≤ C * (2 ^ j) ^ s := by
  obtain ⟨C, hC⟩ := exists_fourierMultiplierCLM_compL_littlewoodPaleyBlock_eq (F := F) φ s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  exact ⟨C * W, hC hg hW⟩

/-- *Bessel potentials of Littlewood–Paley blocks in $`L^p`.* There is a constant $`C \ge 0`,
depending only on {lean}`s` and {lean}`φ`, such that for every $`1 \le p \le \infty` and every $`j`:
if the block $`\Delta_j u` of a tempered distribution $`u` is an $`L^p` function $`f`, then
$`J^s \Delta_j u` is an $`L^p` function $`g` with

$`\|g\|_p \le C 2^{js} \|f\|_p`. -/
theorem exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F] (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (u : 𝓢'(E, F))
      (f : Lp F p (volume : Measure E)), littlewoodPaleyBlock F φ j u = f →
      ∃ g : Lp F p (volume : Measure E),
        besselPotential E F s (littlewoodPaleyBlock F φ j u) = g ∧
          ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_fourierMultiplierCLM_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  have hW0 : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _))
  exact ⟨C * W, by positivity, hC hg hW⟩

/-- *Bessel potentials of enlarged Littlewood–Paley blocks in $`L^p`.* For every width {lean}`L`,
there is a constant $`C \ge 0`, depending only on {lean}`s`, {lean}`φ`, and {lean}`L`, such that for
every $`1 \le p \le \infty`, every $`j`, and every $`f \in L^p`, the distribution $`J^s \Delta'_j f`
is an $`L^p` function $`g` with

$`\|g\|_p \le C 2^{js} \|f\|_p`. -/
theorem exists_besselPotential_enlargedLittlewoodPaleyBlock_eq_and_norm_le [CompleteSpace F]
    (L : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (f : Lp F p (volume : Measure E)),
      ∃ g : Lp F p (volume : Measure E),
        besselPotential E F s (enlargedLittlewoodPaleyBlock F φ L j (f : 𝓢'(E, F))) = g ∧
          ‖g‖ ≤ C * 2 ^ (s * j) * ‖f‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_fourierMultiplierCLM_enlargedLittlewoodPaleyBlock_eq_and_norm_le (F := F) φ L s
  obtain ⟨hg, W, hW⟩ := hasTemperateGrowth_and_exists_norm_iteratedFDeriv_besselSymbol_le (E := E) s
  have hW0 : 0 ≤ W :=
    TauCeti.nonneg_of_forall_norm_le_mul_one_add_norm_sq_rpow (hW 0 (Nat.zero_le _))
  exact ⟨C * W, by positivity, hC hg hW⟩

open Distribution in
/-- *Bessel potentials on a dyadic annulus.* For $`t : \mathbb{R}`, $`a > 0` and every {lean}`b`
there is a constant $`C \ge 0`, depending only on {lean}`t`, {lean}`a` and {lean}`b`, with the
following property. Let $`1 \le p \le \infty` and let $`v \in L^p` have Fourier transform vanishing
outside the closed ball of radius $`2^j b` and, when $`j > 0`, on the open ball of radius $`2^j a`.
Then $`J^t v` is an $`L^p` function $`g` with

$`\|g\|_p \le C 2^{jt} \|v\|_p`. -/
theorem exists_besselPotential_eq_and_norm_le_of_isVanishingOn [CompleteSpace F] (t : ℝ) {a : ℝ}
    (ha : 0 < a) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j : ℕ) (v : Lp F p (volume : Measure E)),
      IsVanishingOn (𝓕 (v : 𝓢'(E, F)) : 𝓢'(E, F)) (closedBall 0 (2 ^ j * b))ᶜ →
        (0 < j → IsVanishingOn (𝓕 (v : 𝓢'(E, F)) : 𝓢'(E, F)) (ball 0 (2 ^ j * a))) →
          ∃ g : Lp F p (volume : Measure E),
            besselPotential E F t v = g ∧ ‖g‖ ≤ C * 2 ^ (t * j) * ‖v‖ := by
  -- Cut `v` into the blocks of any fixed bump function.
  let φ : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨L, hL⟩ := exists_littlewoodPaleyBlock_eq_zero_of_isVanishingOn_annulus (F := F) φ ha b
  obtain ⟨C₀, hC₀⟩ := exists_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ
  obtain ⟨C₁, hC₁, hJ⟩ := exists_besselPotential_littlewoodPaleyBlock_eq_and_norm_le (F := F) φ t
  set K : ℝ := C₁ * 2 ^ (|t| * L) * max C₀ 0
  refine ⟨2 * L * K, by positivity, fun {p} _ j v hb ha' ↦ ?_⟩
  -- Only the blocks `Δₖ v` with `j - L ≤ k < j + L` survive, so `v` is their sum.
  have hv : ∑ k ∈ Finset.Ico (j - L) (j + L), littlewoodPaleyBlock F φ k (v : 𝓢'(E, F)) = v :=
    sum_littlewoodPaleyBlock_eq_self φ _ fun k hk ↦ hL j k _ hb ha' <| by
      rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hk
      omega
  choose f hf hfC using fun k ↦ hC₀ (p := p) k v
  choose g hg hgC using fun k ↦ hJ (p := p) k (v : 𝓢'(E, F)) (f k) (hf k)
  refine ⟨∑ k ∈ Finset.Ico (j - L) (j + L), g k, ?_, ?_⟩
  · rw [← hv, map_sum, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hg k
  -- Each surviving block costs `2^{kt} ≤ 2^{|t| L} 2^{jt}`, and there are at most `2 L` of them.
  have hgk (k : ℕ) (hk : k ∈ Finset.Ico (j - L) (j + L)) :
      ‖g k‖ ≤ K * 2 ^ (t * j) * ‖v‖ := by
    calc ‖g k‖ ≤ C₁ * 2 ^ (t * k) * ‖f k‖ := hgC k
      _ ≤ C₁ * (2 ^ (|t| * L) * 2 ^ (t * j)) * (max C₀ 0 * ‖v‖) := by
        gcongr
        · exact Real.rpow_mul_natCast_le_of_mem_Ico one_le_two t hk
        · exact (hfC k).trans (by gcongr; exact le_max_left C₀ 0)
      _ = K * 2 ^ (t * j) * ‖v‖ := by ring
  calc ‖∑ k ∈ Finset.Ico (j - L) (j + L), g k‖
      ≤ ∑ k ∈ Finset.Ico (j - L) (j + L), K * 2 ^ (t * j) * ‖v‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hgk)
    _ = (Finset.Ico (j - L) (j + L)).card * (K * 2 ^ (t * j) * ‖v‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * L * (K * 2 ^ (t * j) * ‖v‖) := by
        gcongr
        exact_mod_cast Nat.card_Ico_add_le_two_mul_of_sub_le j L le_rfl
    _ = 2 * L * K * 2 ^ (t * j) * ‖v‖ := by ring

end TemperedDistribution
