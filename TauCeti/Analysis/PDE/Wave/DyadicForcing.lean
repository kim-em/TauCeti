/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.HomogeneousLittlewoodPaley
public import TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz
import Mathlib.Order.Filter.AtTopBot.Interval
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.SpecificLimits.DyadicSum
import TauCeti.Analysis.PDE.Wave.WeakSolution
import TauCeti.MeasureTheory.Function.Lp.InfiniteSum
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# The retarded wave integral of a forcing term given by its dyadic blocks

On a nontrivial real inner product space $`E` of dimension $`n`, let $`D = \sqrt{-\Delta}` and let
$`P_j`, $`j \in \mathbb{Z}`, be the homogeneous Littlewood–Paley blocks built from a bump function
$`\varphi`. For an integrable forcing term $`F : \mathbb{R} \to L^2(E)` the solution of
$`\partial_t^2 u - \Delta u = F` with zero data at $`t = -\infty` is the retarded Duhamel integral
$`u(t) = \int_{s < t} D^{-1} \sin((t - s)D) F(s) ds` ({name}`TauCeti.waveSinPropagator`), and for
wave-admissible pairs $`(q, r)` and $`(q_1, r_1)`, with Hölder conjugates $`p_1` and $`r_1'` of
$`q_1` and $`r_1`, it satisfies the retarded Strichartz estimate

$`\|u\|_{L^q_t L^r_x} \le C \sum_j 2^{j\sigma} \|P_j F\|_{L^{p_1}_t L^{r_1'}_x}`,
$`\sigma = \gamma + \gamma_1 - 1`,

where $`\gamma` and $`\gamma_1` are the scaling-critical regularities of the two pairs
({name}`ContDiffBump.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum`). The
right side only involves the blocks of $`F`, and it is finite for forcing terms that are not
functions with values in $`L^2`.

This file treats such forcing terms: $`F(s)` is a tempered distribution for every time $`s`, and it
is known only through its blocks $`G_j(s) = P_j F(s)`, which are assumed to be functions in
$`L^2(E)`, integrable in time, with

$`\sum_j 2^{j\sigma} \|G_j\|_{L^{p_1}_t L^{r_1'}_x} < \infty`.

The retarded integral of $`F` itself has no a priori meaning, but each block has one, and the file
shows that the dyadic series of the retarded integrals of the blocks

$`\sum_j \int_{s < t} D^{-1} \sin((t - s)D) G_j(s) ds`

converges: there is $`U : \mathbb{R} \to L^r`, determined for almost every $`t`, such that the
partial sums converge to $`U(t)` in $`L^r` for almost every time $`t` and to $`U` in $`L^q_t L^r_x`,
with the retarded Strichartz estimate

$`\|U\|_{L^q_t L^r_x} \le C \sum_j 2^{j\sigma} \|G_j\|_{L^{p_1}_t L^{r_1'}_x}`

and $`C` independent of $`F`. This holds at the wave-admissible pairs $`(q, r)` with
$`2 \le q < \infty`, the time exponent $`2` in dimension $`n \ge 4` only
({forward}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`),
and at the pairs $`(\infty, r)`, $`2 \le r \le \infty`, with $`\gamma = n / 2 - n / r`
({forward}`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`);
at $`(\infty, \infty)` the limit is bounded uniformly in space and time.

Every such limit solves $`\partial_t^2 U - \Delta U = \sum_j G_j` in the sense of distributions,
tested against products $`\theta(t) \psi(x)` of a compactly supported $`C^2` function of time and a
Schwartz function: the series
$`\sum_j \int \theta(t) \int \operatorname{conj}(\psi(x)) G_j(t)(x) dx dt` converges, with sum

$`\int \theta''(t) \int \operatorname{conj}(\psi(x)) U(t)(x) dx dt - \int \theta(t) \int \operatorname{conj}(\Delta\psi(x)) U(t)(x) dx dt`

({forward (full := ContDiffBump.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub)}`hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`
in the namespace {name}`ContDiffBump`). The forcing enters through its blocks only, since they
determine $`F` only modulo distributions with spectrum at the origin. Each block is
frequency-localized away from the origin, so $`s \mapsto D^{-1} \sin(sD) G_j(s)` is integrable
({forward}`ContDiffBump.integrable_waveSinPropagator_apply_of_eq_homogeneousLittlewoodPaleyBlock`),
and the theorem is the case of dyadic blocks of
{name}`TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`:
the retarded integral of each $`G_j` solves the wave equation with forcing $`G_j`
({name}`TauCeti.integral_deriv_deriv_mul_inner_setIntegral_Iio_waveSinPropagator_sub`), and both
sides of the tested equation pass to the limit in mixed norm
({name (scope := "TauCeti.MeasureTheory.Function.Lp.Duality")}`TauCeti.tendsto_integral_mul_inner_of_tendsto_eLpNorm_eLpNorm_sub`),
as for the evolutions of Besov data ({module -checked}`TauCeti.Analysis.PDE.Wave.BesovData`).

When the forcing is a function $`f : \mathbb{R} \to L^2(E)` whose retarded integral exists at almost
every time, any such limit agrees with that retarded integral for almost every $`t`
({forward}`ContDiffBump.ae_ae_eq_setIntegral_Iio_waveSinPropagator_sub_of_tendsto`), so the dyadic
series extends the retarded integral of $`L^2` forcing terms. This is the counterpart, for the
forcing, of the evolutions of data in the homogeneous Besov spaces
({module -checked}`TauCeti.Analysis.PDE.Wave.BesovData`).

## The argument

Almost orthogonality of the blocks on $`L^2`
({name}`TemperedDistribution.exists_fourierMultiplierCLM_eq_zero_of_eq_homogeneousLittlewoodPaleyBlock`)
gives $`L` such that $`P_k G_j(s) = P_k P_j F(s) = 0` unless $`|k - j| < L`. So the retarded
Strichartz estimate for the $`L^2` forcing term $`G_j` has at most $`2L - 1` nonzero terms, and
since the blocks are bounded on $`L^{r_1'}` uniformly in the scale
({name}`ContDiffBump.eLpNorm_fourierMultiplierCLM_littlewoodPaley_le`) it bounds the retarded
integral of $`G_j` by a constant times $`2^{j\sigma} \|G_j\|_{L^{p_1}_t L^{r_1'}_x}`. These bounds
are summable, and a series with summable mixed norms converges
({name}`MeasureTheory.exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top`).

For the comparison with $`L^2` forcing terms, $`P_j` commutes with $`D^{-1} \sin((t - s)D)` and with
the integral, so the partial sums of the series are the partial sums $`\sum_j P_j u(t)`, which
converge to $`u(t)` in $`L^2`
({name}`ContDiffBump.tendsto_sum_fourierMultiplierCLM_littlewoodPaley`). Limits in $`L^2` and in
$`L^r` are both limits in measure, so they agree almost everywhere
({name}`MeasureTheory.ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum`).

## Main declarations

* {forward}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`:
  the dyadic series of the retarded integrals of the blocks converges, with the retarded Strichartz
  estimate, at the pairs with $`2 \le q < \infty`.
* {forward}`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`:
  the same at the pairs $`(\infty, r)`.
* {forward}`ContDiffBump.ae_ae_eq_setIntegral_Iio_waveSinPropagator_sub_of_tendsto`: for an $`L^2`
  forcing term the sum is its retarded integral.
* {forward (full := ContDiffBump.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub)}`hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`
  in the namespace {name}`ContDiffBump`: the sum solves the forced wave equation in the sense of
  distributions.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.6 and its proof.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980.
-/

public section

noncomputable section

open Filter MeasureTheory Topology TauCeti TemperedDistribution
open scoped ENNReal NNReal FourierTransform SchwartzMap InnerProductSpace Laplacian

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (φ : ContDiffBump (0 : E))

/-- *The retarded estimate for a forcing term made of $`j`-th blocks.* If the retarded Duhamel
integrals of integrable $`L^2` forcing terms $`F` satisfy
$`\|u\|_{L^q_t L^r_x} \le C \sum_k 2^{k\sigma} \|P_k F\|_{L^{p_1}_t L^{r_1'}_x}`, then a forcing
term $`G` whose values are $`j`-th blocks of tempered distributions satisfies
$`\|u\|_{L^q_t L^r_x} \le C' 2^{j\sigma} \|G\|_{L^{p_1}_t L^{r_1'}_x}`, with $`C'` independent of
$`j`. -/
private theorem exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_of_eq_block
    {q r p₁ r₁' : ℝ≥0∞} (hr₁' : 1 ≤ r₁') {σ : ℝ} {C : ℝ≥0}
    (hC : ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (F s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (F s)) r₁' volume) p₁
              volume) :
    ∃ C' : ℝ≥0, ∀ (j : ℤ) (G : ℝ → Lp ℂ 2 (volume : Measure E)), Integrable G →
      (∀ s, ∃ v : 𝓢'(E, ℂ), (G s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (G s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C' * (ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (G s) r₁' volume) p₁ volume) := by
  obtain ⟨L, K, hLK⟩ :=
    exists_eLpNorm_eLpNorm_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock (G := ℂ) φ
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun j ↦
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).toLp _
  have hm (j : ℤ) : m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley j ∞ ENNReal.top_ne_zero).coeFn_toLp
  refine ⟨C * K * ∑ d ∈ Finset.Ioo (-(L : ℤ)) L, (((2 : ℝ) ^ d) ^ σ).toNNReal,
    fun j G hG hblock ↦ ?_⟩
  -- Only the blocks `Pₖ` with `|k - j| < L` see `G`, and each costs at most the factor `K`.
  have h (k : ℤ) := hLK (p := p₁) hr₁' hG.aestronglyMeasurable (ae_of_all _ hblock) (hm k)
  refine (hC m hm G hG).trans ?_
  grw [tsum_ofReal_two_zpow_rpow_mul_le_of_eq_zero σ (fun k hk ↦ (h k).1 hk) fun k _ ↦ (h k).2]
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact le_of_eq (by ring)

/-- *Summation of the retarded estimates over the blocks of a forcing term.* If the retarded Duhamel
integrals of integrable $`L^2` forcing terms satisfy
$`\|u\|_{L^q_t L^r_x} \le C \sum_k 2^{k\sigma} \|P_k F\|_{L^{p_1}_t L^{r_1'}_x}`, then for a forcing
term $`F` given by blocks $`G_j(s) = P_j F(s)` in $`L^2`, integrable in time, with
$`\sum_j 2^{j\sigma} \|G_j\|_{L^{p_1}_t L^{r_1'}_x} < \infty`, the series of the retarded integrals
of the $`G_j` converges, with the same estimate up to a constant. -/
private theorem exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le
    {q r p₁ r₁' : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) (hr₁' : 1 ≤ r₁') {σ : ℝ} {C : ℝ≥0}
    (hC : ∀ m : ℤ → Lp ℂ ∞ (volume : Measure E),
      (∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (F s) :
            Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
            eLpNorm (fun s ↦ eLpNorm (Lp.fourierMultiplierCLM ℂ (m j) (F s)) r₁' volume) p₁
              volume) :
    ∃ C' : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) atTop (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤ C' * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume := by
  obtain ⟨C', hC'⟩ :=
    φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_of_eq_block hr₁' hC
  refine ⟨C', fun F G hG hint hS ↦ ?_⟩
  have hsum : ∑' j, eLpNorm (fun t ↦ eLpNorm ((∫ τ in Set.Iio t,
      waveSinPropagator ℂ (t - τ) (G j τ) : Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
        C' * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ σ) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun j ↦ hC' j (G j) (hint j) fun s ↦ ⟨F s, hG j s⟩
  obtain ⟨U, hae, hmix, hle⟩ := exists_tendsto_eLpNorm_eLpNorm_sub_sum_of_tsum_ne_top hq
    (g := fun j t ↦ ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))
    (fun j ↦ aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
      (hint j).aestronglyMeasurable)
    (hsum.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hS.lt_top)).ne
  exact ⟨U, hae, hmix, hle.trans hsum⟩

variable [Nontrivial E]

/-- *The retarded wave integral of a forcing term given by its blocks.* Let {lean}`E` be nontrivial
of dimension $`n`, let $`P_j` be the homogeneous Littlewood–Paley blocks built from {lean}`φ`, let
$`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 \le q < \infty`, and
let $`(q_1, r_1)` be wave-admissible with $`2 \le q_1 \le \infty`, with Hölder conjugates {lean}`p₁`
and {lean}`r₁'`, where the time exponent $`2` is allowed, on either side or on both, in dimension
$`n \ge 4`. Put $`\gamma = n / 2 - n / r - 1 / q` and $`\gamma_1 = n / 2 - n / r_1 - 1 / q_1`. There
is $`C` such that the following holds for every family $`F(s)` of tempered distributions whose
blocks $`G_j(s) = P_j F(s)` are $`L^2` functions, integrable in time, with
$`\sum_j 2^{j(\gamma + \gamma_1 - 1)} \|G_j\|_{L^{p_1}_t L^{r_1'}_x} < \infty`: the dyadic series
$`\sum_j \int_{s < t} D^{-1} \sin((t - s)D) G_j(s) ds` converges, to some $`U : \mathbb{R} \to L^r`
in $`L^r` for almost every $`t` and in $`L^q_t L^r_x`, with

$`\|U\|_{L^q_t L^r_x} \le C \sum_j 2^{j(\gamma + \gamma_1 - 1)} \|G_j\|_{L^{p_1}_t L^{r_1'}_x}`. -/
theorem exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub
    {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 2 ≤ q) (hq_top : q ≠ ∞)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) atTop (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) q volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum
    (p₁ := p₁) (r₁' := r₁') hq hq_top hqr hq2 hq₁ hqr₁ hq₁2
  exact φ.exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le
    (one_le_two.trans hq) (ENNReal.HolderConjugate.one_le r₁' r₁) hC

/-- *The retarded wave integral of a forcing term given by its blocks, at the pairs $`(\infty, r)`.*
Let {lean}`E` be nontrivial of dimension $`n`, let $`P_j` be the homogeneous Littlewood–Paley blocks
built from {lean}`φ`, let $`2 \le r \le \infty` and $`\gamma = n / 2 - n / r`. Let $`(q_1, r_1)` be
wave-admissible with $`2 \le q_1 \le \infty` and $`2 \le r_1`, with Hölder conjugates {lean}`p₁` and
{lean}`r₁'`, where $`q_1 = 2` only in dimension $`n \ge 4`, and put
$`\gamma_1 = n / 2 - n / r_1 - 1 / q_1`. There is $`C` such that the following holds for every
family $`F(s)` of tempered distributions whose blocks $`G_j(s) = P_j F(s)` are $`L^2` functions,
integrable in time, with
$`\sum_j 2^{j(\gamma + \gamma_1 - 1)} \|G_j\|_{L^{p_1}_t L^{r_1'}_x} < \infty`: the dyadic series
$`\sum_j \int_{s < t} D^{-1} \sin((t - s)D) G_j(s) ds` converges, to some $`U : \mathbb{R} \to L^r`
in $`L^r` for almost every $`t` and in $`L^{\infty}_t L^r_x`, with

$`\|U\|_{L^\infty_t L^r_x} \le C \sum_j 2^{j(\gamma + \gamma_1 - 1)} \|G_j\|_{L^{p_1}_t L^{r_1'}_x}`.

At $`r = \infty` this bounds the limit uniformly in space and time. -/
theorem exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 ≤ r) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁]
    [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ (F : ℝ → 𝓢'(E, ℂ)) (G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)),
      (∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s)) →
      (∀ j, Integrable (G j)) →
      ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
          Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
          eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume ≠ ∞ →
      ∃ U : ℝ → Lp ℂ r (volume : Measure E),
        (∀ᵐ t, Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) atTop (𝓝 0)) ∧
        Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
          ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) ∞ volume) atTop
            (𝓝 0) ∧
        eLpNorm (fun t ↦ ‖U t‖ₑ) ∞ volume ≤
          C * ∑' j : ℤ, ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (G j s) r₁' volume) p₁ volume := by
  obtain ⟨C, hC⟩ := φ.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le_tsum
    (p₁ := p₁) (r₁' := r₁') hr hq₁ hr₁ hqr₁ hq₁2
  exact φ.exists_tendsto_of_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_le le_top
    (ENNReal.HolderConjugate.one_le r₁' r₁) hC

/-- *The dyadic series extends the retarded integral of $`L^2` forcing terms.* Let
$`f : \mathbb{R} \to L^2(E)` be a forcing term whose retarded integral
$`u(t) = \int_{s < t} D^{-1} \sin((t - s)D) f(s) ds` exists for almost every $`t`. If the dyadic
series $`\sum_j \int_{s < t} D^{-1} \sin((t - s)D) P_j f(s) ds` converges in $`L^r` to $`U(t)` for
almost every $`t`, then $`U(t) = u(t)` for almost every $`t`. -/
theorem ae_ae_eq_setIntegral_Iio_waveSinPropagator_sub_of_tendsto {r : ℝ≥0∞} [Fact (1 ≤ r)]
    {m : ℤ → Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ j, m j =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    {f : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hf : ∀ᵐ t, IntegrableOn (fun s ↦ waveSinPropagator ℂ (t - s) (f s)) (Set.Iio t))
    {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hU : ∀ᵐ t, Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (Lp.fourierMultiplierCLM ℂ (m j) (f τ))))
        r volume) atTop (𝓝 0)) :
    ∀ᵐ t, ⇑(U t) =ᵐ[volume] ⇑(∫ s in Set.Iio t, waveSinPropagator ℂ (t - s) (f s)) := by
  filter_upwards [hf, hU] with t hft ht
  -- Along the partial sums over `(-N, N]`, the series tends to `U(t)` in `L^r` and to `u(t)` in
  -- `L²`, since its partial sums are `∑ⱼ Pⱼ u(t)`.
  refine ae_eq_of_tendsto_eLpNorm_sub_sum_of_tendsto_sum ht (Finset.tendsto_Ioc_neg (R := ℤ))
    ((φ.tendsto_sum_fourierMultiplierCLM_littlewoodPaley hm _).congr fun N ↦ ?_)
  -- `Pⱼ` commutes with the propagator and the integral.
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← ContinuousLinearMap.integral_comp_comm _ hft]
  simp only [fourierMultiplierCLM_waveSinPropagator_apply]

/-! ### The limit solves the wave equation -/

omit [Nontrivial E] in
/-- *Forcing terms made of {lean}`j`-th blocks have integrable retarded integrands.* If
$`G : \mathbb{R} \to L^2(E)` is integrable and each $`G(s)` is the {lean}`j`-th block of a tempered
distribution, then $`s \mapsto D^{-1} \sin(sD) G(s)` is integrable: on frequencies
$`\|\xi\| \approx 2^j` the operators $`D^{-1} \sin(sD)` are bounded uniformly in $`s`. -/
theorem integrable_waveSinPropagator_apply_of_eq_homogeneousLittlewoodPaleyBlock {j : ℤ}
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : Integrable G)
    (hblock : ∀ s, ∃ v : 𝓢'(E, ℂ), (G s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j v) :
    Integrable fun s ↦ waveSinPropagator ℂ s (G s) := by
  obtain ⟨L, hL⟩ :=
    exists_eq_sum_fourierMultiplierCLM_of_eq_homogeneousLittlewoodPaleyBlock (G := ℂ) φ
  set m : ℤ → Lp ℂ ∞ (volume : Measure E) := fun k ↦
    (φ.memLp_ofReal_littlewoodPaley k ∞ ENNReal.top_ne_zero).toLp _
  have hm (k : ℤ) : m k =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley k ξ : ℂ) :=
    (φ.memLp_ofReal_littlewoodPaley k ∞ ENNReal.top_ne_zero).coeFn_toLp
  -- `D⁻¹ sin (sD) = -D⁻¹ sin ((0 - s)D)` on each block.
  have hk (k : ℤ) : Integrable fun s ↦
      waveSinPropagator ℂ s (Lp.fourierMultiplierCLM ℂ (m k) (G s)) :=
    (φ.integrable_waveSinPropagator_sub_littlewoodPaley (hm k) hG 0).neg.congr
      (ae_of_all _ fun s ↦ by simp)
  -- Each `G(s)` is the sum of its blocks `Pₖ G(s)` with `j - L ≤ k < j + L`.
  have h : (fun s ↦ waveSinPropagator ℂ s (G s)) = fun s ↦ ∑ k ∈ Finset.Ico (j - L) (j + L),
      waveSinPropagator ℂ s (Lp.fourierMultiplierCLM ℂ (m k) (G s)) := by
    ext1 s
    obtain ⟨v, hv⟩ := hblock s
    rw [← map_sum, ← hL j hm (G s) v hv]
  rw [h]
  exact integrable_finsetSum _ fun k _ ↦ hk k

omit [Nontrivial E] in
/-- *The retarded wave integral of a forcing term given by its blocks solves the wave equation.* Let
$`F(s)` be tempered distributions whose blocks $`G_j(s) = P_j F(s)` are $`L^2` functions, integrable
in time, and let $`U : \mathbb{R} \to L^r` be a limit of the dyadic series
$`\sum_j \int_{s < t} D^{-1} \sin((t - s)D) G_j(s) ds`, in $`L^r` for almost every $`t` and in the
mixed norm $`L^q_t L^r_x` for some $`1 \le q`, such as the limits of
{name}`ContDiffBump.exists_tendsto_eLpNorm_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`
and
{name}`ContDiffBump.exists_tendsto_eLpNorm_top_eLpNorm_sub_sum_setIntegral_Iio_waveSinPropagator_sub`.
Then $`\partial_t^2 U - \Delta U = \sum_j G_j` in the sense of distributions, tested against
$`\theta(t) \psi(x)`: for every Schwartz function {lean}`ψ` and every compactly supported $`C^2`
function {lean}`θ` of time, the series
$`\sum_j \int \theta(t) \int \operatorname{conj}(\psi(x)) G_j(t)(x) dx dt` converges, with sum

$`\int \theta''(t) \int \operatorname{conj}(\psi(x)) U(t)(x) dx dt - \int \theta(t) \int \operatorname{conj}(\Delta\psi(x)) U(t)(x) dx dt`.

This is the general
{name}`TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub`,
whose integrability hypothesis on $`s \mapsto D^{-1} \sin(sD) G_j(s)` holds for blocks
({name}`ContDiffBump.integrable_waveSinPropagator_apply_of_eq_homogeneousLittlewoodPaleyBlock`). -/
theorem hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub
    {q r : ℝ≥0∞} [Fact (1 ≤ r)] (hq : 1 ≤ q) {F : ℝ → 𝓢'(E, ℂ)}
    {G : ℤ → ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : ∀ j s, (G j s : 𝓢'(E, ℂ)) = homogeneousLittlewoodPaleyBlock ℂ φ j (F s))
    (hint : ∀ j, Integrable (G j)) {U : ℝ → Lp ℂ r (volume : Measure E)}
    (hae : ∀ᵐ t, Tendsto (fun s : Finset ℤ ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) atTop (𝓝 0))
    (hlim : Tendsto (fun s : Finset ℤ ↦ eLpNorm (fun t ↦ eLpNorm (⇑(U t) - ⇑(∑ j ∈ s,
      ∫ τ in Set.Iio t, waveSinPropagator ℂ (t - τ) (G j τ))) r volume) q volume) atTop (𝓝 0))
    (ψ : 𝓢(E, ℂ)) {θ : ℝ → ℂ} (hθ : ContDiff ℝ 2 θ) (hθc : HasCompactSupport θ) :
    HasSum (fun j ↦ ∫ t, θ t * ∫ x, ⟪ψ x, G j t x⟫_ℂ)
      ((∫ t, deriv (deriv θ) t * ∫ x, ⟪ψ x, U t x⟫_ℂ) -
        ∫ t, θ t * ∫ x, ⟪(Δ ψ) x, U t x⟫_ℂ) :=
  TauCeti.hasSum_integral_mul_integral_inner_of_tendsto_sum_setIntegral_Iio_waveSinPropagator_sub
    hq hint (fun j ↦ φ.integrable_waveSinPropagator_apply_of_eq_homogeneousLittlewoodPaleyBlock
      (hint j) fun s ↦ ⟨F s, hG j s⟩) hae hlim ψ hθ hθc

end ContDiffBump
