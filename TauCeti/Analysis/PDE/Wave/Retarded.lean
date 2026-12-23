/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Propagator
public import TauCeti.Analysis.PDE.Wave.Strichartz
import TauCeti.Analysis.Fourier.LittlewoodPaley
import TauCeti.Analysis.Fourier.LittlewoodPaley.Reconstruction
import TauCeti.Analysis.PDE.Strichartz.Retarded
import TauCeti.Analysis.PDE.Wave.Endpoint
import TauCeti.Analysis.PDE.Wave.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Integral.Kernel.Pairing
import TauCeti.MeasureTheory.Integral.Prod.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Frequency-localized retarded Strichartz estimates for the wave equation

On a real inner product space $`E` of dimension $`n`, let $`D = \sqrt{-\Delta}` and let $`P_j`,
$`j \in \mathbb{Z}`, be the $`L^2` Fourier multiplier with the homogeneous Littlewood–Paley cutoff
$`\psi_j` ({name}`ContDiffBump.littlewoodPaley`) as symbol. The Duhamel term of the inhomogeneous
wave equation $`\partial_t^2 u - \Delta u = F` is the retarded integral

$`\int_{s < t} D^{-1} \sin((t - s)D) F(s) ds`

({name}`TauCeti.waveSinPropagator`). This file proves the frequency-localized bilinear and retarded
Strichartz estimates for $`D^{-1} \sin((t - s)D) P_j P_j`, uniformly in the scale $`j`. Let
$`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 \le q < \infty`, and
let $`(q_1, r_1)` be wave-admissible with $`2 \le q_1 \le \infty`, with Hölder conjugates $`p_1` and
$`r_1'`, where the time exponent $`2` is allowed only at the endpoint
$`1 + (n - 1) / r = (n - 1) / 2` in dimension $`n \ge 4`, on either side or on both. Put
$`\gamma = n / 2 - n / r - 1 / q` and $`\gamma_1 = n / 2 - n / r_1 - 1 / q_1`. Then there is $`C`
such that for every $`j \in \mathbb{Z}`:

* $`\|\int_{s < t} D^{-1} \sin((t - s)D) P_j P_j F(s) \, ds\|_{L^q_t L^r_x} \le C 2^{j(\gamma + \gamma_1 - 1)} \|F\|_{L^{p_1}_t L^{r_1'}_x}`
  for forcing terms $`F : \mathbb{R} \to L^2(E)` integrable in time;
* the same estimate at the pairs $`(\infty, r)`, $`2 \le r \le \infty`, with
  $`\gamma = n / 2 - n / r` and a second pair $`(q_1, r_1)` as above with $`r_1 \ge 2`;
* for a single pair $`(q, r)` with $`2 < q < \infty` and Hölder conjugates $`p` and $`r'`, the
  bilinear estimate
  $`\int\int |\langle D^{-1} \sin((t - s)D) P_j P_j F(s), G(t)\rangle| \, ds \, dt \le C 2^{j(2\gamma - 1)} \|F\|_{L^p_t L^{r'}_x} \|G\|_{L^p_t L^{r'}_x}`.

The non-sharp pairs $`(2, r)` beyond the endpoint follow by Bernstein's inequality in
{module -checked}`TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz`, where the estimates are also
summed over the Littlewood–Paley blocks.

## The argument

By {name}`ContDiffBump.exists_waveSinPropagator_fourierMultiplierCLM_eq` there is a Schwartz
function $`\sigma` whose dyadic multipliers $`M_j` satisfy

$`D^{-1} \sin(\tau D) P_j P_j = 2^{-j} (2i)^{-1} (W_+(\tau) - W_+(-\tau)) P_j P_j M_j`,

where $`W_+(\tau) = \exp(i\tau D)` is the half-wave propagator. The factor $`2^{-j}` gained over the
half-wave estimates is the size of $`D^{-1}` at frequencies $`\|\xi\| \approx 2^j`, and $`M_j` is
bounded on every $`L^p` uniformly in $`j`.

For a single pair $`(q, r)` with $`2 < q < \infty`, the bilinear bound for $`W_+` from
{module}`TauCeti.Analysis.PDE.Wave.Strichartz` controls both halves after reflecting time
$`t \mapsto -t`.

With two admissible pairs the Duhamel pairings are no longer controlled in absolute value. Without
the restriction $`s < t` the pairing of $`W_+(t - s) P_j P_j F(s)` with $`G(t)` factors as
$`\langle \int W_+(-s) P_j F(s) \, ds, \int W_+(-t) P_j G(t) \, dt\rangle`, which the dual estimates
for the two pairs bound, and the Christ–Kiselev lemma passes the bound to the retarded region
({name}`TauCeti.enorm_integral_setIntegral_Iio_inner_adjoint_le`), since $`q_1' < q` as long as the
two time exponents are not both $`2`. At the endpoint the dual estimate is that of Keel and Tao
({name}`ContDiffBump.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le_of_endpoint`).
The $`W_+(-\tau)` halves use the same argument for the operators $`W_+(-t) P_j`, whose dual
estimates follow by reversing time ({name}`TauCeti.enorm_integral_adjoint_neg_le`). When both pairs
are at the endpoint, the Christ–Kiselev lemma does not apply, and the Keel–Tao bound on every region
of times,
{name}`ContDiffBump.exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint`,
is used on the region $`s < t`, and, after reflecting time, on the region $`t < s` for the
$`W_+(-\tau)` halves. Finally, testing against $`L^2`-valued functions
({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le`)
turns the weak retarded bounds into mixed-norm estimates.

## Main declarations

All in the {name}`ContDiffBump` namespace, with $`\varphi` the bump function defining the cutoffs.

* {forward (full := ContDiffBump.integrable_waveSinPropagator_sub_littlewoodPaley)}`integrable_waveSinPropagator_sub_littlewoodPaley`:
  integrability of $`s \mapsto D^{-1} \sin((t - s)D) P_j F(s)` for integrable
  $`F : \mathbb{R} \to L^2(E)`.
* {forward (full := ContDiffBump.exists_lintegral_lintegral_enorm_inner_waveSinPropagator_sub_littlewoodPaley_le)}`exists_lintegral_lintegral_enorm_inner_waveSinPropagator_sub_littlewoodPaley_le`:
  the bilinear estimate for the Duhamel pairings.
* {forward (full := ContDiffBump.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp)}`exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp`:
  the retarded estimate for the Duhamel integral, with the forcing measured along a second
  admissible pair, at the pairs with $`q > 2` and at the endpoint.
* {forward (full := ContDiffBump.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp)}`exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp`:
  the retarded estimate at the pairs $`(\infty, r)`, with $`q_1 > 2` or at the endpoint.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (Theorem 2.6 and its proof).
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980.
* M. Christ and A. Kiselev, _Maximal functions associated to filtrations_, J. Funct. Anal. 179
  (2001), 409–425.
-/

public section

noncomputable section

open scoped ENNReal NNReal FourierTransform InnerProductSpace InnerProduct SchwartzMap
open MeasureTheory TauCeti

namespace ContDiffBump

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (φ : ContDiffBump (0 : E)) [MeasurableSpace E] [BorelSpace E]

/-! ### Decomposition helpers, measurability and reflection of time -/

/-- $`D^{-1} \sin(\tau D) P_j P_j = 2^{-j} (2i)^{-1} (W_+(\tau) - W_+(-\tau)) P_j P_j M_j` from the
general multiplier decomposition of $`D^{-1} \sin(\tau D)`. -/
private theorem waveSinPropagator_littlewoodPaley_littlewoodPaley_eq_of_eq {σ : 𝓢(E, ℂ)}
    (hσ : ∀ (j : ℤ) (k : Lp ℂ ∞ (volume : Measure E)),
      (∀ᵐ ξ ∂volume, φ.littlewoodPaley j ξ = 0 → k ξ = 0) →
        ∀ (τ : ℝ) (f : Lp ℂ 2 (volume : Measure E)),
          waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ k f) =
            (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
              (halfWavePropagator ℂ τ
                  (Lp.fourierMultiplierCLM ℂ k (φ.dyadicMultiplier ℂ σ j f)) -
                halfWavePropagator ℂ (-τ)
                  (Lp.fourierMultiplierCLM ℂ k (φ.dyadicMultiplier ℂ σ j f))))
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (τ : ℝ)
    (g : Lp ℂ 2 (volume : Measure E)) :
    waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m g)) =
      (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
        (halfWavePropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g))) -
          halfWavePropagator ℂ (-τ) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g)))) := by
  have hk : ∀ᵐ ξ ∂volume, φ.littlewoodPaley j ξ = 0 →
      ((m • m : Lp ℂ ∞ (volume : Measure E)) : E → ℂ) ξ = 0 := by
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) m m, hm] with ξ h₁ h₂ h
    rw [h₁, Pi.smul_apply', h₂, h, Complex.ofReal_zero, zero_smul]
  simp only [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  exact hσ j (m • m) hk τ g

/-- Joint measurability of the pairings
$`(t, s) \mapsto \|\langle W_+(\tau(t, s)) T Y(s), G(t)\rangle\|`. -/
private theorem aemeasurable_enorm_inner_halfWavePropagator {τ : ℝ × ℝ → ℝ} (hτ : Continuous τ)
    (T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))
    {Y G : ℝ → Lp ℂ 2 (volume : Measure E)} (hY : AEStronglyMeasurable Y)
    (hG : AEStronglyMeasurable G) :
    AEMeasurable (fun z : ℝ × ℝ ↦ ‖⟪halfWavePropagator ℂ (τ z) (T (Y z.2)), G z.1⟫_ℂ‖ₑ)
      (volume.prod volume) :=
  ((aestronglyMeasurable_phasePropagator_apply sqrtNegLaplacianSymbol hτ.aestronglyMeasurable
    (T.continuous.comp_aestronglyMeasurable hY.comp_snd)).inner hG.comp_fst).eNorm

/-- Reflecting time turns a bilinear bound for the pairings
$`\langle W_+(t - s) T F(s), G(t)\rangle` into the same bound for
$`\langle W_+(-(t - s)) T F(s), G(t)\rangle`: substitute $`(t, s) \mapsto (-t, -s)` and use that the
mixed norms are invariant under $`s \mapsto -s`. -/
private theorem lintegral_lintegral_enorm_inner_halfWavePropagator_neg_sub_le
    (T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) {p r : ℝ≥0∞} {X : ℝ≥0∞}
    (h : ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      AEStronglyMeasurable G →
        ∫⁻ t, ∫⁻ s, ‖⟪halfWavePropagator ℂ (t - s) (T (F s)), G t⟫_ℂ‖ₑ ≤
          X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume)
    {F G : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : AEStronglyMeasurable F)
    (hG : AEStronglyMeasurable G) :
    ∫⁻ t, ∫⁻ s, ‖⟪halfWavePropagator ℂ (-(t - s)) (T (F s)), G t⟫_ℂ‖ₑ ≤
      X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
        eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume := by
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  calc _ = ∫⁻ t, ∫⁻ s, ‖⟪halfWavePropagator ℂ (-(-t - -s)) (T (F (-s))), G (-t)⟫_ℂ‖ₑ := by
        rw [← lintegral_neg_eq_self]
        exact lintegral_congr fun t ↦ (lintegral_neg_eq_self _).symm
    _ = ∫⁻ t, ∫⁻ s, ‖⟪halfWavePropagator ℂ (t - s) (T (F (-s))), G (-t)⟫_ℂ‖ₑ := by
        simp only [neg_sub_neg, neg_sub]
    _ ≤ _ := h _ _ (hF.comp_measurePreserving hneg) (hG.comp_measurePreserving hneg)
    _ = _ := by rw [hF.eLpNorm_eLpNorm_comp_neg, hG.eLpNorm_eLpNorm_comp_neg]

/-- If the pairings $`\langle W_+(t - s) T F(s), G(t)\rangle` satisfy a bilinear bound with constant
{lean}`X`, then those of $`c (W_+(t - s) - W_+(-(t - s))) T F(s)` satisfy it with constant
$`2 \|c\| X`. -/
private theorem lintegral_lintegral_enorm_inner_smul_halfWavePropagator_sub_le
    (T : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)) (c : ℂ)
    {p r X : ℝ≥0∞}
    (h : ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      AEStronglyMeasurable G →
        ∫⁻ t, ∫⁻ s, ‖⟪halfWavePropagator ℂ (t - s) (T (F s)), G t⟫_ℂ‖ₑ ≤
          X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume)
    {F G : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : AEStronglyMeasurable F)
    (hG : AEStronglyMeasurable G) :
    ∫⁻ t, ∫⁻ s, ‖⟪c • (halfWavePropagator ℂ (t - s) (T (F s)) -
        halfWavePropagator ℂ (-(t - s)) (T (F s))), G t⟫_ℂ‖ₑ ≤
      ‖c‖ₑ * 2 * (X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
        eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume) := by
  set A : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ‖⟪halfWavePropagator ℂ (t - s) (T (F s)), G t⟫_ℂ‖ₑ
  set B : ℝ → ℝ → ℝ≥0∞ := fun t s ↦ ‖⟪halfWavePropagator ℂ (-(t - s)) (T (F s)), G t⟫_ℂ‖ₑ
  have hAm : AEMeasurable (fun z : ℝ × ℝ ↦ A z.1 z.2) (volume.prod volume) :=
    aemeasurable_enorm_inner_halfWavePropagator (τ := fun z ↦ z.1 - z.2) (by fun_prop) T hF hG
  have hBm : AEMeasurable (fun z : ℝ × ℝ ↦ B z.1 z.2) (volume.prod volume) :=
    aemeasurable_enorm_inner_halfWavePropagator (τ := fun z ↦ -(z.1 - z.2)) (by fun_prop) T hF hG
  calc _ ≤ ∫⁻ t, ∫⁻ s, ‖c‖ₑ * (A t s + B t s) :=
        lintegral_mono fun t ↦ lintegral_mono fun s ↦ by
          rw [inner_smul_left, inner_sub_left, eNorm_mul, RCLike.eNorm_conj]
          gcongr
          exact eNorm_sub_le
    _ = ‖c‖ₑ * ((∫⁻ t, ∫⁻ s, A t s) + ∫⁻ t, ∫⁻ s, B t s) := by
        simp_rw [lintegral_const_mul' _ _ eNorm_ne_top]
        rw [← lintegral_prod (fun z ↦ A z.1 z.2 + B z.1 z.2) (hAm.add hBm),
          lintegral_add_left' hAm, lintegral_prod _ hAm, lintegral_prod _ hBm]
    _ ≤ ‖c‖ₑ * (X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
          eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume +
          X * eLpNorm (fun s ↦ eLpNorm (F s) r volume) p volume *
          eLpNorm (fun t ↦ eLpNorm (G t) r volume) p volume) := by
        gcongr
        · exact h F G hF hG
        · exact lintegral_lintegral_enorm_inner_halfWavePropagator_neg_sub_le T h hF hG
    _ = _ := by ring

/-! ### Bilinear estimate for the Duhamel pairings -/

/-- *The bilinear Strichartz estimate for the frequency-localized wave Duhamel operator.* Let
{lean}`E` have dimension $`n`, let $`P_j` be the $`L^2` Fourier multiplier with the Littlewood–Paley
cutoff $`\psi_j` built from {lean}`φ` as symbol, let $`(q, r)` be wave-admissible,
$`2 / q + (n - 1) / r \le (n - 1) / 2`, with $`2 < q < \infty`, let {lean}`p` and {lean}`r'` be the
Hölder conjugates of {lean}`q` and {lean}`r`, and let $`\gamma = n / 2 - n / r - 1 / q`. There is
$`C` such that for every $`j \in \mathbb{Z}` and all almost everywhere strongly measurable
$`F, G : \mathbb{R} \to L^2(E)`,

$`\int\int |\langle D^{-1} \sin((t - s)D) P_j P_j F(s), G(t)\rangle| \, ds \, dt`
$`\le C 2^{j(2\gamma - 1)} \|F\|_{L^p_t L^{r'}_x} \|G\|_{L^p_t L^{r'}_x}`.

This is the frequency-localized form of the Duhamel term of the wave equation
$`\partial_t^2 u - \Delta u = F`; the factor $`2^{-j}` over the half-wave estimate is the size of
$`D^{-1}` at frequencies $`\|\xi\| \approx 2^j`. The bound controls the integral over any part of
the $`(s, t)` plane, such as the retarded region $`s < t`. -/
theorem exists_lintegral_lintegral_enorm_inner_waveSinPropagator_sub_littlewoodPaley_le
    {p q : ℝ≥0} {r r' : ℝ≥0∞} [r'.HolderConjugate r] (hq : 2 < q) (hpq : p.HolderConjugate q)
    (hqr : 2 / (q : ℝ) + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F → AEStronglyMeasurable G →
        ∫⁻ t, ∫⁻ s, ‖⟪waveSinPropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨σ, hσ⟩ := φ.exists_waveSinPropagator_fourierMultiplierCLM_eq (F := ℂ)
  obtain ⟨C, hC⟩ :=
    φ.exists_lintegral_lintegral_enorm_inner_halfWavePropagator_sub_littlewoodPaley_le (r' := r')
      hq hpq hqr
  set K := eLpNorm (𝓕⁻ ⇑(φ.dyadicDilate σ 0)) 1 volume
  set KP := eLpNorm (𝓕⁻ (fun ξ ↦ (φ.littlewoodPaley 0 ξ : ℂ))) 1 volume
  refine ⟨C * KP.toNNReal * K.toNNReal, fun j m hm F G hF hG ↦ ?_⟩
  set γ := (Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q : ℝ)⁻¹
  set c : ℂ := ((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹
  have hMF : AEStronglyMeasurable fun s ↦ φ.dyadicMultiplier ℂ σ j (F s) :=
    (φ.dyadicMultiplier ℂ σ j).continuous.comp_aestronglyMeasurable hF
  set Y := fun s ↦ Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j (F s))
  have hY : AEStronglyMeasurable Y :=
    (Lp.fourierMultiplierCLM ℂ m).continuous.comp_aestronglyMeasurable hMF
  -- `D⁻¹ sin(τD) Pⱼ Pⱼ = c (W₊(τ) - W₊(-τ)) Pⱼ Pⱼ Mⱼ`, and the single-block half-wave estimate
  -- applies to both halves, with `Pⱼ Mⱼ F` as forcing.
  have hsplit := lintegral_lintegral_enorm_inner_smul_halfWavePropagator_sub_le
    (Lp.fourierMultiplierCLM ℂ m) c (fun F G hF hG ↦ hC j m hm F G hF hG) hY hG
  simp_rw [φ.waveSinPropagator_littlewoodPaley_littlewoodPaley_eq_of_eq hσ hm]
  -- `Pⱼ` and `Mⱼ` cost constant factors in the mixed norm.
  have hr : 1 ≤ r' := ENNReal.HolderConjugate.one_le r' r
  have hYF : eLpNorm (fun s ↦ eLpNorm (Y s) r' volume) p volume ≤
      KP * (K * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p volume) :=
    (eLpNorm_eLpNorm_apply_le (Lp.fourierMultiplierCLM ℂ m).continuous
      (fun f ↦ φ.eLpNorm_fourierMultiplierCLM_littlewoodPaley_le hm f hr) hMF).trans
      (by gcongr; exact φ.eLpNorm_eLpNorm_dyadicMultiplier_le σ j hF hr)
  have hK : (K.toNNReal : ℝ≥0∞) = K := ENNReal.coe_toNNReal
    (φ.eLpNorm_fourierInv_dyadicDilate_ne_top σ 0 1)
  have hKP : (KP.toNNReal : ℝ≥0∞) = KP :=
    ENNReal.coe_toNNReal (φ.memLp_fourierInv_littlewoodPaley 0 1 one_ne_zero).eLpNorm_ne_top
  calc _ ≤ _ := hsplit
    _ ≤ ‖c‖ₑ * 2 * (C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * γ)) *
          (KP * (K * eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p volume)) *
          eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume) := by
        gcongr
    _ = _ := by
        rw [← enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two_mul_ofReal_rpow j (2 * γ),
          ENNReal.coe_mul, ENNReal.coe_mul, hKP, hK]
        ring

/-! ### Retarded pairings -/

/-- The retarded Duhamel integral of $`D^{-1} \sin` splits along
$`D^{-1} \sin(\tau D) P_j P_j = 2^{-j} (2i)^{-1} (W_+(\tau) - W_-(\tau)) P_j P_j M_j`, where
$`W_-(\tau) = W_+(-\tau)` is the phase propagator with the phase $`-2\pi \|\cdot\|`. -/
private theorem setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_eq {σ : 𝓢(E, ℂ)}
    {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hPP : ∀ (τ : ℝ) (g : Lp ℂ 2 (volume : Measure E)),
      waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m g)) =
        (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
          (halfWavePropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m
              (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g))) -
            halfWavePropagator ℂ (-τ) (Lp.fourierMultiplierCLM ℂ m
              (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g)))))
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : Integrable F) (t : ℝ) :
    ∫ s in Set.Iio t, waveSinPropagator ℂ (t - s)
        (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))) =
      (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
        ((∫ s in Set.Iio t, halfWavePropagator ℂ (t - s) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j (F s))))) -
          ∫ s in Set.Iio t, phasePropagator ℂ (-sqrtNegLaplacianSymbol) (t - s)
            (Lp.fourierMultiplierCLM ℂ m
              (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j (F s))))) := by
  have hZ := (Lp.fourierMultiplierCLM ℂ m).integrable_comp
    ((Lp.fourierMultiplierCLM ℂ m).integrable_comp ((φ.dyadicMultiplier ℂ σ j).integrable_comp hF))
  simp_rw [hPP, halfWavePropagator_neg]
  rw [integral_smul, integral_sub
    (integrable_phasePropagator_apply _ (continuous_sub_left t).aestronglyMeasurable
      hZ).integrableOn
    (integrable_phasePropagator_apply _ (continuous_sub_left t).aestronglyMeasurable
      hZ).integrableOn]

/-- The pairing of the retarded Duhamel integral of $`D^{-1} \sin` with an integrable {lean}`G` is
$`\operatorname{conj}(2^{-j} (2i)^{-1})` times the difference of the retarded pairings of its two
half-wave parts. -/
private theorem integral_inner_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_eq
    {σ : 𝓢(E, ℂ)} {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hPP : ∀ (τ : ℝ) (g : Lp ℂ 2 (volume : Measure E)),
      waveSinPropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m g)) =
        (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) •
          (halfWavePropagator ℂ τ (Lp.fourierMultiplierCLM ℂ m
              (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g))) -
            halfWavePropagator ℂ (-τ) (Lp.fourierMultiplierCLM ℂ m
              (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j g)))))
    {F G : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : Integrable F) (hG : Integrable G) :
    ∫ t, ⟪∫ s in Set.Iio t, waveSinPropagator ℂ (t - s)
        (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ =
      (starRingEnd ℂ) (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ) *
        ((∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (t - s) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j (F s)))), G t⟫_ℂ) -
          ∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (-(t - s)) (Lp.fourierMultiplierCLM ℂ m
            (Lp.fourierMultiplierCLM ℂ m (φ.dyadicMultiplier ℂ σ j (F s)))), G t⟫_ℂ) := by
  have hZ := (Lp.fourierMultiplierCLM ℂ m).integrable_comp
    ((Lp.fourierMultiplierCLM ℂ m).integrable_comp ((φ.dyadicMultiplier ℂ σ j).integrable_comp hF))
  simp_rw [φ.setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_eq hPP hF, inner_smul_left,
    inner_sub_left]
  rw [integral_const_mul, integral_sub
    (integrable_inner_setIntegral_Iio_phasePropagator_sub _ hZ hG)
    (integrable_inner_setIntegral_Iio_phasePropagator_sub _ hZ hG)]
  simp_rw [inner_setIntegral_Iio_phasePropagator_sub _ hZ, halfWavePropagator_neg]

/-- For integrable $`F : \mathbb{R} \to L^2(E)` and every time {lean}`t`, the frequency-localized
Duhamel integrand $`s \mapsto D^{-1} \sin((t - s)D) P_j F(s)` of the wave equation is integrable: at
frequencies $`\|\xi\| \approx 2^j` the operators $`D^{-1} \sin(\tau D)` are bounded uniformly in
$`\tau`. -/
theorem integrable_waveSinPropagator_sub_littlewoodPaley {j : ℤ}
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : Integrable F) (t : ℝ) :
    Integrable fun s ↦ waveSinPropagator ℂ (t - s) (Lp.fourierMultiplierCLM ℂ m (F s)) := by
  obtain ⟨σ, hσ⟩ := φ.exists_waveSinPropagator_fourierMultiplierCLM_eq (F := ℂ)
  have hm0 : ∀ᵐ ξ ∂volume, φ.littlewoodPaley j ξ = 0 → m ξ = 0 :=
    hm.mono fun ξ h h0 ↦ by simp only [h, h0, Complex.ofReal_zero]
  have hZ := (Lp.fourierMultiplierCLM ℂ m).integrable_comp
    ((φ.dyadicMultiplier ℂ σ j).integrable_comp hF)
  simp_rw [hσ j m hm0, halfWavePropagator_neg]
  exact Integrable.smul (((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹ : ℂ)
    ((integrable_phasePropagator_apply sqrtNegLaplacianSymbol
      (continuous_sub_left t).aestronglyMeasurable hZ).sub (integrable_phasePropagator_apply
        (-sqrtNegLaplacianSymbol) (continuous_sub_left t).aestronglyMeasurable hZ))

/-! ### Two admissible pairs for the half-wave propagators

With the forcing measured along a second wave-admissible pair, the retarded estimates for the
half-wave propagators no longer follow from a bound on the absolute values of the Duhamel
pairings. The untruncated pairing factors through the dual estimates of the two pairs, and the
Christ–Kiselev lemma passes the bound to the retarded region $`s < t`
({name}`TauCeti.enorm_integral_setIntegral_Iio_inner_adjoint_le`). The time exponents are extended
reals, so that the pairs $`(\infty, r)` are included. -/

section TwoPairs

/-- The dual estimate along a wave-admissible pair $`(q, r)` with $`2 \le q \le \infty` and
$`r \ge 2`, for the Hölder conjugate {lean}`p` of {lean}`q`, where $`q = 2` only at the endpoint
$`1 + (n - 1) / r = (n - 1) / 2` in dimension $`n \ge 4`: the endpoint estimate
{name}`ContDiffBump.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le_of_endpoint`,
the finite-{lean}`q` estimate
{name}`ContDiffBump.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le` and the
estimate at $`q = \infty` in one statement. -/
private theorem exists_enorm_integral_halfWavePropagator_neg_le_of_two_le {p q r r' : ℝ≥0∞}
    [p.HolderConjugate q] [r'.HolderConjugate r] (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
        ‖∫ s, halfWavePropagator ℂ (-s) (Lp.fourierMultiplierCLM ℂ m (F s))‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p volume := by
  rcases hq.eq_or_lt with rfl | hq
  · -- At the endpoint `q = 2` the time exponent is `p = 2`.
    obtain rfl : p = 2 := ENNReal.HolderConjugate.unique (p := 2) (q := p) 2
    obtain ⟨hn, hr'⟩ := hq2 rfl
    obtain ⟨C, hC⟩ :=
      φ.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le_of_endpoint (r' := r') hn
        hr'
    exact ⟨C, fun j m hm F hF ↦ by simpa using hC j m hm F hF⟩
  rcases eq_or_ne q ⊤ with rfl | hqtop
  · -- At `q = ∞` the time exponent is `p = 1`.
    obtain rfl : p = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ⊤ p).1 rfl
    obtain ⟨C, hC⟩ :=
      φ.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le_eLpNorm_one (r' := r') hr
    exact ⟨C, fun j m hm F hF ↦ by simpa using hC j m hm F hF⟩
  -- For `q < ∞` pass to the real exponents `q.toNNReal` and `p.toNNReal`.
  obtain ⟨hqn, hqr⟩ := waveAdmissible_toNNReal hq hqtop hqr
  have hptop : p ≠ ⊤ :=
    (ENNReal.HolderConjugate.ne_top_iff_ne_one p q).2 (ENNReal.one_lt_two.trans hq).ne'
  have hpq : p.toNNReal.HolderConjugate q.toNNReal :=
    (ENNReal.HolderConjugate.toNNReal (p := q) (q := p) (one_lt_two.trans hqn)).symm
  obtain ⟨C, hC⟩ :=
    φ.exists_enorm_integral_halfWavePropagator_neg_littlewoodPaley_le (r' := r') hqn hpq hqr
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  have h := hC j m hm F hF
  rw [ENNReal.coe_toNNReal hptop, ENNReal.coe_toNNReal_eq_toReal, ← ENNReal.toReal_inv] at h
  exact h

/-- The adjoint of $`U(t) = W_+(t) P_j` is $`P_j W_+(-t) = W_+(-t) P_j`, since the symbol $`\psi_j`
is real. -/
private theorem adjoint_halfWavePropagator_comp_apply {j : ℤ} {m : Lp ℂ ∞ (volume : Measure E)}
    (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) (t : ℝ)
    (g : Lp ℂ 2 (volume : Measure E)) :
    ((halfWavePropagator ℂ t ∘L Lp.fourierMultiplierCLM ℂ m)†) g =
      halfWavePropagator ℂ (-t) (Lp.fourierMultiplierCLM ℂ m g) := by
  rw [adjoint_halfWavePropagator_comp_fourierMultiplierCLM_apply,
    Lp.star_eq_self_of_ae_eq_ofReal hm, fourierMultiplierCLM_halfWavePropagator_apply]

/-- The Duhamel pairing $`\langle W_+(t - s) P_j P_j f, g\rangle` is the pairing
$`\langle U(s)^* f, U(t)^* g\rangle` of $`U(t) = W_+(t) P_j`. -/
private theorem inner_halfWavePropagator_sub_eq_inner_adjoint {j : ℤ}
    {m : Lp ℂ ∞ (volume : Measure E)} (hm : m =ᵐ[volume] fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ))
    (s t : ℝ) (f g : Lp ℂ 2 (volume : Measure E)) :
    ⟪halfWavePropagator ℂ (t - s)
        (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m f)), g⟫_ℂ =
      ⟪((halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m)†) f,
        ((halfWavePropagator ℂ t ∘L Lp.fourierMultiplierCLM ℂ m)†) g⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right,
    halfWavePropagator_comp_fourierMultiplierCLM_apply_adjoint,
    Lp.star_eq_self_of_ae_eq_ofReal hm]

variable {p q p₁ q₁ r r' r₁ r₁' : ℝ≥0∞} [p.HolderConjugate q] [p₁.HolderConjugate q₁]
  [r'.HolderConjugate r] [r₁'.HolderConjugate r₁]

/-- The dual estimates of $`U(t) = W_+(t) P_j` along a wave-admissible pair, written with adjoints
as in the abstract retarded estimate
{name}`TauCeti.enorm_integral_setIntegral_Iio_inner_adjoint_le`. -/
private theorem exists_enorm_integral_adjoint_halfWavePropagator_comp_le (hq : 2 ≤ q)
    (hr : 2 ≤ r)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
        ‖∫ s, ((halfWavePropagator ℂ s ∘L Lp.fourierMultiplierCLM ℂ m)†) (F s)‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) p volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_enorm_integral_halfWavePropagator_neg_le_of_two_le (p := p) (r' := r') hq hr hqr hq2
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  simp only [φ.adjoint_halfWavePropagator_comp_apply hm]
  exact hC j m hm F hF

/-- *The Christ–Kiselev step for two admissible pairs.* If operators $`U(t)` on $`L^2(E)` satisfy
the dual estimates along $`(q_1, r_1)` and $`(q, r)`, $`2 \le q, q_1`, not both equal to $`2`, with
the constants $`C_1 2^{j\gamma_1}` and $`C 2^{j\gamma}`, then their retarded pairings are bounded
with the constant $`K C_1 C 2^{j(\gamma + \gamma_1)}`, where $`K` is the Christ–Kiselev constant of
the time exponents
({name}`TauCeti.enorm_integral_setIntegral_Iio_inner_adjoint_le_of_holderConjugate`). -/
private theorem enorm_integral_setIntegral_Iio_inner_adjoint_le_of_two_le (hq : 2 ≤ q)
    (hq₁ : 2 ≤ q₁) (h2 : 2 < q ∨ 2 < q₁)
    {U : ℝ → Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E)}
    {C₁ C : ℝ≥0} {j : ℤ} {γ γ₁ : ℝ}
    (hC₁ : ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      Integrable (fun s ↦ ((U s)†) (F s)) →
      ‖∫ s, ((U s)†) (F s)‖ₑ ≤ C₁ * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ₁) *
        eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume)
    (hC : ∀ G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable G →
      Integrable (fun t ↦ ((U t)†) (G t)) →
      ‖∫ t, ((U t)†) (G t)‖ₑ ≤ C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
        eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume)
    {F G : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : AEStronglyMeasurable F)
    (hG : AEStronglyMeasurable G) (hUF : Integrable (fun s ↦ ((U s)†) (F s)))
    (hUG : Integrable (fun t ↦ ((U t)†) (G t))) :
    ‖∫ t, ∫ s in Set.Iio t, ⟪((U s)†) (F s), ((U t)†) (G t)⟫_ℂ‖ₑ ≤
      (((1 - (2 : ℝ≥0∞) ^ (-(p₁⁻¹ + p⁻¹ - 1).toReal))⁻¹).toNNReal * C₁ * C : ℝ≥0) *
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ (γ + γ₁)) *
        eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume *
        eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  refine (enorm_integral_setIntegral_Iio_inner_adjoint_le_of_holderConjugate hq hq₁ h2 hC₁ hC hF
    hG hUF hUG).trans_eq ?_
  rw [Real.rpow_add (zpow_pos two_pos j), ENNReal.ofReal_mul (by positivity), ENNReal.coe_mul,
    ENNReal.coe_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two pairs at the endpoint $`q = 2`, $`1 + (n - 1) / r = (n - 1) / 2`, in dimension $`n > 1`
agree: their time exponents have the Hölder conjugate $`2`, and the endpoint equation determines
{lean}`r`. -/
private theorem eq_two_and_eq_of_waveEndpoint {r₂ r₂' : ℝ≥0∞} [p.HolderConjugate 2]
    [p₁.HolderConjugate 2] [r₂'.HolderConjugate r₂] (hn : 1 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hr₂ : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₂⁻¹).toReal =
      ((Module.finrank ℝ E : ℝ) - 1) / 2) : p = 2 ∧ p₁ = 2 ∧ r = r₂ ∧ r' = r₂' := by
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
    linarith
  have h : (r⁻¹).toReal = (r₂⁻¹).toReal := mul_left_cancel₀ hn1 (by linarith)
  obtain rfl : r = r₂ := inv_injective ((ENNReal.toReal_eq_toReal_iff'
    (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero r r'))
    (ENNReal.inv_ne_top.2 (ENNReal.HolderConjugate.ne_zero r₂ r₂'))).1 h)
  have : r.HolderConjugate r' := (inferInstance : r'.HolderConjugate r).symm
  exact ⟨ENNReal.HolderConjugate.unique (p := 2) (q := p) 2,
    ENNReal.HolderConjugate.unique (p := 2) (q := p₁) 2, rfl,
    ENNReal.HolderConjugate.unique (p := r) (q := r') r₂'⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Two time exponents $`2 \le q, q_1`, each equal to $`2` only at the endpoint in dimension
$`n \ge 4`, are either both $`2`, and then the two pairs agree at the endpoint with $`p = p_1 = 2`,
or one of them exceeds $`2`. This splits the retarded estimate into the Keel–Tao and the
Christ–Kiselev cases. -/
private theorem eq_two_and_waveEndpoint_or_two_lt (hq : 2 ≤ q)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁ : 2 ≤ q₁)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    (q = 2 ∧ q₁ = 2 ∧ p = 2 ∧ p₁ = 2 ∧ r = r₁ ∧ r' = r₁' ∧ 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) ∨
      2 < q ∨ 2 < q₁ := by
  by_cases h22 : q = 2 ∧ q₁ = 2
  · obtain ⟨rfl, rfl⟩ := h22
    obtain ⟨hn, hre⟩ := hq2 rfl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_two_and_eq_of_waveEndpoint (p := p) (p₁ := p₁) (r' := r')
      (r₂' := r₁') (by omega) hre (hq₁2 rfl).2
    exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn, hre⟩
  rw [not_and_or] at h22
  exact Or.inr (h22.imp hq.lt_of_ne' hq₁.lt_of_ne')

/-- For integrable {lean}`H`, the dual integrands $`s \mapsto W_+(\sigma(s)) P_j H(s)` are
integrable. -/
private theorem integrable_halfWavePropagator_fourierMultiplierCLM
    (m : Lp ℂ ∞ (volume : Measure E)) {H : ℝ → Lp ℂ 2 (volume : Measure E)} (hH : Integrable H)
    {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Integrable fun s ↦ halfWavePropagator ℂ (σ s) (Lp.fourierMultiplierCLM ℂ m (H s)) :=
  integrable_phasePropagator_apply _ hσ.aestronglyMeasurable
    ((Lp.fourierMultiplierCLM ℂ m).integrable_comp hH)

/-- The retarded estimate for the frequency-localized half-wave propagator $`W_+` with both pairs at
the endpoint, in weak form: the Keel–Tao estimate on the region $`s < t`, from
{name}`ContDiffBump.exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint`.
-/
private theorem exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F → Integrable G →
        ‖∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint
      (r' := r') hn hr
  refine ⟨C, fun j m hm F G hF hG ↦ ?_⟩
  -- The pairing is `⟪W₊(-s) Pⱼ F(s), W₊(-t) Pⱼ G(t)⟫`, integrable on the plane.
  have hint : Integrable (fun z : ℝ × ℝ ↦ ⟪halfWavePropagator ℂ (z.2 - z.1)
      (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ)
      (volume.prod volume) := by
    simp_rw [φ.inner_halfWavePropagator_sub_eq_inner_adjoint hm,
      φ.adjoint_halfWavePropagator_comp_apply hm]
    exact (integrable_halfWavePropagator_fourierMultiplierCLM m hF continuous_neg).inner_fst_snd
      (integrable_halfWavePropagator_fourierMultiplierCLM m hG continuous_neg)
  rw [integral_setIntegral_Iio_eq_setIntegral (f := fun z : ℝ × ℝ ↦ ⟪halfWavePropagator ℂ
    (z.2 - z.1) (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ)
    hint.integrableOn]
  exact hC j m hm _ (measurableSet_lt measurable_fst measurable_snd) F G hF hG

open scoped Pointwise in
/-- The retarded estimate of
{name}`ContDiffBump.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le_of_endpoint`
for the backward half-wave propagator $`W_-(\tau) = W_+(-\tau)`: reflecting time,
$`(s, t) \mapsto (-s, -t)`, turns the region $`s < t` into $`t < s` and the pairing into that of
$`W_+`, to which the Keel–Tao estimate applies on every region. -/
private theorem
    exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_neg_sub_le_of_endpoint
    (hn : 3 < Module.finrank ℝ E)
    (hr : 1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F → Integrable G →
        ‖∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (-(t - s))
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (2 * ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - 2⁻¹))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r' volume) 2 volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) 2 volume := by
  obtain ⟨C, hC⟩ :=
    φ.exists_enorm_setIntegral_inner_halfWavePropagator_sub_littlewoodPaley_le_of_endpoint
      (r' := r') hn hr
  refine ⟨C, fun j m hm F G hF hG ↦ ?_⟩
  -- The pairing is `⟪W₊(s) Pⱼ F(s), W₊(t) Pⱼ G(t)⟫`, integrable on the plane.
  have hk (z : ℝ × ℝ) : ⟪halfWavePropagator ℂ (-(z.2 - z.1))
      (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ =
      ⟪halfWavePropagator ℂ z.1 (Lp.fourierMultiplierCLM ℂ m (F z.1)),
        halfWavePropagator ℂ z.2 (Lp.fourierMultiplierCLM ℂ m (G z.2))⟫_ℂ := by
    rw [show -(z.2 - z.1) = -z.2 - -z.1 by ring, φ.inner_halfWavePropagator_sub_eq_inner_adjoint hm,
      φ.adjoint_halfWavePropagator_comp_apply hm, φ.adjoint_halfWavePropagator_comp_apply hm,
      neg_neg, neg_neg]
  have hint : Integrable (fun z : ℝ × ℝ ↦ ⟪halfWavePropagator ℂ (-(z.2 - z.1))
      (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ)
      (volume.prod volume) := by
    simp_rw [hk]
    exact (integrable_halfWavePropagator_fourierMultiplierCLM m hF continuous_id').inner_fst_snd
      (integrable_halfWavePropagator_fourierMultiplierCLM m hG continuous_id')
  set k : ℝ × ℝ → ℂ := fun z ↦ ⟪halfWavePropagator ℂ (-(z.2 - z.1))
    (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F z.1))), G z.2⟫_ℂ
  rw [integral_setIntegral_Iio_eq_setIntegral (f := k) hint.integrableOn]
  -- Reflect time: `z ↦ -z` maps the region `{t < s} = -{s < t}` onto `{s < t}`.
  have hR : (-1 : ℝ)⁻¹ • {z : ℝ × ℝ | z.1 < z.2} = {z | z.2 < z.1} := by
    ext z
    simp
  rw [Measure.setIntegral_prod_eq_mul_smul_setIntegral_comp_smul _ _ k (neg_ne_zero.2 one_ne_zero),
    hR, neg_one_mul, neg_neg, one_smul]
  have hFn : Integrable fun s ↦ F (-s) := hF.comp_neg
  have hGn : Integrable fun t ↦ G (-t) := hG.comp_neg
  have h := hC j m hm {z : ℝ × ℝ | z.2 < z.1} (measurableSet_lt measurable_snd measurable_fst) _ _
    hFn hGn
  rw [hF.aestronglyMeasurable.eLpNorm_eLpNorm_comp_neg,
    hG.aestronglyMeasurable.eLpNorm_eLpNorm_comp_neg] at h
  refine le_of_eq_of_le (congrArg _ (setIntegral_congr_fun ?_ fun z _ ↦ ?_)) h
  · exact measurableSet_lt measurable_snd measurable_fst
  · simp only [k, neg_one_smul, Prod.fst_neg, Prod.snd_neg, neg_sub_neg, neg_sub]

/-- The retarded estimate for the frequency-localized half-wave propagator $`W_+` with two
wave-admissible pairs $`(q, r)` and $`(q_1, r_1)`, $`2 \le q, q_1 \le \infty`, where $`q = 2` or
$`q_1 = 2` only at the endpoint in dimension $`n \ge 4`, in weak form, for integrable $`F` and $`G`:
$`|\int \int_{s < t} \langle W_+(t - s) P_j P_j F(s), G(t)\rangle \, ds \, dt| \le C 2^{j(\gamma + \gamma_1)} \|F\|_{L^{p_1} L^{r_1'}} \|G\|_{L^p L^{r'}}`.
With both pairs at the endpoint this is the Keel–Tao estimate, and otherwise the Christ–Kiselev
step. -/
private theorem exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F → Integrable G →
        ‖∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn, hre⟩ | h2 :=
    eq_two_and_waveEndpoint_or_two_lt (p := p) (p₁ := p₁) (r' := r') (r₁' := r₁') hq hq2 hq₁ hq₁2
  · -- Both pairs at the endpoint: the Keel–Tao estimate.
    obtain ⟨C, hC⟩ :=
      φ.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le_of_endpoint
        (r' := r') hn hre
    refine ⟨C, fun j m hm F G hF hG ↦ (hC j m hm F G hF hG).trans_eq ?_⟩
    -- Only the exponents differ, as `2 * γ` against `γ + γ` with `γ = n / 2 - n / r - 1 / 2`.
    rw [show ((2 : ℝ≥0∞)⁻¹).toReal = 2⁻¹ by simp, two_mul]
  -- Otherwise the Christ–Kiselev step applies.
  obtain ⟨C₁, hC₁⟩ := φ.exists_enorm_integral_adjoint_halfWavePropagator_comp_le (p := p₁)
    (r' := r₁') hq₁ hr₁ hqr₁ hq₁2
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_adjoint_halfWavePropagator_comp_le (p := p)
    (r' := r') hq hr hqr hq2
  refine ⟨((1 - (2 : ℝ≥0∞) ^ (-(p₁⁻¹ + p⁻¹ - 1).toReal))⁻¹).toNNReal * C₁ * C,
    fun j m hm F G hF hG ↦ ?_⟩
  simp_rw [φ.inner_halfWavePropagator_sub_eq_inner_adjoint hm]
  refine enorm_integral_setIntegral_Iio_inner_adjoint_le_of_two_le hq hq₁ h2
    (fun F hF _ ↦ hC₁ j m hm F hF) (fun G hG _ ↦ hC j m hm G hG) hF.aestronglyMeasurable
    hG.aestronglyMeasurable ?_ ?_
  all_goals simpa only [φ.adjoint_halfWavePropagator_comp_apply hm] using
    integrable_halfWavePropagator_fourierMultiplierCLM m ‹_› continuous_neg

/-- The retarded estimate of
{name}`ContDiffBump.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le` for the
backward half-wave propagator $`W_-(\tau) = W_+(-\tau)`: the operators $`W_+(-t) P_j` satisfy the
same dual estimates as $`W_+(t) P_j`, by reversing time
({name}`TauCeti.enorm_integral_adjoint_neg_le`). -/
private theorem exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_neg_sub_le
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F → Integrable G →
        ‖∫ t, ∫ s in Set.Iio t, ⟪halfWavePropagator ℂ (-(t - s))
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal))) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hn, hre⟩ | h2 :=
    eq_two_and_waveEndpoint_or_two_lt (p := p) (p₁ := p₁) (r' := r') (r₁' := r₁') hq hq2 hq₁ hq₁2
  · -- Both pairs at the endpoint: the Keel–Tao estimate after reflecting time.
    obtain ⟨C, hC⟩ :=
      φ.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_neg_sub_le_of_endpoint
        (r' := r') hn hre
    refine ⟨C, fun j m hm F G hF hG ↦ (hC j m hm F G hF hG).trans_eq ?_⟩
    -- Only the exponents differ, as `2 * γ` against `γ + γ` with `γ = n / 2 - n / r - 1 / 2`.
    rw [show ((2 : ℝ≥0∞)⁻¹).toReal = 2⁻¹ by simp, two_mul]
  -- Otherwise the Christ–Kiselev step applies to the reversed operators.
  obtain ⟨C₁, hC₁⟩ := φ.exists_enorm_integral_adjoint_halfWavePropagator_comp_le (p := p₁)
    (r' := r₁') hq₁ hr₁ hqr₁ hq₁2
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_adjoint_halfWavePropagator_comp_le (p := p)
    (r' := r') hq hr hqr hq2
  refine ⟨((1 - (2 : ℝ≥0∞) ^ (-(p₁⁻¹ + p⁻¹ - 1).toReal))⁻¹).toNNReal * C₁ * C,
    fun j m hm F G hF hG ↦ ?_⟩
  -- The pairing is that of the reversed operators `U(-t) = W₊(-t) Pⱼ`.
  have hpair (s t : ℝ) : ⟪halfWavePropagator ℂ (-(t - s))
      (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ =
      ⟪((halfWavePropagator ℂ (-s) ∘L Lp.fourierMultiplierCLM ℂ m)†) (F s),
        ((halfWavePropagator ℂ (-t) ∘L Lp.fourierMultiplierCLM ℂ m)†) (G t)⟫_ℂ := by
    rw [← φ.inner_halfWavePropagator_sub_eq_inner_adjoint hm, neg_sub_neg, neg_sub]
  have hadj (t : ℝ) (g : Lp ℂ 2 (volume : Measure E)) :
      ((halfWavePropagator ℂ (-t) ∘L Lp.fourierMultiplierCLM ℂ m)†) g =
        halfWavePropagator ℂ t (Lp.fourierMultiplierCLM ℂ m g) := by
    rw [φ.adjoint_halfWavePropagator_comp_apply hm, neg_neg]
  simp_rw [hpair]
  refine enorm_integral_setIntegral_Iio_inner_adjoint_le_of_two_le
    (U := fun t ↦ halfWavePropagator ℂ (-t) ∘L Lp.fourierMultiplierCLM ℂ m) hq hq₁ h2
    (fun F hF hUF ↦ enorm_integral_adjoint_neg_le (fun F hF _ ↦ hC₁ j m hm F hF) hF hUF)
    (fun G hG hUG ↦ enorm_integral_adjoint_neg_le (fun G hG _ ↦ hC j m hm G hG) hG hUG)
    hF.aestronglyMeasurable hG.aestronglyMeasurable ?_ ?_
  all_goals simpa only [hadj] using
    integrable_halfWavePropagator_fourierMultiplierCLM m ‹_› continuous_id'

/-- The retarded estimate for the frequency-localized wave Duhamel operator with two wave-admissible
pairs $`(q, r)` and $`(q_1, r_1)`, $`2 \le q, q_1 \le \infty`, where $`q = 2` or $`q_1 = 2` only at
the endpoint in dimension $`n \ge 4`, in weak form: for integrable $`F` and $`G`,
$`|\int \langle \int_{s < t} D^{-1} \sin((t - s)D) P_j P_j F(s) \, ds, G(t)\rangle \, dt| \le C 2^{j(\gamma + \gamma_1 - 1)} \|F\|_{L^{p_1} L^{r_1'}} \|G\|_{L^p L^{r'}}`.
-/
private theorem exists_enorm_integral_inner_setIntegral_Iio_waveSinPropagator_sub_le
    (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F → Integrable G →
        ‖∫ t, ⟪∫ s in Set.Iio t, waveSinPropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))), G t⟫_ℂ‖ₑ ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume *
            eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨σ, hσ⟩ := φ.exists_waveSinPropagator_fourierMultiplierCLM_eq (F := ℂ)
  obtain ⟨Cp, hCp⟩ := φ.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_sub_le
    (p := p) (r' := r') (p₁ := p₁) (r₁' := r₁') hq hr hqr hq2 hq₁ hr₁ hqr₁ hq₁2
  obtain ⟨Cm, hCm⟩ := φ.exists_enorm_integral_setIntegral_Iio_inner_halfWavePropagator_neg_sub_le
    (p := p) (r' := r') (p₁ := p₁) (r₁' := r₁') hq hr hqr hq2 hq₁ hr₁ hqr₁ hq₁2
  set K := eLpNorm (𝓕⁻ ⇑(φ.dyadicDilate σ 0)) 1 volume
  have hK : (K.toNNReal : ℝ≥0∞) = K := ENNReal.coe_toNNReal
    (φ.eLpNorm_fourierInv_dyadicDilate_ne_top σ 0 1)
  refine ⟨(Cp + Cm) * K.toNNReal, fun j m hm F G hF hG ↦ ?_⟩
  set γ := ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) +
    ((Module.finrank ℝ E : ℝ) / 2 - Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal)
  set c : ℂ := ((2 : ℝ) ^ j)⁻¹ * (2 * Complex.I)⁻¹
  set X := eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume
  set Y := fun s ↦ φ.dyadicMultiplier ℂ σ j (F s)
  have hY : Integrable Y := (φ.dyadicMultiplier ℂ σ j).integrable_comp hF
  have hp' := hCp j m hm Y G hY hG
  have hm' := hCm j m hm Y G hY hG
  rw [φ.integral_inner_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_eq
      (φ.waveSinPropagator_littlewoodPaley_littlewoodPaley_eq_of_eq hσ hm) hF hG,
    eNorm_mul, RCLike.eNorm_conj]
  calc _ ≤ ‖c‖ₑ * (Cp * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
          eLpNorm (fun s ↦ eLpNorm (Y s) r₁' volume) p₁ volume * X +
          Cm * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
          eLpNorm (fun s ↦ eLpNorm (Y s) r₁' volume) p₁ volume * X) := by
        gcongr
        exact eNorm_sub_le.trans (add_le_add hp' hm')
    _ ≤ ‖c‖ₑ * 2 * ((Cp + Cm) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ γ) *
          (K * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume) * X) := by
        rw [← add_mul, ← add_mul, ← add_mul, ← ENNReal.coe_add]
        gcongr ?_ * (_ * _ * ?_ * _)
        · exact le_mul_of_one_le_right' one_le_two
        · exact φ.eLpNorm_eLpNorm_dyadicMultiplier_le σ j hF.aestronglyMeasurable
            (ENNReal.HolderConjugate.one_le r₁' r₁)
    _ = _ := by
        rw [← enorm_two_zpow_inv_mul_two_mul_I_inv_mul_two_mul_ofReal_rpow j γ, ENNReal.coe_mul,
          ENNReal.coe_add, hK]
        ring

end TwoPairs

/-! ### Retarded mixed-norm estimates -/

/-- *The retarded Strichartz estimate for the frequency-localized wave Duhamel operator* in mixed
norm, with the forcing measured along a second admissible pair. Let {lean}`E` have dimension $`n`,
let $`P_j` be the $`L^2` Fourier multiplier with the Littlewood–Paley cutoff $`\psi_j` built from
{lean}`φ` as symbol, let $`(q, r)` be wave-admissible, $`2 / q + (n - 1) / r \le (n - 1) / 2`, with
$`2 \le q < \infty`, and let $`(q_1, r_1)` be wave-admissible with $`2 \le q_1 \le \infty`, with
Hölder conjugates {lean}`p₁` and {lean}`r₁'`. The time exponent $`2` is allowed only at the endpoint
in dimension $`n \ge 4`, on either side or on both: $`q = 2` only if
$`1 + (n - 1) / r = (n - 1) / 2`, and $`q_1 = 2` only if $`1 + (n - 1) / r_1 = (n - 1) / 2`. These
are the pairs covered by the Keel–Tao and Christ–Kiselev arguments; the other pairs $`(2, r)` follow
by Bernstein's inequality in
{name (scope := "TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz")}`ContDiffBump.exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le`.
Put $`\gamma = n / 2 - n / r - 1 / q` and $`\gamma_1 = n / 2 - n / r_1 - 1 / q_1`. There is $`C`
such that for every $`j \in \mathbb{Z}` and every forcing term $`F : \mathbb{R} \to L^2(E)` that is
integrable in time,

$`\|\int_{s < t} D^{-1} \sin((t - s)D) P_j P_j F(s) ds\|_{L^q_t L^r_x}`
$`\le C 2^{j(\gamma + \gamma_1 - 1)} \|F\|_{L^{p_1}_t L^{r_1'}_x}`. -/
theorem
    exists_eLpNorm_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp
    {q r : ℝ≥0∞} (hq : 2 ≤ q) (hq_top : q ≠ ∞)
    (hqr : 2 * (q⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq2 : q = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2)
    {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))) :
              Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal - (q⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ _ _ _ ↦ by simp [eLpNorm_exponent_zero, Lp.aestronglyMeasurable]⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hE | hE
  · have : Subsingleton E := Module.finrank_zero_iff.1 hE
    refine ⟨0, fun j m hm F _ ↦
      (eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero (.of_forall fun t ↦ ?_)).trans_le zero_le⟩
    simp_rw [ContDiffBump.fourierMultiplierCLM_littlewoodPaley_eq_zero hm, zero_apply,
      map_zero, integral_zero]
  obtain ⟨hn, hr2⟩ :=
    two_le_finrank_of_waveAdmissible_of_two_le hq hq_top hr0 hqr hE
  -- In dimension `n ≥ 2` admissibility of `(q₁, r₁)` forces `r₁ ≥ 2`, also for `q₁ = ∞`.
  have hr₁ := two_le_of_waveAdmissible (ENNReal.HolderConjugate.ne_zero r₁ r₁') hqr₁ hn
  -- Test against `L^{p}_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  have := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hq)
  have := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr2)
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_inner_setIntegral_Iio_waveSinPropagator_sub_le
    (p := (1 - q⁻¹)⁻¹) (r' := (1 - r⁻¹)⁻¹) (p₁ := p₁) (r₁' := r₁') hq hr2 hqr hq2 hq₁ hr₁ hqr₁
    hq₁2
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  have hPPF := (Lp.fourierMultiplierCLM ℂ m).integrable_comp
    ((Lp.fourierMultiplierCLM ℂ m).integrable_comp hF)
  exact (aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
    hPPF.aestronglyMeasurable).eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (p' := (1 - q⁻¹)⁻¹) (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ hC j m hm F G hF hG

/-- *The retarded Strichartz estimate for the frequency-localized wave Duhamel operator at the pairs
$`(\infty, r)`* in mixed norm. Let {lean}`E` have dimension $`n`, let $`P_j` be the $`L^2` Fourier
multiplier with the Littlewood–Paley cutoff $`\psi_j` built from {lean}`φ` as symbol, let
$`2 \le r \le \infty` and let $`\gamma = n / 2 - n / r`. Let $`(q_1, r_1)` be wave-admissible with
$`2 \le q_1 \le \infty` and $`2 \le r_1`, with Hölder conjugates {lean}`p₁` and {lean}`r₁'`, where
$`q_1 = 2` only if $`1 + (n - 1) / r_1 = (n - 1) / 2` in dimension $`n \ge 4`; the other pairs
$`(2, r_1)` follow by Bernstein's inequality in
{name (scope := "TauCeti.Analysis.PDE.Wave.InhomogeneousStrichartz")}`ContDiffBump.exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le`.
Put $`\gamma_1 = n / 2 - n / r_1 - 1 / q_1`. There is $`C` such that for every $`j` and every
integrable $`F`,

$`\|\int_{s < t} D^{-1} \sin((t - s)D) P_j P_j F(s) ds\|_{L^{\infty}_t L^r_x}`
$`\le C 2^{j(\gamma + \gamma_1 - 1)} \|F\|_{L^{p_1}_t L^{r_1'}_x}`.

In dimension $`n \ge 2` the bound $`2 \le r_1` follows from wave-admissibility
({name}`TauCeti.two_le_of_waveAdmissible`); in dimension $`1` every {lean}`r₁` is admissible with
$`q_1 = \infty`. -/
theorem
    exists_eLpNorm_top_eLpNorm_setIntegral_Iio_waveSinPropagator_sub_littlewoodPaley_le_of_sharp
    {r : ℝ≥0∞} (hr : 2 ≤ r) {p₁ q₁ r₁ r₁' : ℝ≥0∞} [p₁.HolderConjugate q₁]
    [r₁'.HolderConjugate r₁] (hq₁ : 2 ≤ q₁) (hr₁ : 2 ≤ r₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal ≤
      ((Module.finrank ℝ E : ℝ) - 1) / 2)
    (hq₁2 : q₁ = 2 → 3 < Module.finrank ℝ E ∧
      1 + ((Module.finrank ℝ E : ℝ) - 1) * (r₁⁻¹).toReal = ((Module.finrank ℝ E : ℝ) - 1) / 2) :
    ∃ C : ℝ≥0, ∀ (j : ℤ) (m : Lp ℂ ∞ (volume : Measure E)),
      m =ᵐ[volume] (fun ξ ↦ (φ.littlewoodPaley j ξ : ℂ)) →
      ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
        eLpNorm (fun t ↦ eLpNorm ((∫ s in Set.Iio t, waveSinPropagator ℂ (t - s)
            (Lp.fourierMultiplierCLM ℂ m (Lp.fourierMultiplierCLM ℂ m (F s))) :
              Lp ℂ 2 (volume : Measure E))) r volume) ∞ volume ≤
          C * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r⁻¹).toReal) + ((Module.finrank ℝ E : ℝ) / 2 -
            Module.finrank ℝ E * (r₁⁻¹).toReal - (q₁⁻¹).toReal) - 1)) *
            eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with hE | hE
  · have : Subsingleton E := Module.finrank_zero_iff.1 hE
    refine ⟨0, fun j m hm F _ ↦
      (eLpNorm_eLpNorm_eq_zero_of_ae_eq_zero (.of_forall fun t ↦ ?_)).trans_le zero_le⟩
    simp_rw [ContDiffBump.fourierMultiplierCLM_littlewoodPaley_eq_zero hm, zero_apply,
      map_zero, integral_zero]
  -- Test against `L¹_t L^{r'}_x` with `r'` the Hölder conjugate of `r`.
  have := ENNReal.HolderConjugate.inv_one_sub_inv' (one_le_two.trans hr)
  obtain ⟨C, hC⟩ := φ.exists_enorm_integral_inner_setIntegral_Iio_waveSinPropagator_sub_le
    (p := 1) (r' := (1 - r⁻¹)⁻¹) (p₁ := p₁) (r₁' := r₁') le_top hr
    (waveAdmissible_top_of_two_le hr hE) (by simp) hq₁ hr₁ hqr₁ hq₁2
  refine ⟨C, fun j m hm F hF ↦ ?_⟩
  have hPPF := (Lp.fourierMultiplierCLM ℂ m).integrable_comp
    ((Lp.fourierMultiplierCLM ℂ m).integrable_comp hF)
  refine (aestronglyMeasurable_setIntegral_Iio_waveSinPropagator_sub
    hPPF.aestronglyMeasurable).eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ)
    (p' := 1) (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ (hC j m hm F G hF hG).trans_eq ?_
  rw [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]

end ContDiffBump
