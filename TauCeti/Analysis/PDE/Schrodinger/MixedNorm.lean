/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Duhamel
public import TauCeti.Analysis.PDE.Schrodinger.Strichartz
import TauCeti.Analysis.PDE.Schrodinger.Endpoint
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# Strichartz estimates for the Schrödinger equation in mixed norms

On a finite-dimensional real inner product space $`E` of dimension $`n \ge 1`, let
$`S(t) = \exp(it\Delta)` be the Schrödinger propagator. A pair $`(q, r)` is admissible when
$`2 \le q \le \infty` and $`2 / q + n / r = n / 2`, with $`n \ge 3` when $`q = 2`; then
$`2 \le r \le \infty`. For $`2 < q < \infty` it is a non-endpoint pair, and $`r = \infty` occurs
only on the line, at $`(4, \infty)`; for $`q = 2` it is the endpoint pair $`(2, 2n / (n - 2))` of
Keel and Tao; for $`q = \infty` it is the energy pair $`(\infty, 2)`. The Schrödinger propagator is
unitary and satisfies the dispersive estimate $`\|S(t) g\|_\infty \le (4\pi|t|)^{-n/2} \|g\|_1`
({name}`TauCeti.eLpNorm_schrodingerPropagator_adjoint_le_top`), so the abstract Strichartz theorems
of {module}`TauCeti.Analysis.PDE.Strichartz.Admissible`, with decay rate $`\sigma = n / 2`, bound
the pairings of $`S(t) f` and of the retarded Duhamel integral with $`L^2`-valued test functions at
every admissible pair. Duality for mixed norms
({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le`)
turns these weak estimates into bounds in the mixed norm
$`\|u\|_{L^q_t L^r_x} = \|t \mapsto \|u(t)\|_{L^r}\|_{L^q}`. Write $`p_1` and $`r_1'` for the Hölder
conjugates of $`q_1` and $`r_1`, so that $`L^{p_1}_t L^{r_1'}_x` is the dual Strichartz space of
$`(q_1, r_1)`.

* the homogeneous estimate $`\|S(t) f\|_{L^q_t L^r_x} \le C \|f\|_2`
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le`), with its case
  $`\|S(t) f\|_{L^4_t L^\infty_x} \le C \|f\|_2` on the line
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_le_of_finrank_eq_one`), and its
  diagonal case $`q = r = 2 + 4 / n`, Strichartz's space-time estimate
  $`\|S(t) f\|_{L^{2+4/n}(\mathbb{R} \times E)} \le C \|f\|_2`
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le`);
* the retarded estimate, for two admissible pairs $`(q, r)` and $`(q_1, r_1)`,
  $`\left\|\int_{s < t} S(t - s) F(s) \, ds\right\|_{L^q_t L^r_x} \le C \|F\|_{L^{p_1}_t L^{r_1'}_x}`
  for forcing terms $`F : \mathbb{R} \to L^2(E)` integrable in time
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le`);
* the Strichartz estimate for the mild solution $`u` =
  {forward_lean}`TauCeti.schrodingerDuhamel f F` of the inhomogeneous equation
  $`i \partial_t u + \Delta u = F`, $`u(0) = f`, for two admissible pairs, on every interval of
  times $`I \subseteq [0, \infty)` containing $`0`, such as $`[0, T]` and the half-line
  $`[0, \infty)`: $`\|u\|_{L^q(I; L^r)} \le C (\|f\|_2 + \|F\|_{L^{p_1}(I; L^{r_1'})})` with $`C`
  independent of $`I` ({forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`).

The pairs may coincide, either or both may be the endpoint pair or the energy pair, and on the line
either may be $`(4, \infty)`. With the energy pair on both sides the estimate is the energy estimate
{name}`TauCeti.norm_schrodingerDuhamel_le`. The forcing term is assumed integrable on $`I` with
values in $`L^2`, so that Duhamel's formula is a Bochner integral.

The dimension $`n = 0` is excluded: there $`2 / q + n / r = n / 2` forces only $`q = \infty` and
leaves every $`r` admissible.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2 and Corollary 1.3.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace InnerProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {q q₁ p₁ r r₁ r₁' : ℝ≥0∞}

/-- *The Strichartz estimate for the Schrödinger equation* at every admissible pair, in every
dimension $`n \ge 1`: $`2 \le q \le \infty` and $`2 / q + n / r = n / 2`, with $`n \ge 3` when
$`q = 2`. There is $`C` such that for every $`f \in L^2(E)`,

$`\|S(t) f\|_{L^q_t L^r_x} \le C \|f\|_2`.

For $`q = 2` this is the endpoint estimate of Keel and Tao, for $`q = \infty` the pair is the energy
pair $`(\infty, 2)`, and on the line the pairs include $`(4, \infty)`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_le (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume) q volume ≤ C * ‖f‖ₑ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun f ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  -- Test against `L^p_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  obtain ⟨_, _⟩ := holderConjugate_inv_one_sub_inv_of_admissible hE hq hr0 hqr
  obtain ⟨hM, hD, hUm⟩ := schrodingerPropagator_dispersive (E := E)
  obtain ⟨C, hC⟩ := exists_enorm_integral_inner_apply_le_of_dispersive
    (H := Lp ℂ 2 (volume : Measure E)) (μ := (volume : Measure E))
    (σ := (Module.finrank ℝ E : ℝ) / 2) (p := (1 - q⁻¹)⁻¹) (q := q) (r := r)
    (r' := (1 - r⁻¹)⁻¹) (by positivity) hq (one_lt_half_finrank_of_eq_two hn)
    (by linear_combination hqr / 2) _ 1
  refine ⟨C, fun f ↦ (continuous_phasePropagator_apply laplacianSymbol f).aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (p' := (1 - q⁻¹)⁻¹)
      (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ ?_⟩
  refine hC _ hM hD hUm f G hG.aestronglyMeasurable ?_
  simp_rw [adjoint_schrodingerPropagator]
  exact integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG

/-- *The Strichartz estimate for the Schrödinger equation on the line*, at the admissible pair
$`(4, \infty)`. There is $`C` such that for every $`f \in L^2(E)` on a one-dimensional space
{lean}`E`,

$`\|S(t) f\|_{L^4_t L^\infty_x} \le C \|f\|_2`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_le_of_finrank_eq_one
    (hE : Module.finrank ℝ E = 1) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) ∞ volume) 4 volume ≤ C * ‖f‖ₑ :=
  exists_eLpNorm_eLpNorm_schrodingerPropagator_le (E := E) (r := ∞) (by simp [hE])
    (by norm_num) (by norm_num) (by simp [hE]; norm_num)

/-- *Strichartz's estimate*, the diagonal case $`q = r` of the Strichartz estimates. In every
dimension $`n \ge 1` the pair $`q = r = 2 + 4 / n` is admissible, $`(2 + n) / (2 + 4 / n) = n / 2`,
and there is $`C` such that for every $`f \in L^2(E)`,

$`\|S(t) f\|_{L^{2+4/n}_t L^{2+4/n}_x} \le C \|f\|_2`,

a bound in the space-time Lebesgue space $`L^{2+4/n}(\mathbb{R} \times E)`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_two_add_four_div_le
    (hE : 0 < Module.finrank ℝ E) :
    ∃ C : ℝ≥0, ∀ f : Lp ℂ 2 (volume : Measure E),
      eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) (2 + 4 / Module.finrank ℝ E) volume)
        (2 + 4 / Module.finrank ℝ E) volume ≤ C * ‖f‖ₑ := by
  have hp : ((2 + 4 / Module.finrank ℝ E : ℝ≥0∞)⁻¹).toReal =
      Module.finrank ℝ E / (Module.finrank ℝ E + 2) / 2 := by
    simp [ENNReal.inv_two_add_four_div_natCast hE.ne', ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ Module.finrank ℝ E / (Module.finrank ℝ E + 2))]
    ring
  refine exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE le_self_add
    (fun h ↦ absurd h (ENNReal.lt_add_right (by simp) (by simp)).ne') ?_
  rw [hp]
  field_simp
  ring

/-- *The retarded Strichartz estimate for the Schrödinger equation* for any two admissible pairs, in
every dimension $`n \ge 1`: $`2 \le q, q_1 \le \infty` with $`2 / q + n / r = n / 2` and
$`2 / q_1 + n / r_1 = n / 2`, and $`n \ge 3` when $`q = 2` or $`q_1 = 2`, where {lean}`p₁` and
{lean}`r₁'` are the Hölder conjugates of {lean}`q₁` and {lean}`r₁`. There is $`C` such that for
every forcing term $`F : \mathbb{R} \to L^2(E)` that is integrable in time,

$`\left\|\int_{s < t} S(t - s) F(s) \, ds\right\|_{L^q_t L^r_x} \le C \|F\|_{L^{p_1}_t L^{r_1'}_x}`.

The two pairs may coincide, either or both may be the endpoint pair or the energy pair
$`(\infty, 2)`, and on the line either may be $`(4, \infty)`. -/
theorem exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ F : ℝ → Lp ℂ 2 (volume : Measure E), Integrable F →
      eLpNorm (fun t ↦ eLpNorm ((∫ s in Iio t, schrodingerPropagator ℂ (t - s) (F s) :
          Lp ℂ 2 (volume : Measure E))) r volume) q volume ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun F _ ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  -- Test against `L^p_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  obtain ⟨_, _⟩ := holderConjugate_inv_one_sub_inv_of_admissible hE hq hr0 hqr
  obtain ⟨C, hC⟩ :=
    exists_enorm_integral_setIntegral_Iio_inner_schrodingerPropagator_sub_le_of_integrable
      (p := (1 - q⁻¹)⁻¹) (r' := (1 - r⁻¹)⁻¹) (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C, fun F hF ↦ (aestronglyMeasurable_setIntegral_Iio_phasePropagator_sub laplacianSymbol
    hF.aestronglyMeasurable
    |>.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (p' := (1 - q⁻¹)⁻¹)
      (q' := (1 - r⁻¹)⁻¹) fun G hG _ ↦ ?_)⟩
  -- Move the pairing with `G t` inside the integral over `s < t`.
  simp_rw [inner_setIntegral_Iio_phasePropagator_sub _ hF, ← schrodingerPropagator_def]
  exact hC F G hF.aestronglyMeasurable hG.aestronglyMeasurable
    (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hF)
    (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG)

/-- *The Strichartz estimate for the inhomogeneous Schrödinger equation* for any two admissible
pairs, in every dimension $`n \ge 1`: $`2 \le q, q_1 \le \infty` with $`2 / q + n / r = n / 2` and
$`2 / q_1 + n / r_1 = n / 2`, and $`n \ge 3` when $`q = 2` or $`q_1 = 2`, where {lean}`p₁` and
{lean}`r₁'` are the Hölder conjugates of {lean}`q₁` and {lean}`r₁`. There is $`C` such that for
every interval of times $`I \subseteq [0, \infty)` containing $`0`, such as $`[0, T]` or
$`[0, \infty)`, every initial value $`f \in L^2(E)` and every forcing term
$`F : \mathbb{R} \to L^2(E)` integrable on $`I`, the mild solution $`u` =
{forward_lean}`TauCeti.schrodingerDuhamel f F` of $`i \partial_t u + \Delta u = F`, $`u(0) = f`,
satisfies

$`\|u\|_{L^q(I; L^r)} \le C (\|f\|_2 + \|F\|_{L^{p_1}(I; L^{r_1'})})`.

The constant does not depend on $`I`. The two pairs may coincide, either or both may be the
endpoint pair or the energy pair $`(\infty, 2)`, and on the line either may be $`(4, \infty)`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerDuhamel_le
    [p₁.HolderConjugate q₁] [r₁'.HolderConjugate r₁] (hE : 0 < Module.finrank ℝ E)
    (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) (F : ℝ → Lp ℂ 2 (volume : Measure E))
      (I : Set ℝ) [I.OrdConnected], 0 ∈ I → I ⊆ Ici 0 → IntegrableOn F I →
      eLpNorm (fun t ↦ eLpNorm (schrodingerDuhamel f F t) r volume) q (volume.restrict I) ≤
        C * (‖f‖ₑ + eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun f F I _ _ _ _ ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le
    (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C₁ + C₂, fun f F I hIc hI0 hI hF ↦ ?_⟩
  have hr2 := two_le_of_admissible_of_finrank_pos hE hr0 hqr
  have hIm : MeasurableSet I := hIc.measurableSet
  -- Cut the forcing term off to the positive times of `I`.
  set FJ := (I ∩ Ioi 0).indicator F
  have hFJ : Integrable FJ :=
    (integrable_indicator_iff (hIm.inter measurableSet_Ioi)).2 (hF.mono_set inter_subset_left)
  set Φ := fun t ↦ ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (FJ s)
  -- The `Lʳ` norm of `u(t)` is at most that of `S(t) f` plus that of `Φ(t)`.
  have hle (t : ℝ) : ‖eLpNorm ((schrodingerPropagator ℂ t f - Complex.I • Φ t :
      Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume‖ₑ ≤
      ‖eLpNorm (schrodingerPropagator ℂ t f) r volume + eLpNorm (Φ t) r volume‖ₑ := by
    simp only [eNorm_eq_self]
    rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    refine (eLpNorm_sub_le (one_le_two.trans hr2)).trans_eq ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
  -- The forcing norms of `FJ` on the line are those of `F` on `I ∩ (0, ∞)`, at most those on `I`.
  have hFJnorm : eLpNorm (fun s ↦ eLpNorm (FJ s) r₁' volume) p₁ volume ≤
      eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I) :=
    (eLpNorm_eLpNorm_apply_indicator (T := id) rfl
      (hIm.inter measurableSet_Ioi).nullMeasurableSet F).le.trans
      (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl))
  -- On `I`, `u(t)` is `S(t) f` minus `i` times the retarded integral of the cut-off forcing term.
  calc _ = eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f - Complex.I • Φ t :
          Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume) q (volume.restrict I) :=
        eLpNorm_congr_ae ((ae_restrict_mem hIm).mono fun t ht ↦ by
          rw [schrodingerDuhamel_eq_sub_setIntegral_Iio_indicator_inter_Ioi f F hI0 ht (hI ht)])
    _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume +
          eLpNorm (Φ t) r volume) q (volume.restrict I) :=
        eLpNorm_mono_eNorm (AEStronglyMeasurable.aemeasurable_eLpNorm_Lp
          ((continuous_phasePropagator_apply laplacianSymbol f).aestronglyMeasurable.sub
            ((aestronglyMeasurable_setIntegral_Iio_phasePropagator_sub laplacianSymbol
              hFJ.aestronglyMeasurable).const_smul Complex.I)).restrict .rfl r).aestronglyMeasurable
          hle
    _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume) q volume +
          eLpNorm (fun t ↦ eLpNorm (Φ t) r volume) q volume :=
        (eLpNorm_add_le (one_le_two.trans hq)).trans
          (add_le_add (eLpNorm_mono_measure _ Measure.restrict_le_self)
            (eLpNorm_mono_measure _ Measure.restrict_le_self))
    _ ≤ C₁ * ‖f‖ₑ + C₂ * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ (volume.restrict I) :=
        add_le_add (hC₁ f) ((hC₂ FJ hFJ).trans (by gcongr))
    _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul, mul_add, mul_add]
        gcongr
        · exact le_self_add
        · exact le_add_self

end TauCeti
