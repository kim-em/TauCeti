/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Sobolev
public import TauCeti.Analysis.PDE.Schrodinger.DualForcing
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.PDE.Schrodinger.FourierMultiplier
import TauCeti.MeasureTheory.Function.Lp.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity-shifted Strichartz estimates with forcing in a dual Strichartz space

On a finite-dimensional real inner product space $`E` of dimension $`n \ge 1`, let
$`S(t) = \exp(it\Delta)` be the Schrödinger propagator, let $`(q, r)` and $`(q_1, r_1)` be
admissible pairs, $`2 \le q \le \infty` and $`2 / q + n / r = n / 2` with $`n \ge 3` when $`q = 2`,
and let $`p_1`, $`r_1'` be the Hölder conjugates of $`q_1`, $`r_1`. The Strichartz estimate for
$`i \partial_t u + \Delta u = G` bounds the solution in $`L^q_t L^r_x` by the initial value in
$`L^2` and the forcing in the dual Strichartz space $`L^{p_1}_t L^{r_1'}_x`
({name}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le`). For
$`r_1 > 2` this space is not contained in $`L^1_t L^2_x`: at the endpoint pair $`(2, 2n / (n - 2))`
it is $`L^2_t L^{2n / (n + 2)}_x`.

Let $`g(D)` be the Fourier multiplier on tempered distributions with a symbol $`g`
({name}`TemperedDistribution.fourierMultiplierCLM`), such as a directional derivative $`\partial_m`
or a Bessel potential $`J^s`. Since $`g(D)` commutes with $`S(t)` and with the Laplacian, a
distributional solution $`u, G : \mathbb{R} \to \mathcal{S}'(E)` of $`i \partial_t u + \Delta u = G`
on $`[0, T]`,

$`u(t)(\varphi) = u(0)(\varphi) + i \int_{(0,t]} (u(s)(\Delta\varphi) - G(s)(\varphi)) \, ds`,

obeys the Strichartz estimate after $`g(D)` on the exact domain of $`g(D)`, with the forcing in the
dual Strichartz space. Suppose that $`g(D) u(t)` is an $`L^2` function $`v(t)`, continuous in
$`t \in [0, T]`, and that $`g(D) G(s)` is, for almost every $`s \in (0, T]`, the tempered
distribution of $`\Phi(s)`, for some $`\Phi \in L^{p_1}((0, T]; L^{r_1'})`. Neither $`u` and $`G`
nor $`g(D) G` need take values in $`L^2`. Then:

* $`v` is the solution $`v(t) = S(t) v(0) - i \int_{(0,t)} S(t - s) \Phi(s) ds` with data $`v(0)`
  and forcing $`\Phi`, the retarded integral being {name}`TauCeti.schrodingerRetardedL`
  ({forward}`TauCeti.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_fourierMultiplierCLM_eq`);
* hence
  $`\|g(D) u\|_{L^q([0, T]; L^r)} \le C (\|g(D) u(0)\|_2 + \|g(D) G\|_{L^{p_1}((0, T]; L^{r_1'})})`
  with $`C` depending neither on $`g`, $`u`, $`G` nor $`T`
  ({forward}`TauCeti.exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq_of_continuousOn`).

For a directional derivative this is
{forward}`TauCeti.exists_eLpNorm_eLpNorm_le_of_lineDerivOp_eq_of_continuousOn`. For the Bessel
potential $`J^s` ({name}`TemperedDistribution.besselPotential`) it is
{forward}`TauCeti.exists_eLpNorm_eLpNorm_le_of_besselPotential_eq_of_continuousOn`: the $`L^r` norm
of $`J^s w` is the norm of $`w` in the Bessel-potential space $`H^{s,r}`, so this bounds the
solution in $`L^q_t H^{s,r}_x` by the data in $`H^s = H^{s,2}` and the forcing in
$`L^{p_1}_t H^{s,r_1'}_x`, for every real order $`s`.

These complement {name}`TauCeti.exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq`, which assumes
$`g(D) u` and $`g(D) G` integrable in time with values in $`L^2`, and the estimates for data in
$`H^s` and forcing integrable in time with values in $`H^s`
({name (scope := "TauCeti.Analysis.PDE.Schrodinger.Sobolev")}`TauCeti.BesselPotentialSpace.exists_eLpNorm_eLpNorm_toLp_schrodingerDuhamel_le`).

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3 and Section 2.3.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2.
-/

public section

noncomputable section

open MeasureTheory Set Complex Real TemperedDistribution
open scoped ENNReal NNReal InnerProductSpace Laplacian LineDeriv SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

variable {q q₁ p₁ r r₁ r₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ r₁')] [p₁.HolderConjugate q₁]
  [r₁'.HolderConjugate r₁]

include r₁ in
/-- The pairing $`s \mapsto \int \langle \psi(x), \Phi(s)(x) \rangle \, dx` of a Schwartz function
with a forcing $`\Phi \in L^{p_1}((0, T]; L^{r_1'})` is integrable on every $`(0, t]`: it lies in
$`L^{p_1}((0, T])`, and $`(0, T]` has finite measure. -/
private theorem integrableOn_integral_inner (ψ : 𝓢(E, ℂ)) {T : ℝ}
    (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict (Ioc 0 T))) (t : ℝ) :
    IntegrableOn (fun s ↦ ∫ x, ⟪ψ x, (Φ s : E → ℂ) x⟫_ℂ) (Ioc 0 t)
      (volume.restrict (Ioc 0 T)) := by
  have : r₁.HolderConjugate r₁' := (inferInstance : r₁'.HolderConjugate r₁).symm
  set L := (ψ.memLp r₁ this.ne_zero).innerLpCLM ℂ (q' := r₁')
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  refine (((Lp.memLp (L.compLpL p₁ (volume.restrict (Ioc 0 T)) Φ)).integrable
    Fact.out).congr ?_).integrableOn
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p₁) L Φ] with s hs
  rw [hs, MemLp.innerLpCLM_apply]

/-- *Distributional solutions are given by the retarded integral after a Fourier multiplier*, with
forcing in a dual Strichartz space. Let {lean}`p₁` and {lean}`r₁'` be the Hölder conjugates of an
admissible pair $`(q_1, r_1)` in dimension $`n \ge 1`, $`2 \le q_1 \le \infty` and
$`2 / q_1 + n / r_1 = n / 2`, with $`n \ge 3` when $`q_1 = 2`. Let
$`u, G : \mathbb{R} \to \mathcal{S}'(E)` satisfy $`i \partial_t u + \Delta u = G` on $`[0, T]` in
the sense of distributions in space,

$`u(t)(\varphi) = u(0)(\varphi) + i \int_{(0,t]} (u(s)(\Delta\varphi) - G(s)(\varphi)) \, ds`,

and let $`g : E \to \mathbb{C}` be a symbol. If $`g(D) u(t)` is an $`L^2` function $`v(t)` for
$`t \in [0, T]`, continuous in $`t`, and $`g(D) G(s)` is the tempered distribution of $`\Phi(s)` for
almost every $`s \in (0, T]`, where $`\Phi \in L^{p_1}((0, T]; L^{r_1'})`, then on $`[0, T]`

$`v(t) = S(t) v(0) - i R(t)`, where $`R` is {lean}`schrodingerRetardedL p₁ r₁' (Ioc 0 T) Φ`. -/
theorem eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_fourierMultiplierCLM_eq
    (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (g : E → ℂ) {u G : ℝ → 𝓢'(E, ℂ)} {v : ℝ → Lp ℂ 2 (volume : Measure E)} {T : ℝ}
    {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict (Ioc 0 T))}
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
      u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ))
    (hv : ∀ t ∈ Icc 0 T, fourierMultiplierCLM ℂ g (u t) = v t) (hvc : ContinuousOn v (Icc 0 T))
    (hG : ∀ᵐ s ∂volume.restrict (Ioc 0 T),
      fourierMultiplierCLM ℂ g (G s) = (Φ s : 𝓢'(E, ℂ))) :
    EqOn v (fun t ↦ schrodingerPropagator ℂ t (v 0) -
      I • schrodingerRetardedL p₁ r₁' (Ioc 0 T) Φ t) (Icc 0 T) := by
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty_of_lt hT]
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  refine eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq hE hq₁
    hn₁ hqr₁ measurableSet_Ioc (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) (v 0) Φ hvc
    fun ψ t ht ↦ ?_
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  -- Test the weak formulation of `g(D) u` against `conj ψ`, so that the pairings of the `L²`
  -- functions `v s` become inner products with `ψ`.
  have hw := fourierMultiplierCLM_apply_eq_add_I_smul_setIntegral g h (SchwartzMap.conjCLM ψ) ht
  rw [hv t ht, hv 0 h0, setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
    rw [hv s (Ioc_subset_Icc_self (hsub hs))]] at hw
  simp only [Lp.toTemperedDistribution_apply_eq_inner, SchwartzMap.conjCLM_conjCLM,
    SchwartzMap.laplacian_conjCLM] at hw
  -- The forcing pairs with `conj ψ` as `Φ s` does, for almost every time in `(0, t]`.
  set F := fun s ↦ ∫ x, ⟪ψ x, (Φ s : E → ℂ) x⟫_ℂ
  have hGF : (fun s ↦ fourierMultiplierCLM ℂ g (G s) (SchwartzMap.conjCLM ψ))
      =ᵐ[volume.restrict (Ioc 0 t)] F := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG] with s hs
    rw [hs, Lp.toTemperedDistribution_apply_eq_integral_inner, SchwartzMap.conjCLM_conjCLM]
  have hFi : IntegrableOn F (Ioc 0 t) := by
    have hi := integrableOn_integral_inner (r₁ := r₁) ψ Φ t
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub] at hi
  have hvi : IntegrableOn (fun s ↦ ⟪(Δ ψ).toLp 2, v s⟫_ℂ) (Ioc 0 t) :=
    ((continuous_const.inner continuous_id).comp_continuousOn
      (hvc.mono (Icc_subset_Icc_right ht.2))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [hw, integral_sub hvi (hFi.congr hGF.symm), integral_congr_ae hGF,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 hsub, smul_eq_mul]

/-- *The Strichartz estimate on the exact domain of a Fourier multiplier, with forcing in a dual
Strichartz space*, for any two admissible pairs in dimension $`n \ge 1`: $`2 \le q, q_1 \le \infty`
with $`2 / q + n / r = n / 2` and $`2 / q_1 + n / r_1 = n / 2`, and $`n \ge 3` when $`q = 2` or
$`q_1 = 2`, where {lean}`p₁` and {lean}`r₁'` are the Hölder conjugates of {lean}`q₁` and {lean}`r₁`.
There is $`C` with the following property. Let $`g : E \to \mathbb{C}` be a symbol and let
$`u, G : \mathbb{R} \to \mathcal{S}'(E)` satisfy $`i \partial_t u + \Delta u = G` on $`[0, T]` in
the sense of distributions in space,

$`u(t)(\varphi) = u(0)(\varphi) + i \int_{(0,t]} (u(s)(\Delta\varphi) - G(s)(\varphi)) \, ds`.

If $`g(D) u(t)` is an $`L^2` function $`v(t)` for $`t \in [0, T]`, continuous in $`t`, and
$`g(D) G(s)` is the tempered distribution of $`\Phi(s)` for almost every $`s \in (0, T]`, where
$`\Phi \in L^{p_1}((0, T]; L^{r_1'})`, then

$`\|v\|_{L^q([0, T]; L^r)} \le C (\|v(0)\|_2 + \|\Phi\|_{L^{p_1}((0, T]; L^{r_1'})})`.

The constant depends neither on $`g` nor on $`T`. -/
theorem exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq_of_continuousOn
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (g : E → ℂ) (u G : ℝ → 𝓢'(E, ℂ)) (v : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ)
      (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict (Ioc 0 T))),
      (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
        u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ)) →
      (∀ t ∈ Icc 0 T, fourierMultiplierCLM ℂ g (u t) = v t) → ContinuousOn v (Icc 0 T) →
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), fourierMultiplierCLM ℂ g (G s) = (Φ s : 𝓢'(E, ℂ))) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q (volume.restrict (Icc 0 T)) ≤
        C * (‖v 0‖ₑ + ‖Φ‖ₑ) := by
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
      (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C, fun g u G v T Φ h hv hvc hG ↦ ?_⟩
  have hsol := eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_fourierMultiplierCLM_eq
    hE hq₁ hn₁ hqr₁ g h hv hvc hG
  rw [eLpNorm_congr_ae ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by rw [hsol ht])]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (hC (v 0) measurableSet_Ioc Φ)

/-- *The Strichartz estimate for a directional derivative, with forcing in a dual Strichartz space*,
for any two admissible pairs in dimension $`n \ge 1`. There is $`C` such that, whenever
$`u, G : \mathbb{R} \to \mathcal{S}'(E)` satisfy $`i \partial_t u + \Delta u = G` on $`[0, T]` in
the sense of distributions in space and, for a direction $`m`, $`\partial_m u = v` on $`[0, T]` with
$`v` continuous with values in $`L^2` and $`\partial_m G(s) = \Phi(s)` for almost every
$`s \in (0, T]` with $`\Phi \in L^{p_1}((0, T]; L^{r_1'})`,

$`\|v\|_{L^q([0, T]; L^r)} \le C (\|v(0)\|_2 + \|\Phi\|_{L^{p_1}((0, T]; L^{r_1'})})`. -/
theorem exists_eLpNorm_eLpNorm_le_of_lineDerivOp_eq_of_continuousOn
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (m : E) (u G : ℝ → 𝓢'(E, ℂ)) (v : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ)
      (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict (Ioc 0 T))),
      (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
        u t φ = u 0 φ + I • ∫ s in Ioc 0 t, (u s (Δ φ) - G s φ)) →
      (∀ t ∈ Icc 0 T, ∂_{m} (u t) = v t) → ContinuousOn v (Icc 0 T) →
      (∀ᵐ s ∂volume.restrict (Ioc 0 T), ∂_{m} (G s) = (Φ s : 𝓢'(E, ℂ))) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q (volume.restrict (Icc 0 T)) ≤
        C * (‖v 0‖ₑ + ‖Φ‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq_of_continuousOn
    (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  -- `∂ₘ` is the Fourier multiplier with symbol `2πi ⟪ξ, m⟫`.
  exact ⟨C, fun m u G v T Φ h hv hvc hG ↦ hC _ u G v T Φ h
    (fun t ht ↦ (fourierMultiplierCLM_two_pi_I_smul_inner m _).trans (hv t ht)) hvc
    (hG.mono fun s hs ↦ (fourierMultiplierCLM_two_pi_I_smul_inner m _).trans hs)⟩

/-- *The regularity-shifted Strichartz estimate, with forcing in a dual Strichartz space*, for any
two admissible pairs in dimension $`n \ge 1` and every real order $`s`. Let $`J^s` be the Bessel
potential ({name}`TemperedDistribution.besselPotential`). There is $`C`, independent of $`s`, such
that, whenever $`u, G : \mathbb{R} \to \mathcal{S}'(E)` satisfy $`i \partial_t u + \Delta u = G` on
$`[0, T]` in the sense of distributions in space, $`J^s u = v` on $`[0, T]` with $`v` continuous
with values in $`L^2`, and $`J^s G(\tau) = \Phi(\tau)` for almost every $`\tau \in (0, T]` with
$`\Phi \in L^{p_1}((0, T]; L^{r_1'})`,

$`\|J^s u\|_{L^q([0, T]; L^r)} \le C (\|J^s u(0)\|_2 + \|J^s G\|_{L^{p_1}((0, T]; L^{r_1'})})`.

The norms are those of $`u` in $`L^q([0, T]; H^{s,r})`, of $`u(0)` in $`H^s` and of $`G` in
$`L^{p_1}((0, T]; H^{s,r_1'})`. -/
theorem exists_eLpNorm_eLpNorm_le_of_besselPotential_eq_of_continuousOn
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (s : ℝ) (u G : ℝ → 𝓢'(E, ℂ)) (v : ℝ → Lp ℂ 2 (volume : Measure E)) (T : ℝ)
      (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict (Ioc 0 T))),
      (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T,
        u t φ = u 0 φ + I • ∫ τ in Ioc 0 t, (u τ (Δ φ) - G τ φ)) →
      (∀ t ∈ Icc 0 T, besselPotential E ℂ s (u t) = v t) → ContinuousOn v (Icc 0 T) →
      (∀ᵐ τ ∂volume.restrict (Ioc 0 T), besselPotential E ℂ s (G τ) = (Φ τ : 𝓢'(E, ℂ))) →
      eLpNorm (fun t ↦ eLpNorm (v t) r volume) q (volume.restrict (Icc 0 T)) ≤
        C * (‖v 0‖ₑ + ‖Φ‖ₑ) := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_eLpNorm_le_of_fourierMultiplierCLM_eq_of_continuousOn
    (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  -- `J^s` is the Fourier multiplier with symbol `(1 + ‖ξ‖²)^(s/2)`.
  exact ⟨C, fun s u G v T Φ h hv hvc hG ↦ hC _ u G v T Φ h
    (fun t ht ↦ by rw [← hv t ht, besselPotential]) hvc
    (hG.mono fun τ hτ ↦ by rw [← hτ, besselPotential])⟩

end TauCeti
