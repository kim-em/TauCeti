/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.PDE.Schrodinger.MixedNorm
import TauCeti.Analysis.PDE.Schrodinger.EnergyPair
import TauCeti.Analysis.PDE.Schrodinger.Endpoint
import TauCeti.Analysis.PDE.Schrodinger.WeakSolution
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Duality.Norming
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import TauCeti.MeasureTheory.Function.Lp.LpValuedRepresentative
import TauCeti.MeasureTheory.Function.Lp.MixedNorm
import TauCeti.MeasureTheory.Function.Lp.MixedNorm.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The Schrödinger equation with forcing in a dual Strichartz space

On a finite-dimensional real inner product space $`E` of dimension $`n \ge 1`, let
$`S(t) = \exp(it\Delta)` be the Schrödinger propagator and let $`(q_1, r_1)` be an admissible pair:
$`2 \le q_1 \le \infty` and $`2 / q_1 + n / r_1 = n / 2`, with $`n \ge 3` when $`q_1 = 2`. Write
$`p_1` and $`r_1'` for the Hölder conjugates of $`q_1` and $`r_1`, so that $`L^{p_1}_t L^{r_1'}_x`
is the dual Strichartz space of $`(q_1, r_1)`; for the energy pair $`(\infty, 2)` it is
$`L^1_t L^2_x`. Duhamel's formula {name}`TauCeti.schrodingerDuhamel` solves
$`i \partial_t u + \Delta u = F`, $`u(0) = f`, for forcings $`F : \mathbb{R} \to L^2(E)` that are
integrable in time, so that $`\int_0^t S(t - s) F(s) ds` is a Bochner integral in $`L^2`. The
Strichartz estimates ({name}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`) only see the
norm of $`F` in $`L^{p_1}_t L^{r_1'}_x`, and this file extends the solution to every forcing in that
space, by completion.

The forcing space is the Bochner space $`L^{p_1}(I; L^{r_1'}(E))` on a measurable set of times $`I`,
$`\operatorname{Lp}(\operatorname{Lp}(\mathbb{C}, r_1', \operatorname{volume}), p_1, \operatorname{volume}|_I)`.
Its elements need not take values in $`L^2`. Those that have an $`L^2`-valued representative
integrable on $`I` are dense, since $`p_1 \le 2` and $`r_1' \le 2` are finite: the indicators
$`1_A c` of sets of finite measure span a dense subspace, and every $`c \in L^{r_1'}` is a limit of
Schwartz functions ({name}`MeasureTheory.Lp.dense_integrableRepSubmodule`). On them the retarded
integral $`t \mapsto \int_{s < t} S(t - s) (1_I F)(s) ds` is a bounded continuous function of time
with values in $`L^2`, and its supremum is at most $`C \|F\|_{L^{p_1}(I; L^{r_1'})}`
({name}`TauCeti.exists_enorm_setIntegral_schrodingerPropagator_sub_le`). So it extends uniquely to a
continuous linear map

the map {forward}`TauCeti.schrodingerRetardedL` at $`p_1`, $`r_1'`, $`I`, a continuous
$`\mathbb{C}`-linear map from $`L^{p_1}(I; L^{r_1'})` to the bounded continuous functions
$`\mathbb{R} \to L^2(E)`.

For a second admissible pair $`(q, r)`, the retarded Strichartz estimate
$`\|\operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi)\|_{L^q_t L^r_x} \le C \|\Phi\|_{L^{p_1}(I; L^{r_1'})}`
passes from the dense subspace to every $`\Phi` by duality: the solution is tested against bounded
$`L^2`-valued functions of time, and the pairing is continuous in $`\Phi`
({name}`MeasureTheory.AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_bounded_le`).
Either pair may be the energy pair or, in dimension $`n \ge 3`, the endpoint pair.

For a measurable set of nonnegative times $`I \subseteq [0, \infty)`, such as $`[0, T]` or the
half-line $`[0, \infty)`, and $`f \in L^2(E)`, the function
$`u(t) = S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)` is therefore
continuous in time with values in $`L^2`, satisfies
$`\sup_t \|u(t)\|_2 \le \|f\|_2 + C \|\Phi\|_{L^{p_1}(I; L^{r_1'})}` and
$`\|u\|_{L^q(\mathbb{R}; L^r)} \le C (\|f\|_2 + \|\Phi\|_{L^{p_1}(I; L^{r_1'})})` with $`C`
independent of $`I`, and is Duhamel's formula, with the forcing cut off to $`I`, at every time
$`t \ge 0` whenever $`\Phi` has an integrable $`L^2`-valued representative.

It solves $`i \partial_t u + \Delta u = \Phi`, $`u(0) = f`, in the sense of distributions in space:
for every Schwartz function $`\varphi`, which lies in $`L^{r_1}` and so pairs with the values
$`\Phi(s) \in L^{r_1'}` of the forcing, and every $`t \ge 0`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + i \left(\int_{(0,t]} \langle \Delta\varphi, u(s) \rangle ds - \int_{(0,t] \cap I} \int \langle \varphi(x), \Phi(s)(x) \rangle dx\, ds\right)`

({forward}`TauCeti.inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL`). Both sides are
continuous in $`\Phi`, and on forcings with an integrable $`L^2`-valued representative this is the
weak formulation of Duhamel's formula, {name}`TauCeti.inner_toLp_schrodingerDuhamel`. Conversely, a
function continuous on $`[0, T_0]` with values in $`L^2` that satisfies this identity for
$`t \in [0, T_0]` is $`u` there
({forward}`TauCeti.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq`),
by the uniqueness of weak solutions of the free equation tested against Schwartz functions,
{name}`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_I_mul_setIntegral_inner_toLp_laplacian`. So the
Cauchy problem with forcing in the dual Strichartz space is uniquely solvable in $`C([0, T_0]; L^2)`
for every $`T_0`, and with $`I = [0, \infty)` its solution on the half-line obeys the Strichartz
estimates on $`[0, \infty)`.

## Main declarations

* {forward}`TauCeti.schrodingerRetardedL`: the retarded integral on $`L^p(I; L^{r'})`.
* {forward}`TauCeti.schrodingerRetardedL_apply_of_ae_eq`: it is the Bochner integral
  $`\int_{s < t} S(t - s) (1_I F)(s) ds` when $`\Phi` has an $`L^2`-valued representative $`F`
  integrable on $`I`.
* {forward}`TauCeti.eq_schrodingerRetardedL`: it is the only continuous linear map with this
  property.
* {forward}`TauCeti.exists_norm_schrodingerRetardedL_le`: the energy bound
  $`\sup_t \|\operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)\|_2 \le C \|\Phi\|`,
  uniformly in $`I`.
* {forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerRetardedL_le`: the retarded Strichartz
  estimate in $`L^q_t L^r_x`, uniformly in $`I`.
* {forward}`TauCeti.schrodingerDuhamel_eq_sub_smul_schrodingerRetardedL`: for $`t \ge 0` and
  $`I \subseteq [0, \infty)`, Duhamel's formula with the forcing cut off to $`I` is
  $`S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)`.
* {forward}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le`:
  the Strichartz estimate for this solution, uniformly in $`I`, so on $`[0, T]` uniformly in $`T`
  and on $`[0, \infty)`.
* {forward}`TauCeti.inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL`: this solution
  solves the equation in the sense of distributions in space.
* {forward}`TauCeti.eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq`:
  it is the only such solution continuous in time with values in $`L^2`.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Theorem 2.3 and Section 2.3.
* M. Keel and T. Tao, _Endpoint Strichartz estimates_, Amer. J. Math. 120 (1998), 955–980,
  Theorem 1.2.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace BoundedContinuousFunction Laplacian SchwartzMap

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The retarded integral of an integrable forcing -/

section Integrable

variable {μ : Measure ℝ} {H : ℝ → Lp ℂ 2 (volume : Measure E)}

open scoped Classical in
variable (μ) in
/-- The retarded integral $`t \mapsto \int_{s < t} S(t - s) H(s) d\mu(s)` of an integrable forcing
{lean}`H`, as a bounded continuous function of time; $`0` if {lean}`H` is not integrable. -/
private def retardedBCF [NullSingletonClass μ] (H : ℝ → Lp ℂ 2 (volume : Measure E)) :
    ℝ →ᵇ Lp ℂ 2 (volume : Measure E) :=
  if hH : Integrable H μ then
    .ofNormedAddCommGroup (fun t ↦ ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (H s) ∂μ)
      (continuous_setIntegral_Iio_phasePropagator_sub _ hH) _
      (norm_setIntegral_Iio_phasePropagator_sub_le _ hH)
  else 0

private theorem retardedBCF_apply [NullSingletonClass μ] (hH : Integrable H μ) (t : ℝ) :
    retardedBCF μ H t = ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (H s) ∂μ := by
  simp [retardedBCF, hH]

private theorem retardedBCF_congr [NullSingletonClass μ] {H' : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hH : Integrable H μ) (h : H =ᵐ[μ] H') : retardedBCF μ H = retardedBCF μ H' := by
  ext1 t
  rw [retardedBCF_apply hH, retardedBCF_apply (hH.congr h)]
  exact setIntegral_congr_ae₀ nullMeasurableSet_Iio (h.mono fun s hs _ ↦ by rw [hs])

private theorem retardedBCF_add [NullSingletonClass μ] {H' : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hH : Integrable H μ) (hH' : Integrable H' μ) :
    retardedBCF μ (H + H') = retardedBCF μ H + retardedBCF μ H' := by
  ext1 t
  rw [add_apply, retardedBCF_apply (hH.add hH'), retardedBCF_apply hH,
    retardedBCF_apply hH', ← integral_add]
  · simp
  · exact (integrable_phasePropagator_apply _ (by fun_prop) hH).integrableOn
  · exact (integrable_phasePropagator_apply _ (by fun_prop) hH').integrableOn

private theorem retardedBCF_smul [NullSingletonClass μ] (hH : Integrable H μ) (c : ℂ) :
    retardedBCF μ (c • H) = c • retardedBCF μ H := by
  ext1 t
  rw [smul_apply, retardedBCF_apply (hH.smul c), retardedBCF_apply hH,
    ← integral_smul]
  simp

/-- On a measurable set of times {lean}`I`, the retarded integral against {name}`volume` restricted
to {lean}`I` is the retarded integral of the forcing cut off to {lean}`I`. -/
private theorem setIntegral_Iio_restrict_eq_indicator {I : Set ℝ} (hI : MeasurableSet I)
    (F : ℝ → Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (F s) ∂volume.restrict I =
      ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (I.indicator F s) := by
  have hind (s : ℝ) : schrodingerPropagator ℂ (t - s) (I.indicator F s) =
      I.indicator (fun s ↦ schrodingerPropagator ℂ (t - s) (F s)) s := by
    by_cases hs : s ∈ I <;> simp [hs]
  simp_rw [Measure.restrict_restrict measurableSet_Iio, hind, setIntegral_indicator hI]

end Integrable


/-! ### Forcings with an integrable $`L^2`-valued representative -/

section Lift

variable (p r' : ℝ≥0∞) [Fact (1 ≤ r')] (I : Set ℝ)

variable (E) in
/-- The forcings $`\Phi \in L^p(I; L^{r'})` with an integrable $`L^2`-valued representative: some
$`F : \mathbb{R} \to L^2`, integrable on {lean}`I`, with $`\Phi(s) = F(s)` almost everywhere for
almost every $`s \in I`. -/
private abbrev liftSubmodule :
    Submodule ℂ (Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I)) :=
  Lp.integrableRepSubmodule ℂ ℂ r' volume p (volume.restrict I) 2

variable {p r' I}

/-- A chosen integrable $`L^2`-valued representative of a forcing in {name}`liftSubmodule`. -/
private def lift (Φ : liftSubmodule E p r' I) : ℝ → Lp ℂ 2 (volume : Measure E) :=
  (Lp.mem_integrableRepSubmodule_iff.1 Φ.property).choose

private theorem integrableOn_lift (Φ : liftSubmodule E p r' I) : IntegrableOn (lift Φ) I :=
  (Lp.mem_integrableRepSubmodule_iff.1 Φ.property).choose_spec.1

private theorem ae_eq_lift (Φ : liftSubmodule E p r' I) :
    ∀ᵐ s ∂volume.restrict I, ((Φ : Lp (Lp ℂ r' (volume : Measure E)) p
      (volume.restrict I)) s : E → ℂ) =ᵐ[volume] lift Φ s :=
  (Lp.mem_integrableRepSubmodule_iff.1 Φ.property).choose_spec.2

variable (p r' I) in
/-- The retarded integral of a forcing in {name}`liftSubmodule`, computed from its $`L^2`-valued
representative. -/
private def retardedOnLift :
    liftSubmodule E p r' I →ₗ[ℂ] ℝ →ᵇ Lp ℂ 2 (volume : Measure E) where
  toFun Φ := retardedBCF (volume.restrict I) (lift Φ)
  map_add' Φ Ψ := by
    rw [← retardedBCF_add (integrableOn_lift Φ) (integrableOn_lift Ψ)]
    exact retardedBCF_congr (integrableOn_lift _) (Lp.ae_eq_of_ae_ae_eq (ae_eq_lift (Φ + Ψ))
      (Lp.ae_ae_eq_add (ae_eq_lift Φ) (ae_eq_lift Ψ)))
  map_smul' c Φ := by
    rw [RingHom.id_apply, ← retardedBCF_smul (integrableOn_lift Φ)]
    exact retardedBCF_congr (integrableOn_lift _) (Lp.ae_eq_of_ae_ae_eq (ae_eq_lift (c • Φ))
      (Lp.ae_ae_eq_smul (ae_eq_lift Φ) c))

private theorem retardedOnLift_apply (Φ : liftSubmodule E p r' I) :
    retardedOnLift p r' I Φ = retardedBCF (volume.restrict I) (lift Φ) :=
  rfl

private theorem retardedOnLift_apply_of_ae_eq
    {Φ : liftSubmodule E p r' I} {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : IntegrableOn F I)
    (hΦF : ∀ᵐ s ∂volume.restrict I, ((Φ : Lp (Lp ℂ r' (volume : Measure E)) p
      (volume.restrict I)) s : E → ℂ) =ᵐ[volume] F s) (t : ℝ) :
    retardedOnLift p r' I Φ t =
      ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (F s) ∂volume.restrict I := by
  rw [retardedOnLift_apply,
    retardedBCF_congr (integrableOn_lift Φ) (Lp.ae_eq_of_ae_ae_eq (ae_eq_lift Φ) hΦF),
    retardedBCF_apply hF]

/-! ### Density -/

private theorem denseRange_subtype_liftSubmodule [Fact (1 ≤ p)] (hp : p ≠ ∞) (hr' : r' ≠ ∞) :
    DenseRange (liftSubmodule E p r' I).subtype :=
  (Lp.dense_integrableRepSubmodule (𝕜 := ℂ) (μ := (volume : Measure E)) (ρ := volume.restrict I)
    (s := 2) hp hr').denseRange_subtypeVal

/-! ### The retarded integral on the dual Strichartz space -/

variable (p r' I) in
/-- *The retarded Duhamel integral with forcing in $`L^p(I; L^{r'})`.* For a forcing
$`F : \mathbb{R} \to L^2(E)` integrable on {lean}`I`, the retarded integral
$`t \mapsto \int_{s < t} S(t - s) (1_I F)(s) ds` is a bounded continuous function of time with
values in $`L^2`. When {lean}`p` and {lean}`r'` are the Hölder conjugates of an admissible pair
$`(q, r)`, the energy pair $`(\infty, 2)` included, its supremum is bounded by
$`C \|F\|_{L^p(I; L^{r'})}` ({name}`TauCeti.exists_enorm_setIntegral_schrodingerPropagator_sub_le`),
and such forcings are dense in $`L^p(I; L^{r'})`; $`\operatorname{schrodingerRetardedL}(p, r', I)`
is then the continuous linear extension of the retarded integral to all of $`L^p(I; L^{r'})`. It
agrees with the Bochner integral on forcings with an integrable $`L^2`-valued representative
({forward}`TauCeti.schrodingerRetardedL_apply_of_ae_eq`) and is the only continuous linear map that
does ({forward}`TauCeti.eq_schrodingerRetardedL`). For other exponents its value carries no meaning.
-/
def schrodingerRetardedL [Fact (1 ≤ p)] :
    Lp (Lp ℂ r' (volume : Measure E)) p (volume.restrict I) →L[ℂ]
      ℝ →ᵇ Lp ℂ 2 (volume : Measure E) :=
  (retardedOnLift p r' I).extendOfNorm (liftSubmodule E p r' I).subtype

section Estimates

variable {p₁ q₁ r₁ r₁' : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ r₁')] [p₁.HolderConjugate q₁]
  [r₁'.HolderConjugate r₁]

/-- For the Hölder conjugates {lean}`p₁` and {lean}`r₁'` of an admissible pair $`(q_1, r_1)`, the
forcings with an integrable $`L^2`-valued representative are dense in $`L^{p_1}(I; L^{r_1'})`: both
exponents are finite, since $`2 \le q_1` and $`2 \le r_1`. -/
private theorem denseRange_subtype_liftSubmodule_of_admissible (hE : 0 < Module.finrank ℝ E)
    (hq₁ : 2 ≤ q₁)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    DenseRange (liftSubmodule E p₁ r₁' I).subtype := by
  refine denseRange_subtype_liftSubmodule ((ENNReal.HolderConjugate.ne_top_iff_ne_one p₁ q₁).2 ?_)
    (ne_top_of_admissible_of_finrank_pos hE hqr₁)
  rintro rfl
  norm_num at hq₁

/-- The energy bound
$`\sup_t \left\|\int_{s < t} S(t - s) (1_I F)(s) ds\right\|_2 \le C \|F\|_{L^{p_1}(I; L^{r_1'})}` on
the forcings with an integrable $`L^2`-valued representative. -/
private theorem exists_norm_retardedOnLift_le (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁)
    (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I → ∀ Φ : liftSubmodule E p₁ r₁' I,
      ‖retardedOnLift p₁ r₁' I Φ‖ ≤ C * ‖(liftSubmodule E p₁ r₁' I).subtype Φ‖ := by
  obtain ⟨C, hC⟩ := exists_enorm_setIntegral_schrodingerPropagator_sub_le (E := E) (p := p₁)
    (r' := r₁') hE hq₁ hn₁ hqr₁
  refine ⟨C, fun {I} hI Φ ↦ (BoundedContinuousFunction.norm_le (by positivity)).2 fun t ↦ ?_⟩
  rw [Submodule.subtype_apply]
  obtain ⟨F, hF : IntegrableOn F I volume, hΦF⟩ :=
    Lp.mem_integrableRepSubmodule_iff.1 Φ.property
  have h := hC F ((measurableSet_Iio (a := t)).inter hI)
    (hF.mono_set inter_subset_right).aestronglyMeasurable
    (IntegrableOn.mono_set (integrable_phasePropagator_apply laplacianSymbol
      continuous_neg.aestronglyMeasurable hF) inter_subset_right) t
  rw [← Measure.restrict_restrict measurableSet_Iio, ← retardedOnLift_apply_of_ae_eq hF hΦF] at h
  have h₂ : eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁
      ((volume.restrict I).restrict (Iio t)) ≤
        ‖(Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I))‖ₑ :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
      (eLpNorm_eLpNorm_eq_eNorm_of_ae_eq hΦF)
  have h₃ : ‖retardedOnLift p₁ r₁' I Φ t‖ₑ ≤
      C * ‖(Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I))‖ₑ :=
    h.trans (by gcongr)
  simpa [ENNReal.toReal_mul] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top) h₃

/-- *The retarded integral with forcing in a dual Strichartz space agrees with the Bochner integral*
on $`L^2`-valued forcings. Let {lean}`p₁` and {lean}`r₁'` be the Hölder conjugates of an admissible
pair $`(q_1, r_1)` in dimension $`n \ge 1`, $`2 \le q_1 \le \infty` and
$`2 / q_1 + n / r_1 = n / 2`, with $`n \ge 3` when $`q_1 = 2`. If $`\Phi \in L^{p_1}(I; L^{r_1'})`
is represented on {lean}`I` by an $`F : \mathbb{R} \to L^2(E)` integrable on {lean}`I`, then for
every {lean}`t`

$`\operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t) = \int_{s < t} S(t - s) (1_I F)(s) ds`.
-/
theorem schrodingerRetardedL_apply_of_ae_eq (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁)
    (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I) {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : IntegrableOn F I)
    (hΦF : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] F s) (t : ℝ) :
    schrodingerRetardedL p₁ r₁' I Φ t =
      ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (I.indicator F s) := by
  have hmem : Φ ∈ liftSubmodule E p₁ r₁' I := Lp.mem_integrableRepSubmodule_iff.2 ⟨F, hF, hΦF⟩
  obtain ⟨C, hC⟩ := exists_norm_retardedOnLift_le (p₁ := p₁) (r₁' := r₁') hE hq₁ hn₁ hqr₁
  have h := LinearMap.extendOfNorm_eq (f := retardedOnLift p₁ r₁' I)
    (e := (liftSubmodule E p₁ r₁' I).subtype)
    (denseRange_subtype_liftSubmodule_of_admissible hE hq₁ hqr₁) ⟨C, hC hI⟩ ⟨Φ, hmem⟩
  -- `Φ` is the image of `⟨Φ, hmem⟩` under the inclusion of the submodule, by `Subtype.coe_mk`.
  rw [show Φ = (liftSubmodule E p₁ r₁' I).subtype ⟨Φ, hmem⟩ from rfl, schrodingerRetardedL, h,
    retardedOnLift_apply_of_ae_eq hF hΦF, setIntegral_Iio_restrict_eq_indicator hI]

/-- *{name}`schrodingerRetardedL` is the completion of the retarded integral.* Under the hypotheses
of {name}`TauCeti.schrodingerRetardedL_apply_of_ae_eq`, a continuous linear map on
$`L^{p_1}(I; L^{r_1'})` that agrees with the retarded integral
$`t \mapsto \int_{s < t} S(t - s) (1_I F)(s) ds` on every forcing with an integrable $`L^2`-valued
representative $`F` is $`\operatorname{schrodingerRetardedL}(p_1, r_1', I)`. -/
theorem eq_schrodingerRetardedL (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁)
    (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I)
    (V : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I) →L[ℂ]
      ℝ →ᵇ Lp ℂ 2 (volume : Measure E))
    (hV : ∀ (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I))
      (F : ℝ → Lp ℂ 2 (volume : Measure E)), IntegrableOn F I →
      (∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] F s) → ∀ t,
        V Φ t = ∫ s in Iio t, schrodingerPropagator ℂ (t - s) (I.indicator F s)) :
    V = schrodingerRetardedL p₁ r₁' I := by
  obtain ⟨C, hC⟩ := exists_norm_retardedOnLift_le (p₁ := p₁) (r₁' := r₁') hE hq₁ hn₁ hqr₁
  refine (LinearMap.extendOfNorm_unique (f := retardedOnLift p₁ r₁' I)
    (e := (liftSubmodule E p₁ r₁' I).subtype)
    (denseRange_subtype_liftSubmodule_of_admissible hE hq₁ hqr₁) C (hC hI) V ?_).symm
  ext1 Φ
  obtain ⟨F, hF : IntegrableOn F I volume, hΦF⟩ :=
    Lp.mem_integrableRepSubmodule_iff.1 Φ.property
  ext1 t
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.subtype_apply,
    hV _ F hF hΦF, retardedOnLift_apply_of_ae_eq hF hΦF, setIntegral_Iio_restrict_eq_indicator hI]

/-- On a forcing with an integrable $`L^2`-valued representative, a weak retarded Strichartz
estimate with constant {lean}`C` bounds the pairing of {lean}`schrodingerRetardedL p₁ r₁' I Φ` with
an integrable $`G : \mathbb{R} \to L^2` by $`C \|\Phi\| \|G\|_{L^p_t L^{r'}_x}`. -/
private theorem enorm_integral_inner_schrodingerRetardedL_le (hE : 0 < Module.finrank ℝ E)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I) {p r' : ℝ≥0∞} {C : ℝ≥0}
    (hC : ∀ F G : ℝ → Lp ℂ 2 (volume : Measure E), AEStronglyMeasurable F →
      AEStronglyMeasurable G → Integrable (fun s ↦ schrodingerPropagator ℂ (-s) (F s)) →
      Integrable (fun t ↦ schrodingerPropagator ℂ (-t) (G t)) →
      ‖∫ t, ∫ s in Iio t, ⟪schrodingerPropagator ℂ (t - s) (F s), G t⟫_ℂ‖ₑ ≤
        C * eLpNorm (fun s ↦ eLpNorm (F s) r₁' volume) p₁ volume *
          eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume)
    {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    (hΦ : Φ ∈ liftSubmodule E p₁ r₁' I) {G : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : Integrable G) :
    ‖∫ t, ⟪schrodingerRetardedL p₁ r₁' I Φ t, G t⟫_ℂ‖ₑ ≤
      C * ‖Φ‖ₑ * eLpNorm (fun t ↦ eLpNorm (G t) r' volume) p volume := by
  obtain ⟨F, hF : IntegrableOn F I volume, hΦF⟩ := Lp.mem_integrableRepSubmodule_iff.1 hΦ
  have hFI : Integrable (I.indicator F) := hF.integrable_indicator hI
  have hW (t : ℝ) : ⟪schrodingerRetardedL p₁ r₁' I Φ t, G t⟫_ℂ =
      ∫ s in Iio t, ⟪schrodingerPropagator ℂ (t - s) (I.indicator F s), G t⟫_ℂ := by
    rw [schrodingerRetardedL_apply_of_ae_eq hE hq₁ hn₁ hqr₁ hI hF hΦF,
      inner_setIntegral_Iio_phasePropagator_sub laplacianSymbol hFI]
  have hnorm : eLpNorm (fun s ↦ eLpNorm (I.indicator F s : Lp ℂ 2 (volume : Measure E)) r₁'
      volume) p₁ volume = ‖Φ‖ₑ := by
    rw [← eLpNorm_eLpNorm_eq_eNorm_of_ae_eq hΦF]
    exact eLpNorm_eLpNorm_apply_indicator (T := id) rfl hI.nullMeasurableSet F
  simp_rw [hW]
  rw [← hnorm]
  exact hC _ G hFI.aestronglyMeasurable hG.aestronglyMeasurable
    (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hFI)
    (integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable hG)

/-- *The retarded Strichartz estimate with forcing in a dual Strichartz space*, in every dimension
$`n \ge 1`, for any two admissible pairs: $`2 \le q, q_1 \le \infty` with $`2 / q + n / r = n / 2`
and $`2 / q_1 + n / r_1 = n / 2`, and $`n \ge 3` when $`q = 2` or $`q_1 = 2`, where {lean}`p₁` and
{lean}`r₁'` are the Hölder conjugates of {lean}`q₁` and {lean}`r₁`. There is $`C` such that for
every measurable set of times $`I` and every forcing $`\Phi \in L^{p_1}(I; L^{r_1'})`,

$`\|\operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi)\|_{L^q_t L^r_x} \le C \|\Phi\|_{L^{p_1}(I; L^{r_1'})}`.

The constant does not depend on $`I`. Either pair may be the energy pair $`(\infty, 2)`, whose dual
space is $`L^1(I; L^2)`. For $`\Phi` with an integrable $`L^2`-valued representative this is
{name}`TauCeti.exists_eLpNorm_eLpNorm_setIntegral_Iio_schrodingerPropagator_sub_le`; the bound
extends to all of $`L^{p_1}(I; L^{r_1'})` by density, tested against bounded $`L^2`-valued functions
of time. -/
theorem exists_eLpNorm_eLpNorm_schrodingerRetardedL_le {q r : ℝ≥0∞}
    (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q) (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I),
        eLpNorm (fun t ↦ eLpNorm (schrodingerRetardedL p₁ r₁' I Φ t) r volume) q volume ≤
          C * ‖Φ‖ₑ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · exact ⟨0, fun _ _ ↦ by simp [eLpNorm_exponent_zero (Lp.aestronglyMeasurable _)]⟩
  -- Test against `L^p_t L^{r'}_x` with `p` and `r'` the Hölder conjugates of `q` and `r`.
  obtain ⟨_, _⟩ := holderConjugate_inv_one_sub_inv_of_admissible hE hq hr0 hqr
  obtain ⟨C, hC⟩ :=
    exists_enorm_integral_setIntegral_Iio_inner_schrodingerPropagator_sub_le_of_integrable
      (p := (1 - q⁻¹)⁻¹) (r' := (1 - r⁻¹)⁻¹) (p₁ := p₁) (r₁' := r₁') hE hq hn hqr hq₁ hn₁ hqr₁
  refine ⟨C + 1, fun {I} hI Φ ↦ ?_⟩
  set W := schrodingerRetardedL (E := E) p₁ r₁' I
  refine AEStronglyMeasurable.eLpNorm_eLpNorm_le_of_forall_enorm_integral_inner_bounded_le
    (W Φ).continuous.aestronglyMeasurable
    (𝕜 := ℂ) (p' := (1 - q⁻¹)⁻¹) (q' := (1 - r⁻¹)⁻¹) fun G A hA hGA hG ↦ ?_
  have hGi : Integrable G := memLp_one_iff_integrable.1
    (hG.mono_exponent_of_measure_support_ne_top hGA hA le_top)
  set M := eLpNorm (fun t ↦ eLpNorm (G t) (1 - r⁻¹)⁻¹ volume) (1 - q⁻¹)⁻¹ volume
  rcases eq_or_ne M ∞ with hM | hM
  · rcases eq_or_ne Φ 0 with rfl | hΦ
    · simp
    · rw [hM, ENNReal.mul_top (mul_ne_zero (by simp) (eNorm_ne_zero.2 hΦ))]
      exact le_top
  -- The pairing with `G` is continuous in the forcing.
  have hcont : Continuous fun Φ ↦ ‖(memLp_one_iff_integrable.2 hGi).innerLpCLM ℂ (q' := ∞)
      (BoundedContinuousFunction.toLpTop volume ℂ (W Φ))‖ₑ := by
    fun_prop
  -- The bound holds on the dense subspace of forcings with an `L²`-valued representative, and
  -- both sides are continuous in the forcing.
  refine (denseRange_subtype_liftSubmodule_of_admissible (I := I) (p₁ := p₁) (r₁' := r₁') hE hq₁
    hqr₁).induction_on
    (p := fun Φ ↦ ‖∫ t, ⟪W Φ t, G t⟫_ℂ‖ₑ ≤ (C + 1) * ‖Φ‖ₑ * M) Φ
    (isClosed_le (hcont.congr fun Φ ↦ by
        rw [MemLp.innerLpCLM_apply, enorm_integral_inner_comm]
        exact congrArg _ (integral_congr_ae (by
          filter_upwards [BoundedContinuousFunction.coeFn_toLpTop (𝕜 := ℂ) volume (W Φ)] with t ht
          rw [ht])))
      ((ENNReal.continuous_mul_const hM).comp
        ((ENNReal.continuous_const_mul (by simp)).comp continuous_eNorm))) fun Ψ ↦ ?_
  refine (enorm_integral_inner_schrodingerRetardedL_le hE hq₁ hn₁ hqr₁ hI hC Ψ.property
    hGi).trans ?_
  rw [Submodule.subtype_apply]
  gcongr
  exact le_self_add

/-- *The energy bound with forcing in a dual Strichartz space.* Under the hypotheses of
{name}`TauCeti.schrodingerRetardedL_apply_of_ae_eq`, there is $`C` such that for every measurable
set of times $`I` and every $`\Phi \in L^{p_1}(I; L^{r_1'})`,

$`\sup_t \|\operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)\|_2 \le C \|\Phi\|_{L^{p_1}(I; L^{r_1'})}`.

The constant does not depend on $`I`. -/
theorem exists_norm_schrodingerRetardedL_le (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁)
    (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I),
        ‖schrodingerRetardedL p₁ r₁' I Φ‖ ≤ C * ‖Φ‖ := by
  obtain ⟨C, hC⟩ := exists_norm_retardedOnLift_le (p₁ := p₁) (r₁' := r₁') hE hq₁ hn₁ hqr₁
  refine ⟨C, fun {I} hI Φ ↦ ?_⟩
  rw [schrodingerRetardedL]
  exact LinearMap.norm_extendOfNorm_apply_le (f := retardedOnLift p₁ r₁' I)
    (e := (liftSubmodule E p₁ r₁' I).subtype)
    (denseRange_subtype_liftSubmodule_of_admissible hE hq₁ hqr₁) C (hC hI) Φ

/-- *Duhamel's formula through the retarded integral on the dual Strichartz space.* Under the
hypotheses of {name}`TauCeti.schrodingerRetardedL_apply_of_ae_eq`, let $`I \subseteq [0, \infty)` be
a measurable set of nonnegative times, such as $`[0, T]` or $`[0, \infty)`. If
$`\Phi \in L^{p_1}(I; L^{r_1'})` is represented on {lean}`I` by an $`F : \mathbb{R} \to L^2(E)`
integrable there, then for every $`t \ge 0` the mild solution
$`u = \operatorname{schrodingerDuhamel}(f, 1_I F)` ({name}`TauCeti.schrodingerDuhamel`) of
$`i \partial_t u + \Delta u = 1_I F`, $`u(0) = f`, is

$`u(t) = S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)`.

So $`t \mapsto S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)`, which is
defined and continuous with values in $`L^2` for every $`\Phi \in L^{p_1}(I; L^{r_1'})`, extends
Duhamel's formula to forcings in the dual Strichartz space. -/
theorem schrodingerDuhamel_eq_sub_smul_schrodingerRetardedL (hE : 0 < Module.finrank ℝ E)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I) (hI0 : I ⊆ Ici 0)
    {Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)}
    {F : ℝ → Lp ℂ 2 (volume : Measure E)} (hF : IntegrableOn F I)
    (hΦF : ∀ᵐ s ∂volume.restrict I, (Φ s : E → ℂ) =ᵐ[volume] F s)
    (f : Lp ℂ 2 (volume : Measure E)) {t : ℝ} (ht : 0 ≤ t) :
    schrodingerDuhamel f (I.indicator F) t = schrodingerPropagator ℂ t f -
      Complex.I • schrodingerRetardedL p₁ r₁' I Φ t := by
  rw [schrodingerDuhamel_eq_sub_setIntegral_Iio f _ (T := t) ⟨ht, le_rfl⟩,
    schrodingerRetardedL_apply_of_ae_eq hE hq₁ hn₁ hqr₁ hI hF hΦF, indicator_indicator]
  refine congrArg (fun x ↦ _ - Complex.I • x) (setIntegral_congr_ae measurableSet_Iio ?_)
  -- Below `t` and away from the null time `0`, the times of `I ⊆ [0, ∞)` are those of
  -- `(0, t] ∩ I`.
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs0 hs
  have hiff : s ∈ Ioc 0 t ∩ I ↔ s ∈ I :=
    ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(mem_Ici.1 (hI0 h)).lt_of_ne hs0.symm, (mem_Iio.1 hs).le⟩, h⟩⟩
  refine congrArg _ ?_
  by_cases h : s ∈ I
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (hiff.not.2 h)]

/-- *The Strichartz estimate for the inhomogeneous Schrödinger equation with forcing in a dual
Strichartz space*, in every dimension $`n \ge 1`, for any two admissible pairs:
$`2 \le q, q_1 \le \infty` with $`2 / q + n / r = n / 2` and $`2 / q_1 + n / r_1 = n / 2`, and
$`n \ge 3` when $`q = 2` or $`q_1 = 2`, where {lean}`p₁` and {lean}`r₁'` are the Hölder conjugates
of {lean}`q₁` and {lean}`r₁`. There is $`C` such that for every measurable set of times $`I`, every
$`f \in L^2(E)` and every $`\Phi \in L^{p_1}(I; L^{r_1'})`, the function
$`u(t) = S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)` satisfies

$`\|u\|_{L^q(\mathbb{R}; L^r)} \le C (\|f\|_2 + \|\Phi\|_{L^{p_1}(I; L^{r_1'})})`.

The constant does not depend on $`I`. For $`I \subseteq [0, \infty)`, $`u` is the solution of
$`i \partial_t u + \Delta u = \Phi`, $`u(0) = f`, on $`[0, \infty)`, given by Duhamel's formula for
forcings with an integrable $`L^2`-valued representative
({name}`TauCeti.schrodingerDuhamel_eq_sub_smul_schrodingerRetardedL`); so with $`I = [0, T]` this
bounds $`\|u\|_{L^q([0, T]; L^r)}` uniformly in $`T`, and with $`I = [0, \infty)` it bounds
$`\|u\|_{L^q([0, \infty); L^r)}`. With the time norm restricted to an interval
$`I \subseteq [0, \infty)` containing $`0`, for forcings with an integrable $`L^2`-valued
representative, it recovers {name}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerDuhamel_le`. -/
theorem exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le
    {q r : ℝ≥0∞} (hE : 0 < Module.finrank ℝ E) (hq : 2 ≤ q)
    (hn : q = 2 → 2 < Module.finrank ℝ E)
    (hqr : 2 * (q⁻¹).toReal + Module.finrank ℝ E * (r⁻¹).toReal = Module.finrank ℝ E / 2)
    (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2) :
    ∃ C : ℝ≥0, ∀ (f : Lp ℂ 2 (volume : Measure E)) {I : Set ℝ}, MeasurableSet I →
      ∀ Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I),
      eLpNorm (fun t ↦ eLpNorm ((schrodingerPropagator ℂ t f -
          Complex.I • schrodingerRetardedL p₁ r₁' I Φ t :
            Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume) q volume ≤ C * (‖f‖ₑ + ‖Φ‖ₑ) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · have h0 (g : Lp ℂ 2 (volume : Measure E)) : eLpNorm g 0 volume = 0 :=
      eLpNorm_exponent_zero (Lp.aestronglyMeasurable g)
    exact ⟨0, fun _ _ _ _ ↦ by simp only [h0]; simp⟩
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_eLpNorm_schrodingerPropagator_le hE hq hn hqr
  obtain ⟨C₂, hC₂⟩ := exists_eLpNorm_eLpNorm_schrodingerRetardedL_le (p₁ := p₁) (r₁' := r₁') hE hq
    hn hqr hq₁ hn₁ hqr₁
  refine ⟨C₁ + C₂, fun f I hI Φ ↦ ?_⟩
  have hr2 := two_le_of_admissible_of_finrank_pos hE hr0 hqr
  set W := schrodingerRetardedL (E := E) p₁ r₁' I Φ
  -- The `Lʳ` norm of `u(t)` is at most that of `S(t) f` plus that of `W(t)`.
  have hle (t : ℝ) : eLpNorm ((schrodingerPropagator ℂ t f - Complex.I • W t :
      Lp ℂ 2 (volume : Measure E)) : E → ℂ) r volume ≤
      eLpNorm (schrodingerPropagator ℂ t f) r volume + eLpNorm (W t) r volume := by
    rw [eLpNorm_congr_ae (Lp.coeFn_sub _ _)]
    refine (eLpNorm_sub_le (one_le_two.trans hr2)).trans_eq ?_
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, ← ofReal_norm, Complex.norm_I,
      ENNReal.ofReal_one, one_mul]
  calc _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume +
          eLpNorm (W t) r volume) q volume :=
        eLpNorm_mono_eNorm (AEStronglyMeasurable.aemeasurable_eLpNorm_Lp
          ((continuous_phasePropagator_apply laplacianSymbol f).sub
            (W.continuous.const_smul Complex.I)).aestronglyMeasurable .rfl r).aestronglyMeasurable
          fun t ↦ by simpa using hle t
    _ ≤ eLpNorm (fun t ↦ eLpNorm (schrodingerPropagator ℂ t f) r volume) q volume +
          eLpNorm (fun t ↦ eLpNorm (W t) r volume) q volume :=
        eLpNorm_add_le (one_le_two.trans hq)
    _ ≤ C₁ * ‖f‖ₑ + C₂ * ‖Φ‖ₑ := add_le_add (hC₁ f) (hC₂ hI Φ)
    _ ≤ _ := by
        rw [ENNReal.coe_add, add_mul, mul_add, mul_add]
        gcongr
        · exact le_self_add
        · exact le_add_self

/-! ### The weak formulation and uniqueness -/

/-- The time integral over $`(0, t]` of the pairing of $`\Delta\varphi` with the solution, split
into the free part and the retarded part. -/
private theorem setIntegral_inner_sub_smul_eq (W : ℝ →ᵇ Lp ℂ 2 (volume : Measure E))
    (f χ : Lp ℂ 2 (volume : Measure E)) (t : ℝ) :
    ∫ s in Ioc 0 t, ⟪χ, schrodingerPropagator ℂ s f - Complex.I • W s⟫_ℂ =
      ⟪χ, ∫ s in Ioc 0 t, schrodingerPropagator ℂ s f⟫_ℂ -
        Complex.I * ⟪χ, ∫ s in Ioc 0 t, W s⟫_ℂ := by
  have hS : IntegrableOn (fun s ↦ schrodingerPropagator ℂ s f) (Ioc 0 t) :=
    (continuous_phasePropagator_apply laplacianSymbol f).integrableOn_Ioc
  have hW : IntegrableOn (fun s ↦ Complex.I • W s) (Ioc 0 t) :=
    W.continuous.integrableOn_Ioc.smul Complex.I
  have hSW : IntegrableOn (fun s ↦ schrodingerPropagator ℂ s f - Complex.I • W s) (Ioc 0 t) :=
    hS.sub hW
  rw [integral_inner hSW, integral_sub hS hW, integral_smul, inner_sub_right, inner_smul_right]

/-- The time integral over $`(0, t]` of the pairing of {lean}`χ` with $`S(s) f - i h(s)` depends
continuously on the bounded continuous function of time $`h`. -/
private theorem continuous_setIntegral_inner_sub_smul (f χ : Lp ℂ 2 (volume : Measure E))
    (t : ℝ) :
    Continuous fun h : ℝ →ᵇ Lp ℂ 2 (volume : Measure E) ↦
      ∫ s in Ioc 0 t, ⟪χ, schrodingerPropagator ℂ s f - Complex.I • h s⟫_ℂ := by
  have hint : Continuous fun h : ℝ →ᵇ Lp ℂ 2 (volume : Measure E) ↦ ∫ s in Ioc 0 t, h s :=
    (continuous_integral.comp
      (BoundedContinuousFunction.toLp (E := Lp ℂ 2 (volume : Measure E)) 1
        (volume.restrict (Ioc 0 t)) ℂ).continuous).congr fun h ↦
      integral_congr_ae (BoundedContinuousFunction.coeFn_toLp _ _ _ h)
  simp_rw [setIntegral_inner_sub_smul_eq]
  exact continuous_const.sub (continuous_const.mul (continuous_const.inner hint))

include q₁ in
/-- The forcing term $`\int_{(0,t] \cap I} \int \langle \varphi(x), \Phi(s)(x) \rangle dx\, ds` of
the weak formulation is continuous in $`\Phi \in L^{p_1}(I; L^{r_1'})`: it is the pairing of
$`s \mapsto \int \langle \varphi, \Phi(s) \rangle \in L^{p_1}(I)` with the indicator of $`(0, t]`.
-/
private theorem continuous_setIntegral_integral_inner {r : ℝ≥0∞} [r.HolderConjugate r₁']
    (I : Set ℝ) (φ : 𝓢(E, ℂ)) (t : ℝ) :
    Continuous fun Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I) ↦
      ∫ s in Ioc 0 t, (∫ x, ⟪φ x, (Φ s : E → ℂ) x⟫_ℂ) ∂volume.restrict I := by
  have : Fact (1 ≤ q₁) := ⟨ENNReal.HolderConjugate.one_le q₁ p₁⟩
  set L := (φ.memLp r (ENNReal.HolderConjugate.ne_zero r r₁')).innerLpCLM ℂ (q' := r₁')
  refine (((Lp.toDual ℂ (volume.restrict I) p₁ q₁).continuous.comp
    (L.compLpL p₁ (volume.restrict I)).continuous).clm_apply
      (continuous_const (y := indicatorConstLp q₁ (measurableSet_Ioc (a := 0) (b := t))
        ((Measure.restrict_apply_le I _).trans_lt measure_Ioc_lt_top).ne (1 : ℂ)))).congr
    fun Φ ↦ ?_
  rw [Function.comp_apply, Lp.toDual_indicatorConstLp, mul_one]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := p₁) (μ := volume.restrict I) L Φ]
    with s hs
  rw [hs, MemLp.innerLpCLM_apply]

/-- *The solution with forcing in a dual Strichartz space is a weak solution.* Let {lean}`p₁` and
{lean}`r₁'` be the Hölder conjugates of an admissible pair $`(q_1, r_1)` in dimension $`n \ge 1`,
$`2 \le q_1 \le \infty` and $`2 / q_1 + n / r_1 = n / 2`, with $`n \ge 3` when $`q_1 = 2`. Let
$`I \subseteq [0, \infty)` be a measurable set of nonnegative times, such as $`[0, T]` or
$`[0, \infty)`, let $`f \in L^2(E)`, let $`\Phi \in L^{p_1}(I; L^{r_1'})` and let
$`u(t) = S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)`. Then $`u` solves
$`i \partial_t u + \Delta u = \Phi`, $`u(0) = f`, in the sense of distributions in space: for every
Schwartz function {lean}`φ` and every $`t \ge 0`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + i \left(\int_{(0,t]} \langle \Delta\varphi, u(s) \rangle ds - \int_{(0,t] \cap I} \int \langle \varphi(x), \Phi(s)(x) \rangle dx\, ds\right)`.

The forcing need not take values in $`L^2`: $`\Phi(s)` is paired with $`\varphi \in L^{r_1}`. For
forcings with an integrable $`L^2`-valued representative this is
{name}`TauCeti.inner_toLp_schrodingerDuhamel`. -/
theorem inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL
    (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I) (hI0 : I ⊆ Ici 0) (f : Lp ℂ 2 (volume : Measure E))
    (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I)) (φ : 𝓢(E, ℂ))
    {t : ℝ} (ht : 0 ≤ t) :
    ⟪φ.toLp 2, schrodingerPropagator ℂ t f -
        Complex.I • schrodingerRetardedL p₁ r₁' I Φ t⟫_ℂ =
      ⟪φ.toLp 2, f⟫_ℂ + Complex.I * ((∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, schrodingerPropagator ℂ s f -
          Complex.I • schrodingerRetardedL p₁ r₁' I Φ s⟫_ℂ) -
        ∫ s in Ioc 0 t, (∫ x, ⟪φ x, (Φ s : E → ℂ) x⟫_ℂ) ∂volume.restrict I) := by
  have : r₁.HolderConjugate r₁' := (inferInstance : r₁'.HolderConjugate r₁).symm
  -- Both sides are continuous in `Φ`, so it suffices to treat forcings with an integrable
  -- `L²`-valued representative, for which `u` is Duhamel's formula.
  refine (denseRange_subtype_liftSubmodule_of_admissible hE hq₁ hqr₁).induction_on Φ
    (isClosed_eq (by fun_prop) (continuous_const.add (continuous_const.mul
      (((continuous_setIntegral_inner_sub_smul f _ t).comp
        (schrodingerRetardedL (E := E) p₁ r₁' I).continuous).sub
        (continuous_setIntegral_integral_inner (q₁ := q₁) (r := r₁) _ φ t)))))
    fun Ψ ↦ ?_
  rw [Submodule.subtype_apply]
  obtain ⟨F, hF : IntegrableOn F I volume, hΨF⟩ :=
    Lp.mem_integrableRepSubmodule_iff.1 Ψ.property
  have hu (s : ℝ) (hs : 0 ≤ s) :=
    (schrodingerDuhamel_eq_sub_smul_schrodingerRetardedL hE hq₁ hn₁ hqr₁ hI hI0 hF hΨF f hs).symm
  rw [hu t ht, inner_toLp_schrodingerDuhamel
    ((hF.integrable_indicator hI).locallyIntegrable.locallyIntegrableOn _) φ ht]
  congr 3
  · exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [hu s hs.1.le]
  · -- The forcing pairings agree for almost every time in `(0, t] ∩ I`.
    have hind (s : ℝ) : ⟪φ.toLp 2, I.indicator F s⟫_ℂ =
        I.indicator (fun s ↦ ⟪φ.toLp 2, F s⟫_ℂ) s := by
      by_cases hs : s ∈ I <;> simp [hs]
    simp_rw [hind]
    rw [setIntegral_indicator hI, Measure.restrict_restrict measurableSet_Ioc]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hΨF] with s hs
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp two_ne_zero, hs] with x h₁ h₂
    rw [h₁, h₂]

/-- *Uniqueness for the Schrödinger equation with forcing in a dual Strichartz space.* Under the
hypotheses of {name}`TauCeti.inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL`, let
{lean}`v` be continuous on $`[0, T_0]` with values in $`L^2(E)`. If {lean}`v` solves
$`i \partial_t v + \Delta v = \Phi`, $`v(0) = f`, in the sense of distributions in space on
$`[0, T_0]`: for every Schwartz function $`\varphi` and every $`t \in [0, T_0]`,

$`\langle \varphi, v(t) \rangle = \langle \varphi, f \rangle + i \left(\int_{(0,t]} \langle \Delta\varphi, v(s) \rangle ds - \int_{(0,t] \cap I} \int \langle \varphi(x), \Phi(s)(x) \rangle dx\, ds\right)`,

then $`v(t) = S(t) f - i \operatorname{schrodingerRetardedL}(p_1, r_1', I, \Phi, t)` on $`[0, T_0]`.
So the Cauchy problem is uniquely solvable in $`C([0, T_0]; L^2)` for every {lean}`T₀`, and its
solution satisfies the Strichartz estimates of
{name}`TauCeti.exists_eLpNorm_eLpNorm_schrodingerPropagator_sub_smul_schrodingerRetardedL_le`. -/
theorem eqOn_schrodingerPropagator_sub_smul_schrodingerRetardedL_of_forall_inner_toLp_eq
    (hE : 0 < Module.finrank ℝ E) (hq₁ : 2 ≤ q₁) (hn₁ : q₁ = 2 → 2 < Module.finrank ℝ E)
    (hqr₁ : 2 * (q₁⁻¹).toReal + Module.finrank ℝ E * (r₁⁻¹).toReal = Module.finrank ℝ E / 2)
    (hI : MeasurableSet I) (hI0 : I ⊆ Ici 0) {T₀ : ℝ} (f : Lp ℂ 2 (volume : Measure E))
    (Φ : Lp (Lp ℂ r₁' (volume : Measure E)) p₁ (volume.restrict I))
    {v : ℝ → Lp ℂ 2 (volume : Measure E)} (hv : ContinuousOn v (Icc 0 T₀))
    (h : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Icc 0 T₀, ⟪φ.toLp 2, v t⟫_ℂ = ⟪φ.toLp 2, f⟫_ℂ +
      Complex.I * ((∫ s in Ioc 0 t, ⟪(Δ φ).toLp 2, v s⟫_ℂ) -
        ∫ s in Ioc 0 t, (∫ x, ⟪φ x, (Φ s : E → ℂ) x⟫_ℂ) ∂volume.restrict I)) :
    EqOn v (fun t ↦ schrodingerPropagator ℂ t f -
      Complex.I • schrodingerRetardedL p₁ r₁' I Φ t) (Icc 0 T₀) := by
  set u : ℝ → Lp ℂ 2 (volume : Measure E) := fun t ↦ schrodingerPropagator ℂ t f -
    Complex.I • schrodingerRetardedL p₁ r₁' I Φ t
  have hu : Continuous u := (continuous_phasePropagator_apply laplacianSymbol f).sub
    ((schrodingerRetardedL p₁ r₁' I Φ).continuous.const_smul Complex.I)
  exact eqOn_of_forall_inner_toLp_sub_I_mul_setIntegral_inner_toLp_laplacian_eq
    hv hu.continuousOn fun φ t ht ↦ by
    rw [h φ t ht, inner_toLp_schrodingerPropagator_sub_smul_schrodingerRetardedL hE hq₁ hn₁ hqr₁
      hI hI0 f Φ φ ht.1]
    simp only [u]
    ring

end Estimates


end Lift

end TauCeti
