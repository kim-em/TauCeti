/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.Semigroups.CauchyProblem.Inhomogeneous
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The inhomogeneous Schrödinger equation on $`L^2`

On a finite-dimensional real inner product space $`E`, the inhomogeneous free Schrödinger equation

$`i \partial_t u + \Delta u = G`, $`u(0) = f`,

with initial value $`f \in L^2(E, F)` and a forcing term $`G : \mathbb{R} \to L^2(E, F)` that is
locally integrable in time, is solved by *Duhamel's formula*

$`u(t) = S(t) f - i \int_0^t S(t - s) G(s) ds`

({forward}`TauCeti.schrodingerDuhamel`, with the oriented integral, so that the formula also solves
the equation backward in time), where $`S(t) = \exp(it\Delta)` is the Schrödinger propagator
{name}`TauCeti.schrodingerPropagator`. Written as $`\partial_t u = i\Delta u - i G`, the equation is
the inhomogeneous Cauchy problem for the generator $`A` of the Schrödinger group, formally
$`i\Delta`, with forcing $`-i G`. Its solution concept is that of mild solutions
({name}`TauCeti.Semigroups.IsForcedMildSolution`): $`u` is continuous with values in $`L^2`, and
$`A (\int_{(0,t]} u) = u(t) - f + i \int_{(0,t]} G` for every $`t \ge 0`. Duhamel's formula is such
a solution ({forward}`TauCeti.isForcedMildSolution_schrodingerDuhamel`) and the only one
({forward}`TauCeti.Semigroups.IsForcedMildSolution.eq_schrodingerDuhamel`).

Since $`S(t)` is unitary, the solution satisfies the energy estimate

$`\|u(t)\|_2 \le \|f\|_2 + \int_{I(0,t)} \|G(s)\|_2 \, ds`

({forward}`TauCeti.norm_schrodingerDuhamel_le`) at every time $`t`, with constant $`1` and no
integrability hypothesis on $`G`. Together with the continuity of $`u` on $`[0, T]` for $`G`
integrable on $`(0, T]` ({forward}`TauCeti.continuousOn_schrodingerDuhamel_Icc`), this is the
Strichartz estimate at the energy pair $`(\infty, 2)`: the solution lies in $`C([0, T]; L^2)` with
$`\sup_{0 \le t \le T} \|u(t)\|_2 \le \|f\|_2 + \|G\|_{L^1([0,T]; L^2)}`. The constant cannot be
lowered, since for $`G = 0` the solution is $`S(t) f`, whose norm is $`\|f\|_2`
({forward}`TauCeti.one_le_of_forall_norm_schrodingerDuhamel_le`).

## Main declarations

* {forward}`TauCeti.schrodingerDuhamel`: Duhamel's formula.
* {forward}`TauCeti.schrodingerDuhamel_eq_sub_setIntegral_Iio`: on $`[0, T]`, Duhamel's formula
  through the retarded integral of the forcing term cut off to $`(0, T]`, and
  {forward}`TauCeti.schrodingerDuhamel_eq_sub_setIntegral_Iio_indicator_inter_Ioi` on every interval
  of times containing $`0`, such as $`[0, \infty)`.
* {forward}`TauCeti.duhamel_phaseGroup_laplacianSymbol` and
  {forward}`TauCeti.schrodingerDuhamel_eq_realOperator_add_duhamel`: Duhamel's formula at
  nonnegative times through the Schrödinger group and its abstract Duhamel integral.
* {forward}`TauCeti.schrodingerDuhamel_indicator_Ioc`: cutting the forcing term off to $`(0, T]`
  does not change Duhamel's formula on $`[0, T]`.
* {forward}`TauCeti.continuousOn_schrodingerDuhamel_Icc`,
  {forward}`TauCeti.continuousOn_schrodingerDuhamel`,
  {forward}`TauCeti.integrableOn_schrodingerDuhamel` and
  {forward}`TauCeti.norm_schrodingerDuhamel_le`: continuity and integrability in time, and the
  energy estimate.
* {forward}`TauCeti.one_le_of_forall_norm_schrodingerDuhamel_le`: the constant $`1` in the energy
  estimate cannot be lowered.
* {forward}`TauCeti.isForcedMildSolution_schrodingerDuhamel` and
  {forward}`TauCeti.Semigroups.IsForcedMildSolution.eq_schrodingerDuhamel`: Duhamel's formula is the
  unique mild solution.

## References

* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3.
* A. Pazy, _Semigroups of Linear Operators and Applications to Partial Differential Equations_,
  Section 4.2.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {f : Lp F 2 (volume : Measure E)} {G : ℝ → Lp F 2 (volume : Measure E)}

/-- *Duhamel's formula* for the inhomogeneous Schrödinger equation $`i \partial_t u + \Delta u = G`,
$`u(0) = f`: $`u(t) = S(t) f - i \int_0^t S(t - s) G(s) ds`, where $`S(t) = \exp(it\Delta)` and the
integral is oriented, so that for $`t < 0` it is $`-\int_{(t,0]}`. -/
def schrodingerDuhamel (f : Lp F 2 (volume : Measure E)) (G : ℝ → Lp F 2 (volume : Measure E))
    (t : ℝ) : Lp F 2 (volume : Measure E) :=
  schrodingerPropagator F t f -
    Complex.I • ∫ s in (0 : ℝ)..t, schrodingerPropagator F (t - s) (G s)

/-- Unfold Duhamel's formula. -/
theorem schrodingerDuhamel_def (f : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    schrodingerDuhamel f G t =
      schrodingerPropagator F t f -
        Complex.I • ∫ s in (0 : ℝ)..t, schrodingerPropagator F (t - s) (G s) :=
  (rfl)

/-- Duhamel's formula takes the initial value {lean}`f` at time $`0`. -/
@[simp]
theorem schrodingerDuhamel_apply_zero (f : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) : schrodingerDuhamel f G 0 = f := by
  simp [schrodingerDuhamel_def, phasePropagator_zero]

/-- Without forcing, Duhamel's formula is the free evolution $`S(t) f`. -/
@[simp]
theorem schrodingerDuhamel_zero_right (f : Lp F 2 (volume : Measure E)) (t : ℝ) :
    schrodingerDuhamel f 0 t = schrodingerPropagator F t f := by
  simp [schrodingerDuhamel_def]

/-- On $`[0, T]`, Duhamel's formula is the free evolution minus $`i` times the retarded integral
$`\int_{s < t} S(t - s) G(s) ds` of the forcing term cut off to $`(0, T]`. -/
theorem schrodingerDuhamel_eq_sub_setIntegral_Iio (f : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    schrodingerDuhamel f G t = schrodingerPropagator F t f - Complex.I •
      ∫ s in Iio t, schrodingerPropagator F (t - s) ((Ioc 0 T).indicator G s) := by
  have hset : Iio t ∩ Ioc 0 T = Ioo 0 t := by
    ext s
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, -⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, h1, h2.le.trans ht.2⟩
  have hind (s : ℝ) : schrodingerPropagator F (t - s) ((Ioc 0 T).indicator G s) =
      (Ioc 0 T).indicator (fun s ↦ schrodingerPropagator F (t - s) (G s)) s := by
    by_cases hs : s ∈ Ioc 0 T <;> simp [hs]
  simp_rw [schrodingerDuhamel_def, hind, setIntegral_indicator measurableSet_Ioc, hset,
    intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- On an interval of times {lean}`I` containing $`0`, Duhamel's formula at a time $`t \in I`,
$`t \ge 0`, is the free evolution minus $`i` times the retarded integral
$`\int_{s < t} S(t - s) G(s) ds` of the forcing term cut off to the positive times of {lean}`I`. -/
theorem schrodingerDuhamel_eq_sub_setIntegral_Iio_indicator_inter_Ioi
    (f : Lp F 2 (volume : Measure E)) (G : ℝ → Lp F 2 (volume : Measure E)) {I : Set ℝ}
    [hI : I.OrdConnected] (hI0 : 0 ∈ I) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    schrodingerDuhamel f G t = schrodingerPropagator F t f - Complex.I •
      ∫ s in Iio t, schrodingerPropagator F (t - s) ((I ∩ Ioi 0).indicator G s) := by
  rw [schrodingerDuhamel_eq_sub_setIntegral_Iio f G (T := t) ⟨ht0, le_rfl⟩]
  refine congrArg (fun x ↦ _ - Complex.I • x) (setIntegral_congr_fun measurableSet_Iio
    fun s hs ↦ congrArg _ ?_)
  -- Below `t`, the times in `(0, t]` are exactly the positive times of `I`.
  have hiff : s ∈ Ioc 0 t ↔ s ∈ I ∩ Ioi 0 :=
    ⟨fun h ↦ ⟨hI.out hI0 ht ⟨h.1.le, h.2⟩, h.1⟩, fun h ↦ ⟨h.2, (mem_Iio.1 hs).le⟩⟩
  by_cases h : s ∈ I ∩ Ioi 0
  · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
  · rw [indicator_of_notMem h, indicator_of_notMem (hiff.not.2 h)]

/-- Cutting the forcing term off to $`(0, T]` does not change Duhamel's formula on $`[0, T]`. -/
theorem schrodingerDuhamel_indicator_Ioc (f : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) {T t : ℝ} (ht : t ∈ Icc 0 T) :
    schrodingerDuhamel f ((Ioc 0 T).indicator G) t = schrodingerDuhamel f G t := by
  rw [schrodingerDuhamel_eq_sub_setIntegral_Iio _ _ ht, indicator_indicator, inter_self,
    ← schrodingerDuhamel_eq_sub_setIntegral_Iio _ _ ht]

/-- The Duhamel integral of the Schrödinger group is $`\int_{(0,t]} S(t - s) G(s) ds`. -/
theorem duhamel_phaseGroup_laplacianSymbol (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    (phaseGroup E F laplacianSymbol).toSemigroup.duhamel G t =
      ∫ s in Ioc 0 t, schrodingerPropagator F (t - s) (G s) := by
  rw [Semigroups.StronglyContinuousSemigroup.duhamel_def]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [Semigroups.StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _
    (by linarith [hs.2] : 0 ≤ t - s), phaseGroup_apply]

/-- Duhamel's formula through the Schrödinger group and its Duhamel integral, at nonnegative
times. -/
theorem schrodingerDuhamel_eq_realOperator_add_duhamel {t : ℝ} (ht : 0 ≤ t) :
    schrodingerDuhamel f G t =
      (phaseGroup E F laplacianSymbol).toSemigroup.realOperator t f +
        (phaseGroup E F laplacianSymbol).toSemigroup.duhamel ((-Complex.I) • G) t := by
  rw [Semigroups.StronglyContinuousGroup.toSemigroup_realOperator_of_nonneg _ ht, phaseGroup_apply,
    duhamel_phaseGroup_laplacianSymbol, schrodingerDuhamel_def, intervalIntegral.integral_of_le ht]
  simp [sub_eq_add_neg, integral_neg, integral_smul]

/-- Duhamel's formula through the Schrödinger propagator and the abstract Duhamel integral of the
Schrödinger group, at nonnegative times. -/
private theorem eqOn_schrodingerDuhamel :
    EqOn (schrodingerDuhamel f G) (fun t => schrodingerPropagator F t f -
      Complex.I • (phaseGroup E F laplacianSymbol).toSemigroup.duhamel G t) (Ici 0) :=
  fun t ht => by
    dsimp only
    rw [duhamel_phaseGroup_laplacianSymbol, schrodingerDuhamel_def,
      intervalIntegral.integral_of_le (mem_Ici.1 ht)]

/-- Duhamel's formula is continuous on $`[0, T]`, with values in $`L^2`, for a forcing term
integrable on $`(0, T]`. -/
theorem continuousOn_schrodingerDuhamel_Icc (f : Lp F 2 (volume : Measure E)) {T : ℝ}
    (hG : IntegrableOn G (Ioc 0 T)) : ContinuousOn (schrodingerDuhamel f G) (Icc 0 T) :=
  ((continuous_phasePropagator_apply laplacianSymbol f).continuousOn.sub
    ((((phaseGroup E F laplacianSymbol).toSemigroup.continuousOn_duhamel_Iic hG).mono
      Icc_subset_Iic_self).const_smul Complex.I)).congr
    fun _ ht => eqOn_schrodingerDuhamel (Icc_subset_Ici_self ht)

/-- Duhamel's formula is continuous on $`[0, \infty)`, with values in $`L^2`, for a locally
integrable forcing term. -/
theorem continuousOn_schrodingerDuhamel (f : Lp F 2 (volume : Measure E))
    (hG : LocallyIntegrableOn G (Ici 0)) : ContinuousOn (schrodingerDuhamel f G) (Ici 0) :=
  ((continuous_phasePropagator_apply laplacianSymbol f).sub
    (((phaseGroup E F laplacianSymbol).toSemigroup.continuous_duhamel hG).const_smul
      Complex.I)).continuousOn.congr eqOn_schrodingerDuhamel

/-- Duhamel's formula is integrable on $`(0, T]`, with values in $`L^2`, for a forcing term
integrable on $`(0, T]`. -/
theorem integrableOn_schrodingerDuhamel (f : Lp F 2 (volume : Measure E)) {T : ℝ}
    (hG : IntegrableOn G (Ioc 0 T)) : IntegrableOn (schrodingerDuhamel f G) (Ioc 0 T) :=
  (continuousOn_schrodingerDuhamel_Icc f hG).integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- *The energy estimate* for the inhomogeneous Schrödinger equation:
$`\|u(t)\|_2 \le \|f\|_2 + \int_{I(0,t)} \|G(s)\|_2 \, ds` at every time {lean}`t`, where $`I(0,t)`
is $`(0, t]` for $`t \ge 0` and $`(t, 0]` for $`t \le 0`. -/
theorem norm_schrodingerDuhamel_le (f : Lp F 2 (volume : Measure E))
    (G : ℝ → Lp F 2 (volume : Measure E)) (t : ℝ) :
    ‖schrodingerDuhamel f G t‖ ≤ ‖f‖ + ∫ s in uIoc 0 t, ‖G s‖ := by
  rw [schrodingerDuhamel_def]
  refine (norm_sub_le _ _).trans (add_le_add (norm_phasePropagator_apply laplacianSymbol t f).le ?_)
  rw [norm_smul, Complex.norm_I, one_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans (le_of_eq ?_)
  exact setIntegral_congr_fun measurableSet_uIoc fun s _ =>
    norm_phasePropagator_apply laplacianSymbol (t - s) (G s)

/-- *The constant $`1` in the energy estimate is sharp.* If at some time {lean}`t` the bound
$`\|u(t)\|_2 \le C (\|f\|_2 + \int_{I(0,t)} \|G(s)\|_2 \, ds)` holds for every initial value $`f`
and every forcing term $`G`, then $`C \ge 1`: for $`G = 0` the solution is $`S(t) f`, whose norm is
$`\|f\|_2`, and $`L^2(E, F)` has a nonzero element when {lean}`F` is nontrivial. -/
theorem one_le_of_forall_norm_schrodingerDuhamel_le [Nontrivial F] {C t : ℝ}
    (h : ∀ (f : Lp F 2 (volume : Measure E)) (G : ℝ → Lp F 2 (volume : Measure E)),
      ‖schrodingerDuhamel f G t‖ ≤ C * (‖f‖ + ∫ s in uIoc 0 t, ‖G s‖)) : 1 ≤ C := by
  have : Nontrivial (Lp F 2 (volume : Measure E)) :=
    (nontrivial_Lp_iff ENNReal.ofNat_ne_top).2 ⟨‹_›, _, measurableSet_ball,
      (Metric.measure_ball_pos _ (0 : E) one_pos).ne', measure_ball_lt_top.ne⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : Lp F 2 (volume : Measure E))
  have := h f 0
  rw [schrodingerDuhamel_zero_right, norm_phasePropagator_apply] at this
  simp only [Pi.zero_apply, norm_zero, integral_zero, add_zero] at this
  exact le_of_mul_le_mul_right (by rwa [one_mul]) (norm_pos_iff.2 hf)

/-- *Duhamel's formula is a mild solution* of the inhomogeneous Schrödinger equation: of
$`\partial_t u = A u - i G`, $`u(0) = f`, where $`A` is the generator of the Schrödinger group. -/
theorem isForcedMildSolution_schrodingerDuhamel (f : Lp F 2 (volume : Measure E))
    (hG : LocallyIntegrableOn G (Ici 0)) :
    Semigroups.IsForcedMildSolution (phaseGroup E F laplacianSymbol).toSemigroup.generator
      ((-Complex.I) • G) f (schrodingerDuhamel f G) :=
  ((phaseGroup E F laplacianSymbol).toSemigroup.isForcedMildSolution_realOperator_add_duhamel
    (hG.smul (-Complex.I)) f).congr fun _ ht =>
      (schrodingerDuhamel_eq_realOperator_add_duhamel (mem_Ici.1 ht)).symm

/-- *Uniqueness for the inhomogeneous Schrödinger equation.* Every mild solution of
$`\partial_t u = A u - i G`, $`u(0) = f`, where $`A` is the generator of the Schrödinger group, is
given by Duhamel's formula at every nonnegative time. -/
theorem Semigroups.IsForcedMildSolution.eq_schrodingerDuhamel {u : ℝ → Lp F 2 (volume : Measure E)}
    (hu : Semigroups.IsForcedMildSolution (phaseGroup E F laplacianSymbol).toSemigroup.generator
      ((-Complex.I) • G) f u) {t : ℝ} (ht : 0 ≤ t) :
    u t = schrodingerDuhamel f G t := by
  have hG : LocallyIntegrableOn G (Ici 0) := by
    simpa [smul_smul] using hu.locallyIntegrableOn.smul Complex.I
  exact hu.unique (isForcedMildSolution_schrodingerDuhamel f hG) ht

end TauCeti
