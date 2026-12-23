/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Classical.Basic
public import TauCeti.Analysis.PDE.Wave.DAlembert.Basic
import TauCeti.Analysis.PDE.Wave.DAlembert.Estimates
import TauCeti.Analysis.Normed.Group.Real
import TauCeti.MeasureTheory.Function.Lp.Integral.Functional
import scripts.DocRoles

set_option doc.verso true

/-!
# The wave propagators on the line and the absence of Strichartz estimates

On the real line, $`D = \sqrt{-\Delta}` has the symbol $`2\pi |\xi|`, and the wave propagators
$`\cos(tD)` and $`D^{-1} \sin(tD)` of {module}`TauCeti.Analysis.PDE.Wave.Propagator` are given by
d'Alembert's formula ({name}`TauCeti.PDE.dAlembert`): for Schwartz data $`f, g`,

$`\cos(tD) f (x) = (f(x + t) + f(x - t)) / 2`,
$`D^{-1} \sin(tD) g (x) = (1 / 2) \int_{x - t}^{x + t} g`

almost everywhere ({forward}`TauCeti.coeFn_waveCosPropagator_toLp`,
{forward}`TauCeti.coeFn_waveSinPropagator_toLp`). This holds because the classical solution
({name}`TauCeti.waveSolution`) of $`\partial_t^2 u = \partial_x^2 u` with these data $`f, g` is
d'Alembert's formula ({forward}`TauCeti.waveSolution_eq_dAlembert`), every classical solution on
the line being given by it ({name}`TauCeti.PDE.eq_dAlembert_of_deriv_deriv_eq`).

d'Alembert's formula gives the bounds of the one-dimensional equation in every $`L^r`,
$`1 \le r \le \infty`, not only in $`L^2`; the first two are cases of
{name}`TauCeti.PDE.eLpNorm_dAlembert_le`:

* $`\|\cos(tD) f\|_r \le \|f\|_r` ({forward}`TauCeti.eLpNorm_waveCosPropagator_toLp_le`), since
  translations preserve the $`L^r` norm;
* $`\|D^{-1} \sin(tD) g\|_r \le |t| \|g\|_r` ({forward}`TauCeti.eLpNorm_waveSinPropagator_toLp_le`),
  by Minkowski's integral inequality;
* hence, on any measure $`\nu` of times,
  $`\|\cos(tD) f\|_{L^q(\nu; L^r)} \le \nu(\mathbb{R})^{1/q} \|f\|_r`
  ({forward}`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_toLp_le`): $`T^{1/q} \|f\|_r` on $`[0, T]`,
  and $`\|f\|_r` for $`q = \infty` on the whole line.

The equation has *no dispersion*: the dispersive decay exponent $`(n - 1) / 2` of the wave equation
in dimension $`n` vanishes for $`n = 1`. If $`f` vanishes outside $`(-R, R)` and $`|t| \ge R`, the
two halves of $`\cos(tD) f` have disjoint supports, so $`\|f\|_r \le 2 \|\cos(tD) f\|_r`
({forward}`TauCeti.eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp`) and the $`L^r` norm does not
decay. Consequently there is *no Strichartz estimate with a finite time exponent* on the line:

* on $`[0, T]` the mixed norm $`\|\cos(tD) f\|_{L^q_t L^r_x}`, $`0 < q < \infty`, is at least
  $`(T - R)^{1/q} \|f\|_r / 2`
  ({forward}`TauCeti.ofReal_sub_rpow_mul_eLpNorm_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp`),
  so no bound independent of $`T` holds, and for $`r \ge 1`, together with the upper bound, it grows
  exactly like $`T^{1/q}`;
* on the whole time line it is infinite for every nonzero compactly supported Schwartz $`f`
  ({forward}`TauCeti.eLpNorm_eLpNorm_waveCosPropagator_toLp_eq_top`).

This matches the wave-admissibility condition $`2 / q + (n - 1) / r \le (n - 1) / 2`, which for
$`n = 1` leaves only $`q = \infty`, where the bound $`\|f\|_r` above holds. The Strichartz estimates
in dimension $`n \ge 2` are in {module -checked}`TauCeti.Analysis.PDE.Wave.Strichartz` and the files
built on it.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 2.4.1 (d'Alembert's formula).
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (the dispersive decay of the wave propagators
  and the wave Strichartz estimates).
-/

public section

noncomputable section

open scoped SchwartzMap Laplacian ENNReal Interval
open MeasureTheory Set

namespace TauCeti

section Classical

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- *The classical wave solution on the line is d'Alembert's formula.* For Schwartz data $`f, g`
on $`\mathbb{R}`, the inverse Fourier integral {lean}`TauCeti.waveSolution f g` equals
$`(f(x + t) + f(x - t)) / 2 + (1 / 2) \int_{x - t}^{x + t} g` at every point. -/
theorem waveSolution_eq_dAlembert (f g : 𝓢(ℝ, F)) (t x : ℝ) :
    waveSolution f g t x = PDE.dAlembert f g t x := by
  have h := PDE.eq_dAlembert_of_deriv_deriv_eq ((contDiff_waveSolution f g).of_le (by simp))
    (fun t x ↦ by
      rw [deriv_deriv_waveSolution, InnerProductSpace.laplacian_eq_iteratedDeriv_real,
        iteratedDeriv_succ, iteratedDeriv_one]) t x
  rw [h, waveSolution_time_zero]
  congr 1
  exact funext (deriv_waveSolution_time_zero f g)

end Classical

section L2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- *The wave propagators on the line are given by d'Alembert's formula.* For Schwartz data $`f, g`
on $`\mathbb{R}`, $`\cos(tD) f + D^{-1} \sin(tD) g` is represented by
{lean}`TauCeti.PDE.dAlembert f g t`.
-/
theorem waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert (f g : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveCosPropagator F t (f.toLp 2) + waveSinPropagator F t (g.toLp 2) :
        Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] PDE.dAlembert f g t :=
  (waveSolution_ae_eq_waveCosPropagator_add_waveSinPropagator f g t).symm.trans
    (Filter.EventuallyEq.of_eq (funext (waveSolution_eq_dAlembert f g t)))

/-- *$`\cos(tD)` on the line* is the average of the two translates by {lean}`t`: for a Schwartz
function {lean}`f` on $`\mathbb{R}`, $`\cos(tD) f (x) = (f(x + t) + f(x - t)) / 2` almost
everywhere.
-/
theorem coeFn_waveCosPropagator_toLp (f : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveCosPropagator F t (f.toLp 2)) =ᵐ[volume]
      fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t)) := by
  have h0 : (0 : 𝓢(ℝ, F)).toLp 2 = 0 := map_zero (SchwartzMap.toLpCLM ℂ F 2 volume)
  refine (by simpa [h0] using waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert f 0 t :
    _ =ᵐ[volume] PDE.dAlembert f 0 t).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  exact PDE.dAlembert_zero_right f t x

/-- *$`D^{-1} \sin(tD)` on the line* is half the integral over the interval between $`x - t` and
$`x + t`: for a Schwartz function {lean}`g` on $`\mathbb{R}`,
$`D^{-1} \sin(tD) g (x) = (1 / 2) \int_{x - t}^{x + t} g` almost everywhere. -/
theorem coeFn_waveSinPropagator_toLp (g : 𝓢(ℝ, F)) (t : ℝ) :
    ⇑(waveSinPropagator F t (g.toLp 2)) =ᵐ[volume]
      fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y := by
  have h0 : (0 : 𝓢(ℝ, F)).toLp 2 = 0 := map_zero (SchwartzMap.toLpCLM ℂ F 2 volume)
  refine (by simpa [h0] using waveCosPropagator_add_waveSinPropagator_ae_eq_dAlembert 0 g t :
    _ =ᵐ[volume] PDE.dAlembert 0 g t).trans (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [PDE.dAlembert_def]

/-- *$`\cos(tD)` is an $`L^r` contraction on the line*, for every $`1 \le r \le \infty`:
$`\|\cos(tD) f\|_r \le \|f\|_r` for every Schwartz function {lean}`f` on $`\mathbb{R}` and every
time {lean}`t`. -/
theorem eLpNorm_waveCosPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f : 𝓢(ℝ, F)) (t : ℝ) :
    eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume ≤ eLpNorm f r volume := by
  have h := PDE.eLpNorm_dAlembert_le (f := ⇑f) (g := 0) aestronglyMeasurable_zero hr t
  rwa [funext (PDE.dAlembert_zero_right (⇑f) t), eLpNorm_zero, mul_zero, add_zero,
    ← eLpNorm_congr_ae (coeFn_waveCosPropagator_toLp f t)] at h

/-- *The finite-time bound for $`D^{-1} \sin(tD)` on the line*, for every $`1 \le r \le \infty`:
$`\|D^{-1} \sin(tD) g\|_r \le |t| \|g\|_r` for every Schwartz function {lean}`g` on $`\mathbb{R}`.
-/
theorem eLpNorm_waveSinPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (g : 𝓢(ℝ, F)) (t : ℝ) :
    eLpNorm (waveSinPropagator F t (g.toLp 2)) r volume ≤
      ENNReal.ofReal |t| * eLpNorm g r volume := by
  have h := PDE.eLpNorm_dAlembert_le (f := 0) (g := ⇑g) g.continuous.aestronglyMeasurable hr t
  rwa [show PDE.dAlembert 0 (⇑g) t = fun x ↦ (2 : ℝ)⁻¹ • ∫ y in x - t..x + t, g y from
    funext fun x ↦ by simp [PDE.dAlembert_def], eLpNorm_zero, zero_add,
    ← eLpNorm_congr_ae (coeFn_waveSinPropagator_toLp g t)] at h

/-- *No dispersive decay on the line.* If the Schwartz function {lean}`f` vanishes outside
$`(-R, R)` and $`|t| \ge R`, then $`\|f\|_r \le 2 \|\cos(tD) f\|_r` for every exponent {lean}`r`:
the two translates in $`\cos(tD) f = (f(\cdot + t) + f(\cdot - t)) / 2` have disjoint supports, so
the $`L^r` norm of $`\cos(tD) f` does not tend to $`0` as $`|t| \to \infty`. -/
theorem eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp {f : 𝓢(ℝ, F)} {R t : ℝ}
    (hf : ∀ z, R ≤ |z| → f z = 0) (ht : R ≤ |t|) (r : ℝ≥0∞) :
    eLpNorm f r volume ≤ 2 * eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume := by
  have key (x : ℝ) : ‖f (x - t)‖ₑ ≤ ‖(2 : ℝ) • ((2 : ℝ)⁻¹ • (f (x + t) + f (x - t)))‖ₑ := by
    rcases lt_or_ge |x - t| R with hx | hx
    · have h := PDE.dAlembert_zero_right_apply_add_of_abs_lt hf ht hx
      rw [sub_add_cancel, PDE.dAlembert_zero_right] at h
      rw [h, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
    · rw [hf _ hx, eNorm_zero]
      positivity
  calc eLpNorm f r volume = eLpNorm (fun x ↦ f (x - t)) r volume :=
        (eLpNorm_comp_sub_right f t).symm
    _ ≤ eLpNorm (fun x ↦ (2 : ℝ) • ((2 : ℝ)⁻¹ • (f (x + t) + f (x - t)))) r volume :=
        eLpNorm_mono_eNorm (f.continuous.comp (continuous_sub_right t)).aestronglyMeasurable key
    _ = ‖(2 : ℝ)‖ₑ * eLpNorm (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume :=
        eLpNorm_const_smul (2 : ℝ) (fun x ↦ (2 : ℝ)⁻¹ • (f (x + t) + f (x - t))) r volume
    _ = _ := by rw [eLpNorm_congr_ae (coeFn_waveCosPropagator_toLp f t), Real.eNorm_ofNat]

/-- The $`L^r` norms of $`\cos(tD) f` form an almost everywhere strongly measurable function of
$`t`, for every measure on the times. -/
private theorem aestronglyMeasurable_eLpNorm_waveCosPropagator (f : Lp F 2 (volume : Measure ℝ))
    (r : ℝ≥0∞) (ν : Measure ℝ) :
    AEStronglyMeasurable (fun t ↦ eLpNorm (waveCosPropagator F t f) r volume) ν :=
  (MeasureTheory.AEStronglyMeasurable.aemeasurable_eLpNorm_Lp
    (continuous_waveCosPropagator_apply f).aestronglyMeasurable
    (Measure.AbsolutelyContinuous.refl _) r).aestronglyMeasurable

/-- *Mixed-norm bound on the line.* For $`1 \le r \le \infty`, every exponent {lean}`q` and every
measure {lean}`ν` on the times, $`\|\cos(tD) f\|_{L^q(\nu; L^r)} \le \nu(\mathbb{R})^{1/q} \|f\|_r`
for every Schwartz function {lean}`f` on $`\mathbb{R}`. For {lean}`ν` the Lebesgue measure on
$`[0, T]` the factor is $`T^{1/q}`; for $`q = \infty` it is $`1`, also on the whole line. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_toLp_le {r : ℝ≥0∞} (hr : 1 ≤ r) (f : 𝓢(ℝ, F))
    (q : ℝ≥0∞) (ν : Measure ℝ) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q ν ≤
      ν univ ^ q.toReal⁻¹ * eLpNorm f r volume := by
  rw [mul_comm, ← smul_eq_mul]
  exact eLpNorm_le_of_ae_eNorm_bound (aestronglyMeasurable_eLpNorm_waveCosPropagator _ r ν)
    (Filter.Eventually.of_forall fun t ↦ eLpNorm_waveCosPropagator_toLp_le hr f t)

/-- *Mixed-norm lower bound on the line.* Let the Schwartz function {lean}`f` vanish outside
$`(-R, R)` and let $`0 < q < \infty`. For every measure {lean}`ν` on the times and every measurable
set {lean}`s` of times $`t` with $`|t| \ge R`,
$`\|f\|_r \nu(s)^{1/q} \le 2 \|\cos(tD) f\|_{L^q(\nu; L^r)}`. -/
theorem eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp {f : 𝓢(ℝ, F)}
    {R : ℝ} (hf : ∀ z, R ≤ |z| → f z = 0) (r : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0) (hq : q ≠ ∞)
    (ν : Measure ℝ) {s : Set ℝ} (hs : MeasurableSet s) (hsR : ∀ t ∈ s, R ≤ |t|) :
    eLpNorm f r volume * ν s ^ (1 / q.toReal) ≤
      2 * eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q ν := by
  rw [← eNorm_eq_self (eLpNorm f r volume), ← eLpNorm_indicator_const hs.nullMeasurableSet hq0 hq,
    ← eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq0)]
  refine eLpNorm_mono_eNorm ((aestronglyMeasurable_const).indicator hs) fun t ↦ ?_
  by_cases ht : t ∈ s
  · rw [indicator_of_mem ht, eNorm_eq_self, eNorm_eq_self]
    exact eLpNorm_le_two_mul_eLpNorm_waveCosPropagator_toLp hf (hsR t ht) r
  · rw [indicator_of_notMem ht, eNorm_zero]
    positivity

/-- *The mixed norm on $`[0, T]` grows like $`T^{1/q}`.* Let the Schwartz function {lean}`f` vanish
outside $`(-R, R)` and let $`0 < q < \infty`. Then
$`(T - R)^{1/q} \|f\|_r \le 2 \|\cos(tD) f\|_{L^q([0, T]; L^r)}`, so no Strichartz estimate
$`\|\cos(tD) f\|_{L^q([0, T]; L^r)} \le C \|f\|` with $`C` independent of {lean}`T` holds on the
line. -/
theorem ofReal_sub_rpow_mul_eLpNorm_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp
    {f : 𝓢(ℝ, F)} {R : ℝ} (hf : ∀ z, R ≤ |z| → f z = 0) (r : ℝ≥0∞) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) (T : ℝ) :
    ENNReal.ofReal (T - R) ^ (1 / q.toReal) * eLpNorm f r volume ≤
      2 * eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q
        (volume.restrict (Icc 0 T)) := by
  rcases lt_or_ge R 0 with hR | hR
  · have h0 : ⇑f = 0 := funext fun z ↦ hf z (hR.le.trans (abs_nonneg z))
    simp [h0]
  rw [mul_comm]
  convert eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp hf r hq0 hq _
    measurableSet_Icc (s := Icc R T) fun t ht ↦ ht.1.trans (le_abs_self t) using 3
  rw [Measure.restrict_apply measurableSet_Icc, Icc_inter_Icc, max_eq_left hR, min_self,
    Real.volume_Icc]

/-- *No Strichartz estimate with a finite time exponent on the line.* For every nonzero compactly
supported Schwartz function {lean}`f` on $`\mathbb{R}`, every exponent $`r \ne 0` and every
$`0 < q < \infty`, the mixed norm $`\|\cos(tD) f\|_{L^q_t L^r_x}` over the whole time line is
infinite.
-/
theorem eLpNorm_eLpNorm_waveCosPropagator_toLp_eq_top {f : 𝓢(ℝ, F)}
    (hf : HasCompactSupport f) (hf0 : f ≠ 0) {r : ℝ≥0∞} (hr : r ≠ 0) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq : q ≠ ∞) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t (f.toLp 2)) r volume) q volume = ∞ := by
  obtain ⟨R, -, hfR⟩ := hf.exists_pos_le_norm
  have hf' : eLpNorm f r volume ≠ 0 := by
    rw [Ne, eLpNorm_eq_zero_iff hr]
    exact fun h ↦ hf0 (SchwartzMap.ext (congrFun
      ((f.continuous.ae_eq_iff_eq volume continuous_zero).1 h)))
  have h := eLpNorm_mul_rpow_le_two_mul_eLpNorm_eLpNorm_waveCosPropagator_toLp
    (fun z hz ↦ hfR z hz) r hq0 hq volume measurableSet_Ici (s := Ici R)
    fun t ht ↦ (mem_Ici.1 ht).trans (le_abs_self t)
  rw [Real.volume_Ici, ENNReal.top_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hq0 hq)),
    ENNReal.mul_top hf', top_le_iff, ENNReal.mul_eq_top] at h
  simpa using h

end L2

end TauCeti
