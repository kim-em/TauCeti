/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import TauCeti.Analysis.Calculus.BumpFunction.LogLipschitz
import TauCeti.Analysis.Calculus.BumpFunction.SpaceTime
public import TauCeti.Dynamics.Flow.TimeDependent
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.FDeriv.Prod.Mul
import TauCeti.Analysis.Distribution.DuBoisReymond.Primitive
import TauCeti.Dynamics.Flow.Interval
import TauCeti.Dynamics.Flow.TimeDependent.TestFunction
import TauCeti.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.MeasureTheory.Integral.WeakContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuity equation with a log-Lipschitz velocity

Let $`E` be a finite-dimensional inner product space and $`v` a bounded velocity field on
$`[a, c] \times E`. Assume $`v` is continuous in time at every point and log-Lipschitz in space with
a constant $`C` ({name}`TauCeti.LogLipschitzWith`):
$`\|v t x - v t y\| \le C \mathcal{l}(\operatorname{dist} x y)` when
$`\operatorname{dist} x y \le 1`, with $`\mathcal{l}(r) = r (1 + \log^+ r^{-1})`. Let a density
$`\rho` be bounded in $`L^1` on $`[a, c]` and weakly continuous in time against continuous compactly
supported functions. If $`\rho` solves the continuity equation
$`\partial_t \rho + \operatorname{div}(\rho v) = 0` weakly on $`[a, c)` with initial value $`0`,
then $`\rho t = 0` almost everywhere for every $`t \in [a, c]`
({forward}`TauCeti.ae_eq_zero_of_weak_continuity_equation`).

The proof is by duality.

* Mollifying $`v` in space and time ({name}`TauCeti.spaceTimeMollify`) gives smooth fields $`W`.
  Each $`W` is globally Lipschitz in space with constant $`C K (1 + 4m)`, where $`K` is the first
  moment of the mollifier's gradient ({name}`TauCeti.mollifierMoment`). On a given compact set, $`W`
  is within $`(1 + 3C) \sqrt{2} e^{-2m}` of $`v`.
* Test the equation against $`\zeta(Y(t, T, x))`, where $`Y` is the two-time flow of $`W`. This
  gives $`\left|\int \rho(T) \zeta\right| \le A \|\nabla \zeta\| e^{L (T - a)} \sup |v - W| (T - a)`
  ({forward}`TauCeti.abs_integral_mul_le_of_norm_sub_le`).
* The bound tends to $`0` as $`m \to \infty` when $`C K (T - a) \le 1/4`.
* Restarting from later times covers $`[a, c]` in finitely many steps.

## Main declarations

* {forward}`TauCeti.integral_mul_eq_intervalIntegral_fderiv`: the duality identity.
* {forward}`TauCeti.abs_integral_mul_le_of_norm_sub_le`: the duality bound.
* {forward}`TauCeti.ae_eq_zero_of_weak_continuity_equation`: uniqueness for the continuity equation.

## References

* H. Bahouri, J.-Y. Chemin, R. Danchin, *Fourier Analysis and Nonlinear Partial Differential
  Equations*, Springer, 2011, Chapter 3 (transport equations with non-Lipschitz velocities).
* A. J. Majda, A. L. Bertozzi, _Vorticity and Incompressible Flow_, Cambridge University Press,
  2002, Chapter 8 (Yudovich's theorem).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Real Set
open scoped Convolution ENNReal NNReal Topology

namespace TauCeti

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a c : ℝ} {v : ℝ → E → E} {ρ : ℝ → E → ℝ}

/-- *The tested equation at one time.* If $`\partial_t G + \langle W, \nabla G \rangle = 0` at time
{lean}`t` and $`G(t)`, $`\nabla G t` vanish off a compact set, then testing against
$`\chi(t) G(t, x)` gives
$`\int \rho(t) (\partial_t + \langle v(t), \nabla \rangle)(\chi G) = \chi'(t) \int \rho(t) G(t) + \chi(t) \int \rho(t) \langle v(t) - W(t), \nabla G(t) \rangle`.
-/
lemma integral_mul_fderiv_fst_mul_apply {t : ℝ} (hρt : Integrable (ρ t)) (hvx : Continuous (v t))
    {W : ℝ → E → E} (hWc : Continuous fun p : ℝ × E ↦ W p.1 p.2) {G : ℝ × E → ℝ}
    (hGs : ContDiff ℝ (⊤ : ℕ∞) G) (hGW : ∀ x, fderiv ℝ G (t, x) (1, W t x) = 0) {Kc : Set E}
    (hK : IsCompact Kc) (hK0 : ∀ x ∉ Kc, G (t, x) = 0 ∧ fderiv ℝ G (t, x) = 0) {χ : ℝ → ℝ}
    (hχ : Differentiable ℝ χ) :
    ∫ x, ρ t x * fderiv ℝ (fun p : ℝ × E ↦ χ p.1 * G p) (t, x) (1, v t x) =
      deriv χ t * (∫ x, ρ t x * G (t, x)) +
        χ t * ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x) := by
  have hint {g : E → ℝ} (hg : Continuous g) (hgK : ∀ x ∉ Kc, g x = 0) :
      Integrable fun x ↦ ρ t x * g x :=
    hρt.mul_of_top_left (hg.memLp_top_of_hasCompactSupport (HasCompactSupport.intro hK hgK) _)
  have hDt : Continuous fun x ↦ fderiv ℝ G (t, x) (0, v t x - W t x) :=
    ((hGs.continuous_fderiv (by simp)).comp (Continuous.prodMk_right t)).clm_apply
      (continuous_const.prodMk (hvx.sub (hWc.comp (Continuous.prodMk_right t))))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((hint (g := fun x ↦ G (t, x)) (hGs.continuous.comp (Continuous.prodMk_right t))
      fun x hx ↦ (hK0 x hx).1).const_mul _)
    ((hint hDt fun x hx ↦ by simp [(hK0 x hx).2]).const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hsplit : fderiv ℝ G (t, x) (1, v t x) = fderiv ℝ G (t, x) (0, v t x - W t x) := by
    rw [show ((1 : ℝ), v t x) = (1, W t x) + (0, v t x - W t x) by
        rw [Prod.mk_add_mk, add_zero, add_sub_cancel], map_add, hGW, zero_add]
  beta_reduce
  rw [fderiv_fst_mul_apply (hχ t) ((hGs.differentiable (by simp)) (t, x)), hsplit]
  ring

/-- *The duality identity.* Let {lean}`ρ` be bounded in $`L^1` and weakly continuous on $`[a, c]`,
and let it solve $`\partial_t \rho + \operatorname{div}(\rho v) = 0`, {lean}`ρ a = 0`, weakly on
$`[a, c)`. For a smooth, globally Lipschitz field {lean}`W` with flow $`Y`, the transported test
function $`G(t, x) = \zeta(Y(t, T, x))` gives
$`\int \rho(T) \zeta = \int_a^T \int \rho(t) \langle v(t) - W(t), \nabla G(t) \rangle`. -/
lemma integral_mul_eq_intervalIntegral_fderiv (hac : a < c) {A : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W))
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) {T : ℝ}
    (hT : T ∈ Icc a c) :
    ∫ x, ρ T x * ζ x = ∫ t in a..T, ∫ x, ρ t x *
      fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x)
        (0, v t x - W t x) := by
  set G : ℝ × E → ℝ := fun p ↦ ζ (timeDependentFlow W hW p.1 T p.2)
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_comp_timeDependentFlow hW T hWs hζ
  have hDG : Continuous (fderiv ℝ G) := hGs.continuous_fderiv (by simp)
  set Kc := cthickening (V * (c - a + 2)) (tsupport ζ)
  have hK : IsCompact Kc := hζc.isCompact.cthickening
  have hK0 : ∀ t ∈ Icc a c, ∀ x ∉ Kc, G (t, x) = 0 ∧ fderiv ℝ G (t, x) = 0 := fun t ht x hx ↦
    ⟨comp_timeDependentFlow_eq_zero_of_notMem_cthickening hW T hWV hT ht hx,
      fderiv_comp_timeDependentFlow_eq_zero_of_notMem_cthickening hW T hWV hT ht hx⟩
  have hk : ContinuousOn (fun t ↦ ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x)) (Icc a c) :=
    continuousOn_integral_mul isCompact_Icc hρ hA hρc hK
      (G := fun t x ↦ fderiv ℝ G (t, x) (0, v t x - W t x))
      (hDG.continuousOn.clm_apply (continuousOn_const.prodMk (hv.sub hWs.continuous.continuousOn)))
      fun t ht x hx ↦ by simp [(hK0 t ht x hx).2]
  have hH : ContinuousOn (fun t ↦ ∫ x, ρ t x * G (t, x)) (Icc a c) :=
    continuousOn_integral_mul isCompact_Icc hρ hA hρc hK (G := fun t x ↦ G (t, x))
      hGs.continuous.continuousOn fun t ht x hx ↦ (hK0 t ht x hx).1
  have hprim : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ → tsupport χ ⊆ Iio c →
      (∫ t in Ioo a c, (deriv χ t * (∫ x, ρ t x * G (t, x)) +
        χ t * ∫ x, ρ t x * fderiv ℝ G (t, x) (0, v t x - W t x))) + χ a * 0 = 0 := by
    intro χ hχ hχc hχs
    have hψs : tsupport (fun p : ℝ × E ↦ χ p.1 * G p) ⊆ tsupport χ ×ˢ univ := by
      rw [prod_univ]
      exact (tsupport_mul_subset_left (f := fun p : ℝ × E ↦ χ p.1)).trans
        (tsupport_comp_subset_preimage χ continuous_fst)
    rw [mul_zero, add_zero]
    refine (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_).trans
      (hweak (fun p ↦ χ p.1 * G p) ((hχ.comp contDiff_fst).mul hGs)
        (hasCompactSupport_mul_comp_timeDependentFlow hW T hχc hζc)
        (hψs.trans (prod_mono hχs subset_rfl)))
    have ht' : t ∈ Icc a c := Ioo_subset_Icc_self ht
    exact (integral_mul_fderiv_fst_mul_apply (hρ t ht')
      (hv.comp_continuous (Continuous.prodMk_right t) fun x ↦ ⟨ht', mem_univ x⟩) hWs.continuous
      hGs (fderiv_comp_timeDependentFlow_apply_eq_zero hW T hWs hζ t) hK (fun x hx ↦ hK0 t ht' x hx)
      (hχ.differentiable (by simp))).symm
  have h := eq_const_add_primitive hac hH
    ((hk.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
    (fun χ hχ hχc hχs ↦ by simpa only [smul_eq_mul] using hprim χ hχ hχc hχs) T hT
  simpa [G, timeDependentFlow_self] using h

/-- *The duality bound.* In the setting of {name}`integral_mul_eq_intervalIntegral_fderiv`, if
{lean}`ζ` is {lean}`Lζ`-Lipschitz, every $`W(s)` is {lean}`L`-Lipschitz and $`\|v t - W t\| \le B`
on $`[a, T]`, then $`\left|\int \rho(T) \zeta\right| \le A L_\zeta \exp(L (T - a)) B (T - a)`. -/
lemma abs_integral_mul_le_of_norm_sub_le (hac : a < c) {A : ℝ}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {W : ℝ → E → E} {K : ℝ≥0} (hW : LipschitzWith K (timeDependentSuspension W))
    (hWs : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × E ↦ W p.1 p.2) {V : ℝ} (hWV : ∀ s x, ‖W s x‖ ≤ V)
    {L : ℝ≥0} (hL : ∀ s, LipschitzWith L (W s)) {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ)
    (hζc : HasCompactSupport ζ) {Lζ : ℝ≥0} (hζL : LipschitzWith Lζ ζ) {T : ℝ} (hT : T ∈ Icc a c)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ t ∈ Icc a T, ∀ x ∈ cthickening (V * (c - a + 2)) (tsupport ζ), ‖v t x - W t x‖ ≤ B) :
    |∫ x, ρ T x * ζ x| ≤ A * (Lζ * exp (L * (T - a)) * B) * (T - a) := by
  rw [integral_mul_eq_intervalIntegral_fderiv hac hρ hA hρc hv hweak hW hWs hWV hζ hζc hT,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A * (Lζ * exp (L * (T - a)) * B)) fun t ht ↦ ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hT.1)])
  rw [uIoc_of_le hT.1] at ht
  have ht' : t ∈ Icc a c := ⟨ht.1.le, ht.2.trans hT.2⟩
  have he : exp (L * (T - t)) ≤ exp (L * (T - a)) :=
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [ht.1]) L.coe_nonneg)
  calc ‖∫ x, ρ t x * fderiv ℝ (fun p : ℝ × E ↦ ζ (timeDependentFlow W hW p.1 T p.2)) (t, x)
        (0, v t x - W t x)‖ ≤ ∫ x, ‖ρ t x‖ * (Lζ * exp (L * (T - a)) * B) :=
        norm_integral_le_of_norm_le ((hρ t ht').norm.mul_const _) (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          by_cases hx : x ∈ cthickening (V * (c - a + 2)) (tsupport ζ)
          · refine (norm_fderiv_comp_timeDependentFlow_apply_le hW T hWs hζ hζL hL ht.2 x
              _).trans ?_
            exact mul_le_mul (mul_le_mul_of_nonneg_left he Lζ.coe_nonneg)
              (hB t ⟨ht.1.le, ht.2⟩ x hx) (norm_nonneg _) (by positivity)
          · rw [fderiv_comp_timeDependentFlow_eq_zero_of_notMem_cthickening hW T hWV hT ht' hx]
            simp only [zero_apply, norm_zero]
            positivity)
    _ ≤ A * (Lζ * exp (L * (T - a)) * B) := by
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hA t ht') (by positivity)

/-- The spatial scale $`r = 2 e^{-4m}`, $`m \ge 1`: $`0 < r \le 1`, $`\sqrt{r} = \sqrt{2} e^{-2m}`
and $`\log^+ (r / 2)^{-1} = 4m`. -/
private lemma mollifierScale_facts {m : ℕ} (hm : 1 ≤ m) :
    0 < 2 * exp (-(2 * (m : ℝ))) ^ 2 ∧ 2 * exp (-(2 * (m : ℝ))) ^ 2 ≤ 1 ∧
      √(2 * exp (-(2 * (m : ℝ))) ^ 2) = √2 * exp (-(2 * (m : ℝ))) ∧
      log⁺ (2 * exp (-(2 * (m : ℝ))) ^ 2 / 2)⁻¹ = 4 * m := by
  set e := exp (-(2 * (m : ℝ))) with he_def
  have he0 : 0 < e := exp_pos _
  have he : e ≤ 1 / 2 := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 : e ≤ exp (-2) := exp_le_exp.2 (by linarith)
    have h2 : (2 : ℝ) ≤ exp 2 := by linarith [add_one_le_exp (2 : ℝ)]
    have h3 : exp (-2) ≤ 2⁻¹ := by rw [exp_neg]; exact (inv_le_inv₀ (exp_pos 2) two_pos).2 h2
    linarith
  refine ⟨by positivity, by nlinarith, by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq he0.le],
    ?_⟩
  have h : (2 * e ^ 2 / 2)⁻¹ = exp (4 * m) := by
    rw [show 2 * e ^ 2 / 2 = e ^ 2 by ring, he_def, sq, ← exp_add, ← exp_neg]
    congr 1; ring
  rw [h, posLog_eq_log (by rw [abs_of_pos (exp_pos _)]; exact one_le_exp (by positivity)), log_exp]

/-- *Smoothing the field at scale {lean}`m`.* A field bounded by {lean}`V`, continuous on
$`[a, c] \times E` and {lean}`C`-log-Lipschitz in space, is within $`(1 + 3C) \sqrt{2} e^{-2m}` on
$`[a, c] \times Q`, {lean}`Q` compact, of a smooth, globally Lipschitz field $`W`. The field $`W` is
bounded by {lean}`V`, the bound of {lean}`v`, and its time slices are $`C K_1 (1 + 4m)`-Lipschitz,
$`K_1 =` {lean}`mollifierMoment (volume : Measure E)`. -/
private lemma exists_smooth_approx (hac : a < c) {V : ℝ} {C : ℝ≥0}
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hvC : ∀ t ∈ Icc a c, LogLipschitzWith C (v t))
    (hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ)) {Q : Set E}
    (hQ : IsCompact Q) {m : ℕ} (hm : 1 ≤ m) :
    ∃ W : ℝ → E → E, ∃ K : ℝ≥0, LipschitzWith K (timeDependentSuspension W) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × E ↦ W p.1 p.2) ∧ (∀ s x, ‖W s x‖ ≤ V) ∧
      (∀ s, LipschitzWith (C * mollifierMoment (volume : Measure E) * (1 + 4 * m)).toNNReal
        (W s)) ∧
      ∀ t ∈ Icc a c, ∀ x ∈ Q, ‖v t x - W t x‖ ≤ (1 + 3 * C) * √2 * exp (-(2 * (m : ℝ))) := by
  set v' : ℝ → E → E := fun t x ↦ v (projIcc a c hac.le t) x
  have hv' : Continuous fun p : ℝ × E ↦ v' p.1 p.2 :=
    hv.comp_continuous (((continuous_subtypeVal.comp (continuous_projIcc (h := hac.le))).comp
      continuous_fst).prodMk continuous_snd) fun p ↦ ⟨(projIcc a c hac.le p.1).prop, mem_univ _⟩
  have hvv' : ∀ t ∈ Icc a c, v' t = v t := fun t ht ↦ by simp [v', projIcc_of_mem hac.le ht]
  set e := exp (-(2 * (m : ℝ)))
  set r := 2 * e ^ 2
  obtain ⟨hr0, hr1, hsqrt, hlog⟩ := mollifierScale_facts hm
  have hP : IsCompact (Icc (a - 1) (c + 1) ×ˢ cthickening 1 Q) :=
    isCompact_Icc.prod hQ.cthickening
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
    (hP.uniformContinuousOn_of_continuous hv'.continuousOn) (√r) (Real.sqrt_pos.2 hr0)
  let θ : ContDiffBump (0 : ℝ) :=
    ⟨min δ 1 / 2, min δ 1, half_pos (lt_min hδ one_pos), half_lt_self (lt_min hδ one_pos)⟩
  let η : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr0, half_lt_self hr0⟩
  obtain ⟨hηin, hηout⟩ : η.rIn = r / 2 ∧ η.rOut = r := ⟨rfl, rfl⟩
  have hV' (t : ℝ) (x : E) : ‖v' t x‖ ≤ V := hV _ (projIcc a c hac.le t).prop x
  obtain ⟨K, hK⟩ := exists_lipschitzWith_spaceTimeMollify θ η hv' hV'
  refine ⟨fun t x ↦ spaceTimeMollify θ η v' (t, x), K, lipschitzWith_timeDependentSuspension hK,
    contDiff_spaceTimeMollify θ η hv', fun s x ↦ norm_spaceTimeMollify_le θ η hV' (s, x),
    fun s ↦ ?_, fun t ht x hx ↦ ?_⟩
  · have h := lipschitzWith_spaceTimeMollify_apply θ η hv' (fun s ↦
      lipschitzWith_normed_convolution_of_logLipschitzWith (hvC _ (projIcc a c hac.le s).prop) η
        (by rw [hηin, hηout]; ring) (hηout ▸ hr1)) s
    rwa [hηin, hlog] at h
  rw [norm_sub_rev, ← hvv' t ht, show (1 + 3 * C) * √2 * e = √r + 3 * C * √r by rw [hsqrt]; ring]
  refine norm_spaceTimeMollify_sub_le θ η hv' fun s y hs hy ↦ ?_
  have hd : dist (x - y) x = ‖y‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have hy1 : ‖y‖ ≤ 1 := hy.le.trans hr1
  have hs1 := abs_lt.1 (hs.trans_le (min_le_right _ _))
  have hxy : x - y ∈ cthickening 1 Q := mem_cthickening_of_dist_le _ x 1 Q hx (hd ▸ hy1)
  calc ‖v' (t - s) (x - y) - v' t x‖
      ≤ ‖v' (t - s) (x - y) - v' t (x - y)‖ + ‖v' t (x - y) - v' t x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ √r + 3 * C * √r := by
        refine add_le_add ?_ ?_
        · rw [← dist_eq_norm]
          refine (hδ' (t - s, x - y) ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxy⟩ (t, x - y)
            ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hxy⟩ ?_).le
          rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
            max_eq_left (abs_nonneg _)]
          exact hs.trans_le (min_le_left _ _)
        have h := (hvC _ (projIcc a c hac.le t).prop).dist_le_mul_one_add_posLog_inv (hd ▸ hy1)
        rw [hd, dist_eq_norm] at h
        have h3 : 3 * √‖y‖ ≤ 3 * √r := by gcongr
        refine h.trans <| (mul_le_mul_of_nonneg_left ((mul_one_add_posLog_inv_le_three_mul_sqrt
          (norm_nonneg _) hy1).trans h3) C.coe_nonneg).trans_eq (by ring)

/-- *One mollification scale.* Comparing with the smooth field of {name}`exists_smooth_approx`, the
duality bound gives
$`\left|\int \rho(T) \zeta\right| \le A L_\zeta (1 + 3C) \sqrt{2} \exp(C K_1 (T - a)) (T - a) e^{-m}`
once $`C K_1 (T - a) \le 1/4`. -/
private lemma abs_integral_mul_le_exp_neg (hac : a < c) {A V : ℝ} {C : ℝ≥0}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hvC : ∀ t ∈ Icc a c, LogLipschitzWith C (v t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {ζ : E → ℝ} (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ) {Lζ : ℝ≥0}
    (hζL : LipschitzWith Lζ ζ) {T : ℝ} (hT : T ∈ Icc a c)
    (hτ : C * mollifierMoment (volume : Measure E) * (T - a) ≤ 1 / 4) {m : ℕ} (hm : 1 ≤ m) :
    |∫ x, ρ T x * ζ x| ≤ A * Lζ * (1 + 3 * C) * √2 *
      exp (C * mollifierMoment (volume : Measure E) * (T - a)) * (T - a) * exp (-(m : ℝ)) := by
  set K₁ := mollifierMoment (volume : Measure E)
  have hv : ContinuousOn (fun p : ℝ × E ↦ v p.1 p.2) (Icc a c ×ˢ univ) :=
    LogLipschitzWith.continuousOn_uncurry hvC hcont
  obtain ⟨W, K, hW, hWs, hWV, hL, hB⟩ :=
    exists_smooth_approx hac hV hvC hv (hζc.isCompact.cthickening (r := V * (c - a + 2))) hm
  set e := exp (-(2 * (m : ℝ))) with he_def
  have hc0 : 0 ≤ (1 + 3 * (C : ℝ)) * √2 * e := by positivity
  have hmain := abs_integral_mul_le_of_norm_sub_le hac hρ hA hρc hv hweak hW hWs hWV hL hζ hζc hζL
    hT hc0 fun t ht x hx ↦ hB t ⟨ht.1, ht.2.trans hT.2⟩ x hx
  have hA0 : 0 ≤ A := (integral_nonneg fun _ ↦ norm_nonneg _).trans (hA a ⟨le_rfl, hac.le⟩)
  have hτ0 : 0 ≤ T - a := sub_nonneg.2 hT.1
  have hexp : exp ((C * K₁ * (1 + 4 * m)).toNNReal * (T - a)) ≤
      exp (C * K₁ * (T - a)) * exp m := by
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg C.coe_nonneg (mollifierMoment_nonneg _))
      (by positivity)), ← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hτ) (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hme : exp m * e = exp (-(m : ℝ)) := by rw [he_def, ← exp_add]; congr 1; ring
  refine hmain.trans ?_
  calc A * (Lζ * exp ((C * K₁ * (1 + 4 * m)).toNNReal * (T - a)) * ((1 + 3 * C) * √2 * e)) *
        (T - a)
      ≤ A * (Lζ * (exp (C * K₁ * (T - a)) * exp m) * ((1 + 3 * C) * √2 * e)) * (T - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp Lζ.coe_nonneg) hc0) hA0) hτ0
    _ = A * Lζ * (1 + 3 * C) * √2 * exp (C * K₁ * (T - a)) * (T - a) * (exp m * e) := by ring
    _ = _ := by rw [hme]

/-- *The local step.* If $`C K_1 (T - a) \le 1/4`, then {lean}`ρ T = 0` almost everywhere. -/
private lemma ae_eq_zero_of_mul_sub_le (hac : a < c) {A V : ℝ} {C : ℝ≥0}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hvC : ∀ t ∈ Icc a c, LogLipschitzWith C (v t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0)
    {T : ℝ} (hT : T ∈ Icc a c)
    (hτ : C * mollifierMoment (volume : Measure E) * (T - a) ≤ 1 / 4) :
    ρ T =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero (hρ T hT).locallyIntegrable
    fun ζ hζ hζc ↦ ?_
  obtain ⟨Lζ, hζL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hζc hζ (by simp)
  simp_rw [smul_eq_mul, mul_comm (ζ _)]
  set X := A * Lζ * (1 + 3 * C) * √2 * exp (C * mollifierMoment (volume : Measure E) * (T - a)) *
    (T - a)
  have hX : Tendsto (fun m : ℕ ↦ X * exp (-(m : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul X
  exact abs_nonpos_iff.1 (ge_of_tendsto hX (eventually_atTop.2 ⟨1, fun m hm ↦
    abs_integral_mul_le_exp_neg hac hρ hA hρc hV hvC hcont hweak hζ hζc hζL hT hτ hm⟩))

/-- *Uniqueness for the continuity equation with a log-Lipschitz field.* Let
$`v : \mathbb{R} \to E \to E` be bounded on $`[a, c]`, {lean}`C`-log-Lipschitz in space
({name}`TauCeti.LogLipschitzWith`: $`\|v t x - v t y\| \le C \mathcal{l}(\operatorname{dist} x y)`
when $`\operatorname{dist} x y \le 1`, with $`\mathcal{l}(r) = r (1 + \log^+ r^{-1})`), and
continuous in time at every point. Let {lean}`ρ` be bounded in $`L^1` and weakly continuous on
$`[a, c]` and solve $`\partial_t \rho + \operatorname{div}(\rho v) = 0` with {lean}`ρ a = 0`, weakly
on $`[a, c)`: $`\iint \rho (\partial_t \psi + \langle v, \nabla \psi \rangle) = 0` for smooth
compactly supported $`\psi` vanishing for $`t \ge c`. Then {lean}`ρ t = 0` almost everywhere for
every $`t \in [a, c]`. -/
theorem ae_eq_zero_of_weak_continuity_equation (hac : a < c) {A V : ℝ} {C : ℝ≥0}
    (hρ : ∀ t ∈ Icc a c, Integrable (ρ t)) (hA : ∀ t ∈ Icc a c, ∫ x, ‖ρ t x‖ ≤ A)
    (hρc : ∀ g : E → ℝ, Continuous g → HasCompactSupport g →
      ContinuousOn (fun t ↦ ∫ x, ρ t x * g x) (Icc a c))
    (hV : ∀ t ∈ Icc a c, ∀ x, ‖v t x‖ ≤ V) (hvC : ∀ t ∈ Icc a c, LogLipschitzWith C (v t))
    (hcont : ∀ x, ContinuousOn (fun t ↦ v t x) (Icc a c))
    (hweak : ∀ ψ : ℝ × E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Iio c ×ˢ univ → ∫ t in Ioo a c, ∫ x, ρ t x * fderiv ℝ ψ (t, x) (1, v t x) = 0) :
    ∀ t ∈ Icc a c, ρ t =ᵐ[volume] 0 := by
  set K₁ := mollifierMoment (volume : Measure E)
  have hP : 0 ≤ C * K₁ := mul_nonneg C.coe_nonneg (mollifierMoment_nonneg _)
  set τ := 1 / (4 * (C * K₁ + 1))
  have hτ0 : 0 < τ := one_div_pos.2 (by linarith)
  have hτ : C * K₁ * τ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
  -- Steps of length `τ`, restarting the equation at `a + n τ`.
  have key (n : ℕ) : ∀ t ∈ Icc a c, t ≤ a + n * τ → ρ t =ᵐ[volume] 0 := by
    induction n with
    | zero =>
      intro t ht ht'
      refine ae_eq_zero_of_mul_sub_le hac hρ hA hρc hV hvC hcont hweak ht ?_
      rw [show t - a = 0 by push_cast at ht'; linarith [ht.1], mul_zero]; norm_num
    | succ n ih =>
      intro t ht ht'
      by_cases htn : t ≤ a + n * τ
      · exact ih t ht htn
      set a' := a + n * τ
      have ha' : a ≤ a' := le_add_of_nonneg_right (by positivity)
      have hsub : Icc a' c ⊆ Icc a c := Icc_subset_Icc_left ha'
      refine ae_eq_zero_of_mul_sub_le ((lt_of_not_ge htn).trans_le ht.2) (A := A) (V := V)
        (fun s hs ↦ hρ s (hsub hs)) (fun s hs ↦ hA s (hsub hs))
        (fun g hg hgc ↦ (hρc g hg hgc).mono hsub) (fun s hs ↦ hV s (hsub hs))
        (fun s hs ↦ hvC s (hsub hs)) (fun x ↦ (hcont x).mono hsub) (fun ψ hψ hψc hψs ↦ ?_)
        ⟨(lt_of_not_ge htn).le, ht.2⟩ ?_
      · rw [← hweak ψ hψ hψc hψs, ← inter_eq_right.2 (Ioo_subset_Ioo_left ha'),
          ← setIntegral_indicator measurableSet_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        by_cases h : s ∈ Ioo a' c
        · rw [indicator_of_mem h]
        rw [indicator_of_notMem h, eq_comm]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ih s ⟨hs.1.le, hs.2.le⟩ (not_lt.1 fun h' ↦ h ⟨h', hs.2⟩)] with x hx
        simp [hx]
      · have : t - a' ≤ τ := by push_cast at ht'; linarith
        exact (mul_le_mul_of_nonneg_left this hP).trans hτ
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge ((c - a) / τ)
  exact key n t ht (by have := (div_le_iff₀ hτ0).1 hn; linarith [ht.2])

end Duality

end TauCeti
