/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.Cutoff
public import TauCeti.Analysis.Distribution.TemperedDistribution.TestFunction
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Basic
public import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.SingularSupport
public import TauCeti.Analysis.Pseudodifferential.Composition.Parametrix
public import TauCeti.Analysis.Pseudodifferential.MicrolocalCutoff
public import TauCeti.Analysis.Pseudodifferential.Sobolev
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Schwartz
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Localization
import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Normed.Module.Cone
import TauCeti.Analysis.Pseudodifferential.Composition.Sobolev
import TauCeti.Analysis.Pseudodifferential.EllipticRegularity.Basic
import TauCeti.Analysis.Pseudodifferential.FourierSchur
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Deriv
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.SchurTest
import scripts.DocRoles

set_option doc.verso true

/-!
# Microlocal Sobolev mapping and elliptic regularity of pseudodifferential operators

Let $`a` be a symbol of order $`m` on $`\mathbb{R}^n` with compact spatial support, and
$`\operatorname{Op}(a) : H^t \to H^{t - m}` its quantization on Mathlib's Bessel-potential spaces
({name}`TauCeti.Symbol.quantizeSobolev`). This file proves that $`\operatorname{Op}(a)` loses $`m`
orders of Sobolev regularity _microlocally_: if the Fourier transform $`\mathcal{F} u` of
$`u \in H^t` has $`H^s` decay on an open cone $`\Gamma` of frequencies, that is
$`\langle\zeta\rangle^s \mathcal{F} u` is square integrable on $`\Gamma`, then
$`\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)` is square integrable on every cone
$`\Gamma'` whose conic neighbourhoods lie in $`\Gamma`. Here
$`\langle\xi\rangle = (1 + \|\xi\|^2)^{1 / 2}`, and an element $`u \in H^t` is represented on the
Fourier side by the $`L^2` function
$`\mathcal{F}(\operatorname{toLp}(u)) = \langle\zeta\rangle^t \mathcal{F} u`
({name}`BesselPotentialSpace.toTemperedDistribution_fourier_toLp`).

For cut-off distributions this is the order shift of the $`H^s` wave front set: if a complex
distribution $`T` on an open set of $`\mathbb{R}^n` is microlocally $`H^s` at $`(x, \xi)`, then for
every cutoff $`\varphi` supported near $`x` and every scalar symbol $`a` of order $`m` with compact
spatial support, $`\operatorname{Op}(a) (\varphi T)` is $`H^{s - m}` in an open cone around $`\xi`
({forward}`Distribution.IsMicrolocallySobolevAt.exists_nhds_cone_forall_memLp_quantizeSobolev`).

Removing the cutoff gives the order shift of the $`H^s` wave front set itself: for a scalar symbol
$`a` and $`u \in H^t(\mathbb{R}^n, \mathbb{C})`, viewed as a distribution on an open set
$`\Omega \subseteq \mathbb{R}^n`,

$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{WF}_s(u)`

({forward (full := TauCeti.Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset)}`Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`),
and hence
$`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{singsupp}_s(u)`.
Near a point $`x` at which $`u` is microlocally $`H^s` in the direction $`\xi`, split
$`u = \varphi u + (1 - \varphi) u` with a cutoff $`\varphi` equal to $`1` near $`x`. The first part
is the cut-off case. For the second, $`\psi \operatorname{Op}(a) ((1 - \varphi) u)` is the
quantization of a smoothing symbol applied to $`u` whenever $`\varphi = 1` near the support of
$`\psi`, by the locality of the composition symbol
({name}`TauCeti.Symbol.isSmoothing_sharp_sub_comp`), so $`\operatorname{Op}(a) ((1 - \varphi) u)` is
smooth near $`x`.

Where the symbol vanishes at the large frequencies of a cone, $`\operatorname{Op}(a) u` lies in
every Sobolev space in the frequencies of a smaller cone, whatever the regularity of $`u`
({forward (full := TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero)}`Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero`).
Together with the microlocal parametrix this gives *microlocal elliptic regularity*: if $`a` is
elliptic at the large frequencies of an open cone $`\Gamma` over a neighbourhood of $`x_0`, and
$`\operatorname{Op}(a) u` is $`H^{s - m}` in the frequencies of $`\Gamma`, then the cut-off
distributions $`\varphi u`, for $`\varphi` supported near $`x_0`, are $`H^s` in an open cone around
each frequency of $`\Gamma`
({forward (full := TauCeti.Symbol.HasCompactSpatialSupport.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM)}`Symbol.HasCompactSpatialSupport.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM`).
Localizing $`\operatorname{Op}(a) u` in position turns this Fourier-side estimate into a statement
about the $`H^s` wave front set: if $`\operatorname{Op}(a) u` is microlocally $`H^s` at $`(x, \xi)`
and $`a` is elliptic in a conic neighbourhood of $`(x, \xi)`, then $`u` is microlocally $`H^{s + m}`
there
({forward (full := TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev)}`Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`),
so
$`\operatorname{WF}_{s + m}(u) \subseteq \operatorname{WF}_s(\operatorname{Op}(a) u) \cup \operatorname{Char}(a)`.

## The argument

On Schwartz functions,
$`\mathcal{F}(\operatorname{Op}(a) u)(\xi) = \int \hat{a}(\xi - \zeta, 2\pi\zeta) \mathcal{F} u(\zeta) \, d\zeta`,
where $`\hat{a}(\eta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)`
({name}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_quantizeSchwartzValue`). The weighted kernel
$`\langle\xi\rangle^{t - m} \langle\zeta\rangle^{-t} \hat{a}(\xi - \zeta, 2\pi\zeta)` is bounded by
an integrable function of $`\xi - \zeta` ({name}`TauCeti.rpow_mul_norm_fourier_apply_le`), so by
Schur's test it defines a bounded operator on $`L^2` ({name}`TauCeti.integralOperatorLp`). Both this
operator and $`\operatorname{Op}(a)` are continuous on $`H^t`, and they agree on the dense subspace
of Schwartz functions, so the convolution formula holds almost everywhere for every $`u \in H^t`
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_toLp_quantizeSobolev_ae_eq`).

For $`\xi \in \Gamma'` split the integral at $`\Gamma`. For $`\zeta \in \Gamma`, Peetre's inequality
bounds the integrand by $`k(\xi - \zeta) \langle\zeta\rangle^s \|\mathcal{F} u \zeta\|` with an
integrable $`k`, and $`\langle\zeta\rangle^s \mathcal{F} u` is square integrable on $`\Gamma`. For
$`\zeta \notin \Gamma` the frequencies are separated, $`\|\xi - \zeta\| > c \|\xi\|`, hence
$`\|\zeta\|` is at most a multiple of $`1 + \|\xi - \zeta\|`, and the rapid decay of
{forward_lean}`â` in its first variable absorbs the missing weight $`\langle\zeta\rangle^{s - t}`,
leaving $`k(\xi - \zeta) \langle\zeta\rangle^t \|\mathcal{F} u \zeta\|`, which is controlled by the
$`H^t` norm. Schur's test ({name}`TauCeti.memLp_lintegral_mul`) for the kernel $`k(\xi - \zeta)`
applied to the sum of both pieces gives the square integrability on $`\Gamma'`
({forward}`TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev`). When
$`a` vanishes at the large frequencies of the cone $`\Gamma`, the slices
$`\hat{a}(\cdot, 2\pi\zeta)` with $`\zeta \in \Gamma` large are zero, the remaining
$`\zeta \in \Gamma` form a bounded set, and the integrand is controlled by
$`k(\xi - \zeta) \|\mathcal{F} u \zeta\|` for every weight $`\langle\xi\rangle^s`.

For microlocal elliptic regularity, take a microlocal cutoff $`c` of order $`0`, equal to the
identity at the large frequencies of a closed cone $`F \ni \xi_0` over a ball around $`x_0` and
supported where $`a` is elliptic ({name}`TauCeti.Symbol.exists_microlocalCutoff`), and a microlocal
left parametrix symbol $`b` with $`c \sim \sum_k \operatorname{sharpTerm}(b, a, k)`
({name}`TauCeti.Symbol.IsEllipticOn.exists_isAsymptoticSum_sharpTerm_left`). For $`\varphi`
supported in the ball, $`(\varphi b) \# a` is $`\varphi c` up to a smoothing symbol $`r`
({name}`TauCeti.Symbol.isSmoothing_sharp_sub_of_isAsymptoticSum`), so
$`\operatorname{Op}(\varphi b) \operatorname{Op}(a) = \operatorname{Op}(\varphi c) + \operatorname{Op}(r)`
({name (full := TauCeti.Symbol.IsAsymptoticSum.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_add)}`Symbol.IsAsymptoticSum.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_add`)
and

$`\varphi u = \operatorname{Op}(\varphi b) (\operatorname{Op}(a) u) + \operatorname{Op}(\varphi (1 - c)) u - \operatorname{Op}(r) u`.

The first term is $`H^s` near $`\xi_0` by the microlocal Sobolev mapping, the second because
$`\varphi (1 - c)` vanishes at the large frequencies of $`F`, and the third because $`r` is
smoothing.

## Main results

* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.fourier_toLp_quantizeSobolev_ae_eq`: the
  convolution formula for $`\mathcal{F} (\operatorname{Op}(a) u)` on $`H^t`.
* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev`: conic
  $`H^s` regularity of $`u` gives conic $`H^{s - m}` regularity of $`\operatorname{Op}(a) u` on
  smaller cones.
* {forward}`Distribution.IsMicrolocallySobolevAt.exists_nhds_cone_forall_memLp_quantizeSobolev`: the
  order shift for cut-off distributions microlocally $`H^s` at a point.
* {forward}`TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_quantizeSobolev`:
  if $`u \in H^t` is microlocally $`H^s` at $`(x, \xi)`, then $`\operatorname{Op}(a) u` is
  microlocally $`H^{s - m}` there.
* {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset)}`Symbol.HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset`:
  $`\operatorname{WF}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{WF}_s(u)`.
* {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.sobolevSingularSupport_toDistribution_quantizeSobolev_subset)}`Symbol.HasCompactSpatialSupport.sobolevSingularSupport_toDistribution_quantizeSobolev_subset`:
  $`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{singsupp}_s(u)`.
* {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero)}`Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero`:
  $`\operatorname{Op}(a) u` is $`H^s` for every $`s` in the frequencies where $`a` vanishes
  conically.
* {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM)}`Symbol.HasCompactSpatialSupport.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM`:
  microlocal elliptic regularity on $`H^t`, on the Fourier side.
* {forward (full := TauCeti.Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev)}`Symbol.HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev`:
  microlocal elliptic regularity on $`H^t`: if $`\operatorname{Op}(a) u` is microlocally $`H^s` at a
  point where $`a` is elliptic, then $`u` is microlocally $`H^{s + m}` there.

## References

* L. Hörmander, _Lectures on Nonlinear Hyperbolic Differential Equations_, Springer, 1997,
  §11.1 (the $`H^s` wave front set and its behaviour under pseudodifferential operators).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Theorem 18.1.13
  (Sobolev continuity) and §18.1 (microlocality of pseudodifferential operators).
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §7 (microlocal
  parametrices and elliptic regularity,
  $`\operatorname{WF}(u) \subseteq \operatorname{WF}(Pu) \cup \operatorname{Char}(P)`).
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform TemperedDistribution Metric Function
open scoped ENNReal NNReal SchwartzMap BesselPotentialSpace Topology ContDiff

namespace TauCeti

namespace Symbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
  {a : Symbol n V W m}

/-! ### The convolution formula on $`H^t` -/

/-- The weighted Fourier-side kernel
$`\langle\xi\rangle^{t - m} \langle\zeta\rangle^{-t} \hat{a}(\xi - \zeta, 2\pi\zeta)` of
$`\operatorname{Op}(a)`, acting on the $`L^2` representative $`\langle\zeta\rangle^t \mathcal{F} u`
of $`u \in H^t`. -/
private def fourierKernel (a : Symbol n V W m) (t : ℝ) (ξ ζ : CoordinateSpace n) : V →L[ℂ] W :=
  (((1 + ‖ξ‖ ^ 2) ^ ((t - m) / 2) * (1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) •
    𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ)

omit [CompleteSpace V] [CompleteSpace W] in
private theorem HasCompactSpatialSupport.continuous_uncurry_fourierKernel
    (ha : a.HasCompactSpatialSupport) (t : ℝ) : Continuous (uncurry (a.fourierKernel t)) := by
  have hf : Continuous fun p : CoordinateSpace n × CoordinateSpace n ↦ (p.1 - p.2, (2 * π) • p.2) :=
    (continuous_fst.sub continuous_snd).prodMk (continuous_snd.const_smul (2 * π))
  have hslice := ha.continuous_fourier_slice.comp hf
  rw [uncurry_def]
  have hw (r : ℝ) : Continuous fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ (r / 2) :=
    (contDiff_one_add_norm_sq_rpow (n := 0) _).continuous
  exact (Complex.continuous_ofReal.comp (((hw (t - m)).comp continuous_fst).mul
    ((hw (-t)).comp continuous_snd))).smul hslice

omit [CompleteSpace V] [CompleteSpace W] in
/-- The pointwise kernel bounds behind the convolution formula and conic regularity: for an
integrable $`k = B (1 + \|\cdot\|)^{-r}`,
$`\langle\xi\rangle^{s - m} \|\hat{a}(\xi - \zeta, 2\pi\zeta) v\|` is at most
$`k(\xi - \zeta) \langle\zeta\rangle^s \|v\|`, and at most
$`k(\xi - \zeta) \langle\zeta\rangle^t \|v\|` when $`\zeta` is separated from $`\xi` by
$`c \|\xi\| < \|\xi - \zeta\|`. -/
private theorem HasCompactSpatialSupport.exists_rpow_mul_norm_fourier_apply_le
    (ha : a.HasCompactSpatialSupport) (s t : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ B r : ℝ, 0 ≤ B ∧ (n : ℝ) < r ∧ ∀ (ξ ζ : CoordinateSpace n) (v : V),
      (1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) * ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖ ≤
        B * (1 + ‖ξ - ζ‖) ^ (-r) * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖v‖) ∧
      (c * ‖ξ‖ < ‖ξ - ζ‖ →
        (1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) * ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖ ≤
          B * (1 + ‖ξ - ζ‖) ^ (-r) * ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * ‖v‖)) := by
  set N : ℕ := ⌈|s - m| + |s - t|⌉₊ + n + 1
  obtain ⟨C₀, hC₀, hdecay⟩ := ha.exists_one_add_norm_pow_mul_norm_fourier_le N
  set D := (c⁻¹ + 1) ^ |s - t|
  have hD : 1 ≤ D := Real.one_le_rpow (by linarith [inv_pos.2 hc]) (abs_nonneg _)
  set B₀ := 2 ^ (|s - m| / 2) * C₀ * (2 * π) ^ |m|
  have hB₀ : 0 ≤ B₀ := by positivity
  refine ⟨B₀ * D, N - |s - m| - |s - t|, by positivity, ?_, fun ξ ζ v ↦ ?_⟩
  · have := Nat.le_ceil (|s - m| + |s - t|)
    push_cast [N]
    linarith
  set d := 1 + ‖ξ - ζ‖
  have hpt : (1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) *
      ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖ ≤
        B₀ * d ^ (-((N : ℝ) - |s - m|)) * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖v‖) :=
    rpow_mul_norm_fourier_apply_le hdecay ξ ζ v
  have hd : 1 ≤ d := le_add_of_nonneg_right (norm_nonneg _)
  -- The decay exponent `N - |s - m|` exceeds `r` by `|s - t|`.
  have hsplit :
      d ^ (-((N : ℝ) - |s - m|)) * d ^ |s - t| = d ^ (-((N : ℝ) - |s - m| - |s - t|)) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hle : d ^ (-((N : ℝ) - |s - m|)) ≤ d ^ (-((N : ℝ) - |s - m| - |s - t|)) :=
    Real.rpow_le_rpow_of_exponent_le hd (by linarith [abs_nonneg (s - t)])
  refine ⟨hpt.trans ?_, fun hξζ ↦ hpt.trans ?_⟩
  · gcongr
    exact le_mul_of_one_le_right hB₀ hD
  · -- Away from `ξ`, the weight `⟨ζ⟩ ^ (s - t)` is absorbed by the decay in `ξ - ζ`.
    have hw := one_add_norm_sq_rpow_le_of_mul_norm_le_norm_sub hc hξζ.le (s - t)
    have hst :
        (1 + ‖ζ‖ ^ 2) ^ (s / 2) = (1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) * (1 + ‖ζ‖ ^ 2) ^ (t / 2) := by
      rw [← one_add_norm_sq_rpow_add, sub_add_cancel]
    calc B₀ * d ^ (-((N : ℝ) - |s - m|)) * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖v‖)
        ≤ B₀ * d ^ (-((N : ℝ) - |s - m|)) *
            ((D * d ^ |s - t| * (1 + ‖ζ‖ ^ 2) ^ (t / 2)) * ‖v‖) := by
          rw [hst]
          gcongr
      _ = B₀ * D * (d ^ (-((N : ℝ) - |s - m|)) * d ^ |s - t|) *
            ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * ‖v‖) := by ring
      _ = _ := by rw [hsplit]

omit [CompleteSpace V] [CompleteSpace W] in
/-- The weighted kernel is bounded by $`B k(\xi - \zeta)` for an integrable
$`k = (1 + \|\cdot\|)^{-r}`. -/
private theorem HasCompactSpatialSupport.exists_norm_fourierKernel_le
    (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    ∃ B r : ℝ, 0 ≤ B ∧ (n : ℝ) < r ∧ ∀ ξ ζ : CoordinateSpace n,
      ‖a.fourierKernel t ξ ζ‖ ≤ B * (1 + ‖ξ - ζ‖) ^ (-r) := by
  obtain ⟨B, r, hB, hr, hpt⟩ := ha.exists_rpow_mul_norm_fourier_apply_le t t one_pos
  refine ⟨B, r, hB, hr, fun ξ ζ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
  rw [fourierKernel, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc _ = (1 + ‖ζ‖ ^ 2) ^ (-t / 2) * ((1 + ‖ξ‖ ^ 2) ^ ((t - m) / 2) *
          ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖) := by ring
    _ ≤ (1 + ‖ζ‖ ^ 2) ^ (-t / 2) * (B * (1 + ‖ξ - ζ‖) ^ (-r) * ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (hpt ξ ζ v).1 (by positivity)
    _ = B * (1 + ‖ξ - ζ‖) ^ (-r) * ‖v‖ := by
        linear_combination (B * (1 + ‖ξ - ζ‖) ^ (-r) * ‖v‖) * one_add_norm_sq_rpow_neg_mul_rpow ζ t

/-- The row and column integrals of the kernel $`B (1 + \|\xi - \zeta\|)^{-r}`, $`B \ge 0`,
$`r > n`, all equal $`\int B (1 + \|\eta\|)^{-r} \, d\eta`. -/
private theorem lintegral_ofReal_mul_one_add_norm_sub_rpow {B r : ℝ} (hB : 0 ≤ B)
    (hr : (n : ℝ) < r) :
    (∀ ξ : CoordinateSpace n, ∫⁻ ζ, ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) =
        ENNReal.ofReal (∫ η : CoordinateSpace n, B * (1 + ‖η‖) ^ (-r))) ∧
      ∀ ζ : CoordinateSpace n, ∫⁻ ξ, ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) =
        ENNReal.ofReal (∫ η : CoordinateSpace n, B * (1 + ‖η‖) ^ (-r)) := by
  have hk : Integrable fun η : CoordinateSpace n ↦ B * (1 + ‖η‖) ^ (-r) :=
    (integrable_one_add_norm (by rwa [finrank_euclideanSpace_fin])).const_mul B
  have hk0 : 0 ≤ᵐ[volume] fun η : CoordinateSpace n ↦ B * (1 + ‖η‖) ^ (-r) :=
    .of_forall fun _ ↦ mul_nonneg hB (by positivity)
  exact ⟨lintegral_ofReal_sub_left_eq_ofReal_integral hk hk0,
    lintegral_ofReal_sub_right_eq_ofReal_integral hk hk0⟩

omit [CompleteSpace V] [CompleteSpace W] in
/-- The row and column integrals of the weighted kernel are bounded. -/
private theorem HasCompactSpatialSupport.exists_lintegral_enorm_fourierKernel_le
    (ha : a.HasCompactSpatialSupport) (t : ℝ) :
    ∃ A : ℝ≥0, (∀ ξ, ∫⁻ ζ, ‖a.fourierKernel t ξ ζ‖ₑ ≤ A) ∧
      ∀ ζ, ∫⁻ ξ, ‖a.fourierKernel t ξ ζ‖ₑ ≤ A := by
  obtain ⟨B, r, hB, hr, hK⟩ := ha.exists_norm_fourierKernel_le t
  obtain ⟨hrow, hcol⟩ := lintegral_ofReal_mul_one_add_norm_sub_rpow hB hr
  have hle (ξ ζ : CoordinateSpace n) :
      ‖a.fourierKernel t ξ ζ‖ₑ ≤ ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hK ξ ζ)
  exact ⟨_, fun ξ ↦ (lintegral_mono (hle ξ)).trans (hrow ξ).le,
    fun ζ ↦ (lintegral_mono (hle · ζ)).trans (hcol ζ).le⟩

/-- The convolution formula for a Schwartz function {lean}`v`: the integral operator of the weighted
kernel sends $`\langle\zeta\rangle^t \mathcal{F} v` to
$`\langle\xi\rangle^{t - m} \mathcal{F} (\operatorname{Op}(a) v)`. -/
private theorem HasCompactSpatialSupport.fourier_toLp_quantizeSobolev_toBesselPotentialSpaceCLM
    (ha : a.HasCompactSpatialSupport) (t : ℝ) (v : 𝓢(CoordinateSpace n, V)) {A : ℝ≥0}
    (hrow : ∀ᵐ ξ, ∫⁻ ζ, ‖a.fourierKernel t ξ ζ‖ₑ ≤ A)
    (hcol : ∀ᵐ ζ, ∫⁻ ξ, ‖a.fourierKernel t ξ ζ‖ₑ ≤ A)
    (hK : AEStronglyMeasurable (uncurry (a.fourierKernel t)) (volume.prod volume)) :
    𝓕 (a.quantizeSobolev ha t (SchwartzMap.toBesselPotentialSpaceCLM t 2 v)).toLp =
      integralOperatorLp (a.fourierKernel t) 2 hK hrow hcol
        (𝓕 (SchwartzMap.toBesselPotentialSpaceCLM t 2 v).toLp) := by
  have hw (r : ℝ) :
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (r / 2) : ℝ) : ℂ)).HasTemperateGrowth :=
    TauCeti.hasTemperateGrowth_ofReal_one_add_norm_sq_rpow _
  set w := (ha.hasCompactSupport_quantizeSchwartzValue v).toSchwartzMap
    (a.contDiff_quantizeSchwartzValue v)
  rw [ha.quantizeSobolev_toBesselPotentialSpaceCLM,
    SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM,
    SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM]
  refine Lp.ext ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM W
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ ((t - m) / 2) : ℝ) : ℂ)) (𝓕 w))
      two_ne_zero volume,
    coeFn_integralOperatorLp (hA := hrow) (hB := hcol) ((SchwartzMap.smulLeftCLM V
      (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) (𝓕 v)).toLp 2)]
    with ξ h₁ h₂
  have hwq : ⇑w = quantizeSchwartzValue a.coefficient v :=
    funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  rw [h₁, h₂, SchwartzMap.smulLeftCLM_apply_apply (hw _), SchwartzMap.fourier_coe, hwq,
    ha.fourier_quantizeSchwartzValue,
    ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [SchwartzMap.coeFn_toLp (SchwartzMap.smulLeftCLM V
    (fun x : CoordinateSpace n ↦ (((1 + ‖x‖ ^ 2) ^ (t / 2) : ℝ) : ℂ)) (𝓕 v))
    two_ne_zero volume] with ζ hζ
  rw [hζ, SchwartzMap.smulLeftCLM_apply_apply (hw _), fourierKernel, smul_apply, map_smul,
    smul_smul, ← Complex.ofReal_mul, mul_assoc, one_add_norm_sq_rpow_neg_mul_rpow, mul_one]

/-- *The convolution formula on $`H^t`.* For a symbol {lean}`a` of order {lean}`m` with compact
spatial support and $`u \in H^t`, the Fourier transform of $`\operatorname{Op}(a) u` is, almost
everywhere,
$`\mathcal{F}(\operatorname{Op}(a) u)(\xi) = \int \hat{a}(\xi - \zeta, 2\pi\zeta) \mathcal{F} u(\zeta) \, d\zeta`,
where $`\hat{a}(\eta, \xi)` is the Fourier transform of the position slice $`x \mapsto a(x, \xi)` at
$`\eta`. Both sides are written through the $`L^2` representatives
$`\mathcal{F}(\operatorname{toLp}(u)) = \langle\zeta\rangle^t \mathcal{F} u` of $`u \in H^t` and
$`\langle\xi\rangle^{t - m} \mathcal{F} (\operatorname{Op}(a) u)` of
$`\operatorname{Op}(a) u \in H^{t - m}`. -/
theorem HasCompactSpatialSupport.fourier_toLp_quantizeSobolev_ae_eq
    (ha : a.HasCompactSpatialSupport) (t : ℝ) (u : H^{t}(CoordinateSpace n, V)) :
    ⇑(𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _)
      =ᵐ[volume] fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((t - m) / 2) : ℝ) : ℂ) •
        ∫ ζ, 𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ)
          ((((1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) •
            (𝓕 u.toLp : Lp V 2 _) ζ) := by
  obtain ⟨A, hrow, hcol⟩ := ha.exists_lintegral_enorm_fourierKernel_le t
  have hK : AEStronglyMeasurable (uncurry (a.fourierKernel t)) (volume.prod volume) :=
    (ha.continuous_uncurry_fourierKernel t).aestronglyMeasurable
  set T := integralOperatorLp (a.fourierKernel t) 2 hK (A := A) (B := A) (.of_forall hrow)
    (.of_forall hcol)
  set L₂ :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) V).toContinuousLinearEquiv.toContinuousLinearMap
  set M₂ :=
    (Lp.fourierTransformₗᵢ (CoordinateSpace n) W).toContinuousLinearEquiv.toContinuousLinearMap
  -- Both sides as continuous linear maps of `u ∈ H^t`; they agree on Schwartz functions.
  have key : M₂ ∘L (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W (t - m) 2
        ).toContinuousLinearEquiv.toContinuousLinearMap ∘L a.quantizeSobolev ha t =
      T ∘L L₂ ∘L (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) V t 2
        ).toContinuousLinearEquiv.toContinuousLinearMap := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun v ↦ ?_
    have hv := ha.fourier_toLp_quantizeSobolev_toBesselPotentialSpaceCLM t v
      (.of_forall hrow) (.of_forall hcol) hK
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply, L₂, M₂]
    exact hv
  have hu : 𝓕 (a.quantizeSobolev ha t u).toLp = T (𝓕 u.toLp) := by
    have h := congrArg (fun F ↦ F u) key
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, BesselPotentialSpace.toLpₗᵢ_apply, L₂,
      M₂] at h
    exact h
  rw [hu]
  filter_upwards [coeFn_integralOperatorLp (hA := .of_forall hrow) (hB := .of_forall hcol)
    (𝓕 u.toLp)] with ξ hξ
  rw [hξ, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [fourierKernel, smul_apply, map_smul, smul_smul, Complex.ofReal_mul]

/-! ### Conic regularity -/

omit [CompleteSpace V] [CompleteSpace W] in
/-- The pointwise bound of the integrand of the convolution formula on {lean}`Γ'`: it is at most
$`k(\xi - \zeta)` times $`\langle\zeta\rangle^{s - t} \|G \zeta\|` for $`\zeta \in \Gamma`, and
times {lean}`‖G ζ‖` for $`\zeta \notin \Gamma`. -/
private theorem enorm_fourier_slice_apply_le {s t B r c : ℝ} (hB : 0 ≤ B)
    (hpt : ∀ (ξ ζ : CoordinateSpace n) (v : V),
      (1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) * ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖ ≤
        B * (1 + ‖ξ - ζ‖) ^ (-r) * ((1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖v‖) ∧
      (c * ‖ξ‖ < ‖ξ - ζ‖ →
        (1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2) * ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) v‖ ≤
          B * (1 + ‖ξ - ζ‖) ^ (-r) * ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * ‖v‖)))
    {Γ Γ' : Set (CoordinateSpace n)} (hΓΓ' : ∀ ξ ∈ Γ', closedBall ξ (c * ‖ξ‖) ⊆ Γ)
    {ξ : CoordinateSpace n} (hξ : ξ ∈ Γ') (G : CoordinateSpace n → V) (ζ : CoordinateSpace n) :
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2)) *
      ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ)
        ((((1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) • G ζ)‖ₑ ≤
      ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) *
        (Γ.indicator (fun ζ ↦ ‖(((1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) • G ζ‖ₑ) ζ + ‖G ζ‖ₑ) := by
  set v := (((1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) • G ζ
  have hnorm (r' : ℝ) : (1 + ‖ζ‖ ^ 2) ^ (r' / 2) * ‖v‖ =
      ‖(((1 + ‖ζ‖ ^ 2) ^ ((r' - t) / 2) : ℝ) : ℂ) • G ζ‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← one_add_norm_sq_rpow_add, ← sub_eq_add_neg]
  have hk : 0 ≤ B * (1 + ‖ξ - ζ‖) ^ (-r) := mul_nonneg hB (by positivity)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
  by_cases hζ : ζ ∈ Γ
  · rw [Set.indicator_of_mem hζ]
    refine (ENNReal.ofReal_le_ofReal ((hpt ξ ζ v).1.trans_eq (by rw [hnorm]))).trans ?_
    rw [ENNReal.ofReal_mul hk, ofReal_norm]
    gcongr
    exact le_self_add
  · have hsep : c * ‖ξ‖ < ‖ξ - ζ‖ := by
      have h : ζ ∉ closedBall ξ (c * ‖ξ‖) := fun h ↦ hζ (hΓΓ' ξ hξ h)
      rwa [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at h
    refine (ENNReal.ofReal_le_ofReal (((hpt ξ ζ v).2 hsep).trans_eq
      (by rw [hnorm, sub_self, zero_div, Real.rpow_zero, Complex.ofReal_one, one_smul]))).trans ?_
    rw [ENNReal.ofReal_mul hk, ofReal_norm]
    gcongr
    exact le_add_self

/-- Convolution with the integrable kernel $`B (1 + \|\cdot\|)^{-r}`, $`r > n`, preserves finiteness
of the $`L^2` norm, by Schur's test. -/
private theorem eLpNorm_lintegral_ofReal_mul_lt_top {B r : ℝ} (hB : 0 ≤ B) (hr : (n : ℝ) < r)
    {g : CoordinateSpace n → ℝ≥0∞} (hg : eLpNorm g 2 volume < ⊤) :
    eLpNorm (fun ξ ↦ ∫⁻ ζ, ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) * g ζ) 2 volume < ⊤ := by
  obtain ⟨hrow, hcol⟩ := lintegral_ofReal_mul_one_add_norm_sub_rpow hB hr
  have hk : AEMeasurable (uncurry fun ξ ζ : CoordinateSpace n ↦
      ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r))) (volume.prod volume) := by
    fun_prop
  exact (memLp_lintegral_mul hk ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hg) one_le_two
    (.of_forall fun ξ ↦ (hrow ξ).le) (.of_forall fun ζ ↦ (hcol ζ).le)).eLpNorm_lt_top

/-- The Schur step behind conic regularity: if the integrand of the convolution formula for
$`\operatorname{Op}(a) u` is bounded on {lean}`Γ'` by $`k(\xi - \zeta) g(\zeta)`, with the
integrable kernel $`k = B (1 + \|\cdot\|)^{-r}`, $`r > n`, and a square integrable {lean}`g`, then
$`\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)` is square integrable on
{lean}`Γ'`. -/
private theorem HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_le
    (ha : a.HasCompactSpatialSupport) {s t : ℝ} (u : H^{t}(CoordinateSpace n, V))
    {Γ' : Set (CoordinateSpace n)} (hΓ' : MeasurableSet Γ') {B r : ℝ} (hB : 0 ≤ B)
    (hr : (n : ℝ) < r) {g : CoordinateSpace n → ℝ≥0∞} (hg : eLpNorm g 2 volume < ⊤)
    (hbound : ∀ ξ ∈ Γ', ∀ ζ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ((s - m) / 2)) *
      ‖𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ)
        ((((1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) • (𝓕 u.toLp : Lp V 2 _) ζ)‖ₑ ≤
          ENNReal.ofReal (B * (1 + ‖ξ - ζ‖) ^ (-r)) * g ζ) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) 2
      (volume.restrict Γ') := by
  -- On `Γ'`, the weighted Fourier transform of `Op(a) u` is dominated by `k ⋆ g`.
  have hfm : AEStronglyMeasurable (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) :=
    (contDiff_ofReal_one_add_norm_sq_rpow (n := 0) _).continuous.aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (lt_of_le_of_lt ?_ (eLpNorm_lintegral_ofReal_mul_lt_top hB hr hg))
  refine (eLpNorm_mono_eNorm_ae (ε' := ℝ≥0∞) hfm.restrict ?_).trans
    (eLpNorm_mono_measure _ Measure.restrict_le_self)
  filter_upwards [ae_restrict_of_ae (ha.fourier_toLp_quantizeSobolev_ae_eq t u),
    ae_restrict_mem hΓ'] with ξ hξ hξΓ'
  rw [hξ, eNorm_eq_self, smul_smul, ← Complex.ofReal_mul, ← one_add_norm_sq_rpow_add,
    sub_add_sub_cancel, eNorm_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_right (eNorm_integral_le_lintegral_eNorm _) _).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono (hbound ξ hξΓ')

/-- *Microlocal Sobolev mapping.* Let {lean}`a` be a symbol of order {lean}`m` with compact spatial
support and $`u \in H^t`. If $`\langle\zeta\rangle^s \mathcal{F} u` is square integrable on a
measurable set of frequencies {lean}`Γ`, and {lean}`Γ'` is a measurable set such that for some
$`c > 0` the closed ball of radius $`c \|\xi\|` about every $`\xi \in \Gamma'` lies in {lean}`Γ`,
then $`\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)` is square integrable on
{lean}`Γ'`. Both are expressed through the $`L^2` representatives
$`\mathcal{F}(\operatorname{toLp}(u)) = \langle\zeta\rangle^t \mathcal{F} u` and
$`\mathcal{F}(\operatorname{toLp}(\operatorname{Op}(a) u)) = \langle\xi\rangle^{t - m} \mathcal{F}(\operatorname{Op}(a) u)`,
so the weights are $`\langle\cdot\rangle^{s - t}` on both sides. Each point of an open cone
{lean}`Γ` lies in an open cone {lean}`Γ'` of this kind
({name}`IsOpen.exists_cone_closedBall_subset`). -/
theorem HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev
    (ha : a.HasCompactSpatialSupport) {s t : ℝ} {u : H^{t}(CoordinateSpace n, V)}
    {Γ Γ' : Set (CoordinateSpace n)} (hΓ : MeasurableSet Γ) (hΓ' : MeasurableSet Γ') {c : ℝ}
    (hc : 0 < c) (hΓΓ' : ∀ ξ ∈ Γ', closedBall ξ (c * ‖ξ‖) ⊆ Γ)
    (hu : MemLp (fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 u.toLp : Lp V 2 _) ζ) 2 (volume.restrict Γ)) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) 2
      (volume.restrict Γ') := by
  obtain ⟨B, r, hB, hr, hpt⟩ := ha.exists_rpow_mul_norm_fourier_apply_le s t hc
  set G : CoordinateSpace n → V := ⇑(𝓕 u.toLp : Lp V 2 _)
  -- The input: `⟨ζ⟩ ^ (s - t) 𝓕 u.toLp` on `Γ`, and `𝓕 u.toLp` everywhere.
  set g : CoordinateSpace n → ℝ≥0∞ := fun ζ ↦
    Γ.indicator (fun ζ ↦ ‖(((1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) • G ζ‖ₑ) ζ + ‖G ζ‖ₑ
  have hGm : AEStronglyMeasurable G := Lp.aestronglyMeasurable _
  have hwG : AEStronglyMeasurable fun ζ ↦ (((1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) • G ζ :=
    (contDiff_ofReal_one_add_norm_sq_rpow (n := 0) _).continuous.aestronglyMeasurable.smul hGm
  have hg : eLpNorm g 2 volume < ⊤ := by
    refine (eLpNorm_add_le one_le_two).trans_lt (ENNReal.add_lt_top.2 ⟨?_, ?_⟩)
    · rw [eLpNorm_indicator_eq_eLpNorm_restrict hΓ.nullMeasurableSet,
        eLpNorm_eNorm _ hwG.restrict]
      exact hu.eLpNorm_lt_top
    · rw [eLpNorm_eNorm _ hGm]
      exact Lp.eLpNorm_lt_top _
  exact ha.memLp_smul_fourier_toLp_quantizeSobolev_of_le u hΓ' hB hr hg
    fun ξ hξ ζ ↦ enorm_fourier_slice_apply_le hB hpt hΓΓ' hξ G ζ

/-- *Smoothing where the symbol vanishes in a cone.* Let {lean}`a` be a symbol of order {lean}`m`
with compact spatial support which vanishes at every position and every frequency of norm at least
{lean}`R` in a cone {lean}`Γ`, and let $`u \in H^t`. If for some $`c > 0` the closed ball of radius
$`c \|\xi\|` about every point $`\xi` of a measurable set {lean}`Γ'` lies in {lean}`Γ`, then
$`\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)` is square integrable on {lean}`Γ'`
for every {lean}`s`: in the frequencies of {lean}`Γ'`, $`\operatorname{Op}(a) u` lies in every
Sobolev space, whatever the regularity of {lean}`u`. As in
{name}`TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev`, this is
written through the $`L^2` representative
$`\mathcal{F}(\operatorname{toLp}(\operatorname{Op}(a) u)) = \langle\xi\rangle^{t - m} \mathcal{F}(\operatorname{Op}(a) u)`.
-/
theorem HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero
    (ha : a.HasCompactSpatialSupport) {Γ Γ' : Set (CoordinateSpace n)}
    (hcone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Γ, r • ξ ∈ Γ) (hΓ' : MeasurableSet Γ') {c : ℝ} (hc : 0 < c)
    (hΓΓ' : ∀ ξ ∈ Γ', closedBall ξ (c * ‖ξ‖) ⊆ Γ) {R : ℝ}
    (hzero : ∀ x, ∀ ξ ∈ Γ, R ≤ ‖ξ‖ → a.coefficient (x, ξ) = 0) (s t : ℝ)
    (u : H^{t}(CoordinateSpace n, V)) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) 2
      (volume.restrict Γ') := by
  obtain ⟨B, r, hB, hr, hpt⟩ := ha.exists_rpow_mul_norm_fourier_apply_le s t hc
  set G : CoordinateSpace n → V := ⇑(𝓕 u.toLp : Lp V 2 _)
  -- The weight `⟨ζ⟩ ^ (s - t)` is at most `D` on the frequencies with `‖2π ζ‖ < R`.
  set D : ℝ := (1 + R ^ 2) ^ (|s - t| / 2)
  have hD1 : 1 ≤ D := Real.one_le_rpow (by nlinarith) (by positivity)
  have hD (ζ : CoordinateSpace n) (hζ : ‖(2 * π) • ζ‖ < R) :
      (1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) ≤ D := by
    have hζR : ‖ζ‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hζ
      nlinarith [norm_nonneg ζ, Real.two_le_pi]
    calc (1 + ‖ζ‖ ^ 2) ^ ((s - t) / 2) ≤ (1 + ‖ζ‖ ^ 2) ^ (|s - t| / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [norm_nonneg ζ])
            (by linarith [le_abs_self (s - t)])
      _ ≤ D := Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg ζ]) (by positivity)
  have hGm : AEStronglyMeasurable G := Lp.aestronglyMeasurable _
  have hg : eLpNorm (fun ζ ↦ ‖(D • G) ζ‖ₑ) 2 volume < ⊤ := by
    rw [eLpNorm_eNorm _ (hGm.const_smul D), eLpNorm_const_smul]
    exact ENNReal.mul_lt_top eNorm_lt_top (Lp.eLpNorm_lt_top _)
  refine ha.memLp_smul_fourier_toLp_quantizeSobolev_of_le u hΓ' hB hr hg fun ξ hξ ζ ↦ ?_
  set v := (((1 + ‖ζ‖ ^ 2) ^ (-t / 2) : ℝ) : ℂ) • G ζ
  have hnorm (r' : ℝ) : (1 + ‖ζ‖ ^ 2) ^ (r' / 2) * ‖v‖ =
      (1 + ‖ζ‖ ^ 2) ^ ((r' - t) / 2) * ‖G ζ‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc,
      ← one_add_norm_sq_rpow_add, ← sub_eq_add_neg]
  have hk : 0 ≤ B * (1 + ‖ξ - ζ‖) ^ (-r) := mul_nonneg hB (by positivity)
  have hDG : ‖(D • G) ζ‖ₑ = ENNReal.ofReal (D * ‖G ζ‖) := by
    rw [Pi.smul_apply, ← ofReal_norm, norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [hDG, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hk]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hζ : ζ ∈ Γ
  · by_cases hR : R ≤ ‖(2 * π) • ζ‖
    · -- The position slice of `a` at the frequency `2π ζ ∈ Γ` vanishes.
      have h0 : (fun x ↦ a.coefficient (x, (2 * π) • ζ)) = 0 :=
        funext fun x ↦ hzero x _ (hcone _ (by positivity) ζ hζ) hR
      have h1 : 𝓕 (fun x ↦ a.coefficient (x, (2 * π) • ζ)) (ξ - ζ) = 0 := by
        simp only [h0, Real.fourier_eq, Pi.zero_apply, Circle.smul_def, smul_zero, integral_zero]
      rw [h1, zero_apply, norm_zero, mul_zero]
      positivity
    · refine ((hpt ξ ζ v).1.trans_eq (by rw [hnorm])).trans ?_
      gcongr
      exact hD ζ (not_le.1 hR)
  · have hsep : c * ‖ξ‖ < ‖ξ - ζ‖ := by
      have h : ζ ∉ closedBall ξ (c * ‖ξ‖) := fun h ↦ hζ (hΓΓ' ξ hξ h)
      rwa [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev] at h
    refine (((hpt ξ ζ v).2 hsep).trans_eq (by rw [hnorm, sub_self, zero_div, Real.rpow_zero,
      one_mul])).trans ?_
    gcongr
    exact le_mul_of_one_le_left (norm_nonneg _) hD1

/-! ### Microlocal elliptic regularity -/

/-- The localized microlocal parametrix identity. Let {lean}`b` be a microlocal left parametrix
symbol of {lean}`a`, $`c \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, and {lean}`φ` a compactly
supported Schwartz function. Then there are symbols $`q` of order $`-m` and
$`P(x, \xi) = \varphi(x) (1 - c(x, \xi))` of order $`0`, and a smoothing symbol $`r`, all with
compact spatial support, such that
$`\varphi u = \operatorname{Op}(q) (\operatorname{Op}(a) u) + \operatorname{Op}(P) u - \operatorname{Op}(r) u`
for every $`u \in H^t`. Here $`q = \varphi b`, and $`r` is $`(\varphi b) \# a - \varphi c`. -/
private theorem HasCompactSpatialSupport.exists_toDistr_smulLeftCLM_eq
    (ha : a.HasCompactSpatialSupport) {c : Symbol n V V 0} {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k) (Symbol.inclusion (by simp) c)
      (b.sharpTerm a))
    {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : HasCompactSupport φ) :
    ∃ (q : Symbol n W V (-m)) (hq : q.HasCompactSpatialSupport) (P : Symbol n V V 0)
      (hP : P.HasCompactSpatialSupport),
      (∀ x ξ, P.coefficient (x, ξ) = φ x • (ContinuousLinearMap.id ℂ V - c.coefficient (x, ξ))) ∧
      ∃ (r : Symbol n V V (-m + m)) (hr : r.HasCompactSpatialSupport), r.IsSmoothing ∧
        ∀ (t : ℝ) (u : H^{t}(CoordinateSpace n, V)),
          (BesselPotentialSpace.smulLeftCLM t φ u).toDistr =
            (q.quantizeSobolev hq (t - m) (a.quantizeSobolev ha t u)).toDistr +
              (P.quantizeSobolev hP t u).toDistr - (r.quantizeSobolev hr t u).toDistr := by
  obtain ⟨q, hq, -, e₁, he₁, hce₁, r, hr, hsm, hid⟩ :=
    hab.exists_isSmoothing_and_toDistr_quantizeSobolev_eq_quantizeSobolev_add ha hφ
      (.of_forall fun _ _ ↦ rfl)
  set e := ofSpatial (fun x ↦ φ x • ContinuousLinearMap.id ℂ V) ((φ.smooth ⊤).smul contDiff_const)
  have he : e.HasCompactSpatialSupport := hasCompactSpatialSupport_ofSpatial_smul_id hφ
  refine ⟨q, hq, e - e₁, he.sub he₁, fun x ξ ↦ by simp [e, hce₁, smul_sub], r, hr, hsm,
    fun t u ↦ ?_⟩
  rw [hid, toDistr_quantizeSobolev_sub_apply he he₁ (he.sub he₁) t u,
    ← toDistr_quantizeSobolev_ofSpatial_smul_id φ he]
  abel

/-- The parametrix step of microlocal elliptic regularity, for one cutoff {lean}`φ`. Let {lean}`b`
be a microlocal left parametrix symbol of {lean}`a`,
$`c \sim \sum_k \operatorname{sharpTerm}(b, a, k)`, where {lean}`c` is the identity at the large
frequencies of a cone {lean}`F` over the support of {lean}`φ`. Then
$`\varphi u = \operatorname{Op}(\varphi b) (\operatorname{Op}(a) u) + \operatorname{Op}(\varphi (1 - c)) u - \operatorname{Op}(r) u`
with $`r` smoothing, where the first term inherits the conic regularity of $`\operatorname{Op}(a) u`
on {lean}`Γ`, and the second is smooth in the frequencies of {lean}`F`. -/
private theorem HasCompactSpatialSupport.memLp_smul_fourier_toLp_smulLeftCLM_of_isAsymptoticSum
    (ha : a.HasCompactSpatialSupport) {c : Symbol n V V 0} {b : Symbol n W V (-m)}
    (hab : IsAsymptoticSum (m := fun k : ℕ ↦ -m + m - k) (Symbol.inclusion (by simp) c)
      (b.sharpTerm a))
    {Γ Γ' F : Set (CoordinateSpace n)} (hΓ : MeasurableSet Γ) (hΓ' : MeasurableSet Γ')
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hΓΓ' : ∀ ξ ∈ Γ', closedBall ξ (c₀ * ‖ξ‖) ⊆ Γ)
    (hFcone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ F, r • ξ ∈ F) (hFΓ' : ∀ ξ ∈ Γ', closedBall ξ (c₁ * ‖ξ‖) ⊆ F)
    {φ : 𝓢(CoordinateSpace n, ℂ)} (hφ : HasCompactSupport φ) {R' : ℝ}
    (hcφ : ∀ x ∈ tsupport φ, ∀ ξ ∈ F, R' ≤ ‖ξ‖ → c.coefficient (x, ξ) = .id ℂ V)
    {s t : ℝ} {u : H^{t}(CoordinateSpace n, V)}
    (hu : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) 2 (volume.restrict Γ)) :
    MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (BesselPotentialSpace.smulLeftCLM t φ u).toLp : Lp V 2 _) ξ) 2
      (volume.restrict Γ') := by
  obtain ⟨q, hq, P, hP, hPc, r₀, hr₀, hsm, h₀⟩ := ha.exists_toDistr_smulLeftCLM_eq hab hφ
  -- `φ u = X + Y - Z` in `H^t`.
  set X := (q.quantizeSobolev hq (t - m) (a.quantizeSobolev ha t u)).copy t (by ring) with hXd
  set Y := (P.quantizeSobolev hP t u).copy t (by ring) with hYd
  set Z := (r₀.quantizeSobolev hr₀ t u).copy t (by ring) with hZd
  have hdecomp : BesselPotentialSpace.smulLeftCLM t φ u = X + Y - Z := by
    refine BesselPotentialSpace.ext ?_
    rw [BesselPotentialSpace.toDistr_sub, BesselPotentialSpace.toDistr_add, hXd, hYd, hZd,
      BesselPotentialSpace.toDistr_copy _ (by ring), BesselPotentialSpace.toDistr_copy _ (by ring),
      BesselPotentialSpace.toDistr_copy _ (by ring), h₀]
  -- The three pieces are `H^s` on `Γ'`: `X` by the microlocal Sobolev mapping,
  have hX : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 X.toLp : Lp V 2 _) ξ) 2 (volume.restrict Γ') := by
    have h := hq.memLp_smul_fourier_toLp_quantizeSobolev (s := s - m) hΓ hΓ' hc₀ hΓΓ'
      (by rwa [sub_sub_sub_cancel_right])
    rw [sub_sub_sub_cancel_right] at h
    rwa [hXd, BesselPotentialSpace.toLp_copy _ (by ring)]
  -- `Y` since `P` vanishes at the large frequencies of `F`,
  have hY : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 Y.toLp : Lp V 2 _) ξ) 2 (volume.restrict Γ') := by
    rw [hYd, BesselPotentialSpace.toLp_copy _ (by ring)]
    refine hP.memLp_smul_fourier_toLp_quantizeSobolev_of_coefficient_eq_zero hFcone hΓ' hc₁ hFΓ'
      (R := R') (fun x ξ hξ hR ↦ ?_) s t u
    by_cases hx : x ∈ tsupport φ
    · simp [hPc, hcφ x hx ξ hξ hR]
    · simp [hPc, image_eq_zero_of_notMem_tsupport hx]
  -- and `Z = Op(r) u` since it lies in `H^s`, as `r` is smoothing.
  have hS := hsm.memSobolev_toDistr_quantizeSobolev hr₀ t s u
  have hZ := (BesselPotentialSpace.memLp_smul_fourier_toLp_of_toDistr_eq
    (u := hS.toBesselPotentialSpace) (v := Z) (by
      rw [hZd, BesselPotentialSpace.toDistr_copy _ (by ring),
        MemSobolev.toBesselPotentialSpace_toDistr])).restrict Γ'
  -- The sum `X + Y - Z` on the Fourier side.
  rw [hdecomp, BesselPotentialSpace.toLp_sub, BesselPotentialSpace.toLp_add,
    FourierTransform.fourier_sub, FourierTransform.fourier_add]
  refine ((hX.add hY).sub hZ).ae_eq ?_
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (𝓕 X.toLp + 𝓕 Y.toLp : Lp V 2 _) (𝓕 Z.toLp)),
    ae_restrict_of_ae (Lp.coeFn_add (𝓕 X.toLp : Lp V 2 _) (𝓕 Y.toLp))] with ξ h₁ h₂
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [h₁, Pi.sub_apply, h₂, Pi.add_apply, smul_sub, smul_add]

/-- *Microlocal elliptic regularity on $`H^t`.* Let {lean}`a` be a symbol of order {lean}`m` with
compact spatial support which is elliptic at the frequencies of norm at least {lean}`R` in an open
cone {lean}`Γ`, at all positions of a neighbourhood {lean}`U` of {lean}`x₀`, and let $`u \in H^t`.
If $`\operatorname{Op}(a) u` is $`H^{s - m}` in the frequencies of {lean}`Γ`, that is
$`\langle\xi\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) u)` is square integrable on {lean}`Γ`,
then {lean}`u` is $`H^s` microlocally near every $`(x_0, \xi_0)` with $`\xi_0 \in \Gamma`: there are
a neighbourhood $`U'` of {lean}`x₀` and an open cone $`\Gamma'` around {lean}`ξ₀` such that
$`\langle\xi\rangle^s \mathcal{F} (\varphi u)` is square integrable on $`\Gamma'` for every Schwartz
function $`\varphi` supported in $`U'`. Both conditions are written through the $`L^2`
representatives
$`\mathcal{F}(\operatorname{toLp}(\operatorname{Op}(a) u)) = \langle\xi\rangle^{t - m} \mathcal{F}(\operatorname{Op}(a) u)`
and $`\mathcal{F}(\operatorname{toLp}(\varphi u)) = \langle\xi\rangle^t \mathcal{F}(\varphi u)`, so
the weights are $`\langle\xi\rangle^{s - t}` on both sides. Thus an elliptic operator gains back
microlocally the {lean}`m` orders of regularity that it loses
({name}`TauCeti.Symbol.HasCompactSpatialSupport.memLp_smul_fourier_toLp_quantizeSobolev`). -/
theorem HasCompactSpatialSupport.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM
    (ha : a.HasCompactSpatialSupport) {x₀ : CoordinateSpace n}
    {U : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x₀) {Γ : Set (CoordinateSpace n)} (hΓ : IsOpen Γ)
    (hcone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ Γ, r • ξ ∈ Γ) {ξ₀ : CoordinateSpace n} (hξ₀ : ξ₀ ∈ Γ) {R : ℝ}
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖}) {s t : ℝ}
    {u : H^{t}(CoordinateSpace n, V)}
    (hu : MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
      (𝓕 (a.quantizeSobolev ha t u).toLp : Lp W 2 _) ξ) 2 (volume.restrict Γ)) :
    ∃ U' ∈ 𝓝 x₀, ∃ Γ' : Set (CoordinateSpace n), IsOpen Γ' ∧ ξ₀ ∈ Γ' ∧
      (∀ r : ℝ, 0 < r → ∀ ξ ∈ Γ', r • ξ ∈ Γ') ∧
      ∀ φ : 𝓢(CoordinateSpace n, ℂ), tsupport φ ⊆ U' →
        MemLp (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
          (𝓕 (BesselPotentialSpace.smulLeftCLM t φ u).toLp : Lp V 2 _) ξ) 2
          (volume.restrict Γ') := by
  -- Positions: a closed ball `K` around `x₀` inside the interior of `U`.
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
  have hKU : closedBall x₀ (ε / 2) ⊆ interior U :=
    (closedBall_subset_ball (half_lt_self hε)).trans hεU
  -- Frequencies: open cones `Γ₁ ⊆ Γ₀` around `ξ₀`; the closure `F` of `Γ₀` is a closed cone with
  -- `F \ {0} ⊆ Γ`.
  obtain ⟨Γ₀, hΓ₀, hξΓ₀, hcone₀, c₀, hc₀, hΓΓ₀⟩ := hΓ.exists_cone_closedBall_subset hcone hξ₀
  obtain ⟨Γ₁, hΓ₁, hξΓ₁, hcone₁, c₁, hc₁, hΓ₀Γ₁⟩ :=
    hΓ₀.exists_cone_closedBall_subset hcone₀ hξΓ₀
  have hFcone : ∀ r : ℝ, 0 < r → ∀ ξ ∈ closure Γ₀, r • ξ ∈ closure Γ₀ := fun r hr ξ hξ ↦
    map_mem_closure (continuous_const_smul r) hξ fun η hη ↦ hcone₀ r hr η hη
  -- A microlocal cutoff `c` near `K × F`, supported where `a` is elliptic, and a microlocal left
  -- parametrix symbol `b` with `c ∼ ∑ₖ sharpTerm b a k`.
  obtain ⟨c, hcS, R', hcK⟩ := exists_microlocalCutoff (V := V)
    (isCompact_closedBall x₀ (ε / 2)) isOpen_interior hKU isClosed_closure hFcone hΓ hcone
    (fun ξ hξ hξ0 ↦ mem_of_mem_closure_of_forall_closedBall_subset hc₀ hΓΓ₀ hξ hξ0) R
  obtain ⟨b, hab⟩ := hell.exists_isAsymptoticSum_sharpTerm_left (c := c) fun p hp ↦ by
    by_contra h
    obtain ⟨h₁, h₂, h₃⟩ := hcS p h
    exact hp ⟨interior_subset h₁, h₂, h₃⟩
  refine ⟨ball x₀ (ε / 2), ball_mem_nhds x₀ (half_pos hε), Γ₁, hΓ₁, hξΓ₁, hcone₁,
    fun φ hφ ↦ ?_⟩
  have hφK : tsupport φ ⊆ closedBall x₀ (ε / 2) := hφ.trans ball_subset_closedBall
  exact ha.memLp_smul_fourier_toLp_smulLeftCLM_of_isAsymptoticSum hab hΓ.measurableSet
    hΓ₁.measurableSet hc₀ hc₁ (fun ξ hξ ↦ hΓΓ₀ ξ (hΓ₀Γ₁ ξ hξ (mem_closedBall_self (by positivity))))
    hFcone (fun ξ hξ ↦ (hΓ₀Γ₁ ξ hξ).trans subset_closure)
    ((isCompact_closedBall x₀ (ε / 2)).of_isClosed_subset (isClosed_tsupport _) hφK)
    (fun x hx ξ hξ hR ↦ hcK x (hφK hx) ξ hξ hR) hu

end Symbol

end TauCeti

namespace Distribution

open TauCeti TopologicalSpace
open scoped Distributions Topology

variable {n : ℕ} {Ω : Opens (CoordinateSpace n)}

/-- *The order shift of the $`H^s` wave front set for cut-off distributions.* If a complex
distribution {lean}`T` on an open set $`\Omega \subseteq \mathbb{R}^n` is microlocally $`H^s` at
$`(x, \xi)`, there are a neighbourhood $`U` of {lean}`x` and an open cone $`\Gamma` around {lean}`ξ`
such that for every test function $`\varphi` supported in $`U` and every scalar symbol $`a` of order
$`m` with compact spatial support,
$`\langle\eta\rangle^{s - m} \mathcal{F} (\operatorname{Op}(a) (\varphi T))` is square integrable on
$`\Gamma`. Here $`\varphi T \in H^t` (every cut-off distribution lies in some $`H^t`,
{name}`Distribution.exists_memSobolev_cutoffTempered`), and
$`\mathcal{F}(\operatorname{toLp}(\operatorname{Op}(a) (\varphi T))) = \langle\eta\rangle^{t - m} \mathcal{F}(\operatorname{Op}(a) (\varphi T))`,
so the weight in the statement is $`\langle\eta\rangle^{s - t}`. Thus $`\operatorname{Op}(a)` loses
at most $`m` orders of Sobolev regularity in the cone directions near {lean}`ξ`, at every point of
its output. -/
theorem IsMicrolocallySobolevAt.exists_nhds_cone_forall_memLp_quantizeSobolev {s : ℝ}
    {T : 𝓓'(Ω, ℂ)} {x ξ : CoordinateSpace n} (h : T.IsMicrolocallySobolevAt s x ξ) :
    ∃ U ∈ 𝓝 x, ∃ Γ : Set (CoordinateSpace n), IsOpen Γ ∧ ξ ∈ Γ ∧
      (∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) ∧
      ∀ φ : 𝓓(Ω, ℂ), tsupport φ ⊆ U → ∀ {t : ℝ} (hφ : MemSobolev t 2 (T.cutoffTempered φ))
        {m : ℝ} (a : Symbol n ℂ ℂ m) (ha : a.HasCompactSpatialSupport),
        MemLp (fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
          (𝓕 (a.quantizeSobolev ha t hφ.toBesselPotentialSpace).toLp : Lp ℂ 2 _) η) 2
          (volume.restrict Γ) := by
  obtain ⟨U, hU, Γ, hΓo, hξΓ, hcone, hL⟩ := h.exists_nhds_cone
  obtain ⟨Γ', hΓ'o, hξ', hcone', c, hc, hΓΓ'⟩ := hΓo.exists_cone_closedBall_subset hcone hξΓ
  -- The `L²` representative of `φ T ∈ H^t` is `⟨ζ⟩ ^ t` times the localized Fourier transform.
  exact ⟨U, hU, Γ', hΓ'o, hξ', hcone', fun φ hφU t hφ m a ha ↦
    ha.memLp_smul_fourier_toLp_quantizeSobolev hΓo.measurableSet hΓ'o.measurableSet hc hΓΓ'
      ((hL φ hφU).ae_eq (ae_restrict_of_ae (one_add_norm_sq_rpow_smul_localFourier_ae_eq hφ s)))⟩

end Distribution

namespace TauCeti

namespace Symbol

open Distribution TopologicalSpace Set Filter
open scoped Distributions Topology ContDiff

variable {n : ℕ} {m : ℝ} {Ω : Opens (CoordinateSpace n)} {a : Symbol n ℂ ℂ m}

/-! ### The order shift of the $`H^s` wave front set -/

/-- *Pseudodifferential operators lose their order microlocally.* Let {lean}`a` be a scalar symbol
of order {lean}`m` with compact spatial support and $`u \in H^t`. If {lean}`u`, as a distribution on
an open set $`\Omega \subseteq \mathbb{R}^n`, is microlocally $`H^s` at $`(x, \xi)`, then
$`\operatorname{Op}(a) u` is microlocally $`H^{s - m}` at $`(x, \xi)`. No $`H^s` regularity of
{lean}`u` away from {lean}`x`, or in other directions, is needed; $`u \in H^t` for some {lean}`t`
suffices. -/
theorem HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_quantizeSobolev
    (ha : a.HasCompactSpatialSupport) {s t : ℝ} {u : H^{t}(CoordinateSpace n, ℂ)}
    {x ξ : CoordinateSpace n}
    (hu : (toDistribution Ω u.toDistr).IsMicrolocallySobolevAt s x ξ) :
    (toDistribution Ω (a.quantizeSobolev ha t u).toDistr).IsMicrolocallySobolevAt (s - m) x ξ := by
  have hx : x ∈ Ω := by
    obtain ⟨φ, hφ, -⟩ := isMicrolocallySobolevAt_iff.1 hu
    exact φ.tsupport_subset (subset_tsupport _ hφ)
  obtain ⟨U, hU, Γ, hΓo, hξΓ, hcone, hL⟩ := hu.exists_nhds_cone_forall_memLp_quantizeSobolev
  -- Cutoffs `ψ` with `ψ x = 1`, and `φ` equal to `1` near `tsupport ψ`, both supported in `U`.
  obtain ⟨ψ, hψW, hψx⟩ :=
    TestFunction.exists_tsupport_subset_apply_eq (n := ⊤) (interior_mem_nhds.2 hU) hx (1 : ℂ)
  obtain ⟨φ, hφ1, hφW⟩ := TestFunction.exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ)
    ψ.hasCompactSupport (isOpen_interior.mem_nhdsSet.2 hψW) ψ.tsupport_subset
  -- `ψ Op(a) = Op(c)` for the symbol `c = ψ # a`, which vanishes outside `tsupport ψ`.
  set ψ' := TestFunction.toSchwartzMapCLM ℂ ψ
  have hψ' : (ψ' : CoordinateSpace n → ℂ) = ψ := TestFunction.coe_toSchwartzMapCLM ψ
  have hF := hasCompactSpatialSupport_ofSpatial_smul_id (V := ℂ) (hψ' ▸ ψ.hasCompactSupport)
  set c := (ofSpatial (fun y ↦ ψ' y • ContinuousLinearMap.id ℂ ℂ)
    ((ψ'.smooth ⊤).smul contDiff_const)).sharp a ha
  have hc := hF.sharp ha
  have hψc (t : ℝ) (v : H^{t}(CoordinateSpace n, ℂ)) :
      TemperedDistribution.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ)
        (a.quantizeSobolev ha t v).toDistr = (c.quantizeSobolev hc t v).toDistr :=
    hψ' ▸ smulLeftCLM_toDistr_quantizeSobolev ha hF t v
  set v := BesselPotentialSpace.smulLeftCLM t (TestFunction.toSchwartzMapCLM ℂ φ) u
  -- `Op(a) (φ u)` is microlocally `H^{s - m}` at `(x, ξ)`: `ψ Op(a) (φ u) = Op(c) (φ u)`, and
  -- `Op(c)` loses `m` orders in the cone `Γ` on the input `φ u`.
  have hA : (toDistribution Ω (a.quantizeSobolev ha t v).toDistr).IsMicrolocallySobolevAt
      (s - m) x ξ := by
    have hTφ : (toDistribution Ω u.toDistr).cutoffTempered φ = v.toDistr := by simp [v]
    have hφS := hTφ ▸ v.memSobolev_toDistr
    have hφv : hφS.toBesselPotentialSpace = v := hφS.toBesselPotentialSpace_eq_of_toDistr_eq hTφ
    have hLc := hφv ▸ hL φ (hφW.trans interior_subset) hφS c hc
    have hAS : MemSobolev (t - (0 + m)) 2 (TemperedDistribution.smulLeftCLM ℂ
        (ψ : CoordinateSpace n → ℂ) (a.quantizeSobolev ha t v).toDistr) :=
      hψc t v ▸ BesselPotentialSpace.memSobolev_toDistr _
    have hAc : hAS.toBesselPotentialSpace = c.quantizeSobolev hc t v :=
      hAS.toBesselPotentialSpace_eq_of_toDistr_eq (hψc t v)
    refine TemperedDistribution.isMicrolocallySobolevAt_toDistribution_iff.2
      ⟨ψ, by simp [hψx], Γ, hΓo, hξΓ, hcone, _, hAS, ?_⟩
    rwa [hAc, show s - m - (t - (0 + m)) = s - t by ring]
  -- `Op(a) ((1 - φ) u)` is `H^{s - m}` near `x`, since `ψ Op(a) ((1 - φ) u)` is smooth.
  have hB : (toDistribution Ω ((a.quantizeSobolev ha t u).toDistr -
      (a.quantizeSobolev ha t v).toDistr)).IsMicrolocallySobolevAt (s - m) x ξ := by
    refine (TemperedDistribution.isLocallySobolevAt_toDistribution_iff.2
      ⟨ψ, by simp [hψx], ?_⟩).isMicrolocallySobolevAt ξ
    rw [map_sub, hψc, hψc]
    exact memSobolev_toDistr_quantizeSobolev_sub_quantizeSobolev_smulLeftCLM hc
      (fun y hy ↦ coefficient_ofSpatial_smul_id_sharp_eq_zero_of_notMem_tsupport ha (hψ' ▸ hy))
      (by simpa using φ.hasCompactSupport) (hφ1.mono fun y hy ↦ by simpa using hy) t
      (s - m) u
  convert hA.add hB using 1
  rw [← map_add, add_sub_cancel]

/-- *The order shift of the $`H^s` wave front set.* A scalar pseudodifferential operator of order
{lean}`m` with compact spatial support shifts the $`H^s` wave front set by at most {lean}`m` orders:
for $`u \in H^t` and every real {lean}`s`, as distributions on an open set
$`\Omega \subseteq \mathbb{R}^n`,

$`\operatorname{WF}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{WF}_s(u)`. -/
theorem HasCompactSpatialSupport.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset
    (ha : a.HasCompactSpatialSupport) (s : ℝ) {t : ℝ} (u : H^{t}(CoordinateSpace n, ℂ)) :
    (toDistribution Ω (a.quantizeSobolev ha t u).toDistr).sobolevWaveFrontSet (s - m) ⊆
      (toDistribution Ω u.toDistr).sobolevWaveFrontSet s := by
  rintro ⟨y, η⟩ hp
  rw [mem_sobolevWaveFrontSet_iff] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun h ↦ hp.2.2 (ha.isMicrolocallySobolevAt_toDistribution_quantizeSobolev h)⟩

/-- *The order shift of the $`H^s` singular support.* For a scalar symbol {lean}`a` of order
{lean}`m` with compact spatial support and $`u \in H^t`, the operator $`\operatorname{Op}(a)` maps
distributions that are $`H^s` near a point to distributions that are $`H^{s - m}` near it:
$`\operatorname{singsupp}_{s - m}(\operatorname{Op}(a) u) \subseteq \operatorname{singsupp}_s(u)` on
every open set $`\Omega \subseteq \mathbb{R}^n`. -/
theorem HasCompactSpatialSupport.sobolevSingularSupport_toDistribution_quantizeSobolev_subset
    (ha : a.HasCompactSpatialSupport) (s : ℝ) {t : ℝ} (u : H^{t}(CoordinateSpace n, ℂ)) :
    (toDistribution Ω (a.quantizeSobolev ha t u).toDistr).sobolevSingularSupport (s - m) ⊆
      (toDistribution Ω u.toDistr).sobolevSingularSupport s := by
  rw [← fst_image_sobolevWaveFrontSet, ← fst_image_sobolevWaveFrontSet]
  exact image_mono (ha.sobolevWaveFrontSet_toDistribution_quantizeSobolev_subset s u)

/-! ### Microlocal elliptic regularity through {name}`IsMicrolocallySobolevAt` -/

/-- An element $`u \in H^t` is microlocally $`H^s` at $`(x, \xi)`, as a distribution on
$`\Omega \ni x`, if $`\langle\eta\rangle^s \mathcal{F} (\varphi u)` is square integrable on an open
cone around {lean}`ξ` for every Schwartz function $`\varphi` supported in a neighbourhood of
{lean}`x`. -/
private theorem isMicrolocallySobolevAt_toDistribution_of_forall_memLp {s t : ℝ}
    {u : H^{t}(CoordinateSpace n, ℂ)} {x ξ : CoordinateSpace n} (hx : x ∈ Ω)
    {U : Set (CoordinateSpace n)} (hU : U ∈ 𝓝 x) {Γ : Set (CoordinateSpace n)} (hΓ : IsOpen Γ)
    (hξ : ξ ∈ Γ) (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ)
    (h : ∀ φ : 𝓢(CoordinateSpace n, ℂ), tsupport φ ⊆ U →
      MemLp (fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ) •
        (𝓕 (BesselPotentialSpace.smulLeftCLM t φ u).toLp : Lp ℂ 2 _) η) 2 (volume.restrict Γ)) :
    (toDistribution Ω u.toDistr).IsMicrolocallySobolevAt s x ξ := by
  obtain ⟨φ, hφU, hφx⟩ := TestFunction.exists_tsupport_subset_apply_eq (n := ⊤) hU hx (1 : ℂ)
  set v := BesselPotentialSpace.smulLeftCLM t (TestFunction.toSchwartzMapCLM ℂ φ) u
  have hφv : TemperedDistribution.smulLeftCLM ℂ (φ : CoordinateSpace n → ℂ) u.toDistr =
      v.toDistr := by
    simp [v]
  have hφS := hφv ▸ v.memSobolev_toDistr
  refine TemperedDistribution.isMicrolocallySobolevAt_toDistribution_iff.2
    ⟨φ, by simp [hφx], Γ, hΓ, hξ, hcone, t, hφS, ?_⟩
  rw [hφS.toBesselPotentialSpace_eq_of_toDistr_eq hφv]
  exact h _ (by rw [TestFunction.coe_toSchwartzMapCLM]; exact hφU)

/-- *Microlocal elliptic regularity on $`H^t`.* Let {lean}`a` be a scalar symbol of order {lean}`m`
with compact spatial support which is elliptic at the frequencies of norm at least {lean}`R` in an
open cone $`\Gamma \ni \xi`, at all positions of a neighbourhood {lean}`U` of {lean}`x`, and let
$`u \in H^t`. If $`\operatorname{Op}(a) u`, as a distribution on an open set
$`\Omega \subseteq \mathbb{R}^n`, is microlocally $`H^s` at $`(x, \xi)`, then {lean}`u` is
microlocally $`H^{s + m}` at $`(x, \xi)`. No regularity of $`\operatorname{Op}(a) u` away from
{lean}`x`, or in other directions, is needed. -/
theorem HasCompactSpatialSupport.isMicrolocallySobolevAt_toDistribution_of_quantizeSobolev
    (ha : a.HasCompactSpatialSupport) {x ξ : CoordinateSpace n} {U : Set (CoordinateSpace n)}
    (hU : U ∈ 𝓝 x) {Γ : Set (CoordinateSpace n)} (hΓ : IsOpen Γ)
    (hcone : ∀ r : ℝ, 0 < r → ∀ η ∈ Γ, r • η ∈ Γ) (hξ : ξ ∈ Γ) {R : ℝ}
    (hell : a.IsEllipticOn {p | p.1 ∈ U ∧ p.2 ∈ Γ ∧ R ≤ ‖p.2‖}) {s t : ℝ}
    {u : H^{t}(CoordinateSpace n, ℂ)}
    (hu : (toDistribution Ω (a.quantizeSobolev ha t u).toDistr).IsMicrolocallySobolevAt s x ξ) :
    (toDistribution Ω u.toDistr).IsMicrolocallySobolevAt (s + m) x ξ := by
  have hx : x ∈ Ω := hu.mem
  obtain ⟨U₁, hU₁, Γ₁, hΓ₁, hξΓ₁, hcone₁, hL⟩ := hu.exists_nhds_cone
  -- Cut `Op(a) u` off by `ψ`, supported in `U₁` and equal to `1` on an open neighbourhood `V` of
  -- `x`: `ψ Op(a) u = Op(c) u` for the symbol `c = ψ # a`.
  obtain ⟨ψ, V, hV, hxV, hψV, hψU₁⟩ :=
    TestFunction.exists_eqOn_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) hU₁ hx
  set ψ' := TestFunction.toSchwartzMapCLM ℂ ψ
  have hψ' : (ψ' : CoordinateSpace n → ℂ) = ψ := TestFunction.coe_toSchwartzMapCLM ψ
  have hF := hasCompactSpatialSupport_ofSpatial_smul_id (V := ℂ) (hψ' ▸ ψ.hasCompactSupport)
  set c := (ofSpatial (fun y ↦ ψ' y • ContinuousLinearMap.id ℂ ℂ)
    ((ψ'.smooth ⊤).smul contDiff_const)).sharp a ha
  have hc := hF.sharp ha
  -- Since `c(y, η) = ψ(y) a(y, η)`, the symbol `c` agrees with `a` on `V`, so it is elliptic there.
  have hellc : c.IsEllipticOn {p | p.1 ∈ U ∩ V ∧ p.2 ∈ Γ ∩ Γ₁ ∧ R ≤ ‖p.2‖} := by
    refine (hell.mono fun _ hp ↦ ?_).congr (zero_add m) fun ⟨y, η⟩ hp ↦ ?_
    · exact ⟨hp.1.1, hp.2.1.1, hp.2.2⟩
    · rw [coefficient_ofSpatial_smul_id_sharp, hψ', hψV hp.1.2, Pi.one_apply, one_smul]
  -- `Op(c) u = ψ Op(a) u` is `H^s` in the cone `Γ₁`.
  have hψc : TemperedDistribution.smulLeftCLM ℂ (ψ : CoordinateSpace n → ℂ)
      (a.quantizeSobolev ha t u).toDistr = (c.quantizeSobolev hc t u).toDistr :=
    hψ' ▸ smulLeftCLM_toDistr_quantizeSobolev ha hF t u
  have hT : MemSobolev (t - (0 + m)) 2
      ((toDistribution Ω (a.quantizeSobolev ha t u).toDistr).cutoffTempered ψ) := by
    rw [cutoffTempered_toDistribution, hψc]
    exact BesselPotentialSpace.memSobolev_toDistr _
  have hFou : MemLp (fun η ↦ (((1 + ‖η‖ ^ 2) ^ ((s + m - t) / 2) : ℝ) : ℂ) •
      (𝓕 (c.quantizeSobolev hc t u).toLp : Lp ℂ 2 _) η) 2 (volume.restrict (Γ ∩ Γ₁)) := by
    have h := (hL ψ hψU₁).ae_eq
      (ae_restrict_of_ae (one_add_norm_sq_rpow_smul_localFourier_ae_eq hT s))
    rw [hT.toBesselPotentialSpace_eq_of_toDistr_eq (by rw [cutoffTempered_toDistribution, hψc]),
      show s - (t - (0 + m)) = s + m - t by ring] at h
    exact h.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  -- The Fourier-side elliptic regularity of `c` gives `φ u ∈ H^{s + m}` in a cone around `ξ`, for
  -- every `φ` supported near `x`.
  obtain ⟨U', hU', Γ', hΓ', hξΓ', hcone', hφ⟩ :=
    hc.exists_nhds_cone_forall_memLp_smul_fourier_toLp_smulLeftCLM
      (inter_mem hU (hV.mem_nhds hxV)) (hΓ.inter hΓ₁)
      (fun r hr η hη ↦ ⟨hcone r hr η hη.1, hcone₁ r hr η hη.2⟩) ⟨hξ, hξΓ₁⟩ hellc hFou
  exact isMicrolocallySobolevAt_toDistribution_of_forall_memLp hx hU' hΓ' hξΓ' hcone' hφ

end Symbol

end TauCeti
