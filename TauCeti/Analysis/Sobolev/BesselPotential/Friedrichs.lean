/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.Sobolev
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Sobolev.BesselPotential.Multiplication
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import scripts.DocRoles

set_option doc.verso true

/-!
# Friedrichs' commutator estimate on the Bessel-potential spaces $`H^s(\mathbb{R}^n)`

Let $`E` be a finite-dimensional real inner product space and $`F` a complex Hilbert space. A
_Friedrichs mollifier_ is the family of Fourier multipliers

$`J_{\varepsilon} u = \mathcal{F}^- (\theta(\varepsilon \cdot) \mathcal{F} u)`,
$`\varepsilon \in \mathbb{R}`,

for a scalar Schwartz function $`\theta`. When $`\theta = \mathcal{F} \rho` for a Schwartz function
$`\rho` of integral one and $`\varepsilon \ne 0`, $`J_{\varepsilon}` is convolution with the
rescaled kernel $`\rho_{\varepsilon} = |\varepsilon|^{-n} \rho(\cdot / \varepsilon)`, the
convolution regularizer of the theory of weak solutions; $`J_0` is multiplication by the constant
$`\theta 0`. This file proves *Friedrichs' lemma* on the Bessel-potential scale: for a scalar
Schwartz function $`\varphi`, the commutator
$`[M_{\varphi}, J_{\varepsilon}] = M_{\varphi} J_{\varepsilon} - J_{\varepsilon} M_{\varphi}` of
$`J_{\varepsilon}` with multiplication by $`\varphi` gains one derivative, uniformly in
$`\varepsilon`. For every real $`s` and $`|\varepsilon| \le 1` it maps $`H^s(E, F)` to
$`H^{s+1}(E, F)` with

$`\|\varphi J_{\varepsilon} u - J_{\varepsilon} (\varphi u)\|_{H^{s+1}} \le C \|u\|_{H^s}`,

where
$`C = 2^{|s| / 2} \sqrt{2} (p_{0,1}(\theta) + p_{1,1}(\theta)) \int \langle\zeta\rangle^{|s| + 2} \|\mathcal{F} \varphi(\zeta)\| \, d\zeta`
does not depend on $`\varepsilon`; here $`p_{k,1}(\theta) = \sup \|x\|^k \|D\theta(x)\|` are
Schwartz seminorms and $`\langle\zeta\rangle = (1 + \|\zeta\|^2)^{1 / 2}` is the Japanese bracket
({forward}`TemperedDistribution.exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le`).
Each of $`\varphi J_{\varepsilon} u` and $`J_{\varepsilon} (\varphi u)` separately is bounded in
$`H^s` uniformly in $`|\varepsilon| \le 1`, but not uniformly in $`H^{s+1}`; only the commutator
gains the derivative uniformly. When $`\theta 0 = 1` the mollifiers themselves are bounded on every
$`H^s` by $`\sup \|\theta\|`, uniformly in $`\varepsilon`, and $`J_{\varepsilon} u \to u` in $`H^s`
as $`\varepsilon \to 0`
({forward}`TemperedDistribution.exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le_and_tendsto`).

Since $`J_{\varepsilon}` commutes with derivatives, the same holds for the commutator with a
differential operator $`\varphi \partial^m` of order $`k`, which maps $`H^s` to $`H^{s - k + 1}`
uniformly in $`\varepsilon`
({forward (full := TemperedDistribution.exists_besselPotential_smulLeftCLM_iteratedLineDerivOp_fourierMultiplierCLM_sub_eq_and_norm_le)}`exists_besselPotential_smulLeftCLM_iteratedLineDerivOp_fourierMultiplierCLM_sub_eq_and_norm_le`
in the namespace {name}`TemperedDistribution`). This uniform gain of one derivative is what lets
mollification prove regularity of weak solutions of elliptic equations: for an operator
$`P = \sum \varphi_m \partial^m` of order two with Schwartz coefficients,
$`P J_{\varepsilon} u - J_{\varepsilon} P u` stays bounded in $`H^{s-1}` for $`u \in H^s` as
$`\varepsilon \to 0`.

## The Fourier argument

On the Fourier side $`J_{\varepsilon}` multiplies by $`\theta(\varepsilon \xi)` and multiplication
by $`\varphi` is convolution with $`\mathcal{F} \varphi`, so for a Schwartz function $`u`

$`\mathcal{F}(\varphi J_{\varepsilon} u - J_{\varepsilon} (\varphi u))(\xi) = \int \mathcal{F} \varphi(\xi - \eta) (\theta(\varepsilon \eta) - \theta(\varepsilon \xi)) \mathcal{F} u(\eta) \, d\eta`

({name}`SchwartzMap.fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply`).

The difference of the symbols is small exactly where the convolution kernel is large:

$`\langle\xi\rangle \|\theta(\varepsilon \eta) - \theta(\varepsilon \xi)\| \le \sqrt{2} (p_{01}(\theta) + p_{11}(\theta)) \langle\xi - \eta\rangle^2`
for $`|\varepsilon| \le 1`

({forward}`SchwartzMap.one_add_norm_sq_rpow_mul_norm_comp_smul_sub_le`). Indeed by the mean value
theorem the difference is at most $`\|\xi - \eta\|` times
$`|\varepsilon| \|D\theta(\varepsilon w)\|` at some $`w` between $`\eta` and $`\xi`, and
$`\langle w\rangle |\varepsilon| \|D\theta(\varepsilon w)\| \le p_{0,1}(\theta) + p_{1,1}(\theta)`,
while Peetre's inequality gives
$`\langle\xi\rangle \le \sqrt{2} \langle w\rangle \langle\xi - w\rangle \le \sqrt{2} \langle w\rangle \langle\xi - \eta\rangle`
({name}`TauCeti.one_add_norm_sq_rpow_le_of_mem_segment`). The extra factor $`\langle\xi\rangle` is
the gained derivative. With Peetre's inequality for $`\langle\xi\rangle^s` this bounds
$`\langle\xi\rangle^{s + 1}` times the integrand by a convolution of the integrable kernel
$`\langle\cdot\rangle^{|s| + 2} \|\mathcal{F} \varphi\|` with
$`\langle\cdot\rangle^s \|\mathcal{F} u\|`, and Schur's test
({name}`SchwartzMap.eLpNorm_rpow_smul_fourier_le_of_eq_integral`) bounds its $`L^2` norm
({forward}`SchwartzMap.eLpNorm_rpow_smul_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le`). The
estimate passes from Schwartz functions to $`H^s` by density, as for multiplication by $`\varphi` in
{module}`TauCeti.Analysis.Sobolev.BesselPotential.Multiplication`
({name}`TemperedDistribution.exists_besselPotential_apply_eq_and_norm_le_of_norm_toLp_le`).

## Main declarations

* {forward}`SchwartzMap.one_add_norm_sq_rpow_mul_norm_comp_smul_sub_le`: the symbol difference
  estimate.
* {forward}`SchwartzMap.eLpNorm_rpow_smul_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le`,
  {forward}`SchwartzMap.norm_toLp_fourierMultiplierCLM_smulLeftCLM_fourierMultiplierCLM_sub_le`:
  Friedrichs' estimate for Schwartz functions.
* {forward}`TemperedDistribution.exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le`:
  Friedrichs' estimate $`H^s \to H^{s+1}` on tempered distributions, and
  {forward}`TemperedDistribution.MemSobolev.smulLeftCLM_fourierMultiplierCLM_sub`: the commutator
  maps $`H^s` into $`H^{s+1}`.
* {forward (full := TemperedDistribution.exists_besselPotential_smulLeftCLM_iteratedLineDerivOp_fourierMultiplierCLM_sub_eq_and_norm_le)}`exists_besselPotential_smulLeftCLM_iteratedLineDerivOp_fourierMultiplierCLM_sub_eq_and_norm_le`
  (in the namespace {name}`TemperedDistribution`): the commutator with $`\varphi \partial^m`.
* {forward}`TemperedDistribution.exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le_and_tendsto`:
  the mollifiers are uniformly bounded on $`H^s` and converge strongly to the identity.

## References

* K. O. Friedrichs, _The identity of weak and strong extensions of differential operators_,
  Trans. Amer. Math. Soc. 55 (1944), 132–151.
* G. B. Folland, _Introduction to Partial Differential Equations_, 2nd ed., Princeton University
  Press, 1995, Chapter 6 (Sobolev spaces on $`\mathbb{R}^n`, Friedrichs mollifiers and interior
  elliptic regularity).
-/

public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology
open scoped ENNReal SchwartzMap BesselPotentialSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]

namespace SchwartzMap

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of $`x \mapsto \theta(\varepsilon x)` at {lean}`w` has norm at most
$`|\varepsilon| \|D\theta(\varepsilon w)\|`, and for $`|\varepsilon| \le 1` this decays like
$`\langle w\rangle^{-1}`:
$`(1 + \|w\|) |\varepsilon| \|D\theta(\varepsilon w)\| \le p_{0,1}(\theta) + p_{1,1}(\theta)`,
uniformly in {lean}`ε`. -/
private theorem one_add_norm_mul_abs_mul_norm_fderiv_comp_smul_le (θ : 𝓢(E, ℂ)) {ε : ℝ}
    (hε : |ε| ≤ 1) (w : E) :
    (1 + ‖w‖) * (|ε| * ‖fderiv ℝ θ (ε • w)‖) ≤
      SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ := by
  have h0 := SchwartzMap.le_seminorm ℝ 0 1 θ (ε • w)
  have h1 := SchwartzMap.le_seminorm ℝ 1 1 θ (ε • w)
  rw [norm_iteratedFDeriv_one, pow_zero, one_mul] at h0
  rw [norm_iteratedFDeriv_one, pow_one, norm_smul, Real.norm_eq_abs] at h1
  calc (1 + ‖w‖) * (|ε| * ‖fderiv ℝ θ (ε • w)‖)
      = |ε| * ‖fderiv ℝ θ (ε • w)‖ + |ε| * ‖w‖ * ‖fderiv ℝ θ (ε • w)‖ := by ring
    _ ≤ 1 * ‖fderiv ℝ θ (ε • w)‖ + |ε| * ‖w‖ * ‖fderiv ℝ θ (ε • w)‖ := by gcongr
    _ ≤ _ := by linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- *The symbol difference estimate behind Friedrichs' lemma.* For a scalar Schwartz function
{lean}`θ` and $`|\varepsilon| \le 1`, the difference
$`\theta(\varepsilon \eta) - \theta(\varepsilon \xi)` is small compared with
$`\langle\xi\rangle^{-1}` when {lean}`η` is close to {lean}`ξ`:

$`\langle\xi\rangle \|\theta(\varepsilon \eta) - \theta(\varepsilon \xi)\| \le \sqrt{2} (p_{01}(\theta) + p_{11}(\theta)) \langle\xi - \eta\rangle^2`,

where $`\langle\xi\rangle = (1 + \|\xi\|^2)^{1 / 2}` and
$`p_{k,1}(\theta) = \sup \|x\|^k \|D\theta(x)\|`. -/
theorem one_add_norm_sq_rpow_mul_norm_comp_smul_sub_le (θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : |ε| ≤ 1)
    (ξ η : E) :
    (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖θ (ε • η) - θ (ε • ξ)‖ ≤
      √2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ) *
        (1 + ‖ξ - η‖ ^ 2) := by
  set D := SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ
  -- Write `⟨x⟩` for the Japanese bracket.
  set jb : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ)
  have hjb_pos (x : E) : 0 < jb x := by positivity
  -- The derivative of `x ↦ θ(ε x)` is `ε Dθ(ε x)`, and `(1 + ‖w‖) |ε| ‖Dθ(ε w)‖ ≤ D`.
  set f' : E → E →L[ℝ] ℂ := fun w ↦ (fderiv ℝ θ (ε • w)).comp (ε • ContinuousLinearMap.id ℝ E)
  have hf (w : E) : HasFDerivAt (fun x ↦ θ (ε • x)) (f' w) w :=
    (θ.differentiableAt.hasFDerivAt).comp w ((hasFDerivAt_id w).const_smul ε)
  have hf'_le (w : E) : (1 + ‖w‖) * ‖f' w‖ ≤ D := by
    refine le_trans ?_ (one_add_norm_mul_abs_mul_norm_fderiv_comp_smul_le θ hε w)
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [mul_comm, norm_smul, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg ε) ContinuousLinearMap.norm_id_le
  have hbound : ∀ w ∈ segment ℝ ξ η, ‖f' w‖ ≤ √2 * D * jb (ξ - η) / jb ξ := by
    intro w hw
    rw [le_div_iff₀ (hjb_pos ξ)]
    calc ‖f' w‖ * jb ξ ≤ ‖f' w‖ * (√2 * (1 + ‖w‖) * jb (ξ - η)) := by
          gcongr
          exact TauCeti.one_add_norm_sq_rpow_le_of_mem_segment hw
      _ = √2 * jb (ξ - η) * ((1 + ‖w‖) * ‖f' w‖) := by ring
      _ ≤ √2 * jb (ξ - η) * D := by gcongr; exact hf'_le w
      _ = √2 * D * jb (ξ - η) := by ring
  have hmv := (convex_segment ξ η).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hf w).hasFDerivWithinAt) hbound (left_mem_segment ℝ ξ η)
    (right_mem_segment ℝ ξ η)
  calc jb ξ * ‖θ (ε • η) - θ (ε • ξ)‖
      ≤ jb ξ * (√2 * D * jb (ξ - η) / jb ξ * ‖η - ξ‖) := by gcongr
    _ = √2 * D * (jb (ξ - η) * ‖ξ - η‖) := by
        rw [norm_sub_rev η ξ]
        field_simp [(hjb_pos ξ).ne']
    _ ≤ √2 * D * (jb (ξ - η) * jb (ξ - η)) := by
        gcongr
        simp only [jb, ← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le (by linarith)
    _ = √2 * D * (1 + ‖ξ - η‖ ^ 2) := by
        simp only [jb, ← Real.sqrt_eq_rpow]
        rw [Real.mul_self_sqrt (by positivity)]

section NormedSpace

variable [NormedSpace ℂ F]

/-- *Friedrichs' estimate on the Fourier side*, for Schwartz functions. For $`|\varepsilon| \le 1`,

$`\|\langle\xi\rangle^{s + 1} \mathcal{F} (\varphi J_{\varepsilon} f - J_{\varepsilon} (\varphi f))\|_{L^2} \le C \|\langle\xi\rangle^s \mathcal{F} f\|_{L^2}`

with
$`C = 2^{|s| / 2} \sqrt{2} (p_{0,1}(\theta) + p_{1,1}(\theta)) \int \langle\zeta\rangle^{|s| + 2} \|\mathcal{F} \varphi(\zeta)\| \, d\zeta`,
where $`J_{\varepsilon}` is the Fourier multiplier with symbol $`\theta(\varepsilon \cdot)`. -/
theorem eLpNorm_rpow_smul_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le (s : ℝ)
    (φ θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : |ε| ≤ 1) (f : 𝓢(E, F)) :
    eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ) •
        𝓕 (smulLeftCLM F (φ : E → ℂ) (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) f) -
          fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) (smulLeftCLM F (φ : E → ℂ) f)) ξ)
        2 volume ≤
      ENNReal.ofReal (2 ^ (|s| / 2) *
          (√2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ)) *
            ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s| + 2) / 2) * ‖𝓕 φ ζ‖) *
        eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • 𝓕 f ξ) 2 volume := by
  by_cases hF : CompleteSpace F
  swap
  · simp [fourier_eq_zero_of_not_completeSpace hF]
  set K := √2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ)
  rw [← integral_const_mul]
  refine eLpNorm_rpow_smul_fourier_le_of_eq_integral
    (((𝓕 φ).integrable_one_add_norm_sq_rpow_mul_norm ((|s| + 2) / 2)).const_mul _) (by fun_prop)
    (fun ζ ↦ by positivity)
    (fourier_smulLeftCLM_fourierMultiplierCLM_sub_apply φ (g := fun ζ ↦ θ (ε • ζ)) (by fun_prop) f)
    fun ξ y ↦ ?_
  -- Peetre's inequality for `⟨ξ⟩ ^ s` and the symbol difference estimate for `⟨ξ⟩`.
  have hP := TauCeti.one_add_norm_add_sq_rpow_le_mul s y (ξ - y)
  rw [add_sub_cancel] at hP
  have hθ := one_add_norm_sq_rpow_mul_norm_comp_smul_sub_le θ hε ξ y
  have hsplit : (1 + ‖ξ‖ ^ 2) ^ ((s + 1) / 2) =
      (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (by positivity)]
    ring_nf
  have hsplit' : (1 + ‖ξ - y‖ ^ 2) ^ ((|s| + 2) / 2) =
      (1 + ‖ξ - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖ξ - y‖ ^ 2) := by
    rw [← Real.rpow_add_one (by positivity)]
    ring_nf
  rw [norm_smul, norm_smul, hsplit, hsplit']
  calc (1 + ‖ξ‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) *
        (‖𝓕 φ (ξ - y)‖ * (‖θ (ε • y) - θ (ε • ξ)‖ * ‖𝓕 f y‖))
      = (1 + ‖ξ‖ ^ 2) ^ (s / 2) *
          ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖θ (ε • y) - θ (ε • ξ)‖) *
            (‖𝓕 φ (ξ - y)‖ * ‖𝓕 f y‖) := by ring
    _ ≤ (2 ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) * (1 + ‖ξ - y‖ ^ 2) ^ (|s| / 2)) *
          (K * (1 + ‖ξ - y‖ ^ 2)) * (‖𝓕 φ (ξ - y)‖ * ‖𝓕 f y‖) := by
      gcongr
    _ = _ := by ring

end NormedSpace

end SchwartzMap

section InnerProductSpace

variable [InnerProductSpace ℂ F] [CompleteSpace F]

namespace SchwartzMap

/-- *Friedrichs' estimate* for Schwartz functions, with the Bessel-potential norms of Mathlib's
$`H^s`: for $`|\varepsilon| \le 1`,

$`\|J^{s+1} (\varphi J_{\varepsilon} f - J_{\varepsilon} (\varphi f))\|_{L^2} \le C \|J^s f\|_{L^2}`,

where $`J^t` is the Fourier multiplier with symbol $`\langle\xi\rangle^t`, $`J_{\varepsilon}` the
one with symbol $`\theta(\varepsilon \cdot)`, and
$`C = 2^{|s| / 2} \sqrt{2} (p_{0,1}(\theta) + p_{1,1}(\theta)) \int \langle\zeta\rangle^{|s| + 2} \|\mathcal{F} \varphi(\zeta)\| \, d\zeta`.
-/
theorem norm_toLp_fourierMultiplierCLM_smulLeftCLM_fourierMultiplierCLM_sub_le (s : ℝ)
    (φ θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : |ε| ≤ 1) (f : 𝓢(E, F)) :
    ‖(fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((s + 1) / 2) : ℝ) : ℂ))
        (smulLeftCLM F (φ : E → ℂ) (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) f) -
          fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) (smulLeftCLM F (φ : E → ℂ) f))).toLp 2‖ ≤
      (2 ^ (|s| / 2) * (√2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ)) *
          ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s| + 2) / 2) * ‖𝓕 φ ζ‖) *
        ‖(fourierMultiplierCLM F (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)) f).toLp 2‖ :=
  norm_toLp_fourierMultiplierCLM_le_of_eLpNorm_le (by positivity)
    (eLpNorm_rpow_smul_fourier_smulLeftCLM_fourierMultiplierCLM_sub_le s φ θ hε f)

end SchwartzMap

namespace TemperedDistribution

open scoped LineDeriv

/-- *Friedrichs' lemma on the Bessel-potential scale.* Let $`J_{\varepsilon}` be the Fourier
multiplier with symbol $`\theta(\varepsilon \cdot)` for a scalar Schwartz function {lean}`θ`, and
{lean}`φ` a scalar Schwartz function. If the tempered distribution {lean}`u` lies in $`H^s`, with
$`J^s u = v \in L^2`, then for $`|\varepsilon| \le 1` the commutator
$`\varphi J_{\varepsilon} u - J_{\varepsilon} (\varphi u)` lies in $`H^{s+1}`:
$`J^{s+1} (\varphi J_{\varepsilon} u - J_{\varepsilon} (\varphi u)) = v'` for some $`v' \in L^2`
with $`\|v'\| \le C \|v\|`, where
$`C = 2^{|s| / 2} \sqrt{2} (p_{0,1}(\theta) + p_{1,1}(\theta)) \int \langle\zeta\rangle^{|s| + 2} \|\mathcal{F} \varphi(\zeta)\| \, d\zeta`
does not depend on {lean}`ε`. -/
theorem exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le (s : ℝ)
    (φ θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : |ε| ≤ 1) {u : 𝓢'(E, F)} {v : Lp F 2 (volume : Measure E)}
    (hv : besselPotential E F s u = v) :
    ∃ v' : Lp F 2 (volume : Measure E),
      besselPotential E F (s + 1)
          (smulLeftCLM F (φ : E → ℂ) (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) u) -
            fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) (smulLeftCLM F (φ : E → ℂ) u)) = v' ∧
        ‖v'‖ ≤ (2 ^ (|s| / 2) *
            (√2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ)) *
              ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s| + 2) / 2) * ‖𝓕 φ ζ‖) * ‖v‖ := by
  have hg : (fun ζ : E ↦ θ (ε • ζ)).HasTemperateGrowth := by fun_prop
  exact exists_besselPotential_apply_eq_and_norm_le_of_norm_toLp_le
    (smulLeftCLM F (φ : E → ℂ) ∘L fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) -
      fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) ∘L smulLeftCLM F (φ : E → ℂ))
    (SchwartzMap.smulLeftCLM F (φ : E → ℂ) ∘L
        SchwartzMap.fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) -
      SchwartzMap.fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) ∘L
        SchwartzMap.smulLeftCLM F (φ : E → ℂ))
    (fun f ↦ by
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, map_sub,
        smulLeftCLM_toTemperedDistributionCLM_eq,
        fourierMultiplierCLM_toTemperedDistributionCLM_eq hg])
    (SchwartzMap.norm_toLp_fourierMultiplierCLM_smulLeftCLM_fourierMultiplierCLM_sub_le s φ θ hε)
    hv

/-- *Friedrichs' lemma*, membership form: for every real {lean}`s` and every {lean}`ε`, the
commutator $`\varphi J_{\varepsilon} u - J_{\varepsilon} (\varphi u)` of the Friedrichs mollifier
$`J_{\varepsilon}` with symbol $`\theta(\varepsilon \cdot)` and multiplication by a Schwartz
function {lean}`φ` maps $`H^s` into $`H^{s+1}`. Only the bound of
{name}`TemperedDistribution.exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le`
needs $`|\varepsilon| \le 1`: for $`\varepsilon \ne 0` the symbol $`\theta(\varepsilon \cdot)` is
itself a Schwartz function. -/
theorem MemSobolev.smulLeftCLM_fourierMultiplierCLM_sub {s : ℝ} {u : 𝓢'(E, F)}
    (hu : MemSobolev s 2 u) (φ θ : 𝓢(E, ℂ)) (ε : ℝ) :
    MemSobolev (s + 1) 2
      (smulLeftCLM F (φ : E → ℂ) (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) u) -
        fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) (smulLeftCLM F (φ : E → ℂ) u)) := by
  obtain ⟨v, hv⟩ := hu
  rcases eq_or_ne ε 0 with rfl | hε
  · obtain ⟨v', hv', -⟩ :=
      exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le s φ θ (ε := 0)
        (by simp) hv
    exact ⟨v', hv'⟩
  · -- Rescale: `θ(ε ·)` is the symbol `θ'(1 ·)` of the Schwartz function `θ' = θ(ε ·)`.
    set θ' : 𝓢(E, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      (LinearEquiv.smulOfNeZero ℝ E ε hε).toContinuousLinearEquiv θ
    have hθ' : (fun ζ : E ↦ θ' ((1 : ℝ) • ζ)) = fun ζ ↦ θ (ε • ζ) := by
      ext ζ
      simp [θ']
    obtain ⟨v', hv', -⟩ :=
      exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le s φ θ' (ε := 1)
        (by simp) hv
    rw [hθ'] at hv'
    exact ⟨v', hv'⟩

/-- *Friedrichs' lemma for differential operators.* The commutator of the Friedrichs mollifier
$`J_{\varepsilon}` with symbol $`\theta(\varepsilon \cdot)` and the operator $`\varphi \partial^m`
of order {lean}`k`, where {lean}`φ` is a scalar Schwartz function and $`\partial^m` the iterated
directional derivative along {lean}`m : Fin k → E`, maps $`H^s` to $`H^{s - k + 1}` uniformly in
$`|\varepsilon| \le 1`: if $`J^{s-k} (\partial^m u) = v \in L^2`, which holds for every
$`u \in H^s`, then
$`J^{s-k+1} (\varphi \partial^m (J_{\varepsilon} u) - J_{\varepsilon} (\varphi \partial^m u)) = v'`
with $`\|v'\| \le C \|v\|`, and $`C` is the constant of
{name}`TemperedDistribution.exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le`
at the order $`s - k`. -/
theorem
    exists_besselPotential_smulLeftCLM_iteratedLineDerivOp_fourierMultiplierCLM_sub_eq_and_norm_le
    (s : ℝ) (φ θ : 𝓢(E, ℂ)) {ε : ℝ} (hε : |ε| ≤ 1) {k : ℕ} (m : Fin k → E) {u : 𝓢'(E, F)}
    {v : Lp F 2 (volume : Measure E)} (hv : besselPotential E F (s - k) (∂^{m} u) = v) :
    ∃ v' : Lp F 2 (volume : Measure E),
      besselPotential E F (s - k + 1)
          (smulLeftCLM F (φ : E → ℂ) (∂^{m} (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) u)) -
            fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) (smulLeftCLM F (φ : E → ℂ) (∂^{m} u))) =
          v' ∧
        ‖v'‖ ≤ (2 ^ (|s - k| / 2) *
            (√2 * (SchwartzMap.seminorm ℝ 0 1 θ + SchwartzMap.seminorm ℝ 1 1 θ)) *
              ∫ ζ, (1 + ‖ζ‖ ^ 2) ^ ((|s - k| + 2) / 2) * ‖𝓕 φ ζ‖) * ‖v‖ := by
  rw [iteratedLineDerivOp_fourierMultiplierCLM (by fun_prop)]
  exact exists_besselPotential_smulLeftCLM_fourierMultiplierCLM_sub_eq_and_norm_le (s - k) φ θ hε
    hv

/-- *The Friedrichs mollifier is uniformly bounded on $`H^s` and tends to the identity.* Let
$`J_{\varepsilon}` be the Fourier multiplier with symbol $`\theta(\varepsilon \cdot)` for a scalar
Schwartz function {lean}`θ` with {lean}`θ 0 = 1`. If the tempered distribution {lean}`u` lies in
$`H^s`, with $`J^s u = v \in L^2`, then $`J^s (J_{\varepsilon} u) = w \varepsilon` for elements
$`w \varepsilon \in L^2` with $`\|w \varepsilon\| \le \sup \|\theta\| \|v\|`, and
$`w \varepsilon \to v` in $`L^2` as $`\varepsilon \to 0`; that is, $`J_{\varepsilon} u \to u` in
$`H^s`. -/
theorem exists_besselPotential_fourierMultiplierCLM_eq_and_norm_le_and_tendsto (s : ℝ) (θ : 𝓢(E, ℂ))
    (hθ : θ 0 = 1) {u : 𝓢'(E, F)} {v : Lp F 2 (volume : Measure E)}
    (hv : besselPotential E F s u = v) :
    ∃ w : ℝ → Lp F 2 (volume : Measure E),
      (∀ ε, besselPotential E F s (fourierMultiplierCLM F (fun ζ ↦ θ (ε • ζ)) u) = w ε ∧
        ‖w ε‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ * ‖v‖) ∧ Tendsto w (𝓝 0) (𝓝 v) := by
  have hg (ε : ℝ) : (fun ζ : E ↦ θ (ε • ζ)).HasTemperateGrowth := by fun_prop
  have hb (ε : ℝ) (ζ : E) : ‖θ (ε • ζ)‖ ≤ SchwartzMap.seminorm ℝ 0 0 θ :=
    SchwartzMap.norm_le_seminorm ℝ θ _
  have hm (ε : ℝ) : MemLp (fun ζ : E ↦ θ (ε • ζ)) ∞ volume :=
    memLp_top_of_bound (hg ε).1.continuous.aestronglyMeasurable _ (.of_forall (hb ε))
  refine ⟨fun ε ↦ Lp.fourierMultiplierCLM F ((hm ε).toLp _) v, fun ε ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [besselPotential_fourierMultiplierCLM (hg ε), hv,
      Lp.fourierMultiplierCLM_toTemperedDistribution_eq (hg := hg ε) (hg' := hm ε)]
  · exact (Lp.fourierMultiplierCLM F _).le_of_opNorm_le
      (Lp.norm_fourierMultiplierCLM_toLp_le (hm ε) (.of_forall (hb ε))) v
  · -- Along every sequence `εₙ → 0`, dominated convergence on the Fourier side applies, since
    -- `θ(εₙ ζ) → θ 0 = 1` for every `ζ` and `‖θ(εₙ ζ)‖ ≤ sup ‖θ‖`.
    have h1 : MemLp (fun _ : E ↦ (1 : ℂ)) ∞ volume := memLp_top_const 1
    have hid : Lp.fourierMultiplierCLM F (h1.toLp _) v = v := by
      rw [Lp.fourierMultiplierCLM_of_ae_eq_const h1.coeFn_toLp]
      simp
    rw [show 𝓝 v = 𝓝 (Lp.fourierMultiplierCLM F (h1.toLp _) v) by rw [hid]]
    refine tendsto_iff_seq_tendsto.2 fun e he ↦ ?_
    refine Lp.tendsto_fourierMultiplierCLM_apply (l := atTop) (m := fun n ↦ (hm (e n)).toLp _)
      (C := SchwartzMap.seminorm ℝ 0 0 θ)
      (.of_forall fun n ↦ Lp.norm_le_of_ae_bound_top (by positivity) ?_) ?_ v
    · filter_upwards [(hm (e n)).coeFn_toLp] with ζ hζ
      rw [hζ]
      exact hb (e n) ζ
    · filter_upwards [ae_all_iff.2 fun n ↦ (hm (e n)).coeFn_toLp, h1.coeFn_toLp] with ζ hζ hζ1
      simp only [hζ, hζ1]
      rw [← hθ, ← zero_smul ℝ ζ]
      exact (θ.continuous.tendsto _).comp (he.smul_const ζ)

end TemperedDistribution

end InnerProductSpace
