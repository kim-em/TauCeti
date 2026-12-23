/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Semilinear.PowerNonlinearity.Basic
public import TauCeti.Analysis.PDE.Wave.Uniqueness
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy-class solutions of semilinear wave and Klein–Gordon equations

On a finite-dimensional real inner product space $`E` of dimension $`d`, consider the semilinear
wave equation (for $`m = 0`) or Klein–Gordon equation (for $`m > 0`)

$`\partial_t^2 u - \Delta u + m^2 u + \mu|u|^{p-1}u = 0`,

for complex-valued $`u`, with $`\mu = 1` (defocusing) or $`\mu = -1` (focusing). Its solutions in
the energy space $`H^1 \times L^2` are pairs $`(u, v)` of curves in $`L^2(E, \mathbb{C})` on a time
interval $`[0, T)` ({forward}`TauCeti.IsNLWSolution`):

* $`u` is differentiable in $`L^2` with derivative $`v`, and $`v` is continuous in $`L^2`;
* $`u` is continuous with values in $`H^1`: its homogeneous Sobolev seminorm
  $`\|\nabla u(t)\|_2 = |u(t)|_{\dot H^1}` ({name}`MeasureTheory.Lp.eHomogeneousSobolevNorm`) is
  finite and continuous in $`t`, which together with the continuity of $`u` in $`L^2` is continuity
  in $`H^1`;
* in dimension $`d \ge 3`, $`u` lies in the space-time Lebesgue space $`L^q([0, T') \times E)` for
  every $`T' < T`, where $`q = 2(d + 1)/(d - 2)` ({forward}`TauCeti.NLW.strichartzExponent`), the
  diagonal Strichartz exponent at the regularity of the energy, which makes up Kapitanski's
  uniqueness class;
* the velocity satisfies the equation against Schwartz functions: for every
  $`\varphi \in \mathcal{S}(E, \mathbb{C})`,

  $`\langle \varphi, v(t)\rangle = \langle \varphi, v(0)\rangle + \int_0^t \left(\langle \Delta\varphi, u(s)\rangle - m^2\langle \varphi, u(s)\rangle - \int \langle \varphi(x), N(u(s, x))\rangle \, dx\right) ds`,

  where $`N(z) = \mu|z|^{p-1}z` is the power nonlinearity
  ({name}`TauCeti.Semilinear.powerNonlinearity`).

When the forcing $`G(t) = -m^2u(t) - \mu|u(t)|^{p-1}u(t)` is a continuous curve in $`L^2`, the last
condition says exactly that $`u` is given by Duhamel's formula

$`u(t) = \cos(tD)\, u(0) + D^{-1}\sin(tD)\, v(0) + \int_0^t D^{-1}\sin((t - s)D)\, G(s)\, ds`

on $`[0, T)` ({forward}`TauCeti.isNLWSolution_iff_eqOn_waveDuhamelSolution`). This is the
equivalence between energy solutions and the integral equation in the case of continuous $`L^2`
forcing, which holds for instance when $`u` is continuous in $`L^{2p}`; in general the nonlinearity
need not lie in $`L^2`. It rests on the velocity form of the weak wave equation,
{name}`TauCeti.eqOn_waveDuhamelSolution_iff_inner_toLp_eq`, and so on the uniqueness of weak
solutions of the linear wave equation. In particular energy solutions of the free wave equation are
free waves ({forward}`TauCeti.IsNLWSolution.eqOn_waveCosPropagator_add_waveSinPropagator`).

Throughout, $`D = \sqrt{-\Delta}` is the Fourier multiplier $`2\pi|\xi|` of the wave equation, so
$`\cos(tD)` and $`D^{-1}\sin(tD)` are {name}`TauCeti.waveCosPropagator` and
{name}`TauCeti.waveSinPropagator`, even for the Klein–Gordon equation: the mass term $`-m^2u` is
part of the forcing $`G`, not absorbed into the propagator of $`\sqrt{m^2 - \Delta}`.

## Main declarations

* {forward}`TauCeti.NLW.strichartzExponent` of $`E`: the exponent $`2(d + 1)/(d - 2)`, which is $`8`
  in dimension three ({forward}`TauCeti.NLW.strichartzExponent_eq_eight`).
* {forward}`TauCeti.IsNLWSolution` applied to $`\mu, m, p, T, u, v`: $`(u, v)` is an energy-class
  solution on $`[0, T)`; it restricts to every shorter interval
  ({forward}`TauCeti.IsNLWSolution.mono`).
* {forward}`TauCeti.isNLWSolution_iff_eqOn_waveDuhamelSolution`: for continuous $`L^2` forcing, the
  energy solutions are the energy-class curves given by Duhamel's formula.

## References

* J. Ginibre and G. Velo, The global Cauchy problem for the non linear Klein-Gordon equation – II,
  _Ann. Inst. H. Poincaré Anal. Non Linéaire_ 6 (1989), 15–35, Corollary 2.1: the equation in the
  sense of distributions is equivalent to Duhamel's formula.
* L. Kapitanski, Global and unique weak solutions of nonlinear wave equations, _Math. Res. Lett._ 1
  (1994), 211–223, Theorem 1: the uniqueness class
  $`C(H^1) \cap C^1(L^2) \cap L^{2(d+1)/(d-2)}_{t,x}`.
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 3.2, Definition 3.4: strong $`H^1 \times L^2`
  solutions.
-/

public section

noncomputable section

open scoped FourierTransform ComplexInnerProductSpace ENNReal SchwartzMap Laplacian
open MeasureTheory Set Module

namespace TauCeti

namespace NLW

/-! ### The space-time exponent of the energy class -/

section Exponent

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- The exponent $`2(d + 1)/(d - 2)` of the space-time Lebesgue norm $`L^q([0, T) \times E)` of the
energy class, in dimension $`d = \operatorname{finrank}(\mathbb{R}, E) \ge 3`. It is the diagonal
exponent $`q = r` of the Strichartz estimates for the wave equation at the regularity
$`d/2 - (d + 1)/q = 1` of the energy. -/
def strichartzExponent : ℝ :=
  2 * (finrank ℝ E + 1) / (finrank ℝ E - 2)

theorem strichartzExponent_def :
    strichartzExponent E = 2 * (finrank ℝ E + 1) / (finrank ℝ E - 2) :=
  (rfl)

variable {E} in
/-- In dimension three the space-time exponent of the energy class is $`8`: energy solutions lie
in $`L^8_{t,x}`. -/
theorem strichartzExponent_eq_eight (hd : finrank ℝ E = 3) : strichartzExponent E = 8 := by
  rw [strichartzExponent_def, hd]
  norm_num

end Exponent

end NLW

open NLW Semilinear

/-! ### Energy-class solutions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- $`(u, v)` is an *energy-class solution* of the semilinear wave equation
$`\partial_t^2 u - \Delta u + m^2 u + \mu|u|^{p-1}u = 0` on the time interval $`[0, T)`, with
position {lean}`u` and velocity {lean}`v`:

* within $`[0, T)`, {lean}`u` has derivative {lean}`v` in $`L^2`, and {lean}`v` is continuous in
  $`L^2`;
* {lean}`u` is continuous with values in $`H^1`: the homogeneous Sobolev seminorm
  $`|u(t)|_{\dot H^1}`, the $`L^2` norm of the gradient, is finite and continuous in
  $`t \in [0, T)`;
* in dimension $`d \ge 3`, $`\int_0^{T'} \int_E |u(t, x)|^q dx dt < \infty` for every $`T' < T`,
  with $`q = 2(d + 1)/(d - 2)` ({name}`TauCeti.NLW.strichartzExponent`);
* for every Schwartz function $`\varphi` and $`t \in [0, T)`,
  $`\langle \varphi, v(t)\rangle = \langle \varphi, v(0)\rangle + \int_0^t \left(\langle \Delta\varphi, u(s)\rangle - m^2\langle \varphi, u(s)\rangle - \int \langle \varphi(x), N(u(s, x))\rangle \, dx\right) ds`,
  where $`N(z) = \mu|z|^{p-1}z` ({name}`TauCeti.Semilinear.powerNonlinearity`).

The inner integral over {lean}`E` is a Bochner integral, which is $`0` where
$`\langle \varphi, \mu|u(s)|^{p-1}u(s)\rangle` is not integrable. For $`u(s) \in H^1` and powers
{lean}`p` up to the energy-critical power $`(d + 2)/(d - 2)` it converges, by Sobolev's embedding.
-/
structure IsNLWSolution (μ m p T : ℝ) (u v : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop where
  hasDerivWithinAt : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t
  continuousOn_velocity : ContinuousOn v (Ico 0 T)
  eHomogeneousSobolevNorm_ne_top : ∀ t ∈ Ico 0 T, Lp.eHomogeneousSobolevNorm (u t) 1 ≠ ∞
  continuousOn_eHomogeneousSobolevNorm :
    ContinuousOn (fun t ↦ (Lp.eHomogeneousSobolevNorm (u t) 1).toReal) (Ico 0 T)
  lintegral_lt_top : 3 ≤ finrank ℝ E → ∀ T' < T,
    ∫⁻ t in Ico 0 T', ∫⁻ x, ‖(u t : E → ℂ) x‖ₑ ^ strichartzExponent E < ∞
  inner_toLp_eq : ∀ φ : 𝓢(E, ℂ), ∀ t ∈ Ico 0 T, ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
    ∫ s in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u s⟫ - ((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, u s⟫ -
      ∫ x, ⟪φ x, powerNonlinearity μ p ((u s : E → ℂ) x)⟫)

variable {μ m p T : ℝ} {u v : ℝ → Lp ℂ 2 (volume : Measure E)}

/-- An energy-class solution on $`[0, T)` is one on $`[0, T')` for every $`T' \le T`. -/
theorem IsNLWSolution.mono (hu : IsNLWSolution μ m p T u v) {T' : ℝ} (hT : T' ≤ T) :
    IsNLWSolution μ m p T' u v := by
  have hsub : Ico 0 T' ⊆ Ico 0 T := Ico_subset_Ico_right hT
  exact
    { hasDerivWithinAt := fun t ht ↦ (hu.hasDerivWithinAt t (hsub ht)).mono hsub
      continuousOn_velocity := hu.continuousOn_velocity.mono hsub
      eHomogeneousSobolevNorm_ne_top := fun t ht ↦ hu.eHomogeneousSobolevNorm_ne_top t (hsub ht)
      continuousOn_eHomogeneousSobolevNorm := hu.continuousOn_eHomogeneousSobolevNorm.mono hsub
      lintegral_lt_top := fun hd T'' hT'' ↦ hu.lintegral_lt_top hd T'' (hT''.trans_le hT)
      inner_toLp_eq := fun φ t ht ↦ hu.inner_toLp_eq φ t (hsub ht) }

/-- If $`g \in L^2` is the function $`-m^2w - \mu|w|^{p-1}w`, then the lower-order terms of the weak
formulation, tested against a Schwartz function {lean}`φ`, are $`\langle \varphi, g\rangle`. The
integral of $`\langle \varphi, \mu|w|^{p-1}w\rangle` converges, since it is the difference of those
of $`\langle \varphi, -m^2 w\rangle` and $`\langle \varphi, g\rangle`. -/
private theorem neg_mul_inner_toLp_sub_integral_inner_powerNonlinearity
    {w g : Lp ℂ 2 (volume : Measure E)}
    (hg : (g : E → ℂ) =ᵐ[volume] fun x ↦ -((m ^ 2 : ℝ) : ℂ) * w x - powerNonlinearity μ p (w x))
    (φ : 𝓢(E, ℂ)) :
    -((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, w⟫ - ∫ x, ⟪φ x, powerNonlinearity μ p (w x)⟫ =
      ⟪φ.toLp 2, g⟫ := by
  have hint (f : Lp ℂ 2 (volume : Measure E)) : Integrable fun x ↦ ⟪φ x, f x⟫ :=
    (L2.integrable_inner (φ.toLp 2) f).congr
      (by filter_upwards [φ.coeFn_toLp two_ne_zero volume] with x hx; rw [hx])
  have hN : ∫ x, ⟪φ x, powerNonlinearity μ p (w x)⟫ =
      ∫ x, (-((m ^ 2 : ℝ) : ℂ) * ⟪φ x, w x⟫ - ⟪φ x, g x⟫) := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    have : powerNonlinearity μ p (w x) = -((m ^ 2 : ℝ) : ℂ) * w x - g x := by
      rw [hx]
      ring
    rw [this, inner_sub_right, ← smul_eq_mul, inner_smul_right]
  rw [← SchwartzMap.integral_inner_eq_inner_toLp φ w,
    ← SchwartzMap.integral_inner_eq_inner_toLp φ g, hN,
    integral_sub ((hint w).const_mul _) (hint g), integral_const_mul]
  ring

/-- For continuous forcing $`G = -m^2u - \mu|u|^{p-1}u` in $`L^2`, the last clause of
{name}`TauCeti.IsNLWSolution` says exactly that {lean}`u` is given by Duhamel's formula on
$`[0, T)`. -/
private theorem forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t) :
    (∀ φ : 𝓢(E, ℂ), ∀ t ∈ Ico 0 T, ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
      ∫ s in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u s⟫ - ((m ^ 2 : ℝ) : ℂ) * ⟪φ.toLp 2, u s⟫ -
        ∫ x, ⟪φ x, powerNonlinearity μ p ((u s : E → ℂ) x)⟫)) ↔
      EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ico_eq_empty_of_le hT]
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  rw [eqOn_waveDuhamelSolution_iff_inner_toLp_eq hG h0 hu]
  refine forall_congr' fun φ ↦ forall₂_congr fun t ht ↦ iff_of_eq ?_
  congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [← neg_mul_inner_toLp_sub_integral_inner_powerNonlinearity
    (hGu s (Set.OrdConnected.uIcc_subset inferInstance h0 ht hs)) φ]
  ring

/-- *Energy solutions satisfy Duhamel's formula*, for continuous forcing in $`L^2`. If $`(u, v)` is
an energy-class solution on $`[0, T)` and the forcing $`-m^2u(t) - \mu|u(t)|^{p-1}u(t)` is, at every
$`t \in [0, T)`, the value $`G(t)` of a continuous curve {lean}`G` in $`L^2`, then on $`[0, T)`

$`u(t) = \cos(tD)\, u(0) + D^{-1}\sin(tD)\, v(0) + \int_0^t D^{-1}\sin((t - s)D)\, G(s)\, ds`,

where $`D = \sqrt{-\Delta}` ({name}`TauCeti.waveCosPropagator`, {name}`TauCeti.waveSinPropagator`).
-/
theorem IsNLWSolution.eqOn_waveDuhamelSolution (hu : IsNLWSolution μ m p T u v)
    {G : ℝ → Lp ℂ 2 (volume : Measure E)} (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x)) :
    EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) :=
  (forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution hG hGu hu.hasDerivWithinAt).1
    hu.inner_toLp_eq

/-- *Energy solutions are the solutions of Duhamel's formula*, for continuous forcing in $`L^2`. Let
$`(u, v)` be an energy-class curve on $`[0, T)`: {lean}`u` has derivative {lean}`v` in $`L^2`,
{lean}`v` is continuous, {lean}`u` is continuous with values in $`H^1`, and in dimension $`d \ge 3`
it lies in $`L^{2(d+1)/(d-2)}([0, T') \times E)` for every $`T' < T`. If the forcing
$`-m^2u(t) - \mu|u(t)|^{p-1}u(t)` is, at every $`t \in [0, T)`, the value $`G(t)` of a continuous
curve {lean}`G` in $`L^2`, then $`(u, v)` is an energy-class solution of
$`\partial_t^2 u - \Delta u + m^2 u + \mu|u|^{p-1}u = 0` on $`[0, T)` if and only if, on $`[0, T)`,

$`u(t) = \cos(tD)\, u(0) + D^{-1}\sin(tD)\, v(0) + \int_0^t D^{-1}\sin((t - s)D)\, G(s)\, ds`,

where $`D = \sqrt{-\Delta}` ({name}`TauCeti.waveCosPropagator`, {name}`TauCeti.waveSinPropagator`).
-/
theorem isNLWSolution_iff_eqOn_waveDuhamelSolution {G : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hG : Continuous G)
    (hGu : ∀ t ∈ Ico 0 T, (G t : E → ℂ) =ᵐ[volume]
      fun x ↦ -((m ^ 2 : ℝ) : ℂ) * (u t : E → ℂ) x - powerNonlinearity μ p ((u t : E → ℂ) x))
    (hu : ∀ t ∈ Ico 0 T, HasDerivWithinAt u (v t) (Ico 0 T) t) (hv : ContinuousOn v (Ico 0 T))
    (hH : ∀ t ∈ Ico 0 T, Lp.eHomogeneousSobolevNorm (u t) 1 ≠ ∞)
    (hHc : ContinuousOn (fun t ↦ (Lp.eHomogeneousSobolevNorm (u t) 1).toReal) (Ico 0 T))
    (hL : 3 ≤ finrank ℝ E → ∀ T' < T,
      ∫⁻ t in Ico 0 T', ∫⁻ x, ‖(u t : E → ℂ) x‖ₑ ^ strichartzExponent E < ∞) :
    IsNLWSolution μ m p T u v ↔ EqOn u (waveDuhamelSolution ℂ (u 0) (v 0) G) (Ico 0 T) :=
  ⟨fun hsol ↦ hsol.eqOn_waveDuhamelSolution hG hGu, fun heq ↦
    ⟨hu, hv, hH, hHc, hL, (forall_inner_toLp_eq_iff_eqOn_waveDuhamelSolution hG hGu hu).2 heq⟩⟩

/-- *Energy solutions of the free wave equation are free waves.* For $`m = 0` and $`\mu = 0`, an
energy-class solution on $`[0, T)` is $`u(t) = \cos(tD)\, u(0) + D^{-1}\sin(tD)\, v(0)` there, where
$`D = \sqrt{-\Delta}`. -/
theorem IsNLWSolution.eqOn_waveCosPropagator_add_waveSinPropagator
    (hu : IsNLWSolution 0 0 p T u v) :
    EqOn u (fun t ↦ waveCosPropagator ℂ t (u 0) + waveSinPropagator ℂ t (v 0)) (Ico 0 T) := by
  intro t ht
  rw [hu.eqOn_waveDuhamelSolution (G := 0) continuous_zero (fun _ _ ↦ ?_) ht,
    waveDuhamelSolution_zero_forcing]
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  rw [Pi.zero_apply, hx]
  simp

end TauCeti
