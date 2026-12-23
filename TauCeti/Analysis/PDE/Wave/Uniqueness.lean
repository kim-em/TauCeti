/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.WeakSolution
import TauCeti.Analysis.Calculus.Taylor.OrderOne
import TauCeti.Analysis.Fourier.Laplacian.Resolvent
import TauCeti.Analysis.PDE.HeatKernel.Core
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniqueness of weak solutions of the wave equation

On a finite-dimensional real inner product space $`E`, consider the Cauchy problem for the wave
equation

$`\partial_t^2 u - \Delta u = G`, $`u(0) = f`, $`\partial_t u(0) = g`,

with data $`f, g \in L^2(E, F)` and a continuous forcing $`G : \mathbb{R} \to L^2(E, F)`. Pairing
the equation with a test function $`\varphi` and integrating twice in time gives its *weak
formulation*: for every time $`t`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + t \langle \varphi, g \rangle + \int_0^t (t - r) (\langle \Delta\varphi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`,

which is Taylor's formula of order one for $`t \mapsto \langle \varphi, u(t) \rangle`, whose second
derivative is $`\langle \Delta\varphi, u(t) \rangle + \langle \varphi, G(t) \rangle`. It makes sense
for every $`u` continuous in time with values in $`L^2`, with no differentiability in time and no
regularity in space.

Duhamel's formula
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - r)D) G(r) \, dr`
({name}`TauCeti.waveDuhamelSolution`) satisfies the weak formulation against every
$`\varphi \in L^2` whose distributional Laplacian $`\psi = \Delta\varphi` lies in $`L^2`
({name}`TauCeti.inner_waveDuhamelSolution`, in {module}`TauCeti.Analysis.PDE.Wave.WeakSolution`), in
particular against every Schwartz function ({name}`TauCeti.inner_toLp_waveDuhamelSolution`). This
file proves the converse: on an order-connected set of times $`s` containing $`0`, a function
continuous on $`s` with values in $`L^2` satisfies the weak formulation against Schwartz functions
exactly when it agrees on $`s` with Duhamel's formula
({forward}`TauCeti.eqOn_waveDuhamelSolution_iff`). So the Cauchy problem has exactly one weak
solution in $`C(s; L^2)`, and a fortiori in the energy class, where $`u` is moreover continuous with
values in $`H^1` and continuously differentiable with values in $`L^2`. The heart of the matter is
the case of zero data and zero forcing
({forward}`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_integral_smul_inner_toLp_laplacian`). A strong
solution ({name}`TauCeti.IsWaveSolutionOn`) with continuous forcing is given by Duhamel's formula
({name}`TauCeti.IsWaveSolutionOn.eq_waveDuhamelSolution`), so it is a weak solution, and this
uniqueness theorem extends the energy uniqueness theorem {name}`TauCeti.IsWaveSolutionOn.eq_zero`
for strong solutions, from which it is deduced.

## The argument

Let $`w` be continuous on $`s` and satisfy the weak formulation with zero data and zero forcing.

* *Passing to the domain of the Laplacian.* The Schwartz functions are a core for the Laplacian on
  $`L^2` ({name}`TauCeti.exists_tendsto_toLp_and_tendsto_toLp_laplacian`), and both sides of the
  weak formulation are continuous in the pair $`(\varphi, \Delta\varphi)`, once the time integral is
  moved into the second slot of the inner product:
  $`\langle \varphi, w(t) \rangle = \langle \psi, \int_0^t (t - r) w(r) \, dr \rangle` whenever
  $`\Delta\varphi = \psi \in L^2`.
* *Smoothing in space.* Let $`P = (1 - \Delta)^{-1}` and $`Q = \Delta (1 - \Delta)^{-1}`
  ({name}`MeasureTheory.Lp.laplacianResolventCLM`,
  {name}`MeasureTheory.Lp.laplacianMulResolventCLM`), the $`L^2` Fourier multipliers with the real
  symbols $`(1 + 4\pi^2 \|\xi\|^2)^{-1}` and $`-4\pi^2 \|\xi\|^2 (1 + 4\pi^2 \|\xi\|^2)^{-1}`, both
  bounded by $`1`. Both are self-adjoint, $`\Delta(P \chi) = Q \chi` for every $`\chi \in L^2`, and
  $`P` is injective, since its symbol does not vanish. Testing with $`\varphi = P \chi`,
  $`\psi = Q \chi` for arbitrary $`\chi` gives the identity
  $`P(w(t)) = \int_0^t (t - r) Q(w(r)) \, dr` in $`L^2`.
* *A strong solution.* The right-hand side is twice differentiable in $`t` on every compact interval
  of $`s` containing $`0`, with second derivative $`Q(w(t)) = \Delta(P(w(t)))`, since $`Q \circ w`
  is continuous. So $`P \circ w` is a strong solution of the free wave equation with zero data, and
  the energy uniqueness theorem gives $`P(w(t)) = 0`, hence $`w(t) = 0`.

## Main declarations

* {forward}`TauCeti.eqOn_zero_of_forall_inner_toLp_eq_integral_smul_inner_toLp_laplacian`: a
  continuous weak solution of the free equation with zero data vanishes.
* {forward}`TauCeti.eqOn_waveDuhamelSolution_iff`: the weak formulation characterizes Duhamel's
  formula.
* {forward}`TauCeti.eqOn_waveDuhamelSolution_iff_inner_toLp_eq`: so does its velocity form
  $`\langle \varphi, v(t) \rangle = \langle \varphi, v(0) \rangle + \int_0^t (\langle \Delta\varphi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`,
  for $`u` with derivative $`v`, the form in which energy-class solutions of nonlinear wave
  equations are defined.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., Section 7.2 (weak solutions of
  hyperbolic equations and their uniqueness).
* T. Tao, _Nonlinear Dispersive Equations: Local and Global Analysis_, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, Section 2.3 (Duhamel's formula and the wave equation).
-/

public section

noncomputable section

open scoped FourierTransform ComplexInnerProductSpace Topology ENNReal SchwartzMap Laplacian
open MeasureTheory Filter Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### Uniqueness -/

/-- *Uniqueness of weak solutions, against the domain of the Laplacian.* A function {lean}`w`
continuous on an order-connected set of times $`s \ni 0` with
$`\langle \varphi, w(t) \rangle = \langle \psi, \int_0^t (t - r) w(r) \, dr \rangle` for all
$`t \in s` and all $`\varphi, \psi \in L^2` with $`\Delta\varphi = \psi` vanishes on {lean}`s`. -/
private theorem eqOn_zero_of_forall_inner_eq_inner_integral {s : Set ℝ} [s.OrdConnected]
    (h0 : 0 ∈ s) {w : ℝ → Lp F 2 (volume : Measure E)} (hw : ContinuousOn w s)
    (h : ∀ φ ψ : Lp F 2 (volume : Measure E), Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F)) →
      ∀ t ∈ s, ⟪φ, w t⟫ = ⟪ψ, ∫ r in (0 : ℝ)..t, (t - r) • w r⟫) :
    EqOn w 0 s := by
  intro t ht
  have hI : Icc (0 ⊓ t) (0 ⊔ t) ⊆ s := Set.OrdConnected.uIcc_subset ‹_› h0 ht
  have h0I : (0 : ℝ) ∈ Icc (0 ⊓ t) (0 ⊔ t) := ⟨inf_le_left, le_sup_left⟩
  have hwI : ContinuousOn w (Icc (0 ⊓ t) (0 ⊔ t)) := hw.mono hI
  -- Testing with `φ = P χ` and `ψ = Q χ` for every `χ` gives `P (w τ) = ∫₀^τ (τ - r) Q (w r) dr`.
  have hPs (x y : Lp F 2 (volume : Measure E)) :
      ⟪Lp.laplacianResolventCLM F one_pos x, y⟫ = ⟪x, Lp.laplacianResolventCLM F one_pos y⟫ :=
    (Lp.isSelfAdjoint_laplacianResolventCLM one_pos).isSymmetric x y
  have hQs (x y : Lp F 2 (volume : Measure E)) :
      ⟪Lp.laplacianMulResolventCLM F one_pos x, y⟫ =
        ⟪x, Lp.laplacianMulResolventCLM F one_pos y⟫ :=
    (Lp.isSelfAdjoint_laplacianMulResolventCLM one_pos).isSymmetric x y
  have hP (τ : ℝ) (hτ : τ ∈ Icc (0 ⊓ t) (0 ⊔ t)) : Lp.laplacianResolventCLM F one_pos (w τ) =
      ∫ r in (0 : ℝ)..τ, (τ - r) • Lp.laplacianMulResolventCLM F one_pos (w r) := by
    have hint := intervalIntegral.intervalIntegrable_sub_smul (hwI.mono (uIcc_subset_Icc h0I hτ))
    refine ext_inner_left ℂ fun χ ↦ ?_
    rw [← hPs, h _ _ (Lp.laplacian_laplacianResolventCLM_apply one_pos χ) τ (hI hτ), hQs,
      ← (Lp.laplacianMulResolventCLM F one_pos).intervalIntegral_comp_comm hint]
    simp only [ContinuousLinearMap.map_smul_of_tower]
  -- So `P ∘ w` is a strong solution of the free wave equation with zero data on `[0 ⊓ t, 0 ⊔ t]`.
  have hQ : ContinuousOn (fun τ ↦ Lp.laplacianMulResolventCLM F one_pos (w τ))
      (Icc (0 ⊓ t) (0 ⊔ t)) :=
    (Lp.laplacianMulResolventCLM F one_pos).continuous.comp_continuousOn hwI
  have hsol : IsWaveSolutionOn (fun τ ↦ Lp.laplacianResolventCLM F one_pos (w τ))
      (fun τ ↦ ∫ r in (0 : ℝ)..τ, Lp.laplacianMulResolventCLM F one_pos (w r))
      (fun τ ↦ Lp.laplacianMulResolventCLM F one_pos (w τ)) 0 (Icc (0 ⊓ t) (0 ⊔ t)) :=
    ⟨fun τ hτ ↦ (intervalIntegral.hasDerivWithinAt_integral_sub_smul hQ h0I hτ).congr
      (fun σ hσ ↦ hP σ hσ) (hP τ hτ),
    fun τ hτ ↦ intervalIntegral.hasDerivWithinAt_integral hQ h0I hτ,
    fun τ _ ↦ by simpa using Lp.laplacian_laplacianResolventCLM_apply one_pos (w τ)⟩
  have hzero := hsol.eq_zero h0I (by simp [hP 0 h0I]) (by simp) ⟨inf_le_right, le_sup_right⟩
  exact Lp.laplacianResolventCLM_injective one_pos (hzero.trans (map_zero _).symm)

/-- A weak solution of the free equation with zero data against Schwartz functions is one against
every pair $`\varphi, \psi \in L^2` with $`\Delta\varphi = \psi`, since Schwartz functions are a
core for the Laplacian. -/
private theorem inner_eq_inner_integral_of_forall_inner_toLp_eq {s : Set ℝ} [s.OrdConnected]
    (h0 : 0 ∈ s) {w : ℝ → Lp F 2 (volume : Measure E)} (hw : ContinuousOn w s)
    (h : ∀ φ : 𝓢(E, F), ∀ t ∈ s,
      ⟪φ.toLp 2, w t⟫ = ∫ r in (0 : ℝ)..t, (t - r) • ⟪(Δ φ).toLp 2, w r⟫)
    {φ ψ : Lp F 2 (volume : Measure E)} (hφψ : Δ (φ : 𝓢'(E, F)) = (ψ : 𝓢'(E, F))) {t : ℝ}
    (ht : t ∈ s) :
    ⟪φ, w t⟫ = ⟪ψ, ∫ r in (0 : ℝ)..t, (t - r) • w r⟫ := by
  obtain ⟨φₙ, h₁, h₂⟩ := exists_tendsto_toLp_and_tendsto_toLp_laplacian
    ((Lp.laplacian_toTemperedDistribution_eq_iff φ ψ).1 hφψ)
  have hint :=
    intervalIntegral.intervalIntegrable_sub_smul (hw.mono (Set.OrdConnected.uIcc_subset ‹_› h0 ht))
  -- The time integral moves into the second slot of the inner product.
  have hpull (χ : Lp F 2 (volume : Measure E)) :
      ∫ r in (0 : ℝ)..t, (t - r) • ⟪χ, w r⟫ = ⟪χ, ∫ r in (0 : ℝ)..t, (t - r) • w r⟫ := by
    rw [← innerSL_apply_apply ℂ, ← (innerSL ℂ χ).intervalIntegral_comp_comm hint]
    simp only [innerSL_apply_apply, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_real_right]
  refine tendsto_nhds_unique (h₁.inner tendsto_const_nhds)
    ((h₂.inner tendsto_const_nhds).congr fun n ↦ ?_)
  rw [h (φₙ n) t ht, hpull]

/-- *Uniqueness of weak solutions of the wave equation.* Let {lean}`s` be an order-connected set of
times containing $`0`, and let {lean}`w` be continuous on {lean}`s` with values in $`L^2(E, F)`.
Suppose that {lean}`w` solves the free wave equation $`\partial_t^2 w = \Delta w` with $`w(0) = 0`
and $`\partial_t w(0) = 0` weakly against Schwartz functions: for every
$`\varphi \in \mathcal{S}(E, F)` and every $`t \in s`,

$`\langle \varphi, w(t) \rangle = \int_0^t (t - r) \langle \Delta\varphi, w(r) \rangle \, dr`.

Then $`w = 0` on {lean}`s`. -/
theorem eqOn_zero_of_forall_inner_toLp_eq_integral_smul_inner_toLp_laplacian {s : Set ℝ}
    [s.OrdConnected] (h0 : 0 ∈ s) {w : ℝ → Lp F 2 (volume : Measure E)} (hw : ContinuousOn w s)
    (h : ∀ φ : 𝓢(E, F), ∀ t ∈ s,
      ⟪φ.toLp 2, w t⟫ = ∫ r in (0 : ℝ)..t, (t - r) • ⟪(Δ φ).toLp 2, w r⟫) :
    EqOn w 0 s :=
  eqOn_zero_of_forall_inner_eq_inner_integral h0 hw fun _ _ hφψ _ ht ↦
    inner_eq_inner_integral_of_forall_inner_toLp_eq h0 hw h hφψ ht

/-! ### The weak formulation characterizes Duhamel's formula -/

/-- *The weak formulation of the wave equation characterizes Duhamel's formula.* Let {lean}`G` be
continuous, let {lean}`s` be an order-connected set of times containing $`0`, and let {lean}`u` be
continuous on {lean}`s` with values in $`L^2(E, F)`. Then {lean}`u` agrees on {lean}`s` with
Duhamel's formula
$`u(t) = \cos(tD) f + D^{-1} \sin(tD) g + \int_0^t D^{-1} \sin((t - r)D) G(r) \, dr` if and only if
{lean}`u` is a weak solution of $`\partial_t^2 u - \Delta u = G`, $`u(0) = f`,
$`\partial_t u(0) = g` on {lean}`s`: for every Schwartz function $`\varphi` and every $`t \in s`,

$`\langle \varphi, u(t) \rangle = \langle \varphi, f \rangle + t \langle \varphi, g \rangle + \int_0^t (t - r) (\langle \Delta\varphi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`.

In particular the weak solution is unique in $`C(s; L^2)`. -/
theorem eqOn_waveDuhamelSolution_iff {f g : Lp F 2 (volume : Measure E)}
    {G : ℝ → Lp F 2 (volume : Measure E)} (hG : Continuous G) {s : Set ℝ} [s.OrdConnected]
    (h0 : 0 ∈ s) {u : ℝ → Lp F 2 (volume : Measure E)} (hu : ContinuousOn u s) :
    EqOn u (waveDuhamelSolution F f g G) s ↔
      ∀ φ : 𝓢(E, F), ∀ t ∈ s, ⟪φ.toLp 2, u t⟫ = ⟪φ.toLp 2, f⟫ + t • ⟪φ.toLp 2, g⟫ +
        ∫ r in (0 : ℝ)..t, (t - r) • (⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) := by
  have hU : Continuous (waveDuhamelSolution F f g G) := continuous_waveDuhamelSolution f g hG
  refine ⟨fun heq φ t ht ↦ ?_, fun h ↦ ?_⟩
  · have hsub := Set.OrdConnected.uIcc_subset ‹_› h0 ht
    rw [heq ht, inner_toLp_waveDuhamelSolution φ f g hG t]
    congr 1
    exact intervalIntegral.integral_congr fun r hr ↦ by simp only [heq (hsub hr)]
  -- The difference of `u` and Duhamel's formula is a weak solution with zero data.
  have hzero := eqOn_zero_of_forall_inner_toLp_eq_integral_smul_inner_toLp_laplacian h0
    (hu.sub hU.continuousOn) fun φ t ht ↦ ?_
  · exact fun t ht ↦ sub_eq_zero.1 (hzero ht)
  have hsub := Set.OrdConnected.uIcc_subset ‹_› h0 ht
  have hint {v : ℝ → Lp F 2 (volume : Measure E)} (hv : ContinuousOn v (uIcc 0 t)) :
      IntervalIntegrable (fun r ↦ (t - r) • (⟪(Δ φ).toLp 2, v r⟫ + ⟪φ.toLp 2, G r⟫)) volume 0 t :=
    intervalIntegral.intervalIntegrable_sub_smul ((continuousOn_const.inner hv).add
      (continuous_const.inner hG).continuousOn)
  rw [Pi.sub_apply, inner_sub_right, h φ t ht, inner_toLp_waveDuhamelSolution φ f g hG t,
    add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint (hu.mono hsub))
      (hint hU.continuousOn)]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  simp only [Pi.sub_apply, inner_sub_right, ← smul_sub]
  abel_nf

/-! ### The velocity form of the weak formulation -/

/-- If {lean}`u` has derivative {lean}`v` within {lean}`s` and agrees on {lean}`s` with Duhamel's
formula with data $`u(0)`, $`v(0)`, then the velocity solves $`\partial_t v = \Delta u + G` against
every Schwartz function. -/
private theorem inner_toLp_eq_add_integral_of_eqOn_waveDuhamelSolution
    {G : ℝ → Lp F 2 (volume : Measure E)} (hG : Continuous G) {s : Set ℝ} [s.OrdConnected]
    (h0 : 0 ∈ s) {u v : ℝ → Lp F 2 (volume : Measure E)}
    (hu : ∀ t ∈ s, HasDerivWithinAt u (v t) s t)
    (hUu : EqOn u (waveDuhamelSolution F (u 0) (v 0) G) s) (φ : 𝓢(E, F)) {t : ℝ} (ht : t ∈ s) :
    ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
      ∫ r in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) := by
  have hI : Icc (0 ⊓ t) (0 ⊔ t) ⊆ s := Set.OrdConnected.uIcc_subset ‹_› h0 ht
  have hφψ : Δ ((φ.toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (((Δ φ).toLp 2 : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by simp
  -- `A = ⟪φ, U⟫` for Duhamel's formula `U` is twice differentiable, with `A'' = ⟪Δφ, U⟫ + ⟪φ, G⟫`.
  have hA := hasDerivAt_inner_waveDuhamelSolution hφψ (u 0) (v 0) hG t
  have hA₀ := (hasDerivAt_inner_waveDuhamelSolution_zero hφψ (u 0) (v 0) hG).deriv
  have hk : Continuous fun τ ↦
      ⟪(Δ φ).toLp 2, waveDuhamelSolution F (u 0) (v 0) G τ⟫ + ⟪φ.toLp 2, G τ⟫ :=
    (continuous_const.inner (continuous_waveDuhamelSolution _ _ hG)).add
      (continuous_const.inner hG)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_deriv_inner_toLp_waveDuhamelSolution φ (u 0) (v 0) hG τ)
    (hk.intervalIntegrable 0 t)
  rw [hA₀] at hftc
  have hint : ∫ r in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) =
      ∫ r in (0 : ℝ)..t,
        (⟪(Δ φ).toLp 2, waveDuhamelSolution F (u 0) (v 0) G r⟫ + ⟪φ.toLp 2, G r⟫) :=
    intervalIntegral.integral_congr fun r hr ↦ by simp only [hUu (hI hr)]
  rw [hint, hftc, add_sub_cancel]
  rcases eq_or_ne t 0 with rfl | ht0
  · exact hA₀.symm
  -- `⟪φ, u⟫` and `A` agree on `[0 ⊓ t, 0 ⊔ t]`, where derivatives are unique.
  have hdiff : UniqueDiffWithinAt ℝ (Icc (0 ⊓ t) (0 ⊔ t)) t :=
    uniqueDiffOn_Icc (inf_lt_sup.2 ht0.symm) t ⟨inf_le_right, le_sup_right⟩
  have hinner : HasDerivWithinAt (fun τ ↦ ⟪φ.toLp 2, u τ⟫) ⟪φ.toLp 2, v t⟫ s t := by
    simpa using (hasDerivWithinAt_const t s (φ.toLp 2)).inner ℂ (hu t ht)
  exact hdiff.eq_deriv _ (hinner.mono hI) (hA.differentiableAt.hasDerivAt.hasDerivWithinAt.congr
    (fun τ hτ ↦ by rw [hUu (hI hτ)]) (by rw [hUu ht]))

/-- *The velocity form of the weak wave equation characterizes Duhamel's formula.* Let {lean}`G` be
continuous, let {lean}`s` be an order-connected set of times containing $`0`, and let {lean}`u` have
derivative {lean}`v` within {lean}`s` at every time of {lean}`s`. Then {lean}`u` agrees on {lean}`s`
with Duhamel's formula
$`u(t) = \cos(tD) u(0) + D^{-1} \sin(tD) v(0) + \int_0^t D^{-1} \sin((t - r)D) G(r) \, dr` if and
only if the velocity solves $`\partial_t v = \Delta u + G` against Schwartz functions: for every
Schwartz function $`\varphi` and every $`t \in s`,

$`\langle \varphi, v(t) \rangle = \langle \varphi, v(0) \rangle + \int_0^t (\langle \Delta\varphi, u(r) \rangle + \langle \varphi, G(r) \rangle) \, dr`.

This once integrated form is the one in which energy-class solutions of nonlinear wave equations
are defined; it is equivalent to the twice integrated form of
{name}`TauCeti.eqOn_waveDuhamelSolution_iff`. -/
theorem eqOn_waveDuhamelSolution_iff_inner_toLp_eq {G : ℝ → Lp F 2 (volume : Measure E)}
    (hG : Continuous G) {s : Set ℝ} [s.OrdConnected] (h0 : 0 ∈ s)
    {u v : ℝ → Lp F 2 (volume : Measure E)} (hu : ∀ t ∈ s, HasDerivWithinAt u (v t) s t) :
    EqOn u (waveDuhamelSolution F (u 0) (v 0) G) s ↔
      ∀ φ : 𝓢(E, F), ∀ t ∈ s, ⟪φ.toLp 2, v t⟫ = ⟪φ.toLp 2, v 0⟫ +
        ∫ r in (0 : ℝ)..t, (⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) := by
  have huc : ContinuousOn u s := fun t ht ↦ (hu t ht).continuousWithinAt
  refine ⟨fun heq φ _ ht ↦ inner_toLp_eq_add_integral_of_eqOn_waveDuhamelSolution hG h0 hu heq φ ht,
    fun h ↦ (eqOn_waveDuhamelSolution_iff hG h0 huc).2 fun φ t ht ↦ ?_⟩
  -- Integrating the velocity form once more is Taylor's formula of order one on `[0, t]`.
  have hI : uIcc 0 t ⊆ s := Set.OrdConnected.uIcc_subset ‹_› h0 ht
  have hk : ContinuousOn (fun r ↦ ⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) (uIcc 0 t) :=
    ((continuousOn_const.inner huc).add (continuous_const.inner hG).continuousOn).mono hI
  have hTaylor := intervalIntegral.eq_add_sub_smul_add_integral_sub_smul_of_hasDerivWithinAt
    (a := fun τ ↦ ⟪φ.toLp 2, u τ⟫) (b := fun τ ↦ ⟪φ.toLp 2, v τ⟫) (fun τ hτ ↦ ?_)
    (fun τ hτ ↦ ?_) hk
  · simpa using hTaylor
  · simpa using ((hasDerivWithinAt_const τ s (φ.toLp 2)).inner ℂ (hu τ (hI hτ))).mono hI
  · have hEq : ∀ σ ∈ uIcc 0 t, ⟪φ.toLp 2, v σ⟫ = ⟪φ.toLp 2, v 0⟫ +
        ∫ r in (0 : ℝ)..σ, (⟪(Δ φ).toLp 2, u r⟫ + ⟪φ.toLp 2, G r⟫) := fun σ hσ ↦ h φ σ (hI hσ)
    have hInt := (intervalIntegral.hasDerivWithinAt_integral hk left_mem_uIcc hτ).const_add
      ⟪φ.toLp 2, v 0⟫
    exact hInt.congr hEq (h φ τ (hI hτ))

end TauCeti
