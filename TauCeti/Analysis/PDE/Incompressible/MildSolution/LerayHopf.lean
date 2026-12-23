/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.Incompressible.WeakSolution
public import TauCeti.Analysis.Sobolev.GraphStep.SobolevEmbedding
import TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato
import TauCeti.Analysis.PDE.Incompressible.MildSolution.LinearStokes
import TauCeti.Analysis.PDE.Incompressible.MildSolution.ProdiSerrin
import TauCeti.Analysis.PDE.Incompressible.WeakStrongUniqueness
import scripts.DocRoles

set_option doc.verso true

/-!
# Fujita–Kato solutions are Leray–Hopf solutions

Let $`E` be a real inner product space of dimension three with Lebesgue measure, let $`\nu > 0` and
$`T > 0`, and let $`u_0 \in L^2_{\sigma}(E)`. A _Fujita–Kato solution_ is a path $`u` in
$`L^4(0, T; H^1)` whose image under the Sobolev embedding $`H^1 \subset L^6` is a mild solution of
the Navier–Stokes equations at almost every time,

$`u(t) = e^{\nu t\Delta} u_0 - \int_0^t e^{\nu(t-s)\Delta} \mathbb{P} \operatorname{div} (u \otimes u)(s) \, ds`,

as constructed in {module}`TauCeti.Analysis.PDE.Incompressible.MildSolution.FujitaKato`. This file
proves that such a solution agrees at almost every time with a Leray–Hopf solution $`v`
({name}`TauCeti.IsLerayHopfSolution`) with no force and initial value $`u_0`, with values in
$`H^1_{\sigma}`. This $`v` agrees almost everywhere with a path $`w` continuous in time with values
in $`L^2_{\sigma}(E)` that starts at $`u_0`, and it satisfies the energy equality
$`\|w(t)\|^2 + 2\nu \int_0^t \|\nabla v\|^2 = \|u_0\|^2` at every time of $`[0, T]`. Every
Leray–Hopf solution with the same viscosity, no force and the same initial value $`u_0` agrees with
$`u` at almost every time. The datum $`u_0` lies in $`L^2`, so the energy class needs no extra
hypothesis.

## Main results

* {forward}`TauCeti.SolenoidalW1p.ae_coeFn_toLpL_ae_eq_sobolevEmbeddingTopL`: a path in
  $`H^1_{\sigma}` agreeing with $`u` has the same fields as the image of $`u` in $`L^6`, which lies
  in the Prodi–Serrin class $`L^4(0, T; L^6)`
  ({name}`TauCeti.WeakDerivStep.memLp_four_sobolevEmbeddingTopL`).
* {forward}`TauCeti.IsNavierStokesMildSolutionAE.exists_isNavierStokesWeakSolution`: a Fujita–Kato
  solution agrees with a weak solution.
* {forward}`TauCeti.IsNavierStokesMildSolutionAE.exists_isLerayHopfSolution`: it agrees with a
  Leray–Hopf solution $`v`, which agrees with a path $`w` continuous in time with values in
  $`L^2_{\sigma}(E)` and satisfies the energy equality.
* {forward}`TauCeti.IsNavierStokesMildSolutionAE.ae_eq_of_isLerayHopfSolution`: every Leray–Hopf
  solution with the same viscosity, no force and the same initial value agrees with it at almost
  every time.

## The argument

Ladyzhenskaya's inequality puts $`u` in $`L^4(0, T; L^4)`, so the matrix force $`F = -(u \otimes u)`
lies in $`L^2(0, T; L^2)`, and the linear Stokes system
$`\partial_t v - \nu\Delta v + \nabla p = \operatorname{div} F`, $`v(0) = u_0`, has a weak solution
$`v` continuous in time with values in $`L^2_{\sigma}(E)`
({name}`TauCeti.exists_isLinearStokesSolution`). Duhamel's formula for $`v`
({name}`TauCeti.IsLinearStokesSolution.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL`) is
the integral equation of $`u`, with its Duhamel integral taken in $`L^2` instead of $`L^6`. The two
integrals converge at almost every time and have the same integrand up to null sets
({name}`TauCeti.integral_oseenConvolutionL_ae_eq`), so $`v = u` at almost every time. Since
$`B(u, u) = \operatorname{div}(u \otimes u)`, $`v` is then a weak solution of the Navier–Stokes
equations ({name}`TauCeti.IsLinearStokesSolution.isNavierStokesWeakSolution`). It lies in the
Prodi–Serrin class $`L^4(0, T; L^6)`, so it is a Leray–Hopf solution with the energy equality
({name}`TauCeti.IsNavierStokesWeakSolution.isLerayHopfSolution_of_memLp`), and weak–strong
uniqueness ({name}`TauCeti.IsLerayHopfSolution.ae_eq_of_memLp`) identifies with it every Leray–Hopf
solution with the same viscosity, no force and the same initial value.

## References

* H. Fujita, T. Kato, _On the Navier–Stokes initial value problem I_, Arch. Rational Mech. Anal. 16
  (1964), 269–315.
* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of Sur le mouvement d'un liquide visqueux emplissant l'espace*, arXiv:1708.09787,
  Corollary 3.3 and Theorem 3.4 (the energy equality for strong solutions).
* T. Tao, _254A, Notes 2: Weak solutions of the Navier–Stokes equations_, 2018, Proposition 20
  (agreement of mild solutions with weak solutions obeying the energy inequality).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Module Set TopologicalSpace ContinuousLinearMap SolenoidalW1p
open scoped ENNReal NNReal InnerProductSpace
open WeakDerivStep (sobolevEmbeddingTopL coeFn_sobolevEmbeddingTopL
  memLp_four_sobolevEmbeddingTopL)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderTriple r r p] {ν T : ℝ}

/-! ### The Duhamel integrals -/

variable {u₀ : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
  {u : ℝ → WeakDerivStep volume ⊤ 2
    (ContinuousLinearMap.id ℝ (Lp E 2 ((volume : Measure E).restrict (⊤ : Opens E))))}

/-- *The linear Stokes solution with the force $`-(u \otimes u)` is the mild solution.* Let
{lean}`u` be a path in $`H^1`, represented in $`L^4` by $`V \in L^4(0, T; L^4)` and in $`L^r` by
$`W \in L^4(0, T; L^r)`, in a Prodi–Serrin class $`2/4 + d/r = 1`. If {lean}`W` is a mild solution
with datum {lean}`u₀`, then a weak solution {lean}`v` of the linear Stokes system with the force
$`-(V \otimes V)` and initial value {lean}`u₀` agrees with {lean}`u` at almost every time: Duhamel's
formula for {lean}`v` in $`L^2` is the integral equation of {lean}`W`. -/
private theorem ae_subtypeₗᵢ_eq {ν : ℝ≥0} (hν : ν ≠ 0) {V : ℝ → Lp E 4 (volume : Measure E)}
    {W : ℝ → Lp E r (volume : Measure E)} (hV : MemLp V 4 (volume.restrict (Ioo 0 T)))
    (hW : MemLp W ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo 0 T)))
    (hqr : 2 / ((4 : ℝ≥0) : ℝ) + finrank ℝ E / r.toReal = 1)
    (hVu : ∀ t, ⇑(V t) =ᵐ[volume] ⇑(WeakDerivStep.prev _ (u t)))
    (hWu : ∀ t, ⇑(W t) =ᵐ[volume] ⇑(WeakDerivStep.prev _ (u t)))
    (hW' : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) W)
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hL : IsLinearStokesSolution ν 0 (fun t ↦ -tensorLpL 2 (V t) (V t)) 0 T v)
    (hw : ContinuousOn w (Icc 0 T))
    (hvw : (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w) (hw₀ : w 0 = u₀) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t := by
  have hν' : 0 < (ν : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hν)
  have hF : MemLp (fun t ↦ -tensorLpL 2 (V t) (V t)) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hV hV
  filter_upwards [(isNavierStokesMildSolutionAE_iff _).1 hW', hvw,
    ae_restrict_mem measurableSet_Ioo,
    ae_intervalIntegrable_oseenConvolutionL_tensorLpL_four hν' le_rfl ENNReal.ofNat_ne_top
      (e := 1 / 4) (by norm_num) (by rw [ENNReal.toReal_ofNat]; ring) hV hV,
    ae_intervalIntegrable_oseenConvolutionL (p := p) (by norm_num) hqr hν' hW hW]
    with t hWt hwt ht h₂ hr
  -- Duhamel's formula for the linear Stokes solution, with its Oseen integral in `L²`.
  have key := hL.coe_eq_stokesSemigroup_add_setIntegral_oseenConvolutionL hν integrableOn_zero hF
    hw hvw (Ioo_subset_Icc_self ht) (by simpa only [map_neg, Pi.neg_def] using h₂.1.neg)
  simp only [Pi.zero_apply, map_zero, integral_zero, add_zero, sub_zero, hw₀, map_neg,
    integral_neg, ← sub_eq_add_neg, coe_realOperator_stokesSemigroup_apply] at key
  -- The Oseen integrals in `L²` and in `Lʳ` agree, since their integrands do.
  have hD : ⇑(∫ s in Ioc 0 t, oseenConvolutionL le_rfl ((ν : ℝ) * (t - s))
      (tensorLpL 2 (V s) (V s))) =ᵐ[volume]
        ⇑(oseenDuhamel (ENNReal.HolderTriple.le r r p) ν W W t) := by
    rw [oseenDuhamel_def, ← intervalIntegral.integral_of_le ht.1.le]
    refine integral_oseenConvolutionL_ae_eq le_rfl _ ht.1.le (fun s ↦ ?_) h₂ hr
    filter_upwards [coeFn_tensorLpL (p := 2) (V s) (V s), coeFn_tensorLpL (p := p) (W s) (W s),
      hVu s, hWu s] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
  refine WeakDerivStep.ext (Lp.ext (ae_restrict_of_ae ?_))
  have hv : ⇑(WeakDerivStep.prev _ (subtypeₗᵢ E 2 volume (v t))) =
      ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
  rw [hv, hwt, key]
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hD, hWt, hWu t] with x h₂ h₃ h₄
  rw [Pi.sub_apply, h₂, ← h₄, h₃, Pi.sub_apply]

/-- A path in $`H^1_{\sigma}` that agrees with {lean}`u` at almost every time has, at almost every
time, the same field as the image of {lean}`u` under the Sobolev embedding. -/
theorem SolenoidalW1p.ae_coeFn_toLpL_ae_eq_sobolevEmbeddingTopL {hr : r ≠ ∞}
    {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹} {μ : Measure ℝ}
    {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hvu : ∀ᵐ t ∂μ, subtypeₗᵢ E 2 volume (v t) = u t) :
    ∀ᵐ t ∂μ, ⇑(toLpL E 2 volume (v t) : Lp E 2 (volume : Measure E)) =ᵐ[volume]
      sobolevEmbeddingTopL hr hexp (u t) := by
  filter_upwards [hvu] with t ht
  rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply, ht]
  exact (coeFn_sobolevEmbeddingTopL hr hexp (u t)).symm

namespace IsNavierStokesMildSolutionAE

variable {hr : r ≠ ∞} {hexp : r⁻¹ + (finrank ℝ E : ℝ≥0∞)⁻¹ = 2⁻¹}

/-- *Fujita–Kato solutions are weak solutions.* Let {lean}`E` have dimension three, so that $`r = 6`
and $`p = 3`, and let $`\nu > 0` and $`T > 0`. A path $`u \in L^4(0, T; H^1)` whose image in $`L^r`
is a mild solution on $`(0, T)` with initial datum $`u_0 \in L^2_{\sigma}(E)` agrees at almost every
time with a weak solution $`v` of the Navier–Stokes equations on $`(0, T)` with no force and initial
value {lean}`u₀`. -/
theorem exists_isNavierStokesWeakSolution (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsNavierStokesWeakSolution ν 0 u₀ 0 T v := by
  have hd := finrank_mem_Icc_of_finrank_eq_three hE
  have hV : MemLp (fun t ↦ WeakDerivStep.toLpFourL hd (u t)) 4 (volume.restrict (Ioo 0 T)) :=
    (WeakDerivStep.toLpFourL (F := E) hd).comp_memLp' hu'
  have hF : MemLp (fun t ↦ -tensorLpL 2 (WeakDerivStep.toLpFourL hd (u t))
      (WeakDerivStep.toLpFourL hd (u t))) 2 (volume.restrict (Ioo 0 T)) :=
    (-tensorLpL (E := E) 2).memLp_of_bilin 2 hV hV
  obtain ⟨v, w, hL, hw, hvw, hw₀⟩ :=
    exists_isLinearStokesSolution (f := 0) hν hT.le integrableOn_zero hF u₀
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := memLp_four_sobolevEmbeddingTopL hu'
  lift ν to ℝ≥0 using hν.le
  have hvu := ae_subtypeₗᵢ_eq (by exact_mod_cast hν.ne') hV hW
    (two_div_four_add_finrank_div_eq_one hE hr hexp)
    (fun t ↦ WeakDerivStep.coeFn_toLpFourL hd (u t))
    (fun t ↦ coeFn_sobolevEmbeddingTopL hr hexp (u t)) hu hL hw hvw hw₀
  refine ⟨v, hvu, hL.isNavierStokesWeakSolution hd hT ?_ hw hvw hw₀⟩
  filter_upwards [hvu] with t ht
  rw [← ht]
  exact coeFn_toLpL_ae_eq_toLpFourL hd (v t)

/-- *Fujita–Kato solutions are Leray–Hopf solutions with the energy equality.* Let {lean}`E` have
dimension three, so that $`r = 6` and $`p = 3`, and let $`\nu > 0` and $`T > 0`. A path
$`u \in L^4(0, T; H^1)` whose image in $`L^r` is a mild solution on $`(0, T)` with initial datum
$`u_0 \in L^2_{\sigma}(E)` agrees at almost every time with a Leray–Hopf solution $`v` with no force
and initial value {lean}`u₀`. Moreover $`v` agrees almost everywhere on $`(0, T)` with a path $`w`
continuous on $`[0, T]` with values in $`L^2_{\sigma}(E)`, $`w 0 = u_0`, and the energy equality
$`\|w(t)\|^2 + 2\nu \int_0^t \|\nabla v\|^2 = \|u_0\|^2` holds for every $`t \in [0, T]`. -/
theorem exists_isLerayHopfSolution (hE : finrank ℝ E = 3) (hν : 0 < ν) (hT : 0 < T)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E),
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t) ∧
      IsLerayHopfSolution ν 0 u₀ 0 T v ∧
      ∃ w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule, ContinuousOn w (Icc 0 T) ∧
        (fun t ↦ toLpL E 2 volume (v t)) =ᵐ[volume.restrict (Ioo 0 T)] w ∧ w 0 = u₀ ∧
        ∀ t ∈ Icc 0 T, ‖w t‖ ^ 2 + 2 * ν * ∫ s in 0..t, gradientForm volume (v s) (v s) =
          ‖u₀‖ ^ 2 := by
  have hd := finrank_mem_Icc_of_finrank_eq_three hE
  have hr' := finrank_lt_of_finrank_eq_three hE hr hexp
  have hqr := two_div_four_add_finrank_div_eq_one hE hr hexp
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := memLp_four_sobolevEmbeddingTopL hu'
  obtain ⟨v, hvu, hv⟩ := hu.exists_isNavierStokesWeakSolution hE hν hT hu'
  have hvW := ae_coeFn_toLpL_ae_eq_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hvu
  obtain ⟨w, hw, hvw, hw₀⟩ :=
    hv.exists_continuousOn_ae_eq_of_memLp hd integrableOn_zero hr' hqr hW hvW
  refine ⟨v, hvu, hv.isLerayHopfSolution_of_memLp hd integrableOn_zero hr' hqr hW hvW, w, hw, hvw,
    hw₀, fun t ht ↦ ?_⟩
  have h := hv.norm_sq_add_two_mul_integral_eq_of_memLp hd integrableOn_zero hr' hqr hW hvW hw hvw
    (left_mem_Icc.2 hT.le) ht
  simpa only [hw₀, Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, mul_zero,
    add_zero] using h

/-- *Leray–Hopf solutions agree with the Fujita–Kato solution.* Let {lean}`E` have dimension three,
so that $`r = 6` and $`p = 3`, and let $`\nu > 0`. Let $`u \in L^4(0, T; H^1)` be a path whose image
in $`L^r` is a mild solution on $`(0, T)` with initial datum $`u_0 \in L^2_{\sigma}(E)`. Every
Leray–Hopf solution {lean}`v` on $`(0, T)` with no force and initial value {lean}`u₀` agrees with
{lean}`u` at almost every time. -/
theorem ae_eq_of_isLerayHopfSolution (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (hu : IsNavierStokesMildSolutionAE p ENNReal.ofNat_ne_top ν T
      (u₀ : Lp E 2 (volume : Measure E)) (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)))
    (hu' : MemLp u 4 (volume.restrict (Ioo 0 T))) {v : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
    (hv : IsLerayHopfSolution ν 0 u₀ 0 T v) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), subtypeₗᵢ E 2 volume (v t) = u t := by
  rcases le_or_gt T 0 with hT | hT
  · simp [Ioo_eq_empty_of_le hT]
  have hd := finrank_mem_Icc_of_finrank_eq_three hE
  have hr' := finrank_lt_of_finrank_eq_three hE hr hexp
  have hW : MemLp (fun t ↦ sobolevEmbeddingTopL hr hexp (u t)) ((4 : ℝ≥0) : ℝ≥0∞)
      (volume.restrict (Ioo 0 T)) := memLp_four_sobolevEmbeddingTopL hu'
  obtain ⟨z, hzu, hz⟩ := hu.exists_isNavierStokesWeakSolution hE hν hT hu'
  filter_upwards [hv.ae_eq_of_memLp hd hν hz integrableOn_zero hr'
    (two_div_four_add_finrank_div_eq_one hE hr hexp) hW
    (ae_coeFn_toLpL_ae_eq_sobolevEmbeddingTopL (hr := hr) (hexp := hexp) hzu), hzu] with t h₁ h₂
  rw [h₁, h₂]

end IsNavierStokesMildSolutionAE

end TauCeti
