/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Cycle.Winding
import TauCeti.Analysis.Contour.Dixon.H1Diff
import TauCeti.Analysis.Contour.Dixon.H2.Bound
import TauCeti.Analysis.Contour.Dixon.H2.Diff
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import scripts.DocRoles

set_option doc.verso true

/-!
# The homology Cauchy theorem for contour cycles

This file extends the homology form of Cauchy's theorem from one parametrized closed curve to a
finite formal integer cycle. If a cycle $`C` lies in an open set $`U`, is null-homologous there, and
$`f` is holomorphic on $`U`, then the cycle integral of $`f` over $`C`
({name}`TauCeti.Contour.Cycle.integral`) is zero. Here $`f` may take values in any complex
normed space, as needed for Banach-valued contour integrals such as resolvent integrals.

The point is that null-homology belongs to the whole cycle: cancellation between different
generators may make $`C` null-homologous even when no individual generator is. Thus the result does
not follow by applying the single-curve theorem termwise. Instead, Dixon's two auxiliary integrals
are summed over the finite support of $`C`. Their jump across the boundary of $`U` is the winding
number of the whole cycle, so cycle-level null-homology makes the sum entire; decay at infinity and
Liouville then make it zero. For a complete space $`E`, the vector-valued case follows from the
scalar one: every continuous linear functional commutes with the cycle integral
({name}`TauCeti.Contour.Cycle.integral_comp_comm`), and these functionals separate the points of
$`E` by the Hahn–Banach theorem. For an incomplete $`E`, every Bochner integral valued in $`E` is
zero, and hence so is the cycle integral.

## Main results

* {forward}`TauCeti.Contour.Cycle.homologyCauchyTheorem` — Cauchy's theorem for a null-homologous
  cycle.
* {forward}`TauCeti.Contour.Cycle.integral_eq_of_windingNumber_eq` — cycles with the same winding
  numbers about the singular set have the same integral.
* {forward}`TauCeti.Contour.Cycle.differentiableOn_integral_div_sub` and
  {forward}`TauCeti.Contour.Cycle.tendsto_integral_div_sub_cocompact`: for every $`f`, the Cauchy
  integral $`w \mapsto \oint_C f(z)/(z - w)\, dz` is holomorphic off the trace of $`C` and tends to
  $`0` at infinity. These are the two properties of Dixon's second auxiliary function that the proof
  uses.

## References

* J. D. Dixon, _A brief proof of Cauchy's integral theorem_, Proc. Amer. Math. Soc. 29 (1971).
* N. Hungerbühler and M. Wasem, *Non-integer valued winding numbers and a generalized Residue
  Theorem*, arXiv:1808.00997 (2018), Section 2.

## Provenance

No formal implementation is vendored. The proof extends the repository's single-curve Dixon
development to the cycle type by finite additivity.
-/

public section

noncomputable section

open Complex MeasureTheory Set Filter

open scoped Interval Real Topology

namespace TauCeti.Contour.Cycle

/-- An open set containing the trace of a nonzero cycle contains a point outside that trace. -/
private theorem exists_mem_not_mem_trace {C : Cycle} {U : Set ℂ} (hU : IsOpen U)
    (hCU : IsIn C U) (hC : C ≠ 0) : ∃ w ∈ U, w ∉ trace C := by
  have hsupp : (FreeAddCommGroup.support C).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, FreeAddCommGroup.support_eq_empty] at h
    exact hC h
  obtain ⟨γ, hγ⟩ := hsupp
  have htrace_ne : (trace C).Nonempty :=
    ⟨γ γ.a, mem_trace_iff.mpr ⟨γ, hγ, γ.a, left_mem_uIcc, rfl⟩⟩
  have htrace_compact : IsCompact (trace C) := isCompact_trace C
  by_contra h
  push Not at h
  have hCU' := isIn_iff.mp hCU
  have heq : trace C = U := hCU'.antisymm h
  have hcompactU : IsCompact U := heq ▸ htrace_compact
  have huniv : U = Set.univ :=
    IsClopen.eq_univ ⟨hcompactU.isClosed, hU⟩ ⟨htrace_ne.some, hCU' htrace_ne.some_mem⟩
  exact noncompact_univ ℂ (huniv ▸ hcompactU)

/-- Dixon's first auxiliary function, additively extended over the support of a cycle. -/
private def cycleDixonH1 (f : ℂ → ℂ) (C : Cycle) (w : ℂ) : ℂ :=
  ∑ γ ∈ FreeAddCommGroup.support C,
    (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.dixonH1 f γ γ.a γ.b w

/-- Dixon's second auxiliary function, additively extended over the support of a cycle. -/
private def cycleDixonH2 (f : ℂ → ℂ) (C : Cycle) (w : ℂ) : ℂ :=
  ∑ γ ∈ FreeAddCommGroup.support C,
    (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.dixonH2 f γ γ.a γ.b w

/-- Dixon's glued function for a cycle: the finite sum of $`h_1` terms on {lean}`U` and of $`h_2`
terms off {lean}`U`. -/
private def cycleDixonFunction (f : ℂ → ℂ) (U : Set ℂ) (C : Cycle) (w : ℂ) : ℂ :=
  by
    classical
    exact if w ∈ U then cycleDixonH1 f C w else cycleDixonH2 f C w

/-- The cycle $`h_1`/$`h_2` identity. Away from the trace, their difference is the winding number
of the whole cycle, not a separate hypothesis on each generator. -/
private theorem cycleDixonH1_eq_cycleDixonH2_sub {f : ℂ → ℂ} {C : Cycle} {U : Set ℂ}
    (hf : ContinuousOn f U) (hCU : IsIn C U) {w : ℂ} (hw : w ∉ trace C) :
    cycleDixonH1 f C w = cycleDixonH2 f C w -
      2 * (Real.pi : ℂ) * Complex.I * windingNumber w C * f w := by
  rw [cycleDixonH1, cycleDixonH2, windingNumber_eq_sum_support]
  have hterm : ∀ γ ∈ FreeAddCommGroup.support C,
      TauCeti.Contour.dixonH1 f γ γ.a γ.b w =
        TauCeti.Contour.dixonH2 f γ γ.a γ.b w -
          2 * (Real.pi : ℂ) * Complex.I *
            TauCeti.Contour.windingNumber γ γ.a γ.b w * f w := by
    intro γ hγ
    have hoff := avoids_of_mem_support hw hγ
    have hγU := hCU.mapsTo_of_mem_support hγ
    exact TauCeti.Contour.dixonH1_eq_dixonH2_sub_windingNumber_mul_f γ.continuousOn hoff
      (TauCeti.Contour.cauchy_integrand_intervalIntegrable hf γ.continuousOn hγU
        γ.intervalIntegrable_deriv hoff)
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv γ.continuousOn hoff
        γ.intervalIntegrable_deriv)
  calc
    ∑ γ ∈ FreeAddCommGroup.support C,
        (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.dixonH1 f γ γ.a γ.b w =
      ∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℂ) *
        (TauCeti.Contour.dixonH2 f γ γ.a γ.b w - 2 * (Real.pi : ℂ) * Complex.I *
          TauCeti.Contour.windingNumber γ γ.a γ.b w * f w) :=
      Finset.sum_congr rfl fun γ hγ ↦ by rw [hterm γ hγ]
    _ = (∑ γ ∈ FreeAddCommGroup.support C,
          (FreeAddCommGroup.coeff γ C : ℂ) * TauCeti.Contour.dixonH2 f γ γ.a γ.b w) -
        2 * (Real.pi : ℂ) * Complex.I *
          (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℂ) *
            TauCeti.Contour.windingNumber γ γ.a γ.b w) * f w := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The cycle Dixon function agrees with $`h_2` at an off-trace point where the cycle winding
number vanishes. -/
private theorem cycleDixonFunction_eq_cycleDixonH2 {f : ℂ → ℂ} {C : Cycle} {U : Set ℂ}
    (hf : ContinuousOn f U) (hCU : IsIn C U) {w : ℂ} (hw : w ∉ trace C)
    (hwind : windingNumber w C = 0) :
    cycleDixonFunction f U C w = cycleDixonH2 f C w := by
  by_cases hwU : w ∈ U
  · rw [cycleDixonFunction, ite_eq_left hwU, cycleDixonH1_eq_cycleDixonH2_sub hf hCU hw,
      hwind]
    ring
  · rw [cycleDixonFunction, ite_eq_right hwU]

/-- The cycle $`h_2` function is holomorphic off the trace of the cycle, termwise over the finite
support. -/
private theorem differentiableAt_cycleDixonH2 (f : ℂ → ℂ) {C : Cycle} {w : ℂ}
    (hw : w ∉ trace C) : DifferentiableAt ℂ (cycleDixonH2 f C) w := by
  unfold cycleDixonH2
  exact DifferentiableAt.fun_sum fun γ hγ ↦
    (TauCeti.Contour.hasDerivAt_dixonH2 (f := f) γ.continuousOn
      (avoids_of_mem_support hw hγ)).differentiableAt.const_mul (FreeAddCommGroup.coeff γ C : ℂ)

/-- The cycle Dixon function is entire. Null-homology makes the finite sum of the boundary jumps
vanish, even though the individual generator jumps need not vanish. -/
private theorem differentiable_cycleDixonFunction {f : ℂ → ℂ} {C : Cycle} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hCU : IsIn C U)
    (hnull : IsNullHomologous C U) : Differentiable ℂ (cycleDixonFunction f U C) := by
  have hH1 : DifferentiableOn ℂ (cycleDixonH1 f C) U := by
    unfold cycleDixonH1
    exact DifferentiableOn.fun_sum fun γ hγ ↦
      (TauCeti.Contour.differentiableOn_dixonH1 hU hf γ.continuousOn
        (hCU.mapsTo_of_mem_support hγ) γ.intervalIntegrable_deriv).const_mul
          (FreeAddCommGroup.coeff γ C : ℂ)
  intro w
  by_cases hwU : w ∈ U
  · refine (hH1.differentiableAt (hU.mem_nhds hwU)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hwU] with w' hw'U
    rw [cycleDixonFunction, ite_eq_left hw'U]
  · have hwtrace : w ∉ trace C := fun hw ↦ hwU (isIn_iff.mp hCU hw)
    have hH2 := differentiableAt_cycleDixonH2 f hwtrace
    obtain ⟨ε, hε, hball⟩ :=
      Metric.isOpen_iff.mp (isCompact_trace C).isClosed.isOpen_compl w hwtrace
    refine hH2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds w hε] with w' hw'
    have hw'trace : w' ∉ trace C := hball hw'
    have hw'comp : w' ∈ connectedComponentIn (trace C)ᶜ w :=
      (convex_ball w ε).isPreconnected.subset_connectedComponentIn
        (Metric.mem_ball_self hε) hball hw'
    have hw'wind : windingNumber w' C = 0 := by
      rw [windingNumber_eq_of_mem_connectedComponentIn hw'comp]
      exact isNullHomologous_iff.mp hnull w hwU
    exact cycleDixonFunction_eq_cycleDixonH2 hf.continuousOn hCU hw'trace hw'wind

/-- The cycle $`h_2` function tends to zero at infinity, termwise over the finite support. -/
private theorem cycleDixonH2_tendsto_zero (f : ℂ → ℂ) (C : Cycle) :
    Tendsto (cycleDixonH2 f C) (cocompact ℂ) (nhds 0) := by
  unfold cycleDixonH2
  simpa using tendsto_finsetSum (FreeAddCommGroup.support C) fun γ _ ↦
    tendsto_const_nhds.mul (TauCeti.Contour.dixonH2_tendsto_zero_of_continuousOn (f := f)
      γ.continuousOn)

/-- The cycle Dixon function vanishes by Liouville's theorem. -/
private theorem cycleDixonFunction_eq_zero {f : ℂ → ℂ} {C : Cycle} {U : Set ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hCU : IsIn C U)
    (hnull : IsNullHomologous C U) (w : ℂ) : cycleDixonFunction f U C w = 0 := by
  have hfar : ∀ᶠ w in cocompact ℂ, cycleDixonFunction f U C w = cycleDixonH2 f C w := by
    filter_upwards [windingNumber_eventually_zero_cocompact C] with w hw
    exact cycleDixonFunction_eq_cycleDixonH2 hf.continuousOn hCU hw.1 hw.2
  exact Differentiable.apply_eq_of_tendsto_cocompact
    (differentiable_cycleDixonFunction hU hf hCU hnull) w
    ((cycleDixonH2_tendsto_zero f C).congr' (Filter.EventuallyEq.symm hfar))

/-- Dixon's $`h_2` for a cycle is the Cauchy integral $`\oint_C f(z)/(z - w)\, dz`. -/
private theorem cycleDixonH2_eq_integral (f : ℂ → ℂ) (C : Cycle) (w : ℂ) :
    cycleDixonH2 f C w = integral (fun z ↦ f z / (z - w)) C := by
  rw [cycleDixonH2, integral_eq_sum_support]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, TauCeti.Contour.dixonH2_def]
  exact congrArg _ (intervalIntegral.integral_congr fun t _ ↦ by rw [smul_eq_mul, mul_comm])

/-- Dixon's $`h_2` for the twist $`(z - w) \cdot f(z)` is the cycle integral of {lean}`f`, provided
{lean}`w` is outside the trace. -/
private theorem cycleDixonH2_twist_eq_integral {f : ℂ → ℂ} {C : Cycle} {w : ℂ}
    (hw : w ∉ trace C) :
    cycleDixonH2 (fun z ↦ (z - w) * f z) C w = integral f C :=
  (cycleDixonH2_eq_integral _ C w).trans (integral_congr fun _ hz ↦
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr fun h ↦ hw (h ▸ hz)))

/-- *The Cauchy integral over a cycle is holomorphic off its trace.* For every
$`f : \mathbb{C} \to \mathbb{C}`, the function $`w \mapsto \oint_C f(z)/(z - w)\, dz` is complex
differentiable on the complement of the trace of {lean}`C`. -/
theorem differentiableOn_integral_div_sub (f : ℂ → ℂ) (C : Cycle) :
    DifferentiableOn ℂ (fun w ↦ integral (fun z ↦ f z / (z - w)) C) (trace C)ᶜ := fun _ hw ↦
  ((differentiableAt_cycleDixonH2 f hw).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (cycleDixonH2_eq_integral f C w).symm)).differentiableWithinAt

/-- *The Cauchy integral over a cycle vanishes at infinity.* For every
$`f : \mathbb{C} \to \mathbb{C}`, the function $`w \mapsto \oint_C f(z)/(z - w)\, dz` tends to $`0`
along {lean}`cocompact ℂ`. -/
theorem tendsto_integral_div_sub_cocompact (f : ℂ → ℂ) (C : Cycle) :
    Tendsto (fun w ↦ integral (fun z ↦ f z / (z - w)) C) (cocompact ℂ) (𝓝 0) :=
  (cycleDixonH2_tendsto_zero f C).congr fun w ↦ cycleDixonH2_eq_integral f C w

/-- The scalar case of {forward}`homologyCauchyTheorem`, by Dixon's argument. -/
private theorem homologyCauchyTheorem_complex {f : ℂ → ℂ} {C : Cycle} {U : Set ℂ} (hU : IsOpen U)
    (hCU : IsIn C U) (hf : DifferentiableOn ℂ f U) (hnull : IsNullHomologous C U) :
    integral f C = 0 := by
  by_cases hC : C = 0
  · subst C
    simp
  · obtain ⟨w, hwU, hwtrace⟩ := exists_mem_not_mem_trace hU hCU hC
    have htwist : DifferentiableOn ℂ (fun z ↦ (z - w) * f z) U :=
      (differentiableOn_id.sub (differentiableOn_const w)).mul hf
    have hzero := cycleDixonFunction_eq_zero hU
      htwist hCU hnull w
    rw [cycleDixonFunction, ite_eq_left hwU,
      cycleDixonH1_eq_cycleDixonH2_sub
        htwist.continuousOn hCU hwtrace,
      cycleDixonH2_twist_eq_integral hwtrace] at hzero
    simpa using hzero

/-- *The homology Cauchy theorem for contour cycles.* Let {lean}`C` be a finite formal integer
combination of closed absolutely continuous curves whose trace lies in an open set {lean}`U`. If
{lean}`C` is null-homologous in {lean}`U` and {lean}`f` is holomorphic on {lean}`U`, with values in
any complex normed space, then the contour integral of {lean}`f` over the whole cycle vanishes.

The null-homology assumption is imposed only on {lean}`C`, not on each supported curve, so the
theorem includes cancellations between different generators. -/
theorem homologyCauchyTheorem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℂ → E}
    {C : Cycle} {U : Set ℂ} (hU : IsOpen U) (hCU : IsIn C U) (hf : DifferentiableOn ℂ f U)
    (hnull : IsNullHomologous C U) : integral f C = 0 := by
  by_cases hE : CompleteSpace E
  · -- Continuous linear functionals separate points, and each one reduces to the scalar case.
    refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun ℓ ↦ ?_
    rw [← integral_comp_comm fun _ ↦
      intervalIntegrable_of_mem_support (hf.continuousOn.mono (isIn_iff.mp hCU))]
    exact homologyCauchyTheorem_complex hU hCU (ℓ.differentiable.comp_differentiableOn hf) hnull
  · -- Without completeness every Bochner integral valued in `E` vanishes.
    exact integral_of_not_completeSpace hE f C

/-- Two cycles null-homologous in {lean}`U` with the same winding number about every point of
{lean}`K` differ by a cycle null-homologous in {lean}`U \ K`. -/
theorem isNullHomologous_sub_of_windingNumber_eq {U K : Set ℂ} {C D : Cycle}
    (hCU : IsNullHomologous C U) (hDU : IsNullHomologous D U)
    (hCD : ∀ z ∈ K, windingNumber z C = windingNumber z D) : IsNullHomologous (C - D) (U \ K) :=
  isNullHomologous_iff.mpr fun z hz ↦ by
    rw [map_sub, sub_eq_zero]
    by_cases hzU : z ∈ U
    · exact hCD z (by simpa [hzU] using hz)
    · rw [isNullHomologous_iff.mp hCU z hzU, isNullHomologous_iff.mp hDU z hzU]

/-- *Homologous cycles have equal integrals.* Let {lean}`f` be holomorphic on {lean}`U \ K`, with
{lean}`U` open and {lean}`K` closed, and let {lean}`C` and {lean}`D` be cycles in {lean}`U \ K` that
are null-homologous in {lean}`U`. If {lean}`C` and {lean}`D` have the same winding number about
every point of {lean}`K`, then {lean}`f` has the same integral over {lean}`C` and over {lean}`D`. -/
theorem integral_eq_of_windingNumber_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {U K : Set ℂ} (hU : IsOpen U) (hK : IsClosed K)
    (hf : DifferentiableOn ℂ f (U \ K)) {C D : Cycle} (hC : IsIn C (U \ K))
    (hD : IsIn D (U \ K)) (hCU : IsNullHomologous C U) (hDU : IsNullHomologous D U)
    (hCD : ∀ z ∈ K, windingNumber z C = windingNumber z D) :
    integral f C = integral f D := by
  rw [← sub_eq_zero, ← map_sub]
  exact homologyCauchyTheorem (hU.sdiff hK) (hC.sub hD) hf
    (isNullHomologous_sub_of_windingNumber_eq hCU hDU hCD)

end TauCeti.Contour.Cycle

end
