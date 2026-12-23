/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Propagator.Holomorphic.Basic
public import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.ODE.Propagator.ParameterContinuity
import scripts.DocRoles

set_option doc.verso true

/-!
# Analytic dependence of the propagator on several complex parameters

Let $`V` be a finite-dimensional complex normed space, $`U \subseteq V` open, and
$`P : V \to \mathbb{R} \to \mathcal{L}_{\mathbb{C}}(E)` a family of continuous complex-linear
coefficients satisfying the hypotheses of
{name}`TauCeti.differentiableOn_propagator` with $`V` in place of $`\mathbb{C}`: integrable on
$`[a, b]`, holomorphic in the parameter for almost every time, and dominated on compact sets of
parameters by an integrable function. Then the propagator $`z \mapsto N_{P z}(t, s)` is jointly
analytic on $`U` ({forward}`TauCeti.analyticOnNhd_propagator`).

This is how solutions of linear differential equations with several complex parameters, for
instance the basic solutions of Mathieu's equation $`w'' + (a - 2q \cos 2z) w = 0` as functions of
$`(z, a, q)`, are shown to be jointly analytic.

The propagator is continuous on $`U` by {name}`TauCeti.continuousOn_propagator_parameter`, and along
each complex line in $`V` it is holomorphic by the one-parameter theorem
{name}`TauCeti.differentiableOn_propagator`, so Osgood's lemma
({name}`ContinuousOn.analyticAt_of_lineDifferentiableAt`) makes it analytic.

## References

* R. C. Gunning, H. Rossi, _Analytic Functions of Several Complex Variables_, Prentice-Hall,
  1965, Chapter I, §A (Osgood's lemma).
-/

public section

open MeasureTheory Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {P : V → ℝ → E →L[ℂ] E} {U : Set V} {a b s t : ℝ}

/-- *Analytic dependence of the propagator on several parameters.* Let {lean}`U` be an open subset
of a finite-dimensional complex normed space {lean}`V`, and {lean}`P : V → ℝ → E →L[ℂ] E` such that
$`P(z)` is integrable on $`[a, b]` for $`z \in U`, $`z \mapsto P z r` is holomorphic on {lean}`U`
for almost every $`r \in [a, b]`, and for every compact $`K \subseteq U` there is an integrable $`m`
on $`[a, b]` with $`\|P z r\| \le m r` for all $`z \in K` and almost every $`r \in [a, b]`. Then for
$`s, t \in [a, b]` the propagator $`z \mapsto N_{P z}(t, s)` is analytic on {lean}`U`. -/
theorem analyticOnNhd_propagator (hU : IsOpen U)
    (hP : ∀ z ∈ U, IntegrableOn (P z) (Icc a b))
    (hPd : ∀ᵐ r, r ∈ Icc a b → DifferentiableOn ℂ (P · r) U)
    (hm : ∀ K ⊆ U, IsCompact K → ∃ m : ℝ → ℝ, IntegrableOn m (Icc a b) ∧
      ∀ᵐ r, r ∈ Icc a b → ∀ z ∈ K, ‖P z r‖ ≤ m r)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    AnalyticOnNhd ℂ (fun z ↦ propagator (P z) t s) U := by
  have hc : ContinuousOn (fun z ↦ propagator (P z) t s) U := by
    have h := continuousOn_propagator_parameter (P := fun r z ↦ P z r)
      (fun z hz ↦ (hP z hz).aestronglyMeasurable) (hPd.mono fun r hr hr' ↦ (hr hr').continuousOn)
      fun K hKU hK ↦ by
        obtain ⟨m, hmi, hPm⟩ := hm K hKU hK
        exact ⟨m, hmi, fun z hz ↦ hPm.mono fun r hr hr' ↦ hr hr' z hz⟩
    have hl : Continuous fun z : V ↦ ((t, s), z) := by fun_prop
    exact h.comp hl.continuousOn fun z hz ↦ ⟨⟨ht, hs⟩, hz⟩
  intro x hx
  refine hc.analyticAt_of_lineDifferentiableAt (hU.mem_nhds hx) fun y hy v ↦ ?_
  -- Along the complex line `ℓ` through `y`, the propagator is holomorphic in one variable.
  set ℓ : ℂ → V := fun w ↦ y + w • v
  have hℓ : Differentiable ℂ ℓ := by fun_prop
  have hW : IsOpen (ℓ ⁻¹' U) := hU.preimage hℓ.continuous
  refine (differentiableOn_propagator (P := fun w ↦ P (ℓ w)) hW (fun w hw ↦ hP _ hw)
    (hPd.mono fun r hr hr' ↦ (hr hr').comp hℓ.differentiableOn fun w hw ↦ hw)
    (fun K hKW hK ↦ ?_) hs ht).differentiableAt (hW.mem_nhds (by simpa [ℓ] using hy))
  obtain ⟨m, hmi, hPm⟩ := hm (ℓ '' K) (image_subset_iff.2 hKW) (hK.image hℓ.continuous)
  exact ⟨m, hmi, hPm.mono fun r hr hr' w hw ↦ hr hr' (ℓ w) (mem_image_of_mem ℓ hw)⟩

end TauCeti
