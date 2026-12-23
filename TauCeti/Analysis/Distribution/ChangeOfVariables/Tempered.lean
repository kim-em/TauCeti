/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ChangeOfVariables
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Diffeomorph.Germ
import scripts.DocRoles

set_option doc.verso true

/-!
# Local pullbacks of distributions as tempered pullbacks

Let $`e` be a smooth open partial homeomorphism of a finite-dimensional real inner product space
$`E` with smooth inverse, $`U` an open subset of its source and $`\Omega` an open set containing
$`e '' U`. A complex distribution $`T` on $`\Omega` pulls back to the distribution $`e^* T` on $`U`
({name}`Distribution.compCLMOfOpenPartialHomeomorph`). This file shows that near each point $`x` of
$`U`, this pullback is the pullback of a tempered distribution along a global change of variables,
so that the mapping theorems for tempered distributions on function spaces of $`E` apply to it.

Near $`x`, $`e` agrees with a bijection $`\Phi` of $`E` such that $`\Phi` and $`\Phi^{-1}` are
smooth with bounded derivatives of every positive order
({name}`TauCeti.exists_equiv_eventuallyEq_of_det_fderiv_ne_zero`). On a neighbourhood $`N` of $`x`,
$`e^* T` is then the tempered pullback $`\Phi^* (\chi T)` of the cut-off distribution $`\chi T`, for
a test function $`\chi` equal to $`1` on $`e '' N`
({name}`Distribution.restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution`), and $`\chi` can
be supported in any prescribed neighbourhood of $`e(x)`
({forward}`Distribution.exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution`).

This reduces the invariance of local Sobolev or Besov regularity under smooth changes of variables
to the global mapping theorems
({name (scope := "TauCeti.Analysis.Sobolev.BesselPotential.Local")}`Distribution.IsLocallyMemSobolevAt.compCLMOfOpenPartialHomeomorph`,
{name (scope := "TauCeti.Analysis.FunctionalSpaces.BesovSpace.Local.ChangeOfVariables")}`Distribution.IsLocallyMemBesovAt.compCLMOfOpenPartialHomeomorph`).

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, §6.1 (pullback of
  distributions by diffeomorphisms) and _III_, Appendix B.1 (invariance of the local Sobolev
  spaces, by localization).
-/

public section

noncomputable section

open Set Filter Metric TopologicalSpace TestFunction
open scoped Distributions Topology ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {e : OpenPartialHomeomorph E E} {U Ω : Opens E}
  {he : ContDiffOn ℝ (⊤ : ℕ∞) e e.source} {he' : ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target}
  {hU : (U : Set E) ⊆ e.source} {hUΩ : MapsTo e U Ω}

variable (he he' hU hUΩ) in
/-- *Localization of a pullback.* Near a point $`x \in U`, the pullback $`e^* T` is the tempered
pullback $`\Phi^* (\chi T)` of a cut-off of {lean}`T`: there are a bijection $`\Phi` of {lean}`E`
such that $`\Phi` and $`\Phi^{-1}` are smooth with bounded derivatives of every positive order, an
open neighbourhood $`N \subseteq U` of {lean}`x` and a test function $`\chi` supported in a
prescribed neighbourhood {lean}`W` of {lean}`e x` such that $`e^* T` and $`\Phi^* (\chi T)` agree on
$`N`. -/
theorem exists_restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution {x : E} (hx : x ∈ U)
    {W : Set E} (hW : W ∈ 𝓝 (e x)) (T : 𝓓'(Ω, ℂ)) :
    ∃ (Φ : E ≃ E) (hΦ : (Φ : E → E).HasTemperateGrowth)
      (hΨ : (Φ.symm : E → E).HasTemperateGrowth) (N : Opens E) (_ : N ≤ U) (χ : 𝓓(Ω, ℂ)),
      (∀ n, 1 ≤ n → ∃ C, ∀ y, ‖iteratedFDeriv ℝ n Φ y‖ ≤ C) ∧
      (∀ n, 1 ≤ n → ∃ C, ∀ y, ‖iteratedFDeriv ℝ n Φ.symm y‖ ≤ C) ∧ x ∈ N ∧ tsupport χ ⊆ W ∧
      (restrictCLM (compCLMOfOpenPartialHomeomorph e he he' hU hUΩ T) : 𝓓'(N, ℂ)) =
        TemperedDistribution.toDistribution N
          (TemperedDistribution.compCLM ℂ Φ hΦ hΨ (T.cutoffTempered χ)) := by
  have hxs : x ∈ e.source := hU hx
  obtain ⟨W', hW'W, hW', hxW'⟩ := _root_.mem_nhds_iff.1 hW
  -- A global change of variables `Φ` with bounded derivatives agreeing with `e` near `x`.
  obtain ⟨Φ, hΦ, hΨ, hΦb, hΨb, hΦe⟩ := TauCeti.exists_equiv_eventuallyEq_of_det_fderiv_ne_zero
    (eventually_of_mem (e.open_source.mem_nhds hxs) fun y hy ↦
      (he.contDiffAt (e.open_source.mem_nhds hy)))
    (e.det_fderiv_ne_zero_of_contDiffOn he he' (by simp) hxs)
  have hΦt := Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos hΦ hΦb
  have hΨt := Function.HasTemperateGrowth.of_norm_iteratedFDeriv_le_of_pos hΨ hΨb
  -- A closed ball around `x` in `U` on which `Φ = e`, mapped by `e` into `W' ∩ Ω`.
  have hxU : ∀ᶠ y in 𝓝 x, y ∈ U := U.isOpen.mem_nhds hx
  have hxWΩ : ∀ᶠ y in 𝓝 x, e y ∈ W' ∩ Ω :=
    e.continuousAt hxs |>.preimage_mem_nhds ((hW'.inter Ω.isOpen).mem_nhds ⟨hxW', hUΩ hx⟩)
  have hev : ∀ᶠ y in 𝓝 x, Φ y = e y ∧ y ∈ U ∧ e y ∈ W' ∩ Ω := hΦe.and (hxU.and hxWΩ)
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : closedBall x (ε / 2) ⊆ ball x ε := closedBall_subset_ball (by linarith)
  let N : Opens E := ⟨ball x (ε / 2), isOpen_ball⟩
  have hNU : N ≤ U := fun y hy ↦ (hεP (hball (ball_subset_closedBall hy))).2.1
  have hΦeN : EqOn Φ e N := fun y hy ↦ (hεP (hball (ball_subset_closedBall hy))).1
  -- A cutoff `χ` supported in `W' ∩ Ω` which is `1` on `e '' closedBall x (ε / 2)`.
  have hKs : closedBall x (ε / 2) ⊆ e.source := fun y hy ↦ hU (hεP (hball hy)).2.1
  have hK : IsCompact (e '' closedBall x (ε / 2)) :=
    (isCompact_closedBall x (ε / 2)).image_of_continuousOn (e.continuousOn.mono hKs)
  have hKW : e '' closedBall x (ε / 2) ⊆ W' ∩ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hεP (hball hy)).2.2
  obtain ⟨χ, hχ1, hχW⟩ :=
    exists_eventually_eq_one_tsupport_subset (n := ⊤) (𝕜 := ℂ) hK
      (hW'.mem_nhdsSet.2 (hKW.trans inter_subset_left)) (hKW.trans inter_subset_right)
  have hχN : EqOn χ 1 (e '' N) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((eventually_nhdsSet_iff_forall.1 hχ1) _ ⟨y, ball_subset_closedBall hy, rfl⟩).self_of_nhds
  exact ⟨Φ, hΦt, hΨt, N, hNU, χ, hΦb, hΨb, mem_ball_self (by linarith),
    hχW.trans hW'W,
    restrictCLM_compCLMOfOpenPartialHomeomorph_eq_toDistribution hNU hΦt hΨt hΦeN T hχN⟩

end Distribution
