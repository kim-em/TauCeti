/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Topology.Order.ExtendIoo
import Mathlib.Analysis.Calculus.Deriv.Inverse
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.MetricSpace.Arclength.Basic
import TauCeti.Topology.Order.IntermediateValue
import scripts.DocRoles

set_option doc.verso true

/-!
# The arclength parametrization on a $`C^1` piece

Let $`\gamma` be of locally bounded variation on a set $`s \subseteq \mathbb{R}`, with values in a
real normed space, and write $`\theta = \operatorname{variationOnFromTo}(\gamma, s, a)` for its
cumulative variation from a basepoint $`a \in s` and
$`\Gamma = \operatorname{naturalParameterization}(\gamma, s, a)` for its arclength parametrization.

## Main results

* {forward}`LocallyBoundedVariationOn.hasDerivAt_naturalParameterization`: at $`\theta t`, for $`t`
  an interior point of $`s` at which $`\gamma` is $`C^1` with non-zero derivative, $`\Gamma` has the
  unit tangent $`\|\gamma'(t)\|^{-1} \cdot \gamma'(t)` as derivative.
* {forward}`LocallyBoundedVariationOn.hasDerivWithinAt_naturalParameterization`: let $`\gamma` be
  $`C^1` on a piece $`[c, d] \subseteq s` inside which its derivative vanishes nowhere, with unit
  tangent tending to $`v` at $`c` from the right and to $`w` at $`d` from the left. Then at
  $`\theta t`, for $`t \in [c, d]`, $`\Gamma` has as derivative within $`[\theta c, \theta d]` the
  unit tangent at $`t` extended to the ends by $`v` and $`w` ({name}`TauCeti.extendIoo`). For
  $`c < d` this is $`v` at $`\theta c` and $`w` at $`\theta d`; for $`c = d` the extension takes the
  value $`v`, and within the point $`[\theta c, \theta c]` every vector is a derivative.
* {forward}`LocallyBoundedVariationOn.contDiffOn_naturalParameterization`: on such a piece with
  $`c < d`, $`\Gamma` is $`C^1` on $`[\theta c, \theta d]`, and its derivative within
  $`[\theta c, \theta d]` has norm one.

On such a piece $`\theta` is continuous
({name}`LocallyBoundedVariationOn.continuousOn_variationOnFromTo_Icc`) and strictly increasing
({name}`LocallyBoundedVariationOn.strictMonoOn_variationOnFromTo_of_deriv_ne_zero`), with a
continuous inverse $`\psi` ({name}`StrictMonoOn.continuousOn_invFunOn_Icc`), and
$`\Gamma = \gamma \circ \psi` on $`[\theta c, \theta d]`
({name}`LocallyBoundedVariationOn.eqOn_naturalParameterization_comp_invFunOn`). The derivative of
$`\Gamma` there is the unit tangent read through $`\psi`, extended to the ends by its limits
({name}`ContDiffOn.continuousOn_extendIoo_unitTangent`). For
{forward}`LocallyBoundedVariationOn.hasDerivAt_naturalParameterization`, $`t` is an interior point
of $`s` at which $`\gamma` is $`C^1` with non-zero derivative; then $`\gamma` is $`C^1` with
non-zero derivative on a closed interval around $`t` inside $`s`, which is such a piece.
-/

public section

open Set Filter Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ → E} {s : Set ℝ}
  {a c d : ℝ}

/-- On a $`C^1` piece $`[c, d] \subseteq s`, $`c < d`, inside which the derivative vanishes nowhere,
the cumulative variation $`\theta` from $`a \in s` is strictly increasing on $`[c, d]`, every point
of $`[\theta c, \theta d]` is its value at a point of $`[c, d]`, and its inverse on $`[c, d]` is
continuous on $`[\theta c, \theta d]`. -/
private theorem strictMonoOn_surjOn_continuousOn_invFunOn (hγ : LocallyBoundedVariationOn γ s)
    (ha : a ∈ s) (hcd : Icc c d ⊆ s) (hC : ContDiffOn ℝ 1 γ (Icc c d))
    (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) (hlt : c < d) :
    StrictMonoOn (variationOnFromTo γ s a) (Icc c d) ∧
      SurjOn (variationOnFromTo γ s a) (Icc c d)
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) ∧
      ContinuousOn (Function.invFunOn (variationOnFromTo γ s a) (Icc c d))
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) := by
  have hθcont := hγ.continuousOn_variationOnFromTo_Icc ha hcd hC.continuousOn
  have hθmono := hγ.strictMonoOn_variationOnFromTo_of_deriv_ne_zero ha hcd hne
  exact ⟨hθmono, intermediate_value_Icc hlt.le hθcont, hθmono.continuousOn_invFunOn_Icc hθcont⟩

/-- *The derivative of the arclength parametrization at a regular point.* Let {lean}`γ` be of
locally bounded variation on {lean}`s`, and $`C^1` at an interior point {lean}`t` of {lean}`s` with
$`\gamma' t \ne 0`. Then at the cumulative variation $`\theta t` from a basepoint $`a \in s`, the
arclength parametrization of {lean}`γ` has the unit tangent $`\|\gamma'(t)\|^{-1} \cdot \gamma'(t)`
as derivative. -/
theorem _root_.LocallyBoundedVariationOn.hasDerivAt_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) {t : ℝ} (hs : s ∈ 𝓝 t)
    (hC : ContDiffAt ℝ 1 γ t) (hne : deriv γ t ≠ 0) :
    HasDerivAt (naturalParameterization γ s a) (‖deriv γ t‖⁻¹ • deriv γ t)
      (variationOnFromTo γ s a t) := by
  -- A closed interval `[c, d]` around `t` in `s` on which `γ` is `C¹` with non-zero derivative.
  obtain ⟨u, hu, htu, hCu⟩ := hC.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ t), univ_inter] at hCu
  have hdc := (hCu.continuousOn_deriv_of_isOpen hu le_rfl).continuousAt (hu.mem_nhds htu)
  obtain ⟨c, d, -, hcdt, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (inter_mem (inter_mem hs (hu.mem_nhds htu)) (hdc.eventually_ne hne))
  have ht : t ∈ Ioo c d := by simpa only [interior_Icc] using mem_interior_iff_mem_nhds.2 hcdt
  have hcd : Icc c d ⊆ s := fun x hx ↦ (hsub hx).1.1
  have hC' : ContDiffOn ℝ 1 γ (Icc c d) := hCu.mono fun x hx ↦ (hsub hx).1.2
  obtain ⟨hθmono, hsurj, hψcont⟩ := strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC'
    (fun x hx ↦ (hsub (Ioo_subset_Icc_self hx)).2) (ht.1.trans ht.2)
  set θ := variationOnFromTo γ s a
  set ψ := Function.invFunOn θ (Icc c d)
  have htI := Ioo_subset_Icc_self ht
  have hψθ : ψ (θ t) = t := hθmono.injOn.leftInvOn_invFunOn htI
  have hmem : Icc (θ c) (θ d) ∈ 𝓝 (θ t) :=
    Icc_mem_nhds (hθmono (left_mem_Icc.2 (htI.1.trans htI.2)) htI ht.1)
      (hθmono htI (right_mem_Icc.2 (htI.1.trans htI.2)) ht.2)
  -- The inverse `ψ` of `θ` on `[c, d]` has derivative `‖γ' t‖⁻¹` at `θ t`.
  have hψ' : HasDerivAt ψ ‖deriv γ t‖⁻¹ (θ t) :=
    HasDerivAt.of_local_left_inverse (hψcont.continuousAt hmem)
      (by rw [hψθ]; exact hγ.hasDerivAt_variationOnFromTo ha hs hC)
      (norm_ne_zero_iff.2 hne) (eventually_of_mem hmem fun r hr ↦ hsurj.rightInvOn_invFunOn hr)
  have hγ' : HasDerivAt γ (deriv γ t) (ψ (θ t)) := by
    rw [hψθ]
    exact hC.differentiableAt_one.hasDerivAt
  exact (hγ'.scomp (θ t) hψ').congr_of_eventuallyEq
    (eventually_of_mem hmem (hγ.eqOn_naturalParameterization_comp_invFunOn ha hcd hsurj))

/-- *The derivative of the arclength parametrization on a closed $`C^1` piece.* Let {lean}`γ` be of
locally bounded variation on {lean}`s` and $`C^1` on a piece $`[c, d] \subseteq s` inside which its
derivative vanishes nowhere, and let its unit tangent $`\|\gamma'\|^{-1} \cdot \gamma'` tend to
{lean}`v` at {lean}`c` from the right and to {lean}`w` at {lean}`d` from the left. Then at the
cumulative variation $`\theta t` from a basepoint $`a \in s` of a point $`t \in [c, d]`, the
arclength parametrization of {lean}`γ` has as derivative within $`[\theta c, \theta d]` the unit
tangent at {lean}`t` extended to the ends by {lean}`v` and {lean}`w` ({name}`TauCeti.extendIoo`).
For $`c < d` this is {lean}`v` at $`\theta c` and {lean}`w` at $`\theta d`. For $`c = d` the
extension takes the value {lean}`v`, and within the point $`[\theta c, \theta c]` every vector is a
derivative. -/
theorem _root_.LocallyBoundedVariationOn.hasDerivWithinAt_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0)
    {v w : E} (hv : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] c) (𝓝 v))
    (hw : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] d) (𝓝 w)) {t : ℝ}
    (ht : t ∈ Icc c d) :
    HasDerivWithinAt (naturalParameterization γ s a)
      (extendIoo c d v w (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) t)
      (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d))
      (variationOnFromTo γ s a t) := by
  rcases (ht.1.trans ht.2).eq_or_lt with rfl | hlt
  · -- `[θ c, θ c]` is a point, so its point is not an accumulation point.
    obtain rfl : t = c := le_antisymm ht.2 ht.1
    refine HasFDerivWithinAt.of_not_accPt fun h ↦ ?_
    obtain ⟨y, hy, hy'⟩ := (accPt_iff_frequently.1 h).exists
    exact hy (le_antisymm hy'.2 hy'.1)
  set θ := variationOnFromTo γ s a
  set U := extendIoo c d v w fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t with hU
  obtain ⟨hθmono, hsurj, hψcont⟩ :=
    strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC hne hlt
  set ψ := Function.invFunOn θ (Icc c d)
  have hΓψ := hγ.eqOn_naturalParameterization_comp_invFunOn ha hcd hsurj
  have hψmem := hsurj.mapsTo_invFunOn
  have hψIoo := hsurj.mapsTo_invFunOn_Ioo
  have hderiv (σ : ℝ) (hσ : σ ∈ Ioo (θ c) (θ d)) :
      HasDerivAt (naturalParameterization γ s a) ((U ∘ ψ) σ) σ := by
    have hψσ := hψIoo hσ
    have h := hγ.hasDerivAt_naturalParameterization ha
      (mem_of_superset (Icc_mem_nhds hψσ.1 hψσ.2) hcd) (hC.contDiffAt (Icc_mem_nhds hψσ.1 hψσ.2))
      (hne _ hψσ)
    rw [hsurj.rightInvOn_invFunOn (Ioo_subset_Icc_self hσ)] at h
    rwa [Function.comp_apply, hU, extendIoo_apply_of_mem_Ioo hψσ]
  have h := hasDerivWithinAt_Icc_of_continuousOn ((hC.continuousOn.comp hψcont hψmem).congr hΓψ)
    ((hC.continuousOn_extendIoo_unitTangent le_rfl hne hv hw).comp hψcont hψmem) hderiv
    (x := θ t) ⟨hθmono.monotoneOn (left_mem_Icc.2 hlt.le) ht ht.1,
      hθmono.monotoneOn ht (right_mem_Icc.2 hlt.le) ht.2⟩
  have hψθ : ψ (θ t) = t := hθmono.injOn.leftInvOn_invFunOn ht
  rwa [Function.comp_apply, hψθ] at h

/-- *The arclength parametrization on a $`C^1` piece.* Let {lean}`γ` be of locally bounded variation
on {lean}`s` and $`C^1` on a piece $`[c, d] \subseteq s`, $`c < d`, inside which its derivative
vanishes nowhere, and let its unit tangent $`\|\gamma'\|^{-1} \cdot \gamma'` tend to {lean}`v` at
{lean}`c` from the right and to {lean}`w` at {lean}`d` from the left. Then the arclength
parametrization of {lean}`γ` is $`C^1` on $`[\theta c, \theta d]`, $`\theta` being the cumulative
variation from a basepoint $`a \in s`, and its derivative within $`[\theta c, \theta d]` has norm
one. -/
theorem _root_.LocallyBoundedVariationOn.contDiffOn_naturalParameterization
    (hγ : LocallyBoundedVariationOn γ s) (ha : a ∈ s) (hcd : Icc c d ⊆ s)
    (hC : ContDiffOn ℝ 1 γ (Icc c d)) (hne : ∀ t ∈ Ioo c d, deriv γ t ≠ 0) (hlt : c < d)
    {v w : E} (hv : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[>] c) (𝓝 v))
    (hw : Tendsto (fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t) (𝓝[<] d) (𝓝 w)) :
    ContDiffOn ℝ 1 (naturalParameterization γ s a)
        (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) ∧
      ∀ σ ∈ Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d),
        ‖derivWithin (naturalParameterization γ s a)
          (Icc (variationOnFromTo γ s a c) (variationOnFromTo γ s a d)) σ‖ = 1 := by
  set θ := variationOnFromTo γ s a
  set Γ := naturalParameterization γ s a
  set U := extendIoo c d v w fun t ↦ ‖deriv γ t‖⁻¹ • deriv γ t
  obtain ⟨hθmono, hsurj, hψcont⟩ :=
    strictMonoOn_surjOn_continuousOn_invFunOn hγ ha hcd hC hne hlt
  set ψ := Function.invFunOn θ (Icc c d)
  -- The derivative of `Γ` within `[θ c, θ d]` at `σ` is the extended unit tangent at `ψ σ`.
  have hD (σ : ℝ) (hσ : σ ∈ Icc (θ c) (θ d)) :
      HasDerivWithinAt Γ ((U ∘ ψ) σ) (Icc (θ c) (θ d)) σ := by
    have h := hγ.hasDerivWithinAt_naturalParameterization ha hcd hC hne hv hw
      (hsurj.mapsTo_invFunOn hσ)
    rwa [hsurj.rightInvOn_invFunOn hσ] at h
  have hu := uniqueDiffOn_Icc (hθmono (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt)
  have hDw : EqOn (derivWithin Γ (Icc (θ c) (θ d))) (U ∘ ψ) (Icc (θ c) (θ d)) :=
    fun σ hσ ↦ (hD σ hσ).derivWithin (hu σ hσ)
  refine ⟨(contDiffOn_one_iff_derivWithin hu).2 ⟨fun σ hσ ↦ (hD σ hσ).differentiableWithinAt,
    ((hC.continuousOn_extendIoo_unitTangent le_rfl hne hv hw).comp hψcont
      hsurj.mapsTo_invFunOn).congr hDw⟩, fun σ hσ ↦ ?_⟩
  rw [hDw hσ]
  exact norm_extendIoo_unitTangent hlt hne hv hw _

end TauCeti
