/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.Algebra
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication of $`H^s` fields by $`H^s` functions

Let $`s > d / 2`, where $`d` is the dimension of $`E`, and let $`H` be a finite-dimensional complex
inner product space. The product $`f \cdot w` of a function $`f \in H^s(E)` and a field
$`w \in H^s(E; H)` lies in $`H^s(E; H)`, and $`(f, w) \mapsto f \cdot w` is a continuous bilinear
map ({forward}`BesselPotentialSpace.smulCLM`). It is computed in an orthonormal basis $`(e_j)` of
$`H` from the scalar products $`f \langle e_j, w \rangle \in H^s(E)` of the algebra $`H^s(E)`
({name}`BesselPotentialSpace.mulCLM`), and its $`L^2` function is the pointwise product
({forward}`BesselPotentialSpace.coeFn_inclusionLp_smulCLM`).

## Main declarations

* {forward}`BesselPotentialSpace.smulCLM`, applied to $`H` and a proof of $`d < 2s`: the
  continuous $`\mathbb{C}`-linear map
  $`H^s(E) \to_{L[\mathbb{C}]} (H^s(E; H) \to_{L[\mathbb{C}]} H^s(E; H))`.
* {forward}`BesselPotentialSpace.coeFn_inclusionLp_smulCLM`: the $`L^2` function of $`f \cdot w` is
  $`x \mapsto f x \cdot w x`.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped BesselPotentialSpace InnerProductSpace

namespace BesselPotentialSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {s : ℝ}

/-- The component of the product along one vector {lean}`e` of the values. -/
private def smulCoordCLM (hs : finrank ℝ E < 2 * s) (e : H) :
    H^{s}(E) →L[ℂ] H^{s}(E, H) →L[ℂ] H^{s}(E, H) :=
  ContinuousLinearMap.compL ℂ H^{s}(E, H) H^{s}(E) H^{s}(E, H)
      (postcomp E s 2 (ContinuousLinearMap.toSpanSingleton ℂ e)) ∘L
    (mulCLM hs).bilinearComp (ContinuousLinearMap.id ℂ H^{s}(E)) (postcomp E s 2 (innerSL ℂ e))

variable (H) in
/-- *Multiplication of $`H^s` fields by $`H^s` functions*, $`s > d / 2`: the continuous bilinear map
$`(f, w) \mapsto f \cdot w`, computed in the orthonormal basis {lean}`stdOrthonormalBasis ℂ H` of
the values. Its $`L^2` function is the pointwise product
({forward}`BesselPotentialSpace.coeFn_inclusionLp_smulCLM`). -/
def smulCLM (hs : finrank ℝ E < 2 * s) : H^{s}(E) →L[ℂ] H^{s}(E, H) →L[ℂ] H^{s}(E, H) :=
  ∑ j, smulCoordCLM hs (stdOrthonormalBasis ℂ H j)

theorem smulCLM_apply (hs : finrank ℝ E < 2 * s) (f : H^{s}(E)) (w : H^{s}(E, H)) :
    smulCLM H hs f w = ∑ j, postcomp E s 2
      (ContinuousLinearMap.toSpanSingleton ℂ (stdOrthonormalBasis ℂ H j))
        (mulCLM hs f (postcomp E s 2 (innerSL ℂ (stdOrthonormalBasis ℂ H j)) w)) := by
  simp [smulCLM, smulCoordCLM]

/-- The $`L^2` function of the product $`f \cdot w` is the pointwise product of those of {lean}`f`
and {lean}`w`. -/
theorem coeFn_inclusionLp_smulCLM (hs : finrank ℝ E < 2 * s) (h : 0 ≤ s) (f : H^{s}(E))
    (w : H^{s}(E, H)) :
    ⇑(inclusionLp h (smulCLM H hs f w)) =ᵐ[volume]
      fun x ↦ inclusionLp h f x • inclusionLp h w x := by
  set b := stdOrthonormalBasis ℂ H
  have hj (j) : ⇑(inclusionLp h (postcomp E s 2 (ContinuousLinearMap.toSpanSingleton ℂ (b j))
      (mulCLM hs f (postcomp E s 2 (innerSL ℂ (b j)) w)))) =ᵐ[volume]
        fun x ↦ (inclusionLp h f x * ⟪b j, inclusionLp h w x⟫_ℂ) • b j := by
    rw [inclusionLp_postcomp]
    filter_upwards [ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.toSpanSingleton ℂ (b j))
        (inclusionLp h (mulCLM hs f (postcomp E s 2 (innerSL ℂ (b j)) w))),
      coeFn_inclusionLp_mulCLM hs h f (postcomp E s 2 (innerSL ℂ (b j)) w),
      (innerSL ℂ (b j)).coeFn_compLp (inclusionLp h w)] with x h₁ h₂ h₃
    rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, inclusionLp_postcomp, h₃,
      innerSL_apply_apply]
  rw [smulCLM_apply]
  filter_upwards [coeFn_inclusionLp_sum_ae_eq h Finset.univ fun j _ ↦ hj j] with x hx
  rw [hx]
  simp_rw [mul_smul, ← Finset.smul_sum, b.sum_repr']

/-- The product $`f \cdot w` is bounded: {lean}`‖smulCLM H hs f w‖ ≤ ‖smulCLM H hs‖ * ‖f‖ * ‖w‖`. -/
theorem norm_smulCLM_apply_le (hs : finrank ℝ E < 2 * s) (f : H^{s}(E)) (w : H^{s}(E, H)) :
    ‖smulCLM H hs f w‖ ≤ ‖smulCLM H hs‖ * ‖f‖ * ‖w‖ :=
  (smulCLM H hs).le_opNorm₂ f w

end BesselPotentialSpace
