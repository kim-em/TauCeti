/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by a unimodular function on $`L^p`

Multiplication by an a.e. strongly measurable scalar function $`u` with $`\|u x\| = 1` almost
everywhere preserves the $`L^p` norm, and multiplication by $`u^{-1}` inverts it. This file bundles
it as a linear isometry equivalence of $`L^p(\mu; E)`, for $`1 \le p \le \infty`, over any normed
field $`\mathbb{k}`. When $`\mathbb{k}` is {name}`RCLike` and $`E` is an inner product space,
$`L^2(\mu; E)` is an inner product space and this surjective isometry is a unitary operator.

## Main definitions and results

* {forward}`MeasureTheory.Lp.mulUnimodularₗᵢ` applied to $`E`, $`p`, $`u`, hu and h1: multiplication
  by $`u`, as a $`\mathbb{k}`-linear isometric equivalence ({name}`LinearIsometryEquiv`) of
  $`L^p(\mu; E)` with itself.
* {forward}`MeasureTheory.Lp.mulUnimodularₗᵢ_apply`: it is the multiplication operator of the class
  of $`u` in $`L^\infty`.
* {forward}`MeasureTheory.Lp.mulUnimodularₗᵢ_symm`,
  {forward}`MeasureTheory.Lp.mulUnimodularₗᵢ_symm_apply`: its inverse is multiplication by
  $`u^{-1}`, the multiplication operator of the class of $`u^{-1}` in $`L^\infty`.
* {forward}`MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ`,
  {forward}`MeasureTheory.Lp.coeFn_mulUnimodularₗᵢ_symm`: it is represented by
  $`x \mapsto u x \cdot f x`, and its inverse by $`x \mapsto (u x)^{-1} \cdot f x`.
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {X 𝕜 E : Type*} [MeasurableSpace X] {μ : Measure X} [NormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The classes in $`L^\infty` of a unimodular {lean}`u` and of $`u^{-1}` multiply to $`1` almost
everywhere. -/
private theorem coeFn_toLp_mul_coeFn_toLp_inv {u : X → 𝕜} (hu : AEStronglyMeasurable u μ)
    (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    ⇑((memLp_top_of_ae_norm_eq_one hu h1).toLp u) *
      ⇑((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹) =ᵐ[μ] 1 := by
  filter_upwards [(memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp,
    (memLp_top_inv_of_ae_norm_eq_one hu h1).coeFn_toLp, ae_ne_zero_of_ae_norm_eq_one h1]
    with x h₁ h₂ hx
  simp [h₁, h₂, hx]

variable (E p) in
/-- *Multiplication by a unimodular function* {lean}`u`, as a linear isometry equivalence of
$`L^p(\mu; E)`. Its inverse is multiplication by $`u^{-1}`. -/
def mulUnimodularₗᵢ (u : X → 𝕜) (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (multiplicationOperator ((memLp_top_of_ae_norm_eq_one hu h1).toLp u)).toLinearMap
    (multiplicationOperator ((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹)).toLinearMap
    (LinearMap.ext fun f ↦ multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (coeFn_toLp_mul_coeFn_toLp_inv hu h1) f)
    (LinearMap.ext fun f ↦ multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (by rw [mul_comm]; exact coeFn_toLp_mul_coeFn_toLp_inv hu h1) f)
  norm_map' := norm_multiplicationOperator_apply_of_ae_norm_eq_one <| by
    filter_upwards [(memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp, h1] with x h₁ h₂
    rw [h₁, h₂]

variable {u : X → 𝕜}

/-- Multiplication by a unimodular {lean}`u` is the multiplication operator of the class of
{lean}`u` in $`L^\infty`. -/
theorem mulUnimodularₗᵢ_apply (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) :
    mulUnimodularₗᵢ E p u hu h1 f =
      multiplicationOperator ((memLp_top_of_ae_norm_eq_one hu h1).toLp u) f := by
  unfold mulUnimodularₗᵢ
  rfl

/-- Multiplication by {lean}`u` is represented by $`x \mapsto u x \cdot f x`. -/
theorem coeFn_mulUnimodularₗᵢ (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : mulUnimodularₗᵢ E p u hu h1 f =ᵐ[μ] fun x ↦ u x • f x := by
  rw [mulUnimodularₗᵢ_apply]
  filter_upwards [multiplicationOperator_ae ((memLp_top_of_ae_norm_eq_one hu h1).toLp u) f,
    (memLp_top_of_ae_norm_eq_one hu h1).coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂]

/-- The inverse of multiplication by a unimodular {lean}`u` is multiplication by $`u^{-1}`. -/
@[simp]
theorem mulUnimodularₗᵢ_symm (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1) :
    (mulUnimodularₗᵢ E p u hu h1).symm =
      mulUnimodularₗᵢ E p u⁻¹ hu.inv₀ (h1.mono fun x hx ↦ by simp [hx]) := by
  ext1 f
  rw [LinearIsometryEquiv.symm_apply_eq, mulUnimodularₗᵢ_apply, mulUnimodularₗᵢ_apply,
    multiplicationOperator_multiplicationOperator_apply_of_mul_ae_eq_one
      (coeFn_toLp_mul_coeFn_toLp_inv hu h1)]

/-- The inverse of multiplication by a unimodular {lean}`u` is the multiplication operator of the
class of $`u^{-1}` in $`L^\infty`. -/
theorem mulUnimodularₗᵢ_symm_apply (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) :
    (mulUnimodularₗᵢ E p u hu h1).symm f =
      multiplicationOperator ((memLp_top_inv_of_ae_norm_eq_one hu h1).toLp u⁻¹) f := by
  rw [mulUnimodularₗᵢ_symm, mulUnimodularₗᵢ_apply]

/-- The inverse of multiplication by {lean}`u` is represented by $`x \mapsto (u x)^{-1} \cdot f x`.
-/
theorem coeFn_mulUnimodularₗᵢ_symm (hu : AEStronglyMeasurable u μ) (h1 : ∀ᵐ x ∂μ, ‖u x‖ = 1)
    (f : Lp E p μ) : (mulUnimodularₗᵢ E p u hu h1).symm f =ᵐ[μ] fun x ↦ (u x)⁻¹ • f x := by
  rw [mulUnimodularₗᵢ_symm]
  exact coeFn_mulUnimodularₗᵢ _ _ f

end MeasureTheory.Lp
