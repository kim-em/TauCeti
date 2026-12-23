/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.HolomorphicFunctions.Bounded
public import TauCeti.Analysis.Contour.Cycle.Basic
import TauCeti.Analysis.Analytic.Constructions
import TauCeti.Analysis.Contour.Cycle.Residue
import TauCeti.Analysis.Normed.Field.Inversion
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy kernel as a holomorphic map into bounded holomorphic functions

Let $`U \subseteq \mathbb{C}` be open. For a point $`\zeta` outside the closure of $`U`, the Cauchy
kernel $`z \mapsto (\zeta - z)^{-1}` is holomorphic on $`U` and bounded there by the inverse of the
distance from $`\zeta` to $`U`. This file packages it as an element
{forward_lean}`TauCeti.BoundedHolomorphicFunctions.cauchyKernel U ζ` of the Banach space
$`H^{\infty}(U)` and proves that
{forward_lean (ns := TauCeti.BoundedHolomorphicFunctions)}`fun ζ ↦ cauchyKernel U ζ` is holomorphic,
as a map into $`H^{\infty}(U)`, off the closure of $`U`
({forward}`TauCeti.BoundedHolomorphicFunctions.differentiableOn_cauchyKernel`).

Together with the Cauchy integral formula, this writes a function holomorphic near the closure of
$`U` as an $`H^{\infty}(U)`-valued contour integral of Cauchy kernels over a cycle outside the
closure of $`U`
({forward}`TauCeti.BoundedHolomorphicFunctions.eqOn_extend_integral_smul_cauchyKernel`), so that a
continuous linear functional on $`H^{\infty}(U)` can be moved inside the Cauchy integral. Applied to
the functional $`\varphi \mapsto T(\varphi)` this gives the classical Fantappiè transform
$`\zeta \mapsto (2\pi i)^{-1} T((\zeta - \cdot)^{-1})` of an analytic functional $`T`
({name (scope := "TauCeti.Analysis.Hyperfunction.GermDuality")}`TauCeti.Hyperfunction.fantappieTransform`),
which is holomorphic and vanishes at infinity.

## References

* G. Köthe, _Dualität in der Funktionentheorie_, J. Reine Angew. Math. *191* (1953), 30–49.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set Topology TopologicalSpace
open scoped BoundedContinuousFunction Real

namespace TauCeti.BoundedHolomorphicFunctions

variable {U : Opens ℂ} {ζ z : ℂ}

open scoped Classical in
/-- The *Cauchy kernel* $`z \mapsto (\zeta - z)^{-1}` as a bounded holomorphic function on the open
set {lean}`U`, for a point {lean}`ζ` outside the closure of {lean}`U`. For {lean}`ζ` in the closure
of {lean}`U` it is $`0` by convention. -/
def cauchyKernel (U : Opens ℂ) (ζ : ℂ) : boundedHolomorphicFunctions ℂ U :=
  if hζ : ζ ∈ closure (U : Set ℂ) then 0 else
    of U (fun z ↦ (ζ - z)⁻¹)
      (analyticOnNhd_sub_inv_iff.2 fun h ↦ hζ (subset_closure h)).differentiableOn
      (infDist ζ U)⁻¹
      fun _ hz ↦ norm_inv_sub_le_inv_infDist hζ hz

@[simp]
theorem cauchyKernel_apply (hζ : ζ ∉ closure (U : Set ℂ)) (z : U) :
    (cauchyKernel U ζ : U →ᵇ ℂ) z = (ζ - z)⁻¹ := by
  simp [cauchyKernel, hζ]

@[simp]
theorem extend_cauchyKernel (hζ : ζ ∉ closure (U : Set ℂ)) (hz : z ∈ U) :
    extend (cauchyKernel U ζ) z = (ζ - z)⁻¹ := by
  rw [extend_apply _ ⟨z, hz⟩, cauchyKernel_apply hζ]

theorem cauchyKernel_of_mem_closure (hζ : ζ ∈ closure (U : Set ℂ)) : cauchyKernel U ζ = 0 := by
  simp [cauchyKernel, hζ]

/-- The supremum norm of the Cauchy kernel on {lean}`U` is at most the inverse distance from
{lean}`ζ` to {lean}`U`. -/
theorem norm_cauchyKernel_le (U : Opens ℂ) (ζ : ℂ) : ‖cauchyKernel U ζ‖ ≤ (infDist ζ U)⁻¹ := by
  by_cases hζ : ζ ∈ closure (U : Set ℂ)
  · rw [cauchyKernel_of_mem_closure hζ, norm_zero]
    exact inv_nonneg.2 infDist_nonneg
  · rw [← Submodule.norm_coe]
    refine (BoundedContinuousFunction.norm_le (inv_nonneg.2 infDist_nonneg)).2 fun z ↦ ?_
    rw [cauchyKernel_apply hζ]
    exact norm_inv_sub_le_inv_infDist hζ z.property

/-- *The Cauchy kernel is holomorphic in its pole.* As a map into $`H^{\infty}(U)`,
$`\zeta \mapsto (\zeta - \cdot)^{-1}` is complex differentiable at every point outside the closure
of {lean}`U`. -/
theorem differentiableAt_cauchyKernel {ζ₀ : ℂ} (hζ₀ : ζ₀ ∉ closure (U : Set ℂ)) :
    DifferentiableAt ℂ (cauchyKernel U) ζ₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl ζ₀ hζ₀
  -- Points of `U`, hence of its closure, are at distance at least `δ` from `ζ₀`.
  have hfar : ∀ z ∈ U, δ ≤ ‖ζ₀ - z‖ := fun z hz ↦ by
    rw [← dist_eq_norm, dist_comm]
    exact not_lt.1 fun h ↦ hball (mem_ball.2 h) (subset_closure hz)
  have hfar' : ∀ ζ ∈ ball ζ₀ (δ / 2), ∀ z ∈ U, δ / 2 ≤ ‖ζ - z‖ := fun ζ hζ z hz ↦ by
    have := norm_sub_le_norm_sub_add_norm_sub ζ₀ ζ z
    rw [mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hζ
    linarith [hfar z hz]
  have hnot : ∀ ζ ∈ ball ζ₀ (δ / 2), ζ ∉ closure (U : Set ℂ) := fun ζ hζ hcl ↦ hball
    (mem_ball.2 ((mem_ball.1 hζ).trans (half_lt_self hδ))) hcl
  have hD : ∀ z ∈ U, ‖-((ζ₀ - z) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ := fun z hz ↦ by
    rw [norm_neg, norm_inv, norm_pow]
    exact inv_anti₀ (pow_pos hδ 2) (pow_le_pow_left₀ hδ.le (hfar z hz) 2)
  obtain ⟨D, hDz⟩ : ∃ D : boundedHolomorphicFunctions ℂ U,
      ∀ z : U, (D : U →ᵇ ℂ) z = -((ζ₀ - z) ^ 2)⁻¹ :=
    ⟨of U (fun z ↦ -((ζ₀ - z) ^ 2)⁻¹) (fun z hz ↦
      ((by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ (ζ₀ - y) ^ 2) z).inv
        (pow_ne_zero 2 (norm_pos_iff.1 (hδ.trans_le (hfar z hz))))).neg.differentiableWithinAt)
      _ hD, fun _ ↦ of_apply ..⟩
  refine HasDerivAt.differentiableAt (f' := D) <| hasDerivAt_iff_isLittleO.2 <|
    IsBigO.trans_isLittleO (IsBigO.of_bound ((δ / 2 * δ ^ 2)⁻¹) ?_)
      (isLittleO_pow_sub_sub ζ₀ one_lt_two)
  filter_upwards [ball_mem_nhds ζ₀ (half_pos hδ)] with ζ hζ
  rw [norm_pow, norm_norm, ← Submodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun z ↦ ?_
  simp only [Submodule.coe_sub, Submodule.coe_smul, FunLike.coe_sub, FunLike.coe_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [cauchyKernel_apply (hnot ζ hζ), cauchyKernel_apply hζ₀, hDz, mul_neg, sub_neg_eq_add]
  exact norm_inv_sub_sub_inv_sub_add_le (half_pos hδ) hδ (hfar' ζ hζ z z.property)
    (hfar z z.property)

/-- As a map into $`H^{\infty}(U)`, the Cauchy kernel is holomorphic off the closure of {lean}`U`.
-/
theorem differentiableOn_cauchyKernel (U : Opens ℂ) :
    DifferentiableOn ℂ (cauchyKernel U) (closure (U : Set ℂ))ᶜ :=
  fun _ hζ ↦ (differentiableAt_cauchyKernel hζ).differentiableWithinAt

open TauCeti.Contour in
/-- *Cauchy's integral formula in $`H^{\infty}`.* Let {lean}`f` be holomorphic on an open set
{lean}`W`, and let {lean}`Γ` be a cycle in {lean}`W` outside the closure of {lean}`U`,
null-homologous in {lean}`W` and winding once around every point of {lean}`U`. Then the
$`H^{\infty}(U)`-valued contour integral
$`(2\pi i)^{-1} \oint_\Gamma f(\zeta) (\zeta - \cdot)^{-1} \, d\zeta` agrees with {lean}`f` on
{lean}`U`. -/
theorem eqOn_extend_integral_smul_cauchyKernel {W : Set ℂ} (hW : IsOpen W) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f W) {Γ : Cycle} (hΓ : Γ.IsIn (W \ closure (U : Set ℂ)))
    (hΓW : Γ.IsNullHomologous W) (hΓU : ∀ z ∈ U, Cycle.windingNumber z Γ = 1) :
    EqOn (extend ((2 * π * Complex.I)⁻¹ • Cycle.integral (fun ζ ↦ f ζ • cauchyKernel U ζ) Γ))
      f U := by
  intro z hz
  have htrace : Cycle.trace Γ ⊆ W \ closure (U : Set ℂ) := Cycle.isIn_iff.1 hΓ
  have hcont : ContinuousOn (fun ζ ↦ f ζ • cauchyKernel U ζ) (Cycle.trace Γ) :=
    (hf.continuousOn.mono fun ζ hζ ↦ (htrace hζ).1).smul
      ((differentiableOn_cauchyKernel U).continuousOn.mono fun ζ hζ ↦ (htrace hζ).2)
  -- Evaluation at `z` is a continuous linear functional on `H^∞(U)`.
  let ev : boundedHolomorphicFunctions ℂ U →L[ℂ] ℂ :=
    (BoundedContinuousFunction.evalCLM ℂ (⟨z, hz⟩ : U)).comp
      (boundedHolomorphicFunctions ℂ U).subtypeL
  have hev : ∀ F, ev F = extend F z := fun F ↦ (extend_apply F ⟨z, hz⟩).symm
  have hint : Cycle.integral (fun ζ ↦ ev (f ζ • cauchyKernel U ζ)) Γ =
      Cycle.integral (fun ζ ↦ f ζ / (ζ - z)) Γ :=
    Cycle.integral_congr fun ζ hζ ↦ by
      rw [map_smul, hev, extend_cauchyKernel (htrace hζ).2 hz, smul_eq_mul, div_eq_mul_inv]
  have hcomm : ev (Cycle.integral (fun ζ ↦ f ζ • cauchyKernel U ζ) Γ) =
      Cycle.integral (fun ζ ↦ ev (f ζ • cauchyKernel U ζ)) Γ :=
    (Cycle.integral_comp_comm (fun _ hγ ↦ Cycle.intervalIntegrable_of_mem_support hcont hγ) ev).symm
  have hcauchy := Cycle.cauchyIntegralFormula_nullHomologous hW hf (hΓ.mono sdiff_subset) hΓW
    fun h ↦ (htrace h).2 (subset_closure hz)
  rw [extend_smul, Pi.smul_apply, ← hev, hcomm, hint, hcauchy, hΓU z hz, smul_eq_mul]
  field_simp

end TauCeti.BoundedHolomorphicFunctions
