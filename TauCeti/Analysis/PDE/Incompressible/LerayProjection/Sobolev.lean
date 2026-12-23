/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Basic
public import TauCeti.Analysis.PDE.Incompressible.Sobolev
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.PDE.Incompressible.LerayProjection.Commute
import scripts.DocRoles

set_option doc.verso true

/-!
# The Leray projection on $`H^1`

Let $`\mu` be an additive Haar measure on a finite-dimensional real inner product space $`E`. The
Leray projection $`\mathbb{P}` of $`L^2(\mu; E)` commutes with translations, hence with weak
derivatives ({name}`TauCeti.HasWeakFDerivOn.exists_lerayProjection`): if $`u \in L^2` has a weak
derivative $`\nabla u \in L^2`, then $`\mathbb{P}u` has the weak derivative
$`w \mapsto \mathbb{P}(\nabla u(w))`. Since $`\mathbb{P}u` is solenoidal, $`\mathbb{P}` maps
$`H^1(E; E)` into $`H^1_{\sigma}(E)`. This file packages it as a bounded operator
{forward}`TauCeti.SolenoidalW1p.lerayProjectionL`, $`H^1(E; E) \to_{L[\mathbb{R}]} H^1_{\sigma}(E)`,
and shows that it is onto, because it restricts to the identity on $`H^1_{\sigma}(E)`.

Boundedness follows from the closed graph theorem: $`\mathbb{P}u` is determined by its field, which
depends continuously on $`u` in $`L^2`
({name}`ContinuousLinearMap.exists_comp_eq_of_range_le_range`). The gradient energy does not
increase, $`\int \|\nabla \mathbb{P}u\|_{HS}^2 \le \int \|\nabla u\|_{HS}^2`
({forward}`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDerivL_lerayProjectionL_le`).

## Main declarations

* {forward}`TauCeti.SolenoidalW1p.lerayProjectionL`: the Leray projection a continuous
  $`\mathbb{R}`-linear map from $`H^1(E; E)` to $`H^1_{\sigma}(E)`.
* {forward}`TauCeti.SolenoidalW1p.topBaseL_subtypeₗᵢ_lerayProjectionL`: its field is the Leray
  projection of the field, and
  {forward}`TauCeti.SolenoidalW1p.apply_compLpL_weakFDerivL_lerayProjectionL`: its weak derivative
  in each direction is the Leray projection of that of the field, which follows from
  {forward}`TauCeti.SolenoidalW1p.hasWeakFDerivOn_lerayProjectionL`.
* {forward}`TauCeti.SolenoidalW1p.lerayProjectionL_subtypeₗᵢ`: it is the identity on
  $`H^1_{\sigma}(E)`, so {forward}`TauCeti.SolenoidalW1p.lerayProjectionL_surjective`: $`\mathbb{P}`
  maps $`H^1(E; E)` onto $`H^1_{\sigma}(E)`.
* {forward}`TauCeti.SolenoidalW1p.gelfandDual_prev_subtypeₗᵢ`: for $`v \in H^1_{\sigma}(E)` and
  $`w \in H^1(E; E)`, $`\int \langle v, w \rangle = \int \langle v, \mathbb{P}w \rangle`, as
  functionals on $`H^1(E; E)`.

## References

* G. P. Galdi, _An Introduction to the Mathematical Theory of the Navier–Stokes Equations_,
  2nd ed., Springer, 2011, Section III.1.
* R. Temam, _Navier–Stokes Equations: Theory and Numerical Analysis_, AMS Chelsea, 2001,
  Chapter I, §1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory TopologicalSpace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

namespace SolenoidalW1p

/-- The Leray projection of the field of an element of $`H^1(E; E)`, with a weak derivative, as an
element of $`H^1(E; E)`. -/
private def lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) :=
  WeakDerivStep.mkTop (lerayProjection μ (WeakDerivStep.topBaseL _ u))
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection.choose_spec.1

private theorem topBaseL_lerayProjectionAux
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (lerayProjectionAux u) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) :=
  WeakDerivStep.topBaseL_mkTop _ _ _

variable (μ) in
/-- The Leray projection of the field of $`u \in H^1(E; E)` is the field of an element of
$`H^1_{\sigma}(E)`. -/
private theorem range_lerayProjection_comp_topBaseL_le :
    ((lerayProjection μ).comp (WeakDerivStep.topBaseL
        (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))))).range ≤
      ((solenoidalLp E 2 μ).toSubmodule.subtypeL.comp (toLpL E 2 μ)).range := by
  rintro _ ⟨u, rfl⟩
  refine ⟨mk (lerayProjectionAux u) ?_, ?_⟩
  · rw [mem_solenoidalW1pSubmodule_iff, topBaseL_lerayProjectionAux]
    exact lerayProjection_apply_mem _
  · simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply]
    rw [coe_toLpL_apply, subtypeₗᵢ_mk, topBaseL_lerayProjectionAux]

variable (μ) in
/-- *The Leray projection on $`H^1`.* For a field $`u \in H^1(E; E)`, the Leray projection
$`\mathbb{P}u` lies in $`H^1_{\sigma}(E)`
({forward}`TauCeti.SolenoidalW1p.topBaseL_subtypeₗᵢ_lerayProjectionL`), and $`u \mapsto \mathbb{P}u`
is bounded from $`H^1(E; E)` to $`H^1_{\sigma}(E)` by the closed graph theorem
({name}`ContinuousLinearMap.exists_comp_eq_of_range_le_range`). -/
def lerayProjectionL :
    WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))) →L[ℝ]
      SolenoidalW1p E 2 μ :=
  (exists_comp_eq_of_range_le_range _ _ (Subtype.val_injective.comp toLpL_injective)
    (range_lerayProjection_comp_topBaseL_le μ)).choose

/-- *The field of $`\mathbb{P}u` is the Leray projection of the field of {lean}`u`.* -/
theorem topBaseL_subtypeₗᵢ_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    WeakDerivStep.topBaseL _ (subtypeₗᵢ E 2 μ (lerayProjectionL μ u)) =
      lerayProjection μ (WeakDerivStep.topBaseL _ u) := by
  rw [← coe_toLpL_apply]
  exact DFunLike.congr_fun (exists_comp_eq_of_range_le_range _ _
    (Subtype.val_injective.comp toLpL_injective)
    (range_lerayProjection_comp_topBaseL_le μ)).choose_spec u

/-- *$`\mathbb{P}u` has the weak derivative of its $`H^1_{\sigma}` class:* the Leray projection of
the field of $`u \in H^1(E; E)` has the weak derivative $`\nabla \mathbb{P}u` =
{name}`TauCeti.SolenoidalW1p.weakFDerivL` of $`\mathbb{P}u`. -/
theorem hasWeakFDerivOn_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    HasWeakFDerivOn μ ⊤ (lerayProjection μ (WeakDerivStep.topBaseL _ u))
      (weakFDerivL E 2 μ (lerayProjectionL μ u)) := by
  have h := WeakDerivStep.hasWeakFDerivOn_topBaseL _ (subtypeₗᵢ E 2 μ (lerayProjectionL μ u))
  rwa [topBaseL_subtypeₗᵢ_lerayProjectionL, ← weakFDerivL_apply] at h

/-- *The weak derivative of $`\mathbb{P}u` is the Leray projection of the weak derivative of
{lean}`u`*, in each direction {lean}`w`: $`\partial_w \mathbb{P}u = \mathbb{P}\,\partial_w u`. -/
theorem apply_compLpL_weakFDerivL_lerayProjectionL
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E)))))
    (w : E) :
    (ContinuousLinearMap.apply ℝ E w).compLpL 2 μ (weakFDerivL E 2 μ (lerayProjectionL μ u)) =
      lerayProjection μ ((ContinuousLinearMap.apply ℝ E w).compLpL 2 μ
        (WeakDerivStep.topWeakFDerivL _ u)) := by
  obtain ⟨D, hD, hDw⟩ := (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u).exists_lerayProjection
  have hae : ⇑(weakFDerivL E 2 μ (lerayProjectionL μ u)) =ᵐ[μ] D := by
    simpa using (hasWeakFDerivOn_lerayProjectionL u).ae_eq hD
  rw [← hDw, Lp.ext hae]

/-- *The Leray projection does not increase the gradient energy on $`H^1`:*
$`\int \|\nabla \mathbb{P}u\|_{HS}^2 \le \int \|\nabla u\|_{HS}^2`, with pointwise Hilbert–Schmidt
norms. -/
theorem integral_sq_hilbertSchmidtNorm_weakFDerivL_lerayProjectionL_le
    (u : WeakDerivStep μ ⊤ 2 (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))) :
    ∫ x, (weakFDerivL E 2 μ (lerayProjectionL μ u) x).hilbertSchmidtNorm ^ 2 ∂μ ≤
      ∫ x, (WeakDerivStep.topWeakFDerivL _ u x).hilbertSchmidtNorm ^ 2 ∂μ := by
  exact HasWeakFDerivOn.integral_sq_hilbertSchmidtNorm_lerayProjection_le
    (WeakDerivStep.hasWeakFDerivOn_topBaseL _ u) (hasWeakFDerivOn_lerayProjectionL u)

/-- *The Leray projection is the identity on $`H^1_{\sigma}`.* -/
theorem lerayProjectionL_subtypeₗᵢ (v : SolenoidalW1p E 2 μ) :
    lerayProjectionL μ (subtypeₗᵢ E 2 μ v) = v := by
  refine ext (WeakDerivStep.topBaseL_injective Function.injective_id ?_)
  rw [topBaseL_subtypeₗᵢ_lerayProjectionL, lerayProjection_eq_self_iff.2
    (mem_solenoidalW1pSubmodule_iff.1 v.subtypeₗᵢ_mem)]

/-- *The Leray projection maps $`H^1(E; E)` onto $`H^1_{\sigma}(E)`.* -/
theorem lerayProjectionL_surjective : Function.Surjective (lerayProjectionL μ) :=
  fun v ↦ ⟨subtypeₗᵢ E 2 μ v, lerayProjectionL_subtypeₗᵢ v⟩

/-- *The $`L^2` pairing with a solenoidal field factors through $`\mathbb{P}`.* For
$`v \in H^1_{\sigma}(E)`, the functional $`w \mapsto \int \langle v, w \rangle` on $`H^1(E; E)` is
the functional of {lean}`v` in the Gelfand triple
$`H^1_{\sigma}(E) \hookrightarrow L^2_{\sigma}(E) \hookrightarrow (H^1_{\sigma}(E))^*`, evaluated at
$`\mathbb{P}w`. -/
theorem gelfandDual_prev_subtypeₗᵢ (v : SolenoidalW1p E 2 μ) :
    (WeakDerivStep.prevL (ContinuousLinearMap.id ℝ (Lp E 2 (μ.restrict (⊤ : Opens E))))).gelfandDual
        (WeakDerivStep.prev _ (subtypeₗᵢ E 2 μ v)) =
      ((toLpL E 2 μ).gelfandDual (toLpL E 2 μ v)).comp (lerayProjectionL μ) := by
  ext w
  rw [comp_apply, gelfandDual_apply, gelfandDual_apply, Submodule.coe_inner, coe_toLpL_apply,
    coe_toLpL_apply, topBaseL_subtypeₗᵢ_lerayProjectionL, ← inner_lerayProjection_left_eq_right,
    lerayProjection_eq_self_iff.2 (mem_solenoidalW1pSubmodule_iff.1 v.subtypeₗᵢ_mem),
    WeakDerivStep.topBaseL_apply, WeakDerivStep.topBaseL_apply, LinearIsometryEquiv.inner_map_map,
    WeakDerivStep.prevL_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]

end SolenoidalW1p

end TauCeti
