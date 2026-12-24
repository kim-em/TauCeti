/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Geometry.Manifold.ExtChartAt.Image
public import TauCeti.Geometry.Manifold.Measure.Atlas
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Measurable differential coefficients of a map between manifolds

Let $`u : M \to N` be a map between manifolds modelled on real normed spaces $`E` and $`E'`, and let
$`Du(x)`, a continuous $`\mathbb{R}`-linear map from $`T_xM` to $`T_{u(x)}N`, be a family of linear
maps along $`u`, such as a candidate weak differential. The family need not be continuous, nor $`u`,
so $`Du` is not a section of a continuous bundle over $`M`. Its _coefficients_ in a source chart
$`\varphi = \operatorname{extChartAt}(I, x_0)` and a target chart
$`\psi = \operatorname{extChartAt}(J, y_0)` are the maps
$`y \mapsto d\psi_{u(\varphi^{-1}(y))} \circ Du(\varphi^{-1}(y)) \circ d\varphi^{-1}_y : E \to_{L[\mathbb{R}]} E'`
({name}`TauCeti.chartTangentHom` at the preferred charts), read on the part of the target of
$`\varphi` that is mapped into the source of $`\psi`. This set need not be open. The family is
_chart measurable_, {forward}`TauCeti.IsChartMeasurableMFDeriv` applied to $`I`, $`J`, $`u` and
$`Du`, when every such coefficient map is almost everywhere strongly measurable on that set for the
measure {name (full := MeasureTheory.MeasureSpace.volume)}`volume` on the model.

* Changing $`Du` on a null set of $`M` ({name}`TauCeti.Manifold.ae`) keeps chart measurability
  ({forward}`TauCeti.IsChartMeasurableMFDeriv.congr_ae`).
* For maps between normed spaces seen as manifolds over themselves, chart measurability is almost
  everywhere strong measurability of $`Du`
  ({forward}`TauCeti.isChartMeasurableMFDeriv_modelWithCornersSelf_iff`).
* On a boundaryless source, the differential of a $`C^1` map is chart measurable
  ({forward}`ContMDiff.isChartMeasurableMFDeriv_mfderiv`): its coefficients are the derivatives of
  the coordinate expressions $`\psi \circ u \circ \varphi^{-1}`, continuous on the open set where
  they are read.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (measurability on a
  manifold, defined in charts).
-/

public section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {u : M → N}
  {Du Du' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)}

variable [MeasureSpace E]

variable (I J) in
/-- A family $`Du(x)`, a continuous $`\mathbb{R}`-linear map from $`T_xM` to $`T_{u(x)}N`, along
{lean}`u` is _chart measurable_ when, in the preferred charts $`\operatorname{chartAt}(H, x_0)` and
$`\operatorname{chartAt}(H', y_0)`, for every $`x_0 : M` and $`y_0 : N`, its coefficients are almost
everywhere strongly measurable, for the measure {name}`volume` on the model, on the set of points of
the source chart target that {lean}`u` maps into the target chart source. -/
def IsChartMeasurableMFDeriv (u : M → N)
    (Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)) : Prop :=
  ∀ (x₀ : M) (y₀ : N),
    AEStronglyMeasurable (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du)
      (volume.restrict (chartPreimageDomain I J x₀ y₀ u))

/-- Unfolding characterization of {name}`IsChartMeasurableMFDeriv`. -/
theorem isChartMeasurableMFDeriv_iff :
    IsChartMeasurableMFDeriv I J u Du ↔ ∀ (x₀ : M) (y₀ : N),
      AEStronglyMeasurable (chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u Du)
        (volume.restrict (chartPreimageDomain I J x₀ y₀ u)) :=
  Iff.rfl

/-- For maps between normed spaces seen as manifolds over themselves, a family along {lean}`u` is
chart measurable exactly when it is almost everywhere strongly measurable. -/
theorem isChartMeasurableMFDeriv_modelWithCornersSelf_iff {u : E → E'}
    {Du : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') (u x)} :
    IsChartMeasurableMFDeriv 𝓘(ℝ, E) 𝓘(ℝ, E') u Du ↔
      AEStronglyMeasurable (β := E →L[ℝ] E') Du volume := by
  have hcoeff (x₀ : E) (y₀ : E') :
      chartTangentHom 𝓘(ℝ, E) 𝓘(ℝ, E') (chartAt E x₀) (chartAt E' y₀) u Du = Du := by
    ext y v
    simp only [chartAt_self_eq, chartTangentHom_refl, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    -- Both sides are now `Du y v`, typed in `TangentSpace 𝓘(ℝ, E') (u y)` on the left and in `E'`
    -- on the right, where the statement of `hcoeff` reads `Du` as a map into `E →L[ℝ] E'`. The
    -- types agree only by the definition of `TangentSpace`, the identification the statement
    -- itself makes, so the goal is closed by `rfl`.
    rfl
  have hdom (x₀ : E) (y₀ : E') : chartPreimageDomain 𝓘(ℝ, E) 𝓘(ℝ, E') x₀ y₀ u = univ := by
    ext; simp
  simp only [isChartMeasurableMFDeriv_iff, hcoeff, hdom, Measure.restrict_univ, forall_const]

/-! ### Almost-everywhere changes and $`C^1` maps -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

/-- Changing a family along {lean}`u` on a null set of {lean}`M` keeps chart measurability. -/
theorem IsChartMeasurableMFDeriv.congr_ae (hDu : IsChartMeasurableMFDeriv I J u Du)
    (h : ∀ᶠ x in Manifold.ae I M, Du x = Du' x) : IsChartMeasurableMFDeriv I J u Du' :=
  fun x₀ y₀ ↦ by
  have hae := Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x₀) volume
  refine (hDu x₀ y₀).congr (ae_restrict_of_ae_restrict_of_subset
    (fun y hy ↦ (mem_chartPreimageDomain.1 hy).1) ?_)
  refine (ae_restrict_iff' (measurableSet_extChartAt_target x₀)).2 ?_
  filter_upwards [hae] with y hy hyt
  have hy' : Du ((extChartAt I x₀).symm y) = Du' ((extChartAt I x₀).symm y) := hy hyt
  exact chartTangentHom_congr hy'

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- On a boundaryless source, the differential of a $`C^1` map is chart measurable: its coefficients
in a pair of preferred charts are the derivatives of the coordinate expression
$`\psi \circ u \circ \varphi^{-1}`, which are continuous on the open set where they are read. -/
theorem _root_.ContMDiff.isChartMeasurableMFDeriv_mfderiv [I.Boundaryless] [IsManifold J 1 N]
    (hu : ContMDiff I J 1 u) : IsChartMeasurableMFDeriv I J u (fun x ↦ mfderiv I J u x) :=
  fun x₀ y₀ ↦ by
  set φ := extChartAt I x₀
  set ψ := extChartAt J y₀
  have hΩ : IsOpen (chartPreimageDomain I J x₀ y₀ u) :=
    isOpen_chartPreimageDomain hu.continuous x₀ y₀
  -- The coordinate expression is `C¹` on the open set where the coefficients are read.
  have hC1 : ContDiffOn ℝ 1 (ψ ∘ u ∘ φ.symm) (chartPreimageDomain I J x₀ y₀ u) :=
    ((contMDiff_iff.1 hu).2 x₀ y₀).mono fun _ hy ↦ mem_chartPreimageDomain.1 hy
  -- Its derivative is the coefficient map, by the chain rule.
  have hcoeff : ∀ y ∈ chartPreimageDomain I J x₀ y₀ u, fderiv ℝ (ψ ∘ u ∘ φ.symm) y =
      chartTangentHom I J (chartAt H x₀) (chartAt H' y₀) u (fun x ↦ mfderiv I J u x) y := by
    intro y hy
    rw [mem_chartPreimageDomain, extChartAt_source] at hy
    have hz : y ∈ interior (extChartAt I x₀).target := by
      rw [(isOpen_extChartAt_target (I := I) x₀).interior_eq]; exact hy.1
    exact (chartTangentHom_mfderiv (IsManifold.chart_mem_maximalAtlas x₀)
      (IsManifold.chart_mem_maximalAtlas y₀) hz hy.2 (hu.mdifferentiableAt one_ne_zero)).symm
  refine ((hC1.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable
    hΩ.measurableSet).congr ?_
  exact ae_restrict_of_forall_mem hΩ.measurableSet hcoeff

end Atlas

end TauCeti
