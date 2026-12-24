/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak derivatives in charts under changes of chart

Let $`X` be a $`C^1` manifold modelled on a finite-dimensional real space $`E` with Haar
{name (full := MeasureTheory.MeasureSpace.volume)}`volume`, and $`u : X \to M` a map into a manifold
$`M` with a family $`du(x)`, a continuous $`\mathbb{R}`-linear map from $`T_xX` to $`T_{u(x)}M`. The
chart expression of $`du` in charts $`\varphi` of $`X` and $`\psi` of $`M` is
{name}`TauCeti.chartTangentHom` applied to $`J`, $`I`, $`φ`, $`ψ`, $`u` and $`du`. This file shows
that the property of being a weak derivative of the chart representative
$`\operatorname{extend}(\psi, I) \circ u \circ \operatorname{extend}(\varphi, J)^{-1}` is preserved
by changing the source chart and by postcomposing with a $`C^1` map read in target charts.

## Main declarations

* {forward}`TauCeti.hasWeakFDerivOn_comp_chart_transition`: change of source chart, by the change of
  variables along the transition map.
* {forward}`TauCeti.hasWeakFDerivOn_extend_comp`: the weak chain rule in charts, for a continuous
  representative and a boundaryless target.
-/

public section

open Function MeasureTheory Set TopologicalSpace
open scoped Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {H' : Type*} [TopologicalSpace H'] {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
  {J : ModelWithCorners ℝ E H'}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {H'' : Type*} [TopologicalSpace H''] {I' : ModelWithCorners ℝ F' H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N]
  {u : X → M} {du : ∀ x : X, TangentSpace J x →L[ℝ] TangentSpace I (u x)}

/-- *Change of source chart.* If the chart expression of {lean}`du` in charts {lean}`φ` of {lean}`X`
and {lean}`ψ` of {lean}`M` is a weak derivative of the representative
{lean}`ψ.extend I ∘ u ∘ (φ.extend J).symm` on {lean}`U`, and {lean}`φ'` is another chart of the
$`C^1` maximal atlas of {lean}`X`, then the chart expression of {lean}`du` in {lean}`φ'` and
{lean}`ψ` is a weak derivative of the representative in these charts on every open {lean}`W` inside
the interior of the overlap that the transition map {lean}`φ.extend J ∘ (φ'.extend J).symm` sends
into {lean}`U`. -/
theorem hasWeakFDerivOn_comp_chart_transition
    {φ φ' : OpenPartialHomeomorph X H'} (hφ : φ ∈ IsManifold.maximalAtlas J 1 X)
    (hφ' : φ' ∈ IsManifold.maximalAtlas J 1 X) (ψ : OpenPartialHomeomorph M H) {U W : Opens E}
    (hU : HasWeakFDerivOn volume U (ψ.extend I ∘ u ∘ (φ.extend J).symm)
      (chartTangentHom J I φ ψ u du))
    (hW : (W : Set E) ⊆ interior ((φ'.extend J).target ∩ (φ'.extend J).symm ⁻¹' φ.source))
    (hmaps : MapsTo (φ.extend J ∘ (φ'.extend J).symm) W U) :
    HasWeakFDerivOn volume W (ψ.extend I ∘ u ∘ (φ'.extend J).symm)
      (chartTangentHom J I φ' ψ u du) := by
  have hsrc : (W : Set E) ⊆ (J.extendCoordChange φ' φ).source := by
    rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source,
      φ.extend_source]; exact hW.trans interior_subset
  refine ((hU.comp_contDiffOn_diffeo ((J.contDiffOn_extendCoordChange hφ' hφ).mono hsrc)
    (fun w hw ↦ J.det_fderiv_extendCoordChange_ne_zero one_ne_zero hφ' hφ (hW hw))
    hmaps).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    simp only [Function.comp_apply, ModelWithCorners.extendCoordChange, PartialEquiv.trans_apply,
      φ.extend_left_inv (interior_subset (hW hw)).2]
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact chartTangentHom_comp_fderiv_transition hφ hφ' ψ du (hW hw)

/-- *Weak chain rule in charts.* Let {lean}`M` be boundaryless, {lean}`ψ` and {lean}`ψ'` charts of
the $`C^1` maximal atlases of {lean}`M` and {lean}`N`, and $`f : M \to N` a map that is $`C^1` on an
open set {lean}`t`. If the chart expression of {lean}`du` in charts {lean}`φ` of {lean}`X` and
{lean}`ψ` is a weak derivative of the continuous representative
{lean}`ψ.extend I ∘ u ∘ (φ.extend J).symm` on {lean}`W`, and {lean}`u` maps the points of {lean}`W`
into {lean}`ψ.source ∩ t` with images in {lean}`ψ'.source` under {lean}`f`, then the chart
expression of {lean}`fun x ↦ mfderiv I I' f (u x) ∘L du x` in {lean}`φ` and {lean}`ψ'` is a weak
derivative of the representative of $`f \circ u` on {lean}`W`. -/
theorem hasWeakFDerivOn_extend_comp [I.Boundaryless] [CompleteSpace F']
    {φ : OpenPartialHomeomorph X H'} {ψ : OpenPartialHomeomorph M H}
    (hψ : ψ ∈ IsManifold.maximalAtlas I 1 M) {ψ' : OpenPartialHomeomorph N H''}
    (hψ' : ψ' ∈ IsManifold.maximalAtlas I' 1 N) {f : M → N} {t : Set M}
    (hf : ContMDiffOn I I' 1 f t) (ht : IsOpen t) {W : Opens E}
    (hW : HasWeakFDerivOn volume W (ψ.extend I ∘ u ∘ (φ.extend J).symm)
      (chartTangentHom J I φ ψ u du))
    (huc : ContinuousOn (ψ.extend I ∘ u ∘ (φ.extend J).symm) W)
    (hmaps : MapsTo (u ∘ (φ.extend J).symm) W (ψ.source ∩ (t ∩ f ⁻¹' ψ'.source))) :
    HasWeakFDerivOn volume W (ψ'.extend I' ∘ (f ∘ u) ∘ (φ.extend J).symm)
      (chartTangentHom J I' φ ψ' (f ∘ u) (fun x ↦ (mfderiv I I' f (u x)).comp (du x))) := by
  refine ((hW.contDiffOn_comp huc
    (ψ.isOpen_extend_target_inter_preimage
      (hf.continuousOn.isOpen_inter_preimage ht ψ'.open_source))
    (ψ.contDiffOn_extend_comp hψ hψ' hf) fun w hw ↦
    ⟨(ψ.extend I).map_source ((ψ.extend_source (I := I)).symm ▸ (hmaps hw).1),
      by rw [mem_preimage, Function.comp_apply, ψ.extend_left_inv (I := I) (hmaps hw).1]
         exact (hmaps hw).2⟩).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact congrArg (ψ'.extend I' ∘ f) (ψ.extend_left_inv (I := I) (hmaps hw).1)
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with w hw
    exact fderiv_extend_comp_chartTangentHom hψ hψ' hf ht du (hmaps hw)

end TauCeti
