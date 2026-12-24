/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth vector bundles under a change of model

Let $`I` be a model with corners on a normed space $`E` and $`e : E \simeq_{L[\Bbbk]} E'` a
continuous linear equivalence. The model {name}`ModelWithCorners.transContinuousLinearEquiv` of
$`I` and $`e` reads the same charts of a manifold $`M` in $`E'` instead of $`E`, so the identity of
$`M` is a diffeomorphism between the two models
({name}`ContinuousLinearEquiv.toTransContinuousLinearEquiv`).

A $`C^n` vector bundle for $`I` is therefore a $`C^n` vector bundle for
{name}`ModelWithCorners.transContinuousLinearEquiv` of $`I` and $`e`
({forward}`ContMDiffVectorBundle.transContinuousLinearEquiv`), since its coordinate changes are the
same maps.

More generally, let $`\Phi : H \simeq_{m}^{n} H'` (with respect to the models $`I` and $`I'`) be a
$`C^n` diffeomorphism of model spaces, and chart the base $`M` on $`H'` by following each of its
charts with $`\Phi` ({name}`Homeomorph.chartedSpaceComp`). The identity of $`M` is a diffeomorphism
between the two atlases ({name}`Diffeomorph.chartedSpaceCompDiffeomorph`), and the trivializations
of a fibre bundle over $`M` do not involve the charts of $`M`. So the smooth structure of a vector
bundle over $`M` survives the change of atlas:

* a $`C^n` vector bundle for $`I` is a $`C^n` vector bundle for $`I'`
  ({forward}`ContMDiffVectorBundle.chartedSpaceComp`);
* a section of a fibre bundle over $`M` is $`C^n` for $`I'` exactly when it is $`C^n` for $`I`
  ({forward}`Diffeomorph.contMDiffAt_section_chartedSpaceComp_iff`,
  {forward}`Diffeomorph.contMDiff_section_chartedSpaceComp_iff`);
* a $`C^n` Riemannian bundle for $`I` is a $`C^n` Riemannian bundle for $`I'`
  ({forward}`IsContMDiffRiemannianBundle.chartedSpaceComp`), its fibre metric being a section of the
  bundle of bilinear forms on the fibres.

For instance, the product $`M \times N` of manifolds modelled on $`\mathbb{R}^n` and $`\mathbb{R}^m`
is charted on $`\mathbb{R}^{n+m}` by
{name (scope := "TauCeti.Geometry.Manifold.Instances.EuclideanProd")}`TauCeti.prodEuclideanChartedSpace`,
the product charts followed by a diffeomorphism of models; smooth vector bundles over $`M \times N`,
such as external tensor products, stay smooth for these charts.
-/

public section

open Bundle
open scoped ContDiff Manifold

variable {𝕜 E E' H : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  (e : E ≃L[𝕜] E') {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] {n : ℕ∞ω}

/-- A $`C^n` vector bundle for the model {lean}`I` is a $`C^n` vector bundle for the model
{lean}`I.transContinuousLinearEquiv e`: the coordinate changes are the same maps, and the identity
of the base is a diffeomorphism between the two models. -/
instance ContMDiffVectorBundle.transContinuousLinearEquiv [h : ContMDiffVectorBundle n F V I] :
    ContMDiffVectorBundle n F V (I.transContinuousLinearEquiv e) where
  contMDiffOn_coordChangeL t t' _ _ :=
    e.contMDiffOn_transContinuousLinearEquiv_left.2 (h.contMDiffOn_coordChangeL t t')

section Diffeomorph

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} (Φ : H ≃ₘ^n⟮I, I''⟯ H'')

/-- A $`C^n` vector bundle for the model {lean}`I` is a $`C^n` vector bundle for the charts of the
base followed by a $`C^n` diffeomorphism of models {lean}`Φ : H ≃ₘ^n⟮I, I''⟯ H''`
({name}`Homeomorph.chartedSpaceComp`): the coordinate changes are the same maps, and the identity of
the base is a diffeomorphism between the two atlases. -/
theorem ContMDiffVectorBundle.chartedSpaceComp [h : ContMDiffVectorBundle n F V I] :
    letI := Φ.toHomeomorph.chartedSpaceComp M
    ContMDiffVectorBundle n F V I'' :=
  letI := Φ.toHomeomorph.chartedSpaceComp M
  ⟨fun t t' _ _ ↦ Φ.contMDiffOn_chartedSpaceComp_left_iff.2 (h.contMDiffOn_coordChangeL t t')⟩

end Diffeomorph

namespace Diffeomorph

variable {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} (Φ : H ≃ₘ^n⟮I, I''⟯ H'')
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {W : M → Type*}
  [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)] [FiberBundle F' W]
  {s : ∀ x, W x}

/-- Changing the model space of the base {lean}`M` along a $`C^n` diffeomorphism of models
{lean}`Φ : H ≃ₘ^n⟮I, I''⟯ H''` leaves $`C^n` smoothness at {lean}`x₀` of a section {lean}`s` of a
fibre bundle over {lean}`M` unchanged. -/
theorem contMDiffAt_section_chartedSpaceComp_iff {x₀ : M} :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiffAt I'' (I''.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (s x)) x₀) ↔
      ContMDiffAt I (I.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (s x)) x₀ := by
  -- Both sides are read in the trivialization at `x₀`, which does not involve the charts of `M`.
  -- The characterization for the charts of `M` is stated before the charts on `H''` are installed.
  have h := contMDiffAt_section_iff (IB := I) (n := n) (F := F') (E := W) (s := s) x₀
  let := Φ.toHomeomorph.chartedSpaceComp M
  exact (contMDiffAt_section_iff x₀).trans (Φ.contMDiffAt_chartedSpaceComp_left_iff.trans h.symm)

/-- Changing the model space of the base {lean}`M` along a $`C^n` diffeomorphism of models
{lean}`Φ : H ≃ₘ^n⟮I, I''⟯ H''` leaves $`C^n` smoothness of a section {lean}`s` of a fibre bundle
over {lean}`M` unchanged. -/
theorem contMDiff_section_chartedSpaceComp_iff :
    (letI := Φ.toHomeomorph.chartedSpaceComp M
     ContMDiff I'' (I''.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (s x))) ↔
      ContMDiff I (I.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (s x)) :=
  forall_congr' fun _ ↦ Φ.contMDiffAt_section_chartedSpaceComp_iff

end Diffeomorph

section Riemannian

variable {EB HB EB' HB' : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  [NormedAddCommGroup EB'] [NormedSpace ℝ EB'] [TopologicalSpace HB']
  {IB : ModelWithCorners ℝ EB HB} {IB' : ModelWithCorners ℝ EB' HB'}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U : B → Type*} [TopologicalSpace (TotalSpace G U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle G U] [VectorBundle ℝ G U]

/-- A $`C^n` Riemannian bundle for the model {lean}`IB` is a $`C^n` Riemannian bundle for the charts
of the base followed by a $`C^n` diffeomorphism of models {lean}`Φ : HB ≃ₘ^n⟮IB, IB'⟯ HB'`
({name}`Homeomorph.chartedSpaceComp`): its fibre metric is a section of the bundle of bilinear forms
on the fibres, whose smoothness does not depend on the atlas. -/
theorem IsContMDiffRiemannianBundle.chartedSpaceComp (Φ : HB ≃ₘ^n⟮IB, IB'⟯ HB')
    [h : IsContMDiffRiemannianBundle IB n G U] :
    letI := Φ.toHomeomorph.chartedSpaceComp B
    IsContMDiffRiemannianBundle IB' n G U := by
  let := Φ.toHomeomorph.chartedSpaceComp B
  obtain ⟨g, hg, hinner⟩ := h.exists_contMDiff
  exact ⟨g, Φ.contMDiff_section_chartedSpaceComp_iff.2 hg, hinner⟩

end Riemannian
