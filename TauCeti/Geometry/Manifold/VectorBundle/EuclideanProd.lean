/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.EuclideanProd
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Riemannian
public import TauCeti.Geometry.Manifold.VectorBundle.ModelChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth vector bundles over a product read in Euclidean charts

Let $`M` and $`N` be manifolds modelled on $`\mathbb{k}^n` and $`\mathbb{k}^m`. Mathlib charts
$`M \times N` on the product model $`\mathbb{k}^n \times \mathbb{k}^m`, while
{name}`TauCeti.prodEuclideanChartedSpace` charts it on the single Euclidean space
$`\mathbb{k}^{n+m}`, as theories stated for manifolds modelled on $`\mathbb{R}^d` require; for
instance the classical pseudodifferential operators between bundles over a manifold charted on
$`\mathbb{R}^d`
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic")}`TauCeti.sectionClassicalPseudodifferentialOperators`).
This file shows that the smooth structure of a vector bundle over $`M \times N` does not depend on
which of the two atlases is used:

* a $`C^r` vector bundle over $`M \times N` for the product model is a $`C^r` vector bundle for the
  Euclidean charts ({forward}`ContMDiffVectorBundle.prodEuclideanChartedSpace`);
* a section of a fibre bundle over $`M \times N` is $`C^r` for the Euclidean charts exactly when it
  is $`C^r` for the product model
  ({forward}`TauCeti.contMDiff_section_prodEuclideanChartedSpace_iff`), so a $`C^r` section for the
  product model is one for the Euclidean charts
  ({forward}`ContMDiffSection.prodEuclideanChartedSpace`);
* a $`C^r` Riemannian bundle over $`M \times N` for the product model is a $`C^r` Riemannian bundle
  for the Euclidean charts ({forward}`IsContMDiffRiemannianBundle.prodEuclideanChartedSpace`).

In particular the complex external tensor product $`V \boxtimes W` of $`C^r` complex vector bundles
over real manifolds $`M` and $`N`, modelled on $`\mathbb{R}^n` and $`\mathbb{R}^m`, is a $`C^r`
vector bundle over $`M \times N` for the Euclidean charts
({forward}`ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace`), and if
the Hermitian metrics of $`V` and $`W` are $`C^r`, so is the tensor product Hermitian metric of
$`V \boxtimes W` for the Euclidean charts
({forward}`IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace`). This
is the bundle on which the external product of two elliptic operators acts.

All of these are the general change of model along a diffeomorphism of models
({name}`ContMDiffVectorBundle.chartedSpaceComp`,
{name}`Diffeomorph.contMDiff_section_chartedSpaceComp_iff`,
{name}`IsContMDiffRiemannianBundle.chartedSpaceComp`), applied to
{name}`TauCeti.finAddEquivProdSymmDiffeomorph`.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9
  (the external product of elliptic operators on $`V \boxtimes W` over $`M \times N`).
-/

public section

open Bundle TauCeti
open scoped Manifold ContDiff

variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ} {r : ℕ∞ω} {M N : Type*} [TopologicalSpace M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace 𝕜 (Fin n)) M]
  [ChartedSpace (EuclideanSpace 𝕜 (Fin m)) N]

section VectorBundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- A $`C^r` vector bundle over $`M \times N` for the product model
$`\mathbb{k}^n \times \mathbb{k}^m` is a $`C^r` vector bundle for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{k}^{n+m}`. -/
theorem ContMDiffVectorBundle.prodEuclideanChartedSpace
    [ContMDiffVectorBundle r F V
      (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))] :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    ContMDiffVectorBundle r F V 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))) := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact ContMDiffVectorBundle.chartedSpaceComp (finAddEquivProdSymmDiffeomorph r)

end VectorBundle

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  {s : ∀ x, V x}

/-- A section of a fibre bundle over $`M \times N` is $`C^r` at a point for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` exactly when it is $`C^r` there for the product model. -/
theorem contMDiffAt_section_prodEuclideanChartedSpace_iff {x₀ : M × N} :
    (letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     ContMDiffAt 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
       (𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))).prod 𝓘(𝕜, F)) r
       (fun x ↦ TotalSpace.mk' F x (s x)) x₀) ↔
      ContMDiffAt (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
        ((𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))).prod 𝓘(𝕜, F)) r
        (fun x ↦ TotalSpace.mk' F x (s x)) x₀ := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact (finAddEquivProdSymmDiffeomorph r).contMDiffAt_section_chartedSpaceComp_iff

/-- A section of a fibre bundle over $`M \times N` is $`C^r` for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` exactly when it is $`C^r` for the product model. -/
theorem contMDiff_section_prodEuclideanChartedSpace_iff :
    (letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
     ContMDiff 𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m)))
       (𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))).prod 𝓘(𝕜, F)) r
       (fun x ↦ TotalSpace.mk' F x (s x))) ↔
      ContMDiff (𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)))
        ((𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m))).prod 𝓘(𝕜, F)) r
        (fun x ↦ TotalSpace.mk' F x (s x)) :=
  forall_congr' fun _ ↦ contMDiffAt_section_prodEuclideanChartedSpace_iff

end TauCeti

namespace ContMDiffSection

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M × N → Type*}
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]

/-- A $`C^r` section of a fibre bundle over $`M \times N` for the product model
$`\mathbb{k}^n \times \mathbb{k}^m`, read as a $`C^r` section for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{k}^{n+m}`
({name}`TauCeti.contMDiff_section_prodEuclideanChartedSpace_iff`). -/
def prodEuclideanChartedSpace
    (σ : Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)); F, V⟯) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin (n + m))); F, V⟯ :=
  letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
  ⟨σ, contMDiff_section_prodEuclideanChartedSpace_iff.2 σ.contMDiff⟩

/-- A section read in the Euclidean charts has the same values. -/
@[simp]
theorem prodEuclideanChartedSpace_apply
    (σ : Cₛ^r⟮𝓘(𝕜, EuclideanSpace 𝕜 (Fin n)).prod 𝓘(𝕜, EuclideanSpace 𝕜 (Fin m)); F, V⟯)
    (p : M × N) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := 𝕜) (n := n) (m := m) (M := M) (N := N)
    σ.prodEuclideanChartedSpace p = σ p :=
  (rfl)

end ContMDiffSection

section Riemannian

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {U : M × N → Type*}
  [TopologicalSpace (TotalSpace G U)] [∀ x, NormedAddCommGroup (U x)]
  [∀ x, InnerProductSpace ℝ (U x)] [FiberBundle G U] [VectorBundle ℝ G U]

/-- A $`C^r` Riemannian bundle over $`M \times N` for the product model
$`\mathbb{R}^n \times \mathbb{R}^m` is a $`C^r` Riemannian bundle for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{R}^{n+m}`. -/
theorem IsContMDiffRiemannianBundle.prodEuclideanChartedSpace
    [IsContMDiffRiemannianBundle
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) r G U] :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) r G U := by
  rw [prodEuclideanChartedSpace_eq_chartedSpaceComp r]
  exact IsContMDiffRiemannianBundle.chartedSpaceComp (finAddEquivProdSymmDiffeomorph r)

end Riemannian

section ExternalTensor

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
  [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, TopologicalSpace (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℂ G W]

/-- *The complex external tensor product over a product read in Euclidean charts.* For finite-rank
complex vector bundles {lean}`V` over {lean}`M` and {lean}`W` over {lean}`N`, modelled on
$`\mathbb{R}^n` and $`\mathbb{R}^m`, whose underlying real bundles are $`C^r`, the complex external
tensor product $`V \boxtimes W`, with its real structure obtained by restricting scalars, is a
$`C^r` vector bundle over $`M \times N` for the Euclidean charts
{name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{R}^{n+m}`. -/
theorem ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] [∀ y, Module ℝ (W y)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle r F V 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
    [ContMDiffVectorBundle r G W 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]
    [∀ p, Module ℝ (ExternalTensor ℂ V W p)] [∀ p, IsScalarTower ℝ ℂ (ExternalTensor ℂ V W p)] :
    let : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    ContMDiffVectorBundle r (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) := by
  intro _
  have : ContMDiffVectorBundle r (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars
  exact ContMDiffVectorBundle.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m)

end ExternalTensor

section ExternalTensorRiemannian

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, FiniteDimensional ℂ (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle r F V 𝓘(ℝ, EuclideanSpace ℝ (Fin n))]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℂ (W y)]
  [∀ y, FiniteDimensional ℂ (W y)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle r G W 𝓘(ℝ, EuclideanSpace ℝ (Fin m))]

/-- *The Hermitian metric of a complex external tensor product in Euclidean charts.* If the
Hermitian metrics of complex bundles {lean}`V` over {lean}`M` and {lean}`W` over {lean}`N`, modelled
on $`\mathbb{R}^n` and $`\mathbb{R}^m`, are $`C^r`, in the sense that their real parts are $`C^r`
Riemannian metrics, then so is the tensor product metric of the complex external tensor product
$`V \boxtimes W` over $`M \times N`, with its real structure obtained by restricting scalars, for
the Euclidean charts {name}`TauCeti.prodEuclideanChartedSpace` on $`\mathbb{R}^{n+m}`. -/
theorem IsContMDiffRiemannianBundle.externalTensor_rclikeToReal_prodEuclideanChartedSpace
    (hV : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (V x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) r F V)
    (hW : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (W y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) r G W) :
    letI := TauCeti.prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := m) (M := M) (N := N)
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
    IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + m))) r (ProjectiveTensor ℂ F G)
      (ExternalTensor ℂ V W) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let := fun p ↦ InnerProductSpace.rclikeToReal ℂ (ExternalTensor ℂ V W p)
  have := ExternalTensor.isContMDiffRiemannianBundle_rclikeToReal hV hW
  exact IsContMDiffRiemannianBundle.prodEuclideanChartedSpace

end ExternalTensorRiemannian
