/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.Banach
public import TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Smooth bundle maps acting on the bundle Bessel-potential spaces

Let $`1 < p < \infty`, and let $`\Phi x : V x \to W x` be a smooth section of the hom bundle
$`\operatorname{Hom}(V, W)` between smooth real vector bundles over a boundaryless manifold. It acts
on the distributional sections of $`V` ({name}`TauCeti.BundleDistribution.mapCLM`), and this file
shows that it maps the Bessel-potential space $`H^{s,p}(V)` continuously into $`H^{s,p}(W)` for
every real $`s` ({forward}`TauCeti.SquareChartPartition.besselPotentialMapCLM`). Here $`H^{s,p}` is
the space {name}`TauCeti.SquareChartPartition.besselPotentialSpace` of a square chart partition of
the dual density bundle, which does not depend on the partition up to isomorphism. The integer-order
action on the finite-atlas Sobolev spaces $`W^{k,p}` is
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap")}`TauCeti.SobolevSection.bundleMapL`,
in {module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap`.

This is the case of dual density tests of a more general statement. A smooth bundle map $`\phi` from
$`V_1` to $`V_2` acts on bundle tests ({name}`TauCeti.BundleTest.mapCLM`), and its transpose
$`T \mapsto T \circ \phi` sends functionals on the tests of $`V_2` to functionals on the tests of
$`V_1`. It maps the Bessel-potential space $`H^{s,p}` of a square chart partition of $`V_2`
continuously into that of a square chart partition of $`V_1`
({forward}`TauCeti.SquareChartPartition.besselPotentialMapDual`), and if $`\phi` is a smooth bundle
isomorphism this is an isomorphism of Banach spaces
({forward}`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`). The action of $`\Phi` on
distributional sections is the transpose of precomposition $`\tau \mapsto \tau \circ \Phi` of dual
density tests ({name}`TauCeti.BundleDistribution.mapCLM_eq_localOperatorDualCLM`).

The argument is local. The transpose $`T \circ \phi` is $`H^{s,p}` near every point where $`T` is
({name}`TauCeti.BundleTest.IsLocallyMemSobolevAt.localOperatorDualCLM_mapLinearMap`, in
{module}`TauCeti.Geometry.Manifold.VectorBundle.Section.LocalSobolev.BundleMap`): in a chart and two
frames its components are finite sums of smooth multiples of the components of $`T`
({name}`TauCeti.BundleTest.IsLocallyAt.localOperatorDualCLM_mapLinearMap`). Being $`H^{s,p}` with
respect to a square chart partition is being $`H^{s,p}` near every point
({name}`TauCeti.SquareChartPartition.memBesselPotential_iff_forall_isLocallyMemSobolevAt`), so the
transpose preserves it for any two partitions
({forward}`TauCeti.SquareChartPartition.MemBesselPotential.localOperatorDualCLM_mapLinearMap`).

Continuity needs no Sobolev estimate. The induced linear map between the two Banach spaces has a
closed graph, since the functional represented by an element depends continuously on it, test by
test ({name}`TauCeti.SquareChartPartition.continuous_besselPotentialToDistribution_apply`), so the
closed graph theorem applies ({name}`LinearMap.continuous_of_injective_comp_eq`), as for the
identification of the spaces of two partitions
({name}`TauCeti.SquareChartPartition.besselPotentialSpaceCongr`).

## Main declarations

* {forward}`TauCeti.SquareChartPartition.MemBesselPotential.localOperatorDualCLM_mapLinearMap` and
  {forward}`TauCeti.SquareChartPartition.memBesselPotential_localOperatorDualCLM_mapLinearMap_iff`:
  transposes by smooth bundle maps preserve $`H^{s,p}` with respect to square chart partitions, and
  do not change it for bundle maps with a smooth right inverse.
* {forward}`TauCeti.SquareChartPartition.besselPotentialMapDual`: the transpose of a smooth bundle
  map as a continuous linear map between Bessel-potential spaces, and
  {forward}`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`, the isomorphism induced by a
  smooth bundle isomorphism.
* {forward}`TauCeti.SquareChartPartition.MemBesselPotential.mapCLM`: a smooth section of
  $`\operatorname{Hom}(V, W)` maps $`H^{s,p}` distributional sections of $`V` to $`H^{s,p}`
  distributional sections of $`W`.
* {forward}`TauCeti.SquareChartPartition.besselPotentialMapCLM`: its action
  a continuous $`\mathbb{R}`-linear map from $`H^{s,p}(V)` to $`H^{s,p}(W)`, with
  {forward}`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapCLM`.

## References

* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions with values in vector bundles, and their multiplication by
  smooth bundle maps).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold CompactConvergenceCLM ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [LindelofSpace M]
  {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Transposes of bundle maps on tests -/

section Transpose

variable {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ I]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ I]
  {ι κ : Type*} [Fintype ι] [Fintype κ] (A : SquareChartPartition ι I F₂ V₂)
  (B : SquareChartPartition κ I F₁ V₁)
  {ϕ : ∀ x, V₁ x →ₗ[ℝ] V₂ x}
  (hϕ : ContMDiff (I.prod 𝓘(ℝ, F₁)) (I.prod 𝓘(ℝ, F₂)) ∞
    (fun p : TotalSpace F₁ V₁ ↦ (⟨p.proj, ϕ p.proj p.snd⟩ : TotalSpace F₂ V₂)))
  {ψ : ∀ x, V₂ x →ₗ[ℝ] V₁ x}
  (hψ : ContMDiff (I.prod 𝓘(ℝ, F₂)) (I.prod 𝓘(ℝ, F₁)) ∞
    (fun p : TotalSpace F₂ V₂ ↦ (⟨p.proj, ψ p.proj p.snd⟩ : TotalSpace F₁ V₁)))
  (hϕψ : ∀ x v, ϕ x (ψ x v) = v)
  {T : BundleTest I F₂ V₂ →L_c[ℝ] ℝ}

namespace SquareChartPartition

open BundleTest

variable {A} in
include hϕ in
/-- Let $`1 < p < \infty`. If a functional {lean}`T` on the bundle tests of {lean}`V₂` is $`H^{s,p}`
with respect to a square chart partition of {lean}`V₂`, its transpose $`T \circ \phi` by a smooth
bundle map {lean}`ϕ` is $`H^{s,p}` with respect to every square chart partition {lean}`B` of
{lean}`V₁`. -/
theorem MemBesselPotential.localOperatorDualCLM_mapLinearMap (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) :=
  (B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).2 fun x ↦
    ((A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top).1 hT x
      ).localOperatorDualCLM_mapLinearMap hϕ hp hp_top

include hψ hϕψ in
/-- Let $`1 < p < \infty`. If the smooth bundle map {lean}`ϕ` has a smooth fibrewise right inverse,
the transpose $`T \circ \phi` is $`H^{s,p}` with respect to a square chart partition {lean}`B` of
{lean}`V₁` exactly when {lean}`T` is $`H^{s,p}` with respect to a square chart partition {lean}`A`
of {lean}`V₂`. -/
theorem memBesselPotential_localOperatorDualCLM_mapLinearMap_iff (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    B.MemBesselPotential s p (localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ)
      (fun _ _ ↦ ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ) T) ↔
      A.MemBesselPotential s p T := by
  simp only [B.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top,
    A.memBesselPotential_iff_forall_isLocallyMemSobolevAt hp hp_top,
    BundleTest.isLocallyMemSobolevAt_localOperatorDualCLM_mapLinearMap_iff hϕ hψ hϕψ hp hp_top]

/-- The transpose by {lean}`ϕ` on the Bessel-potential spaces, as a linear map. -/
private def besselPotentialMapDualLinearMap (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace s p :=
  (B.besselPotentialSpaceEquiv s p).symm.toLinearMap ∘ₗ
    ((localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)).toLinearMap.restrict
      fun _ hT ↦ (B.mem_memBesselPotentialSubmodule s p).2 <|
        ((A.mem_memBesselPotentialSubmodule s p).1 hT).localOperatorDualCLM_mapLinearMap B hϕ hp
          hp_top) ∘ₗ
    (A.besselPotentialSpaceEquiv s p).toLinearMap

private theorem besselPotentialToDistribution_besselPotentialMapDualLinearMap (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapDualLinearMap B hϕ s hp hp_top u) =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)
          (A.besselPotentialToDistribution s p u) := by
  simp [besselPotentialMapDualLinearMap]

/-- *The transpose of a smooth bundle map on the Bessel-potential spaces.* Let $`1 < p < \infty`. A
smooth bundle map {lean}`ϕ` from {lean}`V₁` to {lean}`V₂` acts on bundle tests, and its transpose
$`T \mapsto T \circ \phi` sends functionals on the tests of {lean}`V₂` to functionals on the tests
of {lean}`V₁`. It is a continuous linear map $`H^{s,p} \to H^{s,p}` from the Bessel-potential space
of a square chart partition {lean}`A` of {lean}`V₂` to that of a square chart partition {lean}`B` of
{lean}`V₁`: an element goes to the element representing the transpose of the functional it
represents
({forward}`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapDual`). -/
def besselPotentialMapDual (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace s p :=
  ⟨A.besselPotentialMapDualLinearMap B hϕ s hp hp_top,
    (A.besselPotentialMapDualLinearMap B hϕ s hp hp_top).continuous_of_injective_comp_eq
      (f := fun u φ ↦ A.besselPotentialToDistribution s p u (BundleTest.mapCLM ϕ hϕ φ))
      (continuous_pi fun φ ↦ A.continuous_besselPotentialToDistribution_apply s p _)
      (continuous_pi (B.continuous_besselPotentialToDistribution_apply s p))
      (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective) fun u ↦ funext
        fun φ ↦ by
          rw [besselPotentialToDistribution_besselPotentialMapDualLinearMap,
            localOperatorDualCLM_apply, BundleTest.mapCLM_eq_localOperatorCLM]⟩

/-- The transpose by {lean}`ϕ` on the Bessel-potential spaces represents the transpose of
functionals. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialMapDual (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapDual B hϕ s hp hp_top u) =
      localOperatorDualCLM (ContMDiffSection.mapLinearMap ϕ hϕ) (fun _ _ ↦
        ContMDiffSection.mapLinearMap_apply_eq_zero_of_eventuallyEq ϕ hϕ)
          (A.besselPotentialToDistribution s p u) :=
  A.besselPotentialToDistribution_besselPotentialMapDualLinearMap B hϕ hp hp_top u

/-- The transpose by {lean}`ϕ` sends the tuple of localizations of a functional {lean}`T` which is
$`H^{s,p}` with respect to {lean}`A` to the tuple of localizations of $`T \circ \phi` with respect
to {lean}`B`. -/
@[simp]
theorem besselPotentialMapDual_ofMemBesselPotential (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    (hT : A.MemBesselPotential s p T) :
    A.besselPotentialMapDual B hϕ s hp hp_top (A.ofMemBesselPotential hT) =
      B.ofMemBesselPotential (hT.localOperatorDualCLM_mapLinearMap B hϕ hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

include hϕψ in
/-- *The transpose of a smooth bundle isomorphism on the Bessel-potential spaces.* Let
$`1 < p < \infty`, and let {lean}`ψ` be a smooth fibrewise inverse of the smooth bundle map
{lean}`ϕ` from {lean}`V₁` to {lean}`V₂`. The transpose by {lean}`ϕ` is an isomorphism of Banach
spaces from the Bessel-potential space $`H^{s,p}` of a square chart partition {lean}`A` of
{lean}`V₂` to that of a square chart partition {lean}`B` of {lean}`V₁`
({forward}`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv_apply`), with inverse the
transpose by {lean}`ψ`
({forward}`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv_symm_apply`). -/
def besselPotentialMapDualEquiv (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (s : ℝ) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p ≃L[ℝ] B.besselPotentialSpace s p where
  toLinearMap := (A.besselPotentialMapDual B hϕ s hp hp_top).toLinearMap
  invFun := B.besselPotentialMapDual A hψ s hp hp_top
  left_inv u := A.besselPotentialToDistribution_injective <| by
    simp [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hϕ hψ hϕψ]
  right_inv u := B.besselPotentialToDistribution_injective <| by
    simp [localOperatorDualCLM_mapLinearMap_localOperatorDualCLM_mapLinearMap hψ hϕ hψϕ]
  continuous_toFun := (A.besselPotentialMapDual B hϕ s hp hp_top).continuous
  continuous_invFun := (B.besselPotentialMapDual A hψ s hp hp_top).continuous

@[simp]
theorem besselPotentialMapDualEquiv_apply (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    A.besselPotentialMapDualEquiv B hϕ hψ hϕψ hψϕ s hp hp_top u =
      A.besselPotentialMapDual B hϕ s hp hp_top u :=
  (rfl)

@[simp]
theorem besselPotentialMapDualEquiv_symm_apply (hψϕ : ∀ x v, ψ x (ϕ x v) = v) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : B.besselPotentialSpace s p) :
    (A.besselPotentialMapDualEquiv B hϕ hψ hϕψ hψϕ s hp hp_top).symm u =
      B.besselPotentialMapDual A hψ s hp hp_top u :=
  (rfl)

end SquareChartPartition

end Transpose

/-! ### Bundle maps on distributional sections -/

namespace SquareChartPartition

open BundleTest

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℝ (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  (A : SquareChartPartition ι I (F →L[ℝ] ℝ) (fun x ↦ V x →L[ℝ] DensityBundle I M x))
  (B : SquareChartPartition κ I (G →L[ℝ] ℝ) (fun x ↦ W x →L[ℝ] DensityBundle I M x))
  {Φ : ∀ x, V x →L[ℝ] W x}
  (hΦ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] G)) ∞
    (fun x ↦ TotalSpace.mk' (F →L[ℝ] G) (E := fun x ↦ V x →L[ℝ] W x) x (Φ x)))

variable {A} in
include hΦ in
/-- *Smooth bundle maps preserve $`H^{s,p}`.* Let $`1 < p < \infty`. A smooth section {lean}`Φ` of
the hom bundle $`\operatorname{Hom}(V, W)` sends a distributional section of {lean}`V` which is
$`H^{s,p}` with respect to a square chart partition {lean}`A` of the dual density bundle of
{lean}`V` to a distributional section of {lean}`W` which is $`H^{s,p}` with respect to every square
chart partition {lean}`B` of the dual density bundle of {lean}`W`. -/
theorem MemBesselPotential.mapCLM (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleDistribution I M F V} (hT : A.MemBesselPotential s p T) :
    B.MemBesselPotential s p (BundleDistribution.mapCLM hΦ T) := by
  rw [BundleDistribution.mapCLM_eq_localOperatorDualCLM]
  exact hT.localOperatorDualCLM_mapLinearMap B (contMDiff_precompLinearMap hΦ) hp hp_top

/-- *A smooth bundle map acting on the Bessel-potential spaces.* Let $`1 < p < \infty`. A smooth
section {lean}`Φ` of the hom bundle $`\operatorname{Hom}(V, W)` acts on distributional sections
({name}`TauCeti.BundleDistribution.mapCLM`) as a continuous linear map $`H^{s,p}(V) \to H^{s,p}(W)`
between the Bessel-potential spaces of square chart partitions {lean}`A` and {lean}`B` of the dual
density bundles of {lean}`V` and {lean}`W`: an element of $`H^{s,p}(V)` goes to the element of
$`H^{s,p}(W)` representing the image of the distributional section it represents
({forward}`TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialMapCLM`). It is
the transpose of precomposition of dual density tests with {lean}`Φ`
({name}`TauCeti.SquareChartPartition.besselPotentialMapDual`). -/
def besselPotentialMapCLM (s : ℝ) (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace s p :=
  A.besselPotentialMapDual B (contMDiff_precompLinearMap hΦ) s hp hp_top

/-- The action of {lean}`Φ` on the Bessel-potential spaces represents the action of {lean}`Φ` on
distributional sections. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialMapCLM (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution s p (A.besselPotentialMapCLM B hΦ s hp hp_top u) =
      BundleDistribution.mapCLM hΦ (A.besselPotentialToDistribution s p u) := by
  rw [besselPotentialMapCLM, besselPotentialToDistribution_besselPotentialMapDual,
    BundleDistribution.mapCLM_eq_localOperatorDualCLM]

/-- The action of {lean}`Φ` sends the tuple of localizations of an $`H^{s,p}` distributional section
{lean}`T` of {lean}`V` to the tuple of localizations of $`\Phi T`. -/
@[simp]
theorem besselPotentialMapCLM_ofMemBesselPotential (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞))
    {T : BundleDistribution I M F V} (hT : A.MemBesselPotential s p T) :
    A.besselPotentialMapCLM B hΦ s hp hp_top (A.ofMemBesselPotential hT) =
      B.ofMemBesselPotential (hT.mapCLM B hΦ hp hp_top) :=
  B.besselPotentialToDistribution_injective (by simp)

end SquareChartPartition

end TauCeti
