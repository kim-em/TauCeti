/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundleMap
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap.Ext
import scripts.DocRoles

set_option doc.verso true

/-!
# Bundle-valued distribution densities with wave front set in a cone, and their normal topology

Let $`V \to M` be a smooth real vector bundle of finite rank over a manifold without boundary
modelled on a finite-dimensional real inner product space. The continuous linear functionals on the
tests {name}`TauCeti.BundleTest` I F V of $`V`, the compactly supported smooth sections, are the
distribution densities on $`M` with values in the dual bundle: for $`V = B^*` they are the
distribution densities with values in $`B`, just as the scalar distribution densities are the
functionals on the compactly supported smooth functions. These are the objects that are pushed
forward along smooth maps with values in a pullback bundle
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward")}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`,
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward")}`TauCeti.BundleTest.Pullback.pushforward`).
This file defines Hörmander's space $`\mathcal{D}'_{\Gamma}` of these functionals with wave front
set in a set $`\Gamma` of covectors ({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace` F V
Γ), with its _normal topology_.

A smooth section $`s` of $`V` multiplies compactly supported smooth functions $`\varphi` into tests
$`\varphi s` of $`V` ({name}`TauCeti.BundleTest.smulSectionCLM`), so it contracts a functional $`T`
on the tests of $`V` to the scalar distribution density
$`\langle T, s\rangle : \varphi \mapsto T(\varphi s)`
({name}`TauCeti.BundleTest.smulSectionDualCLM`). The wave front set of the contraction lies in that
of $`T` ({name}`TauCeti.BundleTest.waveFrontSet_smulSectionDualCLM_subset`), and a functional is
determined by its contractions ({name}`TauCeti.BundleTest.eq_of_forall_smulSectionCLM_eq`). The
normal topology of $`\mathcal{D}'_{\Gamma}` is the coarsest topology for which all these
contractions are continuous into the space $`\mathcal{D}'_{\Gamma}(M)` of scalar distribution
densities with its normal topology
({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`): a net converges exactly
when all its contractions converge
({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff`). The contractions
replace the components in local frames of Hörmander's definition: for a cut-off frame $`(e_j)` near
a point, the contractions with the $`e_j` are the components of $`T` there, and near that point a
section $`s` is $`\sum_j s^j e_j` with smooth coefficients, so $`\langle T, s\rangle` is
$`\sum_j s^j \langle T, e_j\rangle` there. It is the same construction as for the distributional
sections of $`V`
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic")}`TauCeti.BundleDistribution.BundleWaveFrontSpace`),
whose tests carry an extra density factor.

## Main declarations

* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace` F V Γ: the space
  $`\mathcal{D}'_{\Gamma}` of functionals on the tests of $`V` with wave front set in $`\Gamma`,
  with its normal topology.
* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`: the contraction with a
  smooth section, a continuous linear map into $`\mathcal{D}'_{\Gamma}(M)`.
* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.continuous_iff`,
  {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.tendsto_nhds_iff`: continuity and
  convergence are those of the contractions.
* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.supportedIn`: the members of
  $`\mathcal{D}'_{\Gamma}` supported in a set.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition, Springer,
  1990, §6.3 (distributions and densities on manifolds, with values in vector bundles) and §8.2 (the
  space $`\mathcal{D}'_{\Gamma}`, Definition 8.2.2, and its definition on manifolds and for vector
  bundles through local coordinates and trivializations).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Topology CompactConvergenceCLM

namespace TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-! ### The space $`\mathcal{D}'_{\Gamma}` of bundle-valued distribution densities -/

variable (F V) in
/-- *Hörmander's space $`\mathcal{D}'_{\Gamma}`* of the continuous linear functionals on the tests
of {lean}`V` whose wave front set lies in {lean}`Γ`, with the _normal topology_: the coarsest
topology for which the contractions with the smooth sections of {lean}`V` are continuous into the
space $`\mathcal{D}'_{\Gamma}(M)` of scalar distribution densities with its normal topology
({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`). For $`V = B^*` these are
the distribution densities with values in $`B` whose wave front set lies in {lean}`Γ`. -/
def BundleDensityWaveFrontSpace (Γ : Set (CotangentBundle I M)) : Type _ :=
  waveFrontSubmodule I F V Γ

namespace BundleDensityWaveFrontSpace

variable {Γ Γ' : Set (CotangentBundle I M)}

instance : AddCommGroup (BundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (AddCommGroup (waveFrontSubmodule I F V Γ))

instance : Module ℝ (BundleDensityWaveFrontSpace F V Γ) :=
  inferInstanceAs (Module ℝ (waveFrontSubmodule I F V Γ))

/-- The underlying functional of an element of $`\mathcal{D}'_{\Gamma}`. -/
def toFunctional : BundleDensityWaveFrontSpace F V Γ →ₗ[ℝ] BundleTest I F V →L_c[ℝ] ℝ :=
  (waveFrontSubmodule I F V Γ).subtype

theorem toFunctional_injective :
    Injective (toFunctional : BundleDensityWaveFrontSpace F V Γ → _) :=
  Subtype.val_injective

@[ext]
theorem ext {u v : BundleDensityWaveFrontSpace F V Γ} (h : u.toFunctional = v.toFunctional) :
    u = v :=
  toFunctional_injective h

/-- The wave front set of an element of $`\mathcal{D}'_{\Gamma}` lies in {lean}`Γ`. -/
theorem waveFrontSet_toFunctional_subset (u : BundleDensityWaveFrontSpace F V Γ) :
    waveFrontSet I u.toFunctional ⊆ Γ :=
  mem_waveFrontSubmodule.1 u.property

/-- A functional on the tests of {lean}`V` with wave front set in {lean}`Γ` as an element of
$`\mathcal{D}'_{\Gamma}`. -/
def mk (T : BundleTest I F V →L_c[ℝ] ℝ) (hT : waveFrontSet I T ⊆ Γ) :
    BundleDensityWaveFrontSpace F V Γ :=
  ⟨T, mem_waveFrontSubmodule.2 hT⟩

@[simp]
theorem toFunctional_mk (T : BundleTest I F V →L_c[ℝ] ℝ) (hT : waveFrontSet I T ⊆ Γ) :
    (mk T hT).toFunctional = T :=
  (rfl)

@[simp]
theorem mk_toFunctional (u : BundleDensityWaveFrontSpace F V Γ) :
    mk u.toFunctional u.waveFrontSet_toFunctional_subset = u :=
  (rfl)

/-- The functionals in $`\mathcal{D}'_{\Gamma}` are those with wave front set in {lean}`Γ`. -/
theorem range_toFunctional :
    LinearMap.range (toFunctional : BundleDensityWaveFrontSpace F V Γ →ₗ[ℝ] _) =
      waveFrontSubmodule I F V Γ :=
  Submodule.range_subtype _

/-! ### Contractions and the normal topology -/

section Topology

variable [LindelofSpace M]

/-- The contraction with a smooth section {lean}`s` of {lean}`V`, as a linear map into
$`\mathcal{D}'_{\Gamma}(M)`. Its continuous version for the normal topology is
{forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.contractCLM`. -/
def contractₗ (s : Cₛ^∞⟮I; F, V⟯) :
    BundleDensityWaveFrontSpace F V Γ →ₗ[ℝ] DensityWaveFrontSpace Γ where
  toFun u := ChartWaveFrontSpace.mk (smulSectionDualCLM s u.toFunctional)
    ((waveFrontSet_smulSectionDualCLM_subset s _).trans u.waveFrontSet_toFunctional_subset)
  map_add' u v := ChartWaveFrontSpace.ext (by simp)
  map_smul' a u := ChartWaveFrontSpace.ext (by simp)

/-- The *normal topology* on $`\mathcal{D}'_{\Gamma}`: the coarsest topology for which the
contractions with the smooth sections of {lean}`V` are continuous for the normal topology of
$`\mathcal{D}'_{\Gamma}(M)`. -/
instance instTopologicalSpace : TopologicalSpace (BundleDensityWaveFrontSpace F V Γ) :=
  ⨅ s : Cₛ^∞⟮I; F, V⟯, .induced (contractₗ (Γ := Γ) s) inferInstance

/-- The *contraction* $`\langle T, s\rangle : \varphi \mapsto T(\varphi s)` with a smooth section
{lean}`s` of {lean}`V`, a continuous linear map from $`\mathcal{D}'_{\Gamma}` to the space
$`\mathcal{D}'_{\Gamma}(M)` of scalar distribution densities. -/
def contractCLM (s : Cₛ^∞⟮I; F, V⟯) :
    BundleDensityWaveFrontSpace F V Γ →L[ℝ] DensityWaveFrontSpace Γ :=
  ⟨contractₗ s, continuous_iInf_dom (i := s) continuous_induced_dom⟩

-- Not `@[simp]`: it would rewrite the left-hand side of
-- `TauCeti.BundleTest.BundleDensityWaveFrontSpace.toFunctional_contractCLM`.
/-- The contraction {lean}`contractCLM s` is the linear map {lean}`contractₗ s` that defines the
normal topology. -/
theorem coe_contractCLM (s : Cₛ^∞⟮I; F, V⟯) :
    ⇑(contractCLM (Γ := Γ) s) = contractₗ s :=
  (rfl)

@[simp]
theorem toFunctional_contractCLM (s : Cₛ^∞⟮I; F, V⟯) (u : BundleDensityWaveFrontSpace F V Γ) :
    (contractCLM s u).toFunctional = smulSectionDualCLM s u.toFunctional :=
  (rfl)

/-- *Continuity into $`\mathcal{D}'_{\Gamma}`* is continuity of all the contractions with smooth
sections of {lean}`V`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    {f : X → BundleDensityWaveFrontSpace F V Γ} :
    Continuous f ↔ ∀ s : Cₛ^∞⟮I; F, V⟯, Continuous fun a ↦ contractCLM s (f a) := by
  simp only [continuous_iInf_rng, continuous_induced_rng, coe_contractCLM, Function.comp_def]

/-- *Convergence in $`\mathcal{D}'_{\Gamma}`* is convergence of all the contractions with smooth
sections of {lean}`V`, in the normal topology of $`\mathcal{D}'_{\Gamma}(M)`. -/
theorem tendsto_nhds_iff {ι : Type*} {l : Filter ι} {f : ι → BundleDensityWaveFrontSpace F V Γ}
    {u : BundleDensityWaveFrontSpace F V Γ} :
    Tendsto f l (𝓝 u) ↔ ∀ s : Cₛ^∞⟮I; F, V⟯,
      Tendsto (fun i ↦ contractCLM s (f i)) l (𝓝 (contractCLM s u)) := by
  simp only [nhds_iInf, tendsto_iInf, nhds_induced, tendsto_comap_iff, coe_contractCLM,
    Function.comp_def]

instance : IsTopologicalAddGroup (BundleDensityWaveFrontSpace F V Γ) :=
  isTopologicalAddGroup_iInf fun s ↦ isTopologicalAddGroup_induced (contractₗ (Γ := Γ) s)

/-- A functional on the tests of {lean}`V` is determined by its contractions, so
$`\mathcal{D}'_{\Gamma}` is Hausdorff. -/
instance : T2Space (BundleDensityWaveFrontSpace F V Γ) := by
  refine .of_injective_continuous (f := fun u (s : Cₛ^∞⟮I; F, V⟯) ↦ contractCLM (Γ := Γ) s u)
    (fun u v huv ↦ ext (eq_of_forall_smulSectionCLM_eq fun s φ ↦ ?_))
    (continuous_pi fun s ↦ (contractCLM s).continuous)
  have h := congrArg ChartWaveFrontSpace.toFunctional (congrFun huv s)
  simpa only [toFunctional_contractCLM, smulSectionDualCLM_apply] using DFunLike.congr_fun h φ

/-- The inclusion $`\mathcal{D}'_{\Gamma} \to \mathcal{D}'_{\Gamma'}` for
$`\Gamma \subseteq \Gamma'`, a continuous linear map. -/
def inclusionCLM (h : Γ ⊆ Γ') :
    BundleDensityWaveFrontSpace F V Γ →L[ℝ] BundleDensityWaveFrontSpace F V Γ' where
  toFun u := mk u.toFunctional (u.waveFrontSet_toFunctional_subset.trans h)
  map_add' _ _ := (rfl)
  map_smul' _ _ := (rfl)
  cont := continuous_iff.2 fun s ↦
    (ChartWaveFrontSpace.inclusionCLM h ∘L contractCLM s).continuous.congr fun u ↦
      ChartWaveFrontSpace.ext (by simp)

@[simp]
theorem toFunctional_inclusionCLM (h : Γ ⊆ Γ') (u : BundleDensityWaveFrontSpace F V Γ) :
    (inclusionCLM h u).toFunctional = u.toFunctional :=
  (rfl)

end Topology

/-! ### Members supported in a set -/

variable (F V Γ) in
/-- The members of $`\mathcal{D}'_{\Gamma}` supported in a set {lean}`C`, as a submodule. With the
subspace topology, this is the carrier on which the pushforward along a map proper on {lean}`C` is
continuous
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Pushforward")}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM`).
-/
def supportedIn (C : Set M) : Submodule ℝ (BundleDensityWaveFrontSpace F V Γ) where
  carrier := {u | dsupport ⇑u.toFunctional ⊆ C}
  add_mem' {u v} hu hv := by
    simp only [mem_ofPred_eq, map_add]
    exact (dsupport_add_subset _ _).trans (union_subset hu hv)
  zero_mem' := by simp [dsupport_zero]
  smul_mem' a u hu := by
    simp only [mem_ofPred_eq, map_smul]
    exact (dsupport_smul_subset a _).trans hu

@[simp]
theorem mem_supportedIn {C : Set M} {u : BundleDensityWaveFrontSpace F V Γ} :
    u ∈ supportedIn F V Γ C ↔ dsupport ⇑u.toFunctional ⊆ C :=
  Iff.rfl

end BundleDensityWaveFrontSpace

end TauCeti.BundleTest
