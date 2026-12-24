/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Contraction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.ProperPushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the pushforward of bundle-valued distribution densities in the normal topology

Let $`f : X \to Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, and let $`V \to Y` be a smooth real vector bundle of finite rank. A functional
$`T` on the tests of the pullback bundle $`f\cdot V` over $`X` is pushed forward to a functional on
the tests of $`V`, as $`f_*(\chi T) : s \mapsto T(\chi f^*s)` with a compactly supported smooth
cutoff $`\chi` ({name}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`), and, when $`f` is proper
on the support of $`T`, as {name}`TauCeti.BundleTest.Pullback.pushforward`. For $`V = B^*` these
push the distribution densities on $`X` with values in $`f\cdot B` forward to distribution densities
on $`Y` with values in $`B`. If the wave front set of $`T` lies in a cone $`\Gamma`, that of
$`f_*(\chi T)` lies in the fixed cone $`f_*(\Gamma, \operatorname{supp} \chi)`
({name}`ContMDiffMap.covectorPushforward`), and that of $`f_* T`, for $`T` supported in a set $`C`
on which $`f` is proper, lies in $`f_*(\Gamma, C)`. This file proves that both pushforwards are
continuous for the normal topologies of Hörmander's spaces of bundle-valued distribution densities
({name}`TauCeti.BundleTest.BundleDensityWaveFrontSpace`):

$`f_*(\chi \, \cdot)`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_\Gamma(X; f^*V)` to
$`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y; V)`

({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.cutoffPushforwardCLM`) and

$`f_*`, a continuous $`\mathbb{R}`-linear map from
$`\{u \in \mathcal{D}'_\Gamma(X; f^*V) \mid \operatorname{supp} u \subseteq C\}` to
$`\mathcal{D}'_{f_*(\Gamma, C)}(Y; V)`

({forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM`), where
$`\mathcal{D}'_\Gamma(X; f^*V)` denotes the functionals on the tests of $`f\cdot V` with wave front
set in $`\Gamma`. The target cones are fixed in advance; they do not vary with the distribution
density. These are the bundle versions of the scalar statements
{name}`TauCeti.BundleTest.DensityWaveFrontSpace.cutoffPushforwardCLM` and
{name}`TauCeti.BundleTest.DensityWaveFrontSpace.pushforwardCLM` (Brouder, Dang and Hélein, §6, on
open subsets of Euclidean spaces).

## The argument

The topology of the target is defined by the contractions
$`\langle S, s \rangle : \varphi \mapsto S(\varphi s)` with the smooth sections $`s` of $`V`. The
pushforward commutes with contraction: pulling back the test $`\varphi s` along $`f` gives
$`(\varphi \circ f) f^*s`, so

$`\langle f_*(\chi T), s \rangle = f_*(\chi \langle T, f^*s \rangle)` and
$`\langle f_* T, s \rangle = f_* \langle T, f^*s \rangle`

({name}`TauCeti.BundleTest.Pullback.smulSectionDualCLM_cutoffPushforwardCLM`,
{name}`TauCeti.BundleTest.Pullback.smulSectionDualCLM_pushforward`, in
{module}`TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundlePushforward.Contraction`),
where the right-hand sides are the scalar pushforwards of the contraction of $`T` with the
pulled-back section $`f^*s` of $`f\cdot V`. The contraction is continuous on
$`\mathcal{D}'_\Gamma(X; f^*V)` by definition of its topology, it does not enlarge supports, and the
scalar pushforwards are continuous. So every contraction of the pushforward is continuous, which is
continuity into $`\mathcal{D}'_{f_*(\Gamma, \cdot)}(Y; V)`.

## Main declarations

* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.cutoffPushforwardCLM`: the pushforward
  with a cutoff, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_\Gamma(X; f^*V)` to
  $`\mathcal{D}'_{f_*(\Gamma, \operatorname{supp} \chi)}(Y; V)`.
* {forward}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM`: the pushforward along a
  map proper on a fixed support $`C`, from the members of $`\mathcal{D}'_\Gamma(X; f^*V)` supported
  in $`C` to $`\mathcal{D}'_{f_*(\Gamma, C)}(Y; V)`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, Theorem 8.2.13 (the wave front set of a pushforward) and §8.2 (the wave front set
  on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §3 (the normal topology) and §6 (continuity of the operations).
-/

public section

noncomputable section

open Bundle Filter Set Function TopologicalSpace
open scoped Manifold ContDiff Topology CompactConvergenceCLM

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)]
  [∀ y, TopologicalSpace (V y)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]

namespace TauCeti.BundleTest

/-! ### Continuity of the pushforwards -/

namespace BundleDensityWaveFrontSpace

variable [LindelofSpace X] [LindelofSpace Y] {Γ : Set (CotangentBundle I X)}
  (hΓ : IsOpen (zeroSectionCompl (E →L[ℝ] ℝ) (fun x : X ↦ TangentSpace I x →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)

include hΓ hcone hΓ0 in
/-- *Continuity of the pushforward of bundle-valued densities in the normal topology.* Let {lean}`χ`
be a compactly supported smooth function on {lean}`X` and {lean}`Γ` a cone of nonzero covectors of
{lean}`X`, closed in the complement of the zero section. Then the pushforward
$`T \mapsto f_*(\chi T)` ({name}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`) is a continuous
linear map from the functionals on the tests of $`f\cdot V` with wave front set in {lean}`Γ` to the
functionals on the tests of {lean}`V` with wave front set in
$`f_*(\Gamma, \operatorname{supp} \chi)`, for the normal topologies, where
$`f_*(\Gamma, \operatorname{supp} \chi)` is the fixed cone {name}`ContMDiffMap.covectorPushforward`,
which contains the wave front set of every such pushforward by Hörmander's bound (Hörmander, Theorem
8.2.13). -/
def cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ) (f : C^∞⟮I, X; J, Y⟯) :
    BundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ →L[ℝ]
      BundleDensityWaveFrontSpace F V (f.covectorPushforward (tsupport χ) Γ) :=
  let A : BundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ →ₗ[ℝ]
      BundleDensityWaveFrontSpace F V (f.covectorPushforward (tsupport χ) Γ) :=
    { toFun u := mk (Pullback.cutoffPushforwardCLM χ hχ f u.toFunctional)
        (Pullback.waveFrontSet_cutoffPushforwardCLM_subset_covectorPushforward hχ
          u.waveFrontSet_toFunctional_subset)
      map_add' u v := ext (by simp only [map_add, toFunctional_mk])
      map_smul' a u := ext (by simp only [map_smul, toFunctional_mk, RingHom.id_apply]) }
  ⟨A, continuous_iff.2 fun s ↦
    (DensityWaveFrontSpace.cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f ∘L
      contractCLM (s.pullback f)).continuous.congr fun u ↦ ChartWaveFrontSpace.ext <| by
        rw [ContinuousLinearMap.comp_apply, DensityWaveFrontSpace.toFunctional_cutoffPushforwardCLM,
          toFunctional_contractCLM, toFunctional_contractCLM]
        simp only [A, toFunctional_mk]
        exact (Pullback.smulSectionDualCLM_cutoffPushforwardCLM s χ hχ f _).symm⟩

include hΓ hcone hΓ0 in
-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The pushforward {name}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.cutoffPushforwardCLM` is
{name}`TauCeti.BundleTest.Pullback.cutoffPushforwardCLM`. -/
theorem toFunctional_cutoffPushforwardCLM (χ : C^∞⟮I, X; ℝ⟯) (hχ : HasCompactSupport χ)
    (f : C^∞⟮I, X; J, Y⟯) (u : BundleDensityWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) Γ) :
    (cutoffPushforwardCLM hΓ hcone hΓ0 χ hχ f u).toFunctional =
      Pullback.cutoffPushforwardCLM χ hχ f u.toFunctional :=
  toFunctional_mk _ _

variable {C : Set X}

/-- The contraction with the pulled-back section $`f^*s` sends the members of
$`\mathcal{D}'_\Gamma(X; f^*V)` supported in {lean}`C` to scalar distribution densities supported in
{lean}`C`. -/
private def contractSupportedInCLM (f : C^∞⟮I, X; J, Y⟯) (s : Cₛ^∞⟮J; F, V⟯) :
    supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C →L[ℝ]
      ChartWaveFrontSpace.supportedIn (densityChartReadings I) Γ C :=
  (contractCLM (s.pullback f) ∘L (supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C).subtypeL)
    |>.codRestrict _ fun u ↦ ChartWaveFrontSpace.mem_supportedIn.2 <| by
      simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        toFunctional_contractCLM] using
        (dsupport_smulSectionDualCLM_subset _ _).trans (mem_supportedIn.1 u.property)

include hΓ hcone hΓ0 in
/-- *Continuity of the pushforward of bundle-valued densities along a map proper on a fixed
support.* Let {lean}`f` be proper on {lean}`C`: the part $`C \cap f^{-1}(K)` of {lean}`C` over every
compact $`K \subseteq Y` is compact. Let {lean}`Γ` be a cone of nonzero covectors of {lean}`X`,
closed in the complement of the zero section, whose base points lie in {lean}`C`. Then the
pushforward $`T \mapsto f_* T` ({name}`TauCeti.BundleTest.Pullback.pushforward`) is a continuous
linear map from the functionals on the tests of $`f\cdot V` with wave front set in {lean}`Γ` and
supported in {lean}`C` to the functionals on the tests of {lean}`V` with wave front set in
$`f_*(\Gamma, C)`, for the normal topologies, where $`f_*(\Gamma, C)` is the fixed cone
{name}`ContMDiffMap.covectorPushforward` of the covectors $`(f x, \eta)`, $`x \in C`, with
$`(x, \eta \circ D f(x)) \in \Gamma`, or $`\eta \ne 0` and $`\eta \circ D f(x) = 0`, which contains
the wave front set of every such pushforward by Hörmander's bound (Hörmander, Theorem 8.2.13). -/
def pushforwardCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C) :
    supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C →L[ℝ]
      BundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ) :=
  let A : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C →ₗ[ℝ]
      BundleDensityWaveFrontSpace F V (f.covectorPushforward C Γ) :=
    { toFun u := mk (Pullback.pushforward u.val.toFunctional
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)))
        (Pullback.waveFrontSet_pushforward_subset_covectorPushforward _
          (mem_supportedIn.1 u.property) u.val.waveFrontSet_toFunctional_subset)
      map_add' u v := ext <| by
        simp only [Submodule.coe_add, map_add, toFunctional_mk]
        exact Pullback.pushforward_add
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property))
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 v.property)) _
      map_smul' a u := ext <| by
        simp only [Submodule.coe_smul, map_smul, toFunctional_mk, RingHom.id_apply]
        exact Pullback.pushforward_smul
          (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) a _ }
  ⟨A, continuous_iff.2 fun s ↦
    (DensityWaveFrontSpace.pushforwardCLM hΓ hcone hΓ0 f hC hΓC ∘L
      contractSupportedInCLM f s).continuous.congr fun u ↦ ChartWaveFrontSpace.ext <| by
        rw [ContinuousLinearMap.comp_apply, DensityWaveFrontSpace.toFunctional_pushforwardCLM,
          toFunctional_contractCLM]
        simp only [contractSupportedInCLM, ContinuousLinearMap.coe_codRestrict_apply,
          ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, toFunctional_contractCLM, A,
          toFunctional_mk]
        exact (Pullback.smulSectionDualCLM_pushforward s _).symm⟩

include hΓ hcone hΓ0 in
-- Not `@[simp]`: `ContinuousMap.coe_ofClass` rewrites the pullback bundle `ofClass f *ᵖ V` in
-- the type of the left-hand side, so tagging this theorem is a `simpNF` violation.
/-- The pushforward {name}`TauCeti.BundleTest.BundleDensityWaveFrontSpace.pushforwardCLM` is
{name}`TauCeti.BundleTest.Pullback.pushforward`. -/
theorem toFunctional_pushforwardCLM (f : C^∞⟮I, X; J, Y⟯)
    (hC : ∀ K : Set Y, IsCompact K → IsCompact (C ∩ f ⁻¹' K)) (hΓC : ∀ p ∈ Γ, p.proj ∈ C)
    (u : supportedIn F ((ContinuousMap.ofClass f) *ᵖ V) Γ C) :
    (pushforwardCLM hΓ hcone hΓ0 f hC hΓC u).toFunctional =
      Pullback.pushforward u.val.toFunctional
        (isProperOnSupport_of_dsupport_subset hC (mem_supportedIn.1 u.property)) :=
  toFunctional_mk _ _

end BundleDensityWaveFrontSpace

end TauCeti.BundleTest
