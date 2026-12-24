/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.BundlePullback
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Bundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.NormalTopology.Pullback
import TauCeti.Geometry.Manifold.BumpFunction
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.ReproducingFamily
import scripts.DocRoles

set_option doc.verso true

/-!
# Continuity of the pullback of distributional sections in the normal topology

Let $`f : X \to Y` be a smooth map of manifolds without boundary modelled on finite-dimensional real
inner product spaces, $`V \to Y` a smooth real vector bundle of finite rank, and $`\Gamma` a cone of
nonzero covectors of $`Y`, closed in the complement of the zero section, which does not meet the
normal set of $`f`: no $`\eta \in \Gamma` at a point $`f(x)` has $`\eta \circ D f(x) = 0`. Every
distributional section $`T` of $`V` with wave front set in $`\Gamma` has a pullback $`f^* T`
({name}`TauCeti.BundleDistribution.bundlePullback`), a distributional section of the pullback bundle
$`f\cdot V`, with wave front set in the fixed cone
$`f^* \Gamma = \{(x, \eta \circ D f(x)) \mid (f(x), \eta) \in \Gamma\}`
({name}`ContMDiffMap.covectorPullback`).

This file proves that the pullback is continuous for the normal topologies
({forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`):

$`f^*`, a continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_\Gamma(Y; V)` to
$`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`.

This is the continuity of the pullback in the normal topology (Brouder, Dang and Hélein,
Theorem 6.3) for distributional sections of a vector bundle; the scalar case is
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`.

## The argument

By definition of the normal topology on $`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`
({name}`TauCeti.BundleDistribution.BundleWaveFrontSpace.continuous_iff`), it suffices that, for
every smooth section $`\varepsilon` of the dual of $`f\cdot V`, the scalar distribution
$`\langle f^* T, \varepsilon\rangle` depends continuously on $`T` in
$`\mathcal{D}'_{f^* \Gamma}(X)`, and this is a local question on $`X`
({name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM`).
Near a point $`x_0`, take a cut-off frame $`e_j = \psi t^{-1} b_j` of $`V` with dual frame
$`\varepsilon^j = \psi b_j^* \circ t` around $`f x_0`, so that
$`\sum_j \varepsilon^j(v)\, e_j = \psi^2 v`, and a smooth function $`\rho`, equal to $`1` near
$`x_0`, supported where $`\psi \circ f = 1`. Then
$`\rho \varepsilon = \sum_j \rho\, \varepsilon(f^* e_j)\, f^* \varepsilon^j`, and since contraction
is linear over the smooth functions and contracting $`f^* T` with $`f^* \varepsilon^j` is pulling
back $`\langle T, \varepsilon^j\rangle` ({name}`TauCeti.BundleDistribution.mapCLM_bundlePullback`),

$`\rho \langle f^* T, \varepsilon\rangle = \sum_j \rho\, \varepsilon(f^* e_j)\, f^* \langle T, \varepsilon^j\rangle`.

Each term is the composite of a contraction, continuous by definition of the normal topology on
$`\mathcal{D}'_\Gamma(Y; V)`, the scalar pullback, continuous by
{name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.pullbackCLM`, and multiplication by a smooth
function, continuous by {name}`TauCeti.BundleDistribution.ScalarWaveFrontSpace.smulLeftCLM`.

## Main declarations

* {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.bundlePullbackCLM`: the pullback a
  continuous $`\mathbb{R}`-linear map from $`\mathcal{D}'_\Gamma(Y; V)` to
  $`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`, with
  {forward}`TauCeti.BundleDistribution.BundleWaveFrontSpace.toBundleDistribution_bundlePullbackCLM`.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition, Springer,
  1990, Theorem 8.2.4 (the pullback, its wave front set and its sequential continuity on
  $`\mathcal{D}'_{\Gamma}`) and §8.2 after it (the pullback on a manifold and for vector bundles).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, Theorem 6.3 (continuity of the pullback in the normal topology).
-/

public section

noncomputable section

open Bundle Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti.BundleDistribution

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [T2Space X] [IsManifold I ∞ X] [LindelofSpace X]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H' Y] [T2Space Y] [IsManifold J ∞ Y] [LindelofSpace Y]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Y → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, AddCommGroup (V y)] [∀ y, Module ℝ (V y)] [∀ y, TopologicalSpace (V y)]
  [∀ y, IsTopologicalAddGroup (V y)] [∀ y, ContinuousSMul ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V J]
  {f : C^∞⟮I, X; J, Y⟯}

omit [J.Boundaryless] [LindelofSpace Y] [∀ y, IsTopologicalAddGroup (V y)]
  [∀ y, ContinuousSMul ℝ (V y)] in
/-- *Contractions with the pullback bundle in a cut-off frame.* Let $`e_j = \psi t^{-1} b_j` be a
cut-off frame of {lean}`V` with dual frame $`\varepsilon^j = \psi b_j^* \circ t`, and {lean}`ρ` a
smooth function on {lean}`X` supported where $`\psi \circ f = 1`. For every smooth section {lean}`ε`
of the dual of $`f\cdot V`, contracting a distributional section {lean}`S` of $`f\cdot V` with
{lean}`ε` and multiplying by {lean}`ρ` is
$`\sum_j \rho\, \varepsilon(f^* e_j)\, \langle S, f^* \varepsilon^j\rangle`. -/
private theorem smulLeftDualCLM_mapCLM_eq_sum {y : Y} {ψ : C^∞⟮J, Y; ℝ⟯}
    (hψ : tsupport ψ ⊆ (trivializationAt F V y).baseSet) {ρ : C^∞⟮I, X; ℝ⟯}
    (hρ : ∀ x, ρ x ≠ 0 → ψ (f x) = 1)
    {ε : ∀ x, ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ε x)))
    (S : BundleDistribution I X F ((ContinuousMap.ofClass f) *ᵖ V)) :
    BundleTest.smulLeftDualCLM ρ (mapCLM hε S) =
      ∑ j, BundleTest.smulLeftDualCLM
        (ρ * contractSection hε (((trivializationAt F V y).cutoffFrameSection ψ hψ
          (Module.finBasis ℝ F j)).pullback f))
        (mapCLM (V := (ContinuousMap.ofClass f) *ᵖ V) (W := Trivial X ℝ)
          (Pullback.contMDiff_dual_comp f ((trivializationAt F V y).contMDiff_cutoffDualFrame hψ
            (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)))) S) := by
  set t := trivializationAt F V y
  set b := Module.finBasis ℝ F
  -- The section `ρ ε` of the dual of `f*V`.
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ)
      (E := fun x ↦ ((ContinuousMap.ofClass f) *ᵖ V) x →L[ℝ] Trivial X ℝ x) x (ρ x • ε x)) :=
    ρ.contMDiff.smul_section hε
  rw [← mapCLM_eq_smulLeftDualCLM hA ρ hε fun _ ↦ rfl]
  refine mapCLM_eq_sum_smulLeftDualCLM hA _ _ _ (fun x ↦ ?_) S
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, contractSection_apply]
  -- The fibre of `f*V` at `x` is `V (f x)` only after unfolding the pullback, so the identities
  -- below are closed by `exact`, which unifies up to this unfolding, rather than by rewriting.
  rcases eq_or_ne (ρ x) 0 with hx | hx
  · exact (congrArg (· • ε x) hx).trans ((zero_smul ℝ _).trans (Finset.sum_eq_zero fun j _ ↦
      (congrArg (· • _) (mul_eq_zero_of_left hx _)).trans (zero_smul ℝ _)).symm)
  -- Where `ρ ≠ 0`, `ψ ∘ f = 1` and the frame and the dual frame reproduce every vector.
  refine (congrArg (ρ x • ·) (ContinuousLinearMap.sum_apply_smul_eq_of_forall_sum_smul_eq (ε x)
    (e := fun j ↦ ((t.cutoffFrameSection ψ hψ (b j)).pullback f) x)
    (δ := fun j ↦ t.cutoffDualFrame ψ (LinearMap.toContinuousLinearMap (b.coord j)) (f x))
    fun v ↦ ?_).symm).trans
    (Finset.smul_sum.trans (Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _))
  have h1 : ψ (f x) ^ 2 = 1 := by rw [hρ x hx, one_pow]
  have hv := t.sum_cutoffDualFrame_smul_cutoffFrameSection b hψ (f x) v
  rw [h1] at hv
  have hpb (j : Fin (Module.finrank ℝ F)) :
      ((t.cutoffFrameSection ψ hψ (b j)).pullback f) x = t.cutoffFrameSection ψ hψ (b j) (f x) :=
    ContMDiffSection.pullback_apply _ _ _
  exact (Finset.sum_congr rfl fun j _ ↦ congrArg (HSMul.hSMul _) (hpb j)).trans
    (hv.trans (one_smul ℝ _))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']

namespace BundleWaveFrontSpace

variable {Γ : Set (CotangentBundle J Y)}
  (hΓ : IsOpen (zeroSectionCompl (E' →L[ℝ] ℝ) (fun y : Y ↦ TangentSpace J y →L[ℝ] ℝ) \ Γ))
  (hcone : ∀ p ∈ Γ, ∀ t : ℝ, 0 < t → TotalSpace.mk p.proj (t • p.snd) ∈ Γ)
  (hΓ0 : ∀ p ∈ Γ, p.snd ≠ 0)
  (hN : ∀ p ∈ Γ, ∀ x, f x = p.proj → p.snd ∘L mfderiv I J f x ≠ 0)

include hN in
/-- The pullback of the elements of $`\mathcal{D}'_\Gamma(Y; V)`, as a linear map into
$`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`. -/
private def bundlePullbackₗ :
    BundleWaveFrontSpace F V Γ →ₗ[ℝ]
      BundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) (f.covectorPullback Γ) where
  toFun u := mk (u.toBundleDistribution.bundlePullback f fun p hp ↦
      hN p (u.waveFrontSet_toBundleDistribution_subset hp))
    ((waveFrontSet_bundlePullback_subset f _).trans
      (ContMDiffMap.covectorPullback_mono u.waveFrontSet_toBundleDistribution_subset))
  map_add' u v := ext (by
    simp only [toBundleDistribution_mk, map_add]
    exact bundlePullback_add f _ _)
  map_smul' a u := ext (by
    simp only [toBundleDistribution_mk, map_smul, RingHom.id_apply]
    exact bundlePullback_smul f a _)

include hN in
private theorem toBundleDistribution_bundlePullbackₗ (u : BundleWaveFrontSpace F V Γ) :
    (bundlePullbackₗ hN u).toBundleDistribution =
      u.toBundleDistribution.bundlePullback f fun p hp ↦
        hN p (u.waveFrontSet_toBundleDistribution_subset hp) :=
  toBundleDistribution_mk _ _

include hΓ hcone hΓ0 hN in
/-- *Continuity of the pullback of distributional sections in the normal topology.* Let {lean}`Γ` be
a cone of nonzero covectors of {lean}`Y`, closed in the complement of the zero section, which does
not meet the normal set of {lean}`f`. Then the pullback $`f^* T` of distributional sections of
{lean}`V` ({name}`TauCeti.BundleDistribution.bundlePullback`) is a continuous linear map from
$`\mathcal{D}'_\Gamma(Y; V)` to $`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`, for the normal topologies.
-/
def bundlePullbackCLM :
    BundleWaveFrontSpace F V Γ →L[ℝ]
      BundleWaveFrontSpace F ((ContinuousMap.ofClass f) *ᵖ V) (f.covectorPullback Γ) :=
  ⟨bundlePullbackₗ hN, continuous_iff.2 fun ε hε ↦
    ScalarWaveFrontSpace.continuous_of_forall_continuous_smulLeftCLM fun x₀ ↦ by
      -- A cut-off frame of `V` around `f x₀`, with cutoff `ψ`.
      obtain ⟨ψ, hψ, hψ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := J)
        (n := ∞) ((trivializationAt F V (f x₀)).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F V (f x₀)))
      -- A smooth function `ρ`, equal to `1` near `x₀`, supported where `ψ ∘ f = 1`.
      obtain ⟨ρ, hρs, hρ1⟩ := ContMDiffMap.exists_tsupport_subset_eventually_eq_one (I := I)
        (n := ∞) ((isOpen_interior.preimage f.contMDiff.continuous).mem_nhds
          (mem_interior_iff_mem_nhds.2 hψ1) : f ⁻¹' interior {y | ψ y = 1} ∈ 𝓝 x₀)
      have hρ : ∀ x, ρ x ≠ 0 → ψ (f x) = 1 := fun x hx ↦
        interior_subset (hρs (subset_tsupport _ hx))
      refine ⟨ρ, hρ1, ?_⟩
      -- In the frame, `ρ ⟨f^* T, ε⟩` is a sum of smooth multiples of pullbacks of contractions.
      refine (continuous_finsetSum Finset.univ fun j _ ↦
        (ScalarWaveFrontSpace.smulLeftCLM (ρ * contractSection hε
          (((trivializationAt F V (f x₀)).cutoffFrameSection ψ hψ
            (Module.finBasis ℝ F j)).pullback f)) ∘L
          ScalarWaveFrontSpace.pullbackCLM hΓ hcone hΓ0 hN ∘L
          contractCLM ((trivializationAt F V (f x₀)).contMDiff_cutoffDualFrame hψ
            (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j)))).continuous).congr
        fun u ↦ BundleTest.ChartWaveFrontSpace.ext ?_
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        BundleTest.ChartWaveFrontSpace.toFunctional_sum,
        ScalarWaveFrontSpace.toFunctional_smulLeftCLM,
        ScalarWaveFrontSpace.toFunctional_pullbackCLM, toFunctional_contractCLM]
      rw [smulLeftDualCLM_mapCLM_eq_sum hψ hρ hε]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [LinearMap.toFun_eq_coe, toBundleDistribution_bundlePullbackₗ, mapCLM_bundlePullback]⟩

include hΓ hcone hΓ0 hN in
-- Not `@[simp]`: simp rewrites the `ContinuousMap.ofClass` coercion inside the type of the
-- left-hand side, so the simpNF linter rejects it.
/-- The underlying distributional section of the pullback in $`\mathcal{D}'_{f^* \Gamma}(X; f^* V)`
is the pullback $`f^* T`. -/
theorem toBundleDistribution_bundlePullbackCLM (u : BundleWaveFrontSpace F V Γ) :
    (bundlePullbackCLM hΓ hcone hΓ0 hN u).toBundleDistribution =
      u.toBundleDistribution.bundlePullback f fun p hp ↦
        hN p (u.waveFrontSet_toBundleDistribution_subset hp) :=
  toBundleDistribution_mk _ _

end BundleWaveFrontSpace

end TauCeti.BundleDistribution
