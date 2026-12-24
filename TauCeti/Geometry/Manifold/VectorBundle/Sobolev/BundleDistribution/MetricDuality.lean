/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleDistribution.Duality
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BundleMap.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Metric duality of the bundle Bessel-potential spaces

Let $`V \to M` be a smooth real vector bundle with model fibre $`F` over a compact manifold without
boundary modelled on $`E`, and let $`1 < p < \infty` and $`1 / p + 1 / q = 1`. The density duality
{name}`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv` identifies
$`H^{-s,q}(V^* \otimes |\Lambda|)`, made of functionals on the tests of $`V`, with the continuous
dual of $`H^{s,p}(V)`. This file transports it along an identification of $`V` with the dual-density
bundle of another bundle.

* *Along a bundle isomorphism.* Let $`W` be a second smooth real vector bundle and
  $`\phi : V \simeq \operatorname{Hom}(W, |\Lambda|)` a smooth family of fibrewise isomorphisms.
  Transposing by $`\phi` ({name}`TauCeti.SquareChartPartition.besselPotentialMapDualEquiv`)
  identifies $`H^{-s,q}(W)` with $`H^{-s,q}(V^* \otimes |\Lambda|)`, so $`H^{-s,q}(W)` is isomorphic
  to the continuous dual of $`H^{s,p}(V)`, through an isomorphism under which $`S` pairs with the
  distributional section of a test $`\varphi` of $`V` as the value of $`S` at the dual-density test
  $`\phi \circ \varphi`
  ({forward}`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_bundleEquiv`).
* *The metric duality.* A smooth fibre metric $`g` on $`V` and a smooth density $`\mu` without zeros
  identify $`V` with its own dual-density bundle, $`v \mapsto g(v, \cdot) \mu`
  ({name}`TauCeti.dualDensityEquiv`). So $`H^{-s,q}(V)` is isomorphic to the continuous dual of
  $`H^{s,p}(V)`
  ({forward}`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric`).
  The pairing extends the $`L^2` pairing of sections: if $`T` is the distributional section of a
  test $`\varphi` and $`S` that of a continuous section $`\psi`, then $`S` pairs with $`T` as
  $`\int g(\varphi, \psi) \mu`, the integral of the density $`x \mapsto g(\varphi x, \psi x) \mu x`.
  This is the Riesz form of the density duality, in which $`H^{-s,q}` and $`H^{s,p}` are spaces of
  distributional sections of the same bundle; for the Riemannian density $`\mu` of a metric on $`M`,
  the pairing of smooth sections is $`\int g(\varphi, \psi) \, dV` against the Riemannian volume
  ({name}`TauCeti.integralDensity_dualDensitySectionEquiv_riemannianDensitySection`).

## Main results

* {forward}`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_bundleEquiv`: the
  duality $`H^{-s,q}(W) \simeq (H^{s,p}(V))^*` given by a smooth isomorphism
  $`V \simeq \operatorname{Hom}(W, |\Lambda|)`.
* {forward}`TauCeti.SquareChartPartition.exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric`:
  the metric duality $`H^{-s,q}(V) \simeq (H^{s,p}(V))^*`, extending
  $`(\psi, \varphi) \mapsto \int g(\varphi, \psi) \mu`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds and the duality of $`H^s` and $`H^{-s}` through the $`L^2`
  pairing of a fibre metric and a smooth positive density).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distribution densities on manifolds).
-/

public section

noncomputable section

open Bundle Set
open scoped ENNReal Manifold ContDiff

universe u

namespace TauCeti.SquareChartPartition

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

section BundleEquiv

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (ϕ : ∀ x, V x ≃L[ℝ] (W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (hϕ : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, G →L[ℝ] ℝ)) ∞
    fun p : TotalSpace F V ↦ TotalSpace.mk' (G →L[ℝ] ℝ)
      (E := fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x) p.proj (ϕ p.proj p.snd))

/-- *Duality along an identification with a dual-density bundle.* Let {lean}`M` be compact,
$`1 < p < \infty` and $`1 / p + 1 / q = 1`, and let
$`\phi : V \simeq \operatorname{Hom}(W, |\Lambda|)` be a smooth family of fibrewise isomorphisms
from {lean}`V` to the dual-density bundle of {lean}`W`. For square chart partitions {lean}`B` of
$`V \to L |\Lambda|` and {lean}`C` of $`W \to L |\Lambda|`, the Bessel-potential space $`H^{-s,q}`
of {lean}`C`, made of distributional sections of {lean}`W`, is isomorphic to the continuous dual of
the Bessel-potential space $`H^{s,p}` of {lean}`B`, made of distributional sections of {lean}`V`,
through an isomorphism under which:

* $`S` pairs with the element of $`H^{s,p}` representing the distributional section of a test
  $`\varphi` of {lean}`V` as the value of the distributional section represented by $`S` at the
  dual-density test $`x \mapsto \phi(x)(\varphi(x))`;
* in particular, if $`S` represents the distributional section of a locally integrable section
  $`\psi` of {lean}`W`, this value is the integral of the density
  $`x \mapsto \phi(x)(\varphi(x))(\psi(x))`.

Since tests are dense, this determines the isomorphism. -/
theorem exists_besselPotentialDualEquiv_of_bundleEquiv
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) (G →L[ℝ] ℝ)
      (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ e : C.besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ (B.besselPotentialSpace s p),
      (∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V),
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
          e S T = C.besselPotentialToDistribution (-s) q S
            (BundleTest.mapCLM (fun x ↦ (ϕ x).toLinearMap) hϕ φ)) ∧
      ∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V) {ψ : ∀ x, W x}, LocallyIntegrableSection 𝓘(ℝ, E) G ψ →
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
        C.besselPotentialToDistribution (-s) q S = BundleDistribution.ofSection 𝓘(ℝ, E) G ψ →
          e S T = integralDensity fun x ↦ ϕ x (φ x) (ψ x) := by
  have hq : 1 < q := (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).1 hp_top.lt_top
  have hq_top : q ≠ (∞ : ℝ≥0∞) := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q p).2 hp).ne
  obtain ⟨n, ⟨C₀⟩⟩ := exists_squareChartPartition (I := 𝓘(ℝ, E)) (F := F) (V := V)
  obtain ⟨e₀, he₀⟩ := exists_besselPotentialDualEquiv (s := s) (q := q) B C₀ hp hp_top
  -- Transpose by `ϕ` from `H^{-s,q}(W)` to `H^{-s,q}(V* ⊗ |Λ|)`, then apply the density duality.
  have he (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
      (φ : BundleTest 𝓘(ℝ, E) F V)
      (hT : B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ) :
      ((C.besselPotentialMapDualEquiv C₀ (ϕ := fun x ↦ (ϕ x).toLinearMap) hϕ
        (ψ := fun x ↦ (ϕ x).symm.toLinearMap) (contMDiff_bundle_symm ϕ hϕ)
        (fun x v ↦ (ϕ x).apply_symm_apply v) (fun x v ↦ (ϕ x).symm_apply_apply v) (-s) hq
        hq_top).trans e₀) S T =
        C.besselPotentialToDistribution (-s) q S
          (BundleTest.mapCLM (fun x ↦ (ϕ x).toLinearMap) hϕ φ) := by
    rw [ContinuousLinearEquiv.trans_apply, he₀ _ T φ hT, besselPotentialMapDualEquiv_apply,
      besselPotentialToDistribution_besselPotentialMapDual, BundleTest.localOperatorDualCLM_apply,
      ← BundleTest.mapCLM_eq_localOperatorCLM]
  refine ⟨_, he, fun S T φ ψ hψ hT hS ↦ ?_⟩
  rw [he S T φ hT, hS, BundleDistribution.ofSection_apply hψ]
  simp

end BundleEquiv

section Metric

variable [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  {μ : Cₛ^∞⟮𝓘(ℝ, E); ℝ, DensityBundle 𝓘(ℝ, E) M⟯}

/-- *Metric duality of the bundle Bessel-potential spaces.* Let {lean}`M` be compact,
$`1 < p < \infty` and $`1 / p + 1 / q = 1`, and let {lean}`g` be a smooth fibre metric on {lean}`V`
and {lean}`μ` a smooth density on {lean}`M` without zeros. For square chart partitions {lean}`B` and
{lean}`C` of the dual-density bundle $`V \to L |\Lambda|`, the Bessel-potential space $`H^{-s,q}` of
{lean}`C` is isomorphic to the continuous dual of the Bessel-potential space $`H^{s,p}` of
{lean}`B`, both made of distributional sections of {lean}`V`, through an isomorphism extending the
$`L^2` pairing $`(\psi, \varphi) \mapsto \int g(\varphi, \psi) \mu`:

* $`S` pairs with the element of $`H^{s,p}` representing the distributional section of a test
  $`\varphi` of {lean}`V` as the value of the distributional section represented by $`S` at the
  dual-density test $`x \mapsto g(\varphi x, \cdot) \mu x`;
* in particular, if $`S` represents the distributional section of a locally integrable section
  $`\psi` of {lean}`V`, this value is the integral of the density
  $`x \mapsto g(\varphi x, \psi x) \mu x`.

Since tests are dense, this determines the isomorphism. -/
theorem exists_besselPotentialDualEquiv_of_contMDiffRiemannianMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ F V) (hμ : ∀ x, μ x ≠ 0)
    (B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (C : SquareChartPartition κ' 𝓘(ℝ, E) (F →L[ℝ] ℝ)
      (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ e : C.besselPotentialSpace (-s) q ≃L[ℝ] StrongDual ℝ (B.besselPotentialSpace s p),
      (∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V),
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
          e S T = C.besselPotentialToDistribution (-s) q S
            (BundleTest.mapCLM (fun x ↦ (dualDensityEquiv g hμ x).toLinearMap)
              (contMDiff_dualDensityEquiv g hμ) φ)) ∧
      ∀ (S : C.besselPotentialSpace (-s) q) (T : B.besselPotentialSpace s p)
        (φ : BundleTest 𝓘(ℝ, E) F V) {ψ : ∀ x, V x}, LocallyIntegrableSection 𝓘(ℝ, E) F ψ →
        B.besselPotentialToDistribution s p T = BundleDistribution.ofSection 𝓘(ℝ, E) F φ →
        C.besselPotentialToDistribution (-s) q S = BundleDistribution.ofSection 𝓘(ℝ, E) F ψ →
          e S T = integralDensity fun x ↦ g.inner x (φ x) (ψ x) • μ x := by
  obtain ⟨e, he, he'⟩ := exists_besselPotentialDualEquiv_of_bundleEquiv (s := s) (q := q)
    (dualDensityEquiv g hμ) (contMDiff_dualDensityEquiv g hμ) B C hp hp_top
  refine ⟨e, he, fun S T φ ψ hψ hT hS ↦ ?_⟩
  rw [he' S T φ hψ hT hS]
  simp

end Metric

end TauCeti.SquareChartPartition
