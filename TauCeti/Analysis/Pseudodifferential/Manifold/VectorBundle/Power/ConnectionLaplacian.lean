/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ConnectionLaplacian
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.Equivariant
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Isometry
import scripts.DocRoles

set_option doc.verso true

/-!
# The spectral powers of an invariant positive connection Laplacian

Let $`M` be a closed Riemannian manifold, $`E` a smooth complex vector bundle over $`M` with a
Hermitian metric whose real part is a smooth Riemannian metric, and $`\nabla` a complex-linear
metric connection on $`E`. Let $`A` be the realization in $`L^2(E, dV)`, with domain $`H^2(M; E)`,
of the positive connection Laplacian $`L = 1 + \nabla\cdot\nabla`, a strictly positive self-adjoint
operator with compact resolvent
({name (full := CovariantDerivative.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian)}`isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`
in the namespace {name}`CovariantDerivative`).

Let a group $`G` act on $`M` by smooth isometries and on $`E` by fibrewise linear isometries $`\Phi`
mapping smooth sections to smooth sections, so that $`G` acts on $`L^2(E, dV)` by the unitary
representation
{name (full := TauCeti.IsometricBundleAction.lpSectionRepresentation)}`lpSectionRepresentation`
of $`\Phi`; the Riemannian volume is invariant
({name}`TauCeti.measurePreserving_smul_riemannianVolume`). If $`\nabla` is invariant,
$`\nabla (g \cdot \sigma) y = \Phi g y \circ \nabla \sigma (g^{-1} \cdot y) \circ d(g^{-1} \cdot)_y`,
then $`L` commutes with the action
({name}`CovariantDerivative.id_add_complexSmoothRoughLaplacian_smul_section`), and so the spectral
powers of $`A` are invariant. In the namespace {name}`CovariantDerivative`:

* every negative power $`A^{-s}` commutes with the representation
  ({forward (full := CovariantDerivative.commute_negPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian)}`commute_negPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`);
* the action preserves the domain $`H^{2 s}(M; E)` of every positive power $`A^s` and commutes with
  $`A^s` there
  ({forward (full := CovariantDerivative.isEquivariant_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian)}`isEquivariant_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian`).

These are the invariant powers $`L^{1/2}` and $`L^{-\sigma}` used to change the order of an
equivariant elliptic operator while keeping it equivariant. Haar averaging over a compact Lie group
produces smooth invariant connections
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.HaarAverage")}`TauCeti.LinearBundleAction.exists_contMDiffCovariantDerivative_smul_section`),
not necessarily metric or complex linear.

## References

* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6 ($`G`-invariant elliptic operators) and §9 (the normalization by $`L^{1/2}`).
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, 2nd ed., Springer, 2001,
  Chapter II, §10 (powers of an elliptic operator).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace NNReal Distributions

noncomputable section

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, CoordinateSpace n) V E)
  [ContMDiffCovariantDerivative cov ∞]
  (hJ : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (x : M)
    (v : TangentSpace 𝓘(ℝ, CoordinateSpace n) x), cov (Complex.I • ⇑σ) x v = Complex.I • cov σ x v)
  (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hcov : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    cov.IsMetricCompatible)

local instance instIsContinuousRiemannianBundleTangentSpaceConnectionLaplacianPower :
    IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, CoordinateSpace n))
    (n := ∞) (F := CoordinateSpace n) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)

local instance instIsContMDiffRiemannianBundleOneTangentSpaceConnectionLaplacianPower :
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) 1 (CoordinateSpace n)
      (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {G : Type*} [Group G] [MulAction G M] [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ G M]
  (Φ : IsometricBundleAction ℂ V E G)
  (hG : ∀ (g : G) (x : M) (u w : TangentSpace 𝓘(ℝ, CoordinateSpace n) x),
    ⟪mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x u,
      mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (g • ·) x w⟫_ℝ = ⟪u, w⟫_ℝ)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hinv : ∀ (g : G) (σ : Π x : M, E x),
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, V)) ∞
      (fun x ↦ TotalSpace.mk' V x (σ x)) → ∀ y,
      cov (fun z ↦ Φ g z (σ (g⁻¹ • z))) y =
        ((Φ g y).toContinuousLinearMap.restrictScalars ℝ : E (g⁻¹ • y) →L[ℝ] E y) ∘L
          cov σ (g⁻¹ • y) ∘L
            mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) (fun z : M ↦ g⁻¹ • z) y)

omit [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℂ V] [ContinuousFiberNorm V E] in
include hG hinv in
/-- The positive connection Laplacian $`1 + \nabla\cdot\nabla` of an invariant connection commutes
with an action by isometries of {lean}`M`, in the form taken by the equivariant spectral theory. -/
private theorem id_add_complexSmoothRoughLaplacian_smul_section_of_inner (g : G)
    (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (huv : ∀ y, v y = Φ g y (u (g⁻¹ • y))) (y : M) :
    (LinearMap.id + cov.complexSmoothRoughLaplacian
      (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ :
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) v y =
      Φ g y ((LinearMap.id + cov.complexSmoothRoughLaplacian
        (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ :
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) u
        (g⁻¹ • y)) := by
  refine cov.id_add_complexSmoothRoughLaplacian_smul_section hJ
    (fun k z ↦ (Φ k z).toContinuousLinearMap) (fun k ↦ ?_) hinv g u v huv y
  simpa only [RiemannianIsometry.coe_constSMul] using
    (RiemannianIsometry.constSMul k (hG k)).isLocalRiemannianIsometry

include hE hcov hΦ hG hinv in
/-- *The negative powers of an invariant positive connection Laplacian are invariant.* On a closed
Riemannian manifold, let a group {lean}`G` act by isometries and on a Hermitian bundle {lean}`E` by
fibrewise linear isometries {lean}`Φ`, mapping smooth sections to smooth sections, and let $`\nabla`
be a complex-linear metric connection on {lean}`E` invariant under the action. Then every negative
power $`A^{-s}` of the realization $`A` of $`1 + \nabla\cdot\nabla` in $`L^2(E, dV)` commutes with
the representation of {lean}`G` on $`L^2(E, dV)`. -/
theorem commute_negPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (s : ℝ≥0) (g : G) :
    Commute ((sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ
      hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).negPow
        (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
          hcov he ψ t ρ hρ b hψ hρψ)
        (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ) s)
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2 g) :=
  IsSectionClassicalElliptic.commute_negPow_sectionChartSobolevRealization Φ _
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ) hΦ
    (cov.id_add_complexSmoothRoughLaplacian_smul_section_of_inner hJ Φ hG hinv) _ _ s g

include hE hcov hΦ hG hinv in
/-- *The positive powers of an invariant positive connection Laplacian are invariant.* On a closed
Riemannian manifold, let a group {lean}`G` act by isometries and on a Hermitian bundle {lean}`E` by
fibrewise linear isometries {lean}`Φ`, mapping smooth sections to smooth sections, and let $`\nabla`
be a complex-linear metric connection on {lean}`E` invariant under the action. Then for every real
$`s \ge 0`, the representation of {lean}`G` on $`L^2(E, dV)` preserves the domain $`H^{2 s}(M; E)`
of the positive power $`A^s` of the realization $`A` of $`1 + \nabla\cdot\nabla`, and commutes with
$`A^s` there. -/
theorem isEquivariant_posPow_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
    (s : ℝ≥0) :
    ((sectionChartSobolevRealization hasSmoothPositiveDensity_riemannianVolume he ψ t ρ hρ b hψ hρψ
      he ψ t ρ hρ b hψ hρψ (LinearMap.id +
        cov.complexSmoothRoughLaplacian (leviCivitaConnection 𝓘(ℝ, CoordinateSpace n) M) hJ)
      zero_le_two).posPow
        (cov.isSelfAdjoint_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian hJ hE
          hcov he ψ t ρ hρ b hψ hρψ)
        (cov.hasCompactResolvent_sectionChartSobolevRealization_id_add_complexSmoothRoughLaplacian
          hJ hE hcov he ψ t ρ hρ b hψ hρψ) s).IsEquivariant
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2)
      (Φ.lpSectionRepresentation (fun k ↦ measurePreserving_smul_riemannianVolume k (hG k)) 2) :=
  IsSectionClassicalElliptic.isEquivariant_posPow_sectionChartSobolevRealization Φ _
    (cov.id_add_complexSmoothRoughLaplacian_mem_sectionClassicalPseudodifferentialOperators _ hJ)
    (cov.isSectionClassicalElliptic_id_add_complexSmoothRoughLaplacian _ hJ) hΦ
    (cov.id_add_complexSmoothRoughLaplacian_smul_section_of_inner hJ Φ hG hinv) _ _ s

end CovariantDerivative
