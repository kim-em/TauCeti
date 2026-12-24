/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Quotient.Isospectral.Spectrum
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Spectrum.H2
import scripts.DocRoles

set_option doc.verso true

/-!
# Sunada's theorem for the $`H^2` realization of the Laplacian

Let a finite group $`Q` act on a closed manifold $`M` modelled on $`\mathbb{R}^n`, $`n \ne 0`, by
isometries, and let $`K_1`, $`K_2` be almost-conjugate subgroups acting freely, with smooth metrics
on the orbit spaces making the orbit projections local isometries. *Sunada's theorem* says that the
Laplacians of $`M / K_1` and $`M / K_2` are isospectral with multiplicities. This file states it for
the realizations $`\Delta_{H^2}` of the complexified operators $`-\Delta` on complex $`L^2(M / K_i)`
with domain the Sobolev space $`H^2(M / K_i)` of a chart partition
({name}`TauCeti.chartSobolevRealization`), read through arbitrary chart partitions of the two
quotients:

* for every $`z : \mathbb{C}`, their eigenspaces $`\ker (\Delta_{H^2} - z)` are linearly equivalent
  ({forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_ker_subScalar_chartSobolevRealization`),
  so they have the same dimension
  ({forward}`Subgroup.AlmostConjugate.finrank_ker_subScalar_chartSobolevRealization_eq`);
* the two operators have the same spectrum
  ({forward}`Subgroup.AlmostConjugate.spectrum_chartSobolevRealization_eq`).

The $`H^2` realization is the complexification of the operator $`\Delta^+` of the Dirichlet form:
for real $`\mu` its eigenspace $`\ker (\Delta_{H^2} - \mu)` is
$`\mathbb{C} \otimes_{\mathbb{R}} \ker (\Delta^+ - \mu)`
({name}`TauCeti.Manifold.SobolevH1.kerSubScalarBaseChangeEquiv`), it has no other eigenvalues, and
its spectrum is that of $`\Delta^+`
({name}`TauCeti.Manifold.SobolevH1.spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami`). So
the statements follow from Sunada's theorem for $`\Delta^+`
({name}`Subgroup.AlmostConjugate.nonempty_linearEquiv_ker_subScalar_negLaplacian`,
{name}`Subgroup.AlmostConjugate.spectrum_negLaplacian_eq`), the equivalence of the real eigenspaces
being extended to their complexifications ({name}`LinearEquiv.baseChange`).

## Main results

* {forward}`Subgroup.AlmostConjugate.nonempty_linearEquiv_ker_subScalar_chartSobolevRealization`,
  {forward}`Subgroup.AlmostConjugate.finrank_ker_subScalar_chartSobolevRealization_eq`: the
  eigenspaces of the $`H^2` realizations of the Laplacians of the two quotients are linearly
  equivalent, with the same dimension.
* {forward}`Subgroup.AlmostConjugate.spectrum_chartSobolevRealization_eq`: the $`H^2` realizations
  of the Laplacians of the two quotients have the same spectrum.

## References

* T. Sunada, _Riemannian coverings and isospectral manifolds_, Ann. of Math. *121* (1985),
  169–186.
* P. Bérard, _Transplantation et isospectralité I_, Math. Ann. *292* (1992), §II, Theorem 17.
-/

public section

open Bundle MeasureTheory Module
open scoped ContDiff Manifold Distributions

noncomputable section

namespace Subgroup.AlmostConjugate

open TauCeti TauCeti.Manifold

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  {Q : Type} [Group Q] [Finite Q] [MulAction Q M] [ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n) ∞ Q M]
  [ContinuousConstSMul Q M] [T2Space M] [LocallyCompactSpace M]
  {K₁ K₂ : Subgroup Q} [IsCancelSMul K₁ M] [IsCancelSMul K₂ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace (MulAction.orbitRel.Quotient K₁ M)]
  [BorelSpace (MulAction.orbitRel.Quotient K₁ M)]
  [RiemannianBundle
    (fun x : MulAction.orbitRel.Quotient K₁ M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : MulAction.orbitRel.Quotient K₁ M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [MeasurableSpace (MulAction.orbitRel.Quotient K₂ M)]
  [BorelSpace (MulAction.orbitRel.Quotient K₂ M)]
  [RiemannianBundle
    (fun x : MulAction.orbitRel.Quotient K₂ M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : MulAction.orbitRel.Quotient K₂ M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {ι₁ : Type*} [Fintype ι₁]
  {c₁ : ι₁ → OpenPartialHomeomorph (MulAction.orbitRel.Quotient K₁ M) (CoordinateSpace n)}
  (hc₁ : ∀ i, c₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞
    (MulAction.orbitRel.Quotient K₁ M))
  (ψ₁ : ∀ i, 𝓓(⟨(c₁ i).target, (c₁ i).open_target⟩, ℝ))
  (hψ₁ : ∀ x, ∑ i, (c₁ i).cutoffPullback (hc₁ i) (ψ₁ i) 1 x = 1)
  {ι₂ : Type*} [Fintype ι₂]
  {c₂ : ι₂ → OpenPartialHomeomorph (MulAction.orbitRel.Quotient K₂ M) (CoordinateSpace n)}
  (hc₂ : ∀ i, c₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞
    (MulAction.orbitRel.Quotient K₂ M))
  (ψ₂ : ∀ i, 𝓓(⟨(c₂ i).target, (c₂ i).open_target⟩, ℝ))
  (hψ₂ : ∀ x, ∑ i, (c₂ i).cutoffPullback (hc₂ i) (ψ₂ i) 1 x = 1)

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- *Sunada's theorem* for the eigenspaces of the $`H^2` realization of the Laplacian. Let a finite
group {lean}`Q` act on a closed manifold {lean}`M` modelled on $`\mathbb{R}^n` by isometries, and
let {lean}`K₁`, {lean}`K₂` be almost-conjugate subgroups of {lean}`Q` acting freely on {lean}`M`.
Give the orbit spaces $`M / K_1` and $`M / K_2` smooth metrics for which the orbit projections are
local Riemannian isometries. Then for every $`z : \mathbb{C}` the eigenspaces
$`\ker (\Delta_{H^2} - z)` of the realizations of the complexified Laplacians $`-\Delta` on
$`L^2(M / K_1)` and on $`L^2(M / K_2)` with domains $`H^2(M / K_1)` and $`H^2(M / K_2)` are linearly
equivalent. -/
theorem nonempty_linearEquiv_ker_subScalar_chartSobolevRealization (h : K₁.AlmostConjugate K₂)
    (hQ : ∀ q : Q, IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (q • · : M → M))
    (h₁ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₁ M)))
    (h₂ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₂ M))) (z : ℂ) :
    Nonempty
      (((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₁ ψ₁ hψ₁
          (ContMDiffMap.complexifyLinearMap
            (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₁ M)))
          zero_le_two).subScalar z).ker ≃ₗ[ℂ]
        ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₂ ψ₂ hψ₂
          (ContMDiffMap.complexifyLinearMap
            (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₂ M)))
          zero_le_two).subScalar z).ker) := by
  by_cases hz : z.im = 0
  · -- For real `z`, complexify the equivalence of the eigenspaces of `Δ⁺`.
    obtain ⟨μ, rfl⟩ : ∃ μ : ℝ, (μ : ℂ) = z := ⟨z.re, Complex.ext (by simp) (by simp [hz])⟩
    obtain ⟨e⟩ := h.nonempty_linearEquiv_ker_subScalar_negLaplacian hQ h₁ h₂ μ
    exact ⟨(SobolevH1.kerSubScalarBaseChangeEquiv hc₁ ψ₁ hψ₁ μ).symm ≪≫ₗ e.baseChange ℝ ℂ _ _ ≪≫ₗ
      SobolevH1.kerSubScalarBaseChangeEquiv hc₂ ψ₂ hψ₂ μ⟩
  · -- Otherwise both eigenspaces are zero.
    rw [SobolevH1.ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero hc₁ ψ₁ hψ₁ hz,
      SobolevH1.ker_subScalar_chartSobolevRealization_eq_bot_of_im_ne_zero hc₂ ψ₂ hψ₂ hz]
    exact ⟨(Submodule.botEquivPUnit : _ ≃ₗ[ℂ] PUnit.{1}) ≪≫ₗ Submodule.botEquivPUnit.symm⟩

/-- *Equal multiplicities.* Under the hypotheses of
{name}`Subgroup.AlmostConjugate.nonempty_linearEquiv_ker_subScalar_chartSobolevRealization`, the
eigenspaces $`\ker (\Delta_{H^2} - z)` of the $`H^2` realizations of the Laplacians on
$`L^2(M / K_1)` and on $`L^2(M / K_2)` have the same {name}`finrank`. -/
theorem finrank_ker_subScalar_chartSobolevRealization_eq (h : K₁.AlmostConjugate K₂)
    (hQ : ∀ q : Q, IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (q • · : M → M))
    (h₁ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₁ M)))
    (h₂ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₂ M))) (z : ℂ) :
    finrank ℂ ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₁ ψ₁ hψ₁
        (ContMDiffMap.complexifyLinearMap
          (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₁ M)))
        zero_le_two).subScalar z).ker =
      finrank ℂ ((chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₂ ψ₂ hψ₂
        (ContMDiffMap.complexifyLinearMap
          (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₂ M)))
        zero_le_two).subScalar z).ker :=
  let ⟨e⟩ := h.nonempty_linearEquiv_ker_subScalar_chartSobolevRealization hc₁ ψ₁ hψ₁ hc₂ ψ₂ hψ₂
    hQ h₁ h₂ z
  e.finrank_eq

/-- *Isospectrality.* Under the hypotheses of
{name}`Subgroup.AlmostConjugate.nonempty_linearEquiv_ker_subScalar_chartSobolevRealization`, the
$`H^2` realizations of the Laplacians on $`L^2(M / K_1)` and on $`L^2(M / K_2)` have the same
spectrum. -/
theorem spectrum_chartSobolevRealization_eq (h : K₁.AlmostConjugate K₂)
    (hQ : ∀ q : Q, IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (q • · : M → M))
    (h₁ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₁ M)))
    (h₂ : IsLocalRiemannianIsometry 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)
      (Quotient.mk (MulAction.orbitRel K₂ M))) :
    (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₁ ψ₁ hψ₁
        (ContMDiffMap.complexifyLinearMap
          (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₁ M)))
        zero_le_two).spectrum =
      (chartSobolevRealization hasSmoothPositiveDensity_riemannianVolume hc₂ ψ₂ hψ₂
        (ContMDiffMap.complexifyLinearMap
          (-smoothLaplaceBeltrami 𝓘(ℝ, CoordinateSpace n) (MulAction.orbitRel.Quotient K₂ M)))
        zero_le_two).spectrum := by
  rw [SobolevH1.spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami hc₁ ψ₁ hψ₁,
    SobolevH1.spectrum_chartSobolevRealization_neg_smoothLaplaceBeltrami hc₂ ψ₂ hψ₂,
    h.spectrum_negLaplacian_eq hQ h₁ h₂]

end Subgroup.AlmostConjugate
