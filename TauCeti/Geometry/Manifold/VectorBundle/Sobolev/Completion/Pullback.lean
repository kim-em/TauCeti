/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Chart readings of pulled-back sections

Let $`\Psi : N \to M` be a diffeomorphism of manifolds modelled on $`\mathbb{R}^n` and $`E \to M` a
smooth complex vector bundle with finite-dimensional fibres. Chart and frame data of $`E` transport
along $`\Psi` to data of the pullback bundle $`\Psi^* E`: the charts $`\Psi \gg e_i`, the same
cutoffs $`\psi_i`, the pulled-back trivializations and the functions $`\rho_i \circ \Psi`. The chart
readings ({name}`TauCeti.sectionChartReading`) of the pullback $`u \circ \Psi` of a section in the
transported data are those of $`u` ({forward}`Diffeomorph.sectionChartReading_pullback`).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace Diffeomorph

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n) N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (Ψ : N ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M)
  {ι κ : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- *Chart readings of a pulled-back section.* Transport chart and frame data of {lean}`E` along a
diffeomorphism $`\Psi : N \to M`: the charts $`\Psi \gg e_i` of {lean}`N`, which have the same
targets as the $`e_i`, the same cutoffs $`\psi_i`, the pulled-back trivializations $`\Psi^* t_i` of
$`\Psi^* E` and the functions $`\rho_i \circ \Psi`. The chart readings of the pullback
$`u \circ \Psi` of a smooth section {lean}`u` of {lean}`E` in these data are the chart readings of
{lean}`u` in the original data. -/
theorem sectionChartReading_pullback (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartReading (fun i ↦ Ψ.transOpenPartialHomeomorph_mem_maximalAtlas le_rfl (he i)) ψ
        (fun i ↦ (t i).pullback (ContinuousMap.ofClass Ψ.toContMDiffMap))
        (fun i ↦ (ρ i).comp Ψ.toContMDiffMap)
        (fun i ↦ Trivialization.tsupport_comp_subset_pullback_baseSet (hρ i)) b s
        (u.pullback Ψ.toContMDiffMap) =
      sectionChartReading he ψ t ρ hρ b s u := by
  ext1 ik
  refine (sectionChartReading_apply _ _ _ _ _ _ s _ ik).trans
    (Eq.trans ?_ (sectionChartReading_apply he ψ t ρ hρ b s u ik).symm)
  congr 1
  ext y
  refine (cutoffPushforwardSchwartz_apply _ _ _ y).trans
    (Eq.trans ?_ (cutoffPushforwardSchwartz_apply (he ik.1) _ _ y).symm)
  rw [Trivialization.cutoffFrameCoeff_pullback (hρ ik.1)]
  -- The chart `Ψ ≫ eᵢ` has inverse `Ψ⁻¹ ∘ eᵢ⁻¹`, and `Ψ` read as a `C^∞` map is `Ψ`, so the
  -- coefficient is evaluated at `Ψ (Ψ⁻¹ (eᵢ⁻¹ y)) = eᵢ⁻¹ y`. The two cutoffs are `ψᵢ`, read in the
  -- target of `eᵢ` or in that of `Ψ ≫ eᵢ`, which is the target of `eᵢ` by definition.
  exact congrArg₂ (· • ·) rfl (congrArg _ (Ψ.apply_symm_apply ((e ik.1).symm y)))

end Diffeomorph
