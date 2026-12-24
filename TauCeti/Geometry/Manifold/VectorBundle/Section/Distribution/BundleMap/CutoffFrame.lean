/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.BundleMap
import scripts.DocRoles

set_option doc.verso true

/-!
# Contracting distributional sections in a cut-off frame

Let $`V \to M` be a smooth real vector bundle of finite rank over a finite-dimensional Hausdorff
boundaryless Lindelöf manifold, $`t` a trivialization of $`V` and $`\psi` a smooth cutoff supported
in its base set, with cut-off frame $`e_j = \psi t^{-1} b_j`
({name}`Bundle.Trivialization.cutoffFrameSection`) and cut-off dual frame
$`\varepsilon^j = \psi b_j^* \circ t` ({name}`Bundle.Trivialization.cutoffDualFrame`). A smooth
section $`\varepsilon` of the dual bundle $`V^* = \operatorname{Hom}(V, \mathbb{R})` contracts a
distributional section $`T` of $`V` to the scalar distribution $`\langle T, \varepsilon\rangle`
({name}`TauCeti.BundleDistribution.mapCLM`). Since
$`\sum_j \varepsilon(e_j) \varepsilon^j = \psi^2 \varepsilon`,

$`\sum_j \varepsilon(e_j) \langle T, \varepsilon^j\rangle = \psi^2 \langle T, \varepsilon\rangle`

({forward}`Bundle.Trivialization.sum_smulLeftDualCLM_mapCLM_cutoffDualFrame`), and likewise for the
frame of a frame cutoff ({forward}`TauCeti.FrameCutoff.sum_smulLeftDualCLM_mapCLM_dualFrame`).
Constructions on distributional sections made in a cut-off frame, such as pullbacks and products,
are characterized through this identity.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, second edition,
  Springer, 1990, §6.3 (distributions on manifolds, with values in vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

open TauCeti TauCeti.BundleDistribution in
/-- *Contraction in a cut-off frame.* For a cutoff {lean}`ψ` supported in the base set of a
trivialization {lean}`t` of {lean}`V`, summing the contractions of {lean}`T` with the cut-off dual
frame of {lean}`ψ`, weighted by the contractions of a covector field {lean}`ε` with the cut-off
frame, gives $`\psi^2` times the contraction of {lean}`T` with {lean}`ε`. -/
theorem Bundle.Trivialization.sum_smulLeftDualCLM_mapCLM_cutoffDualFrame
    (t : Trivialization F (π F V)) [MemTrivializationAtlas t] {ψ : C^∞⟮I, M; ℝ⟯}
    (hψ : tsupport ψ ⊆ t.baseSet) {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (T : BundleDistribution I M F V) :
    ∑ j, BundleTest.smulLeftDualCLM
        (contractSection hε (t.cutoffFrameSection ψ hψ (Module.finBasis ℝ F j)))
        (mapCLM (t.contMDiff_cutoffDualFrame hψ
          (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ F).coord j))) T) =
      BundleTest.smulLeftDualCLM (ψ * ψ) (mapCLM hε T) := by
  have hA : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x
        ((ψ * ψ : C^∞⟮I, M; ℝ⟯) x • ε x)) :=
    (ψ * ψ).contMDiff.smul_section hε
  rw [← mapCLM_eq_sum_smulLeftDualCLM hA _ _ _ fun x ↦ ?_]
  · exact mapCLM_eq_smulLeftDualCLM hA _ hε (fun _ ↦ rfl) T
  · -- The frame and the dual frame reproduce `ψ² v`.
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv := congrArg (ε x) (t.sum_cutoffDualFrame_smul_cutoffFrameSection
      (Module.finBasis ℝ F) hψ x v)
    simp only [map_sum, map_smul, smul_eq_mul] at hv
    simp only [ContMDiffMap.coe_mul, Pi.mul_apply, _root_.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, contractSection_apply, smul_eq_mul]
    rw [← sq, ← hv]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

namespace TauCeti.FrameCutoff

open BundleDistribution

/-- *Contraction in the cut-off frame of a frame cutoff.* Summing the contractions of {lean}`T` with
the dual frame $`\varepsilon^j` of a frame cutoff $`\psi`, weighted by the contractions of a
covector field {lean}`ε` with the frame $`e_j`, gives $`\psi^2` times the contraction of {lean}`T`
with {lean}`ε`. -/
theorem sum_smulLeftDualCLM_mapCLM_dualFrame (d : FrameCutoff I F V)
    {ε : ∀ x, V x →L[ℝ] Trivial M ℝ x}
    (hε : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] ℝ) (E := fun x ↦ V x →L[ℝ] Trivial M ℝ x) x (ε x)))
    (T : BundleDistribution I M F V) :
    ∑ j, BundleTest.smulLeftDualCLM (contractSection hε (d.frame j))
        (mapCLM (d.contMDiff_dualFrame j) T) =
      BundleTest.smulLeftDualCLM (d.cutoff * d.cutoff) (mapCLM hε T) := by
  simp only [frame_def, dualFrame_def]
  exact (trivializationAt F V d.base).sum_smulLeftDualCLM_mapCLM_cutoffDualFrame
    d.tsupport_subset hε T

end TauCeti.FrameCutoff
