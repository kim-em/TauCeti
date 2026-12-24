/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.AddCircle
public import TauCeti.Geometry.Manifold.DeRham.HomologyPeriod
import scripts.DocRoles

set_option doc.verso true

/-!
# Periods of closed one-forms on loops of the circle

A continuous loop $`g : \mathbb{R} / \mathbb{Z} \to M` has the homology class
$`g_*[S^1] \in H_1(M; \mathbb{Z})`, the image of the circuit class
{lean}`AddCircle.fundamentalClass 1`. When the loop reads $`s \mapsto c s` on $`[0, 1]` for a $`C^1`
curve $`c`, the period of a closed $`C^1` one-form on this class is the line integral of the form
along $`c` over one period
({forward}`TauCeti.homologyPeriodHom_singularHomologyMap_fundamentalClass`). Since periods are
defined on homology classes, this is how line integrals of closed forms along freely homotopic
loops, such as the loops of a swept torus, are compared.

## Main results

* {forward}`TauCeti.homologyPeriodHom_singularHomologyMap_fundamentalClass`: the period on the class
  of a $`C^1` loop of the circle is its line integral.

## References

* M. Farber, _Topology of Closed One-Forms_, Section 1.1 (the homomorphism of periods
  $`H_1(M; \mathbb{Z}) \to \mathbb{R}`).
-/

public section

noncomputable section

open Set TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

variable {E H : Type*} {M F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [CompleteSpace F]
  {θ : RoughForm I M F 1}

/-- *The period on the class of a $`C^1` loop is its line integral.* Let $`g : S^1 \to M` be a loop
of the circle $`\mathbb{R} / \mathbb{Z}` which reads $`s \mapsto c s` on $`[0, 1]`, for a $`C^1`
curve {lean}`c`. The period of a closed $`C^1` one-form on the class $`g_*[S^1]` is the line
integral of the form along {lean}`c` over one period. -/
theorem homologyPeriodHom_singularHomologyMap_fundamentalClass (hθ : IsSmoothForm I 1 θ)
    (hclosed : mextDeriv θ = 0) (g : C(UnitAddCircle, M)) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I 1 c) (hgc : ∀ s : unitInterval, g (s : ℝ) = c s) :
    homologyPeriodHom θ (ContinuousMap.singularHomologyMap ℤ 1 g (AddCircle.fundamentalClass 1)) =
      pathIntegral θ c 0 1 := by
  rw [AddCircle.fundamentalClass_def, ContinuousMap.singularHomologyMap_loopClass,
    homologyPeriodHom_loopClass]
  refine pathClassIntegral_mk_eq_pathIntegral hθ hclosed hc fun t ↦ ?_
  rw [Path.map_coe, Function.comp_apply, AddCircle.zsmulLoop_apply]
  simp [hgc]

end TauCeti
