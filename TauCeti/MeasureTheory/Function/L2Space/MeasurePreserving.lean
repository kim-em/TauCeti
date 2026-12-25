/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonality in $`L^2` from a measure-preserving symmetry

If a map $`T` preserves the measure $`\mu`, a function of $`L^2(\mu)` that is invariant under $`T`
is orthogonal to every function of $`L^2(\mu)` that changes sign under $`T`
({forward}`MeasureTheory.L2.inner_eq_zero_of_measurePreserving`). For the reflection $`T(x) = -x` of
a symmetric measure this is the orthogonality of even and odd functions.

This generalizes the orthogonality argument adapted from B. Braams, lean-CKSD, file
CKSD/Asymptotics/Semiparametric.lean (the source's lemma that the efficient score is orthogonal to
the location score).
-/

public section

open scoped InnerProductSpace

namespace MeasureTheory.L2

variable {X E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]

/-- If {lean}`T` preserves {lean}`μ`, then $`f \in L^2(\mu)` with $`f \circ T = f` is orthogonal to
$`g \in L^2(\mu)` with $`g \circ T = -g`. -/
theorem inner_eq_zero_of_measurePreserving {T : X → X} (hT : MeasurePreserving T μ μ)
    {f g : Lp E 2 μ} (hf : f ∘ T =ᵐ[μ] f) (hg : g ∘ T =ᵐ[μ] -g) : ⟪f, g⟫_𝕜 = 0 := by
  have hm : AEStronglyMeasurable (fun x ↦ ⟪f x, g x⟫_𝕜) (μ.map T) := by
    rw [hT.map_eq]
    exact (Lp.aestronglyMeasurable f).inner (Lp.aestronglyMeasurable g)
  have h : ∫ x, ⟪f x, g x⟫_𝕜 ∂μ = -∫ x, ⟪f x, g x⟫_𝕜 ∂μ := by
    refine ((congrArg (fun ν ↦ ∫ x, ⟪f x, g x⟫_𝕜 ∂ν) hT.map_eq).symm.trans
      (integral_map hT.aemeasurable hm)).trans ?_
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hf, hg] with x hfx hgx
    rw [← inner_neg_right, ← Pi.neg_apply, ← hgx, ← hfx, Function.comp_apply, Function.comp_apply]
  rw [inner_def]
  exact self_eq_neg.1 h

end MeasureTheory.L2
