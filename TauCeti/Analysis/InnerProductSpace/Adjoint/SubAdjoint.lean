/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Entries of $`A - A^\dagger`

For a bounded operator $`A` on a Hilbert space, the antisymmetrized entry
$`\langle e, A(w)\rangle - \langle A(e), w\rangle` is the entry
$`\langle e, (A - A^\dagger)(w)\rangle` of $`A - A^\dagger`
({forward}`ContinuousLinearMap.inner_apply_sub_inner_apply_eq_inner_sub_adjoint`), so it is bounded
by $`\|A - A^\dagger\| \, \|e\| \, \|w\|`
({forward}`ContinuousLinearMap.norm_inner_apply_sub_inner_apply_le`).

For a function $`U` with values in the operators on a real inner product space and unit vectors $`e`
and $`w`, the antisymmetrized entry
$`x \mapsto \langle e, U(x)(w)\rangle - \langle w, U(x)(e)\rangle`, regarded as a complex function,
therefore has $`L^p` norm at most that of $`x \mapsto U(x) - U(x)^\dagger`
({forward}`MeasureTheory.MemLp.eLpNorm_compLp_sub_compLp_le`). When $`U` is the derivative of a
vector field $`u`, these are the entries $`\partial_w u_e - \partial_e u_w` of the vorticity tensor
of $`u`.
-/

public section

open ContinuousLinearMap
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- The antisymmetrized entry $`\langle e, A(w)\rangle - \langle A(e), w\rangle` of an operator is
the entry of $`A - A^\dagger`. -/
theorem inner_apply_sub_inner_apply_eq_inner_sub_adjoint (A : E →L[𝕜] E) (e w : E) :
    ⟪e, A w⟫_𝕜 - ⟪A e, w⟫_𝕜 = ⟪e, (A - adjoint A) w⟫_𝕜 := by
  rw [sub_apply, inner_sub_right, adjoint_inner_right]

/-- The antisymmetrized entry $`\langle e, A(w)\rangle - \langle A(e), w\rangle` of an operator is
bounded by the operator norm of $`A - A^\dagger`. -/
theorem norm_inner_apply_sub_inner_apply_le (A : E →L[𝕜] E) (e w : E) :
    ‖⟪e, A w⟫_𝕜 - ⟪A e, w⟫_𝕜‖ ≤ ‖A - adjoint A‖ * ‖e‖ * ‖w‖ := by
  rw [inner_apply_sub_inner_apply_eq_inner_sub_adjoint]
  calc _ ≤ ‖e‖ * ‖(A - adjoint A) w‖ := norm_inner_le_norm _ _
    _ ≤ ‖e‖ * (‖A - adjoint A‖ * ‖w‖) := by gcongr; exact le_opNorm _ _
    _ = _ := by ring

end ContinuousLinearMap

namespace MeasureTheory.MemLp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] {q : ℝ≥0∞} {U : α → E →L[ℝ] E}

/-- For $`U \in L^q` with values in the operators on a real inner product space and unit vectors
{lean}`e` and {lean}`w`, the antisymmetrized entry
$`\langle e, U(w)\rangle - \langle w, U(e)\rangle` of {lean}`U`, regarded as a complex function, has
$`L^p` norm at most that of $`U - U^\dagger`, for every {lean}`p`. -/
theorem eLpNorm_compLp_sub_compLp_le (hU : MemLp U q μ) {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1)
    (p : ℝ≥0∞) :
    eLpNorm (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).compLp (hU.toLp U) -
        ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).compLp (hU.toLp U)) p μ ≤
      eLpNorm (fun x ↦ U x - adjoint (U x)) p μ := by
  refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
  filter_upwards [Lp.coeFn_sub
      (((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).compLp (hU.toLp U))
      (((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).compLp (hU.toLp U)),
    ((Complex.ofRealCLM ∘L innerSL ℝ e) ∘L apply ℝ E w).coeFn_compLp (hU.toLp U),
    ((Complex.ofRealCLM ∘L innerSL ℝ w) ∘L apply ℝ E e).coeFn_compLp (hU.toLp U),
    hU.coeFn_toLp] with x hsub h₁ h₂ hx
  simp only [hsub, Pi.sub_apply, h₁, h₂, hx, comp_apply, apply_apply, innerSL_apply_apply,
    Complex.ofRealCLM_apply, ← Complex.ofReal_sub, Complex.norm_real, real_inner_comm (U x e)]
  simpa [he, hw] using (U x).norm_inner_apply_sub_inner_apply_le e w

end MeasureTheory.MemLp
