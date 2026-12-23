/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import scripts.DocRoles

set_option doc.verso true

/-!
# Regularity read through a local diffeomorphism

Let $`\varphi` be a $`C^m` map, $`m \ne 0`, whose derivative at $`a` is invertible. If
$`f \circ \varphi` is $`C^n` at $`a` for some $`n \le m`, then $`f` is $`C^n` at $`\varphi a`
({forward}`ContDiffAt.of_comp_right`): near $`\varphi a`, $`f` is $`f \circ \varphi` composed with
the local inverse of $`\varphi`, which is $`C^m` by the inverse function theorem
({name}`ContDiffAt.to_localInverse`). This is how smoothness of a map defined on a surface is read
off in a chart that covers its domain only up to a periodicity, such as the cylindrical chart of an
end. Together with the chain rule, $`f \circ \varphi` is then $`C^n` at $`a` exactly when $`f` is
$`C^n` at $`\varphi a` ({forward}`ContDiffAt.contDiffAt_comp_iff`).

The same holds for differentiability at a point, over any nontrivially normed field and for a
complete domain $`E`: if $`\varphi` has a strict derivative at $`a` that is a continuous linear
equivalence, then $`f \circ \varphi` is differentiable at $`a` exactly when $`f` is differentiable
at $`\varphi a` ({forward}`HasStrictFDerivAt.differentiableAt_comp_iff`).
-/

public section

namespace ContDiffAt

variable {𝕂 : Type*} [RCLike 𝕂]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕂 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕂 G]

/-- *Regularity read through a local diffeomorphism.* If {lean}`φ` is $`C^m` at {lean}`a`,
$`m \ne 0`, with an invertible derivative there, and $`f \circ \varphi` is $`C^n` at {lean}`a` for
some $`n \le m`, then {lean}`f` is $`C^n` at {lean}`φ a`. -/
theorem of_comp_right {f : F → G} {φ : E → F} {L : E ≃L[𝕂] F} {a : E} {m n : WithTop ℕ∞}
    (hf : ContDiffAt 𝕂 n (f ∘ φ) a) (hφ : ContDiffAt 𝕂 m φ a)
    (hφ' : HasFDerivAt φ (L : E →L[𝕂] F) a) (hm : m ≠ 0) (hnm : n ≤ m) :
    ContDiffAt 𝕂 n f (φ a) := by
  rw [← hφ.localInverse_apply_image hφ' hm] at hf
  refine (hf.comp _ ((hφ.to_localInverse hφ' hm).of_le hnm)).congr_of_eventuallyEq ?_
  filter_upwards [(hφ.hasStrictFDerivAt hφ' hm).eventually_right_inverse] with w hw
  exact congrArg f hw.symm

/-- *Precomposition with a local diffeomorphism.* If {lean}`φ` is $`C^n` at {lean}`a`, $`n \ne 0`,
with an invertible derivative there, then $`f \circ \varphi` is $`C^n` at {lean}`a` exactly when
{lean}`f` is $`C^n` at {lean}`φ a`. -/
theorem contDiffAt_comp_iff {f : F → G} {φ : E → F} {L : E ≃L[𝕂] F} {a : E} {n : WithTop ℕ∞}
    (hφ : ContDiffAt 𝕂 n φ a) (hφ' : HasFDerivAt φ (L : E →L[𝕂] F) a) (hn : n ≠ 0) :
    ContDiffAt 𝕂 n (f ∘ φ) a ↔ ContDiffAt 𝕂 n f (φ a) :=
  ⟨fun hf ↦ hf.of_comp_right hφ hφ' hn le_rfl, fun hf ↦ hf.comp a hφ⟩

end ContDiffAt

namespace HasStrictFDerivAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *Differentiability read through a local diffeomorphism.* If {lean}`φ` has a strict derivative at
{lean}`a` that is a continuous linear equivalence, then $`f \circ \varphi` is differentiable at
{lean}`a` exactly when {lean}`f` is differentiable at {lean}`φ a`. -/
theorem differentiableAt_comp_iff {f : F → G} {φ : E → F} {L : E ≃L[𝕜] F} {a : E}
    (hφ : HasStrictFDerivAt φ (L : E →L[𝕜] F) a) :
    DifferentiableAt 𝕜 (f ∘ φ) a ↔ DifferentiableAt 𝕜 f (φ a) := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp a hφ.differentiableAt⟩
  -- Near `φ a`, `f` is `f ∘ φ` composed with the local inverse of `φ`.
  rw [← hφ.localInverse_apply_image] at hf
  refine (hf.comp _ hφ.to_localInverse.differentiableAt).congr_of_eventuallyEq ?_
  filter_upwards [hφ.eventually_right_inverse] with w hw
  exact congrArg f hw.symm

end HasStrictFDerivAt
