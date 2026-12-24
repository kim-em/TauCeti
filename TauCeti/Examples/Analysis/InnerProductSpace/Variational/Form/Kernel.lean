/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Kernel
import TauCeti.Examples.Analysis.InnerProductSpace.Variational.CompactFormPair.Basic
import TauCeti.Examples.Analysis.InnerProductSpace.Variational.DiagForm

set_option doc.verso true

/-!
# Checks for the kernel-orthogonal Poincaré connector

Two compact form pairs on $`\mathbb{k}^2` with $`V = H` and $`j = \operatorname{id}`.

* The form $`a = \operatorname{diag}(1, -1)`, $`a(u, v) = \overline{u_1} v_1 - \overline{u_2} v_2`,
  is not nonnegative: $`q(e_2) = -1`. The vector $`(1, 1)` has $`q(1, 1) = 0` but does not lie in
  the form kernel $`N`, since $`a((1, 1), e_1) = 1`. So the hypothesis $`q \ge 0` is used in
  identifying $`N` with $`\{q = 0\}`
  ({name}`TauCeti.CompactFormPair.mem_formKernel_iff_energy_eq_zero`).
* The zero form has $`N = V`, so $`W = (j N)^\perp = 0` and the constrained sphere $`S_W` is empty:
  the best constant $`\delta`, the minimum of $`q` on $`S_W`, is not defined. The $`W = 0` clause
  ({name}`TauCeti.CompactFormPair.finiteDimensional_of_orthogonal_eq_bot`) gives that $`H` is finite
  dimensional, as it is.
-/

public section

noncomputable section

open RCLike ComplexConjugate

namespace TauCeti.FormKernelExamples

open CompactFormPairExamples VariationalExamples

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## $`\operatorname{diag}(1, -1)` -/

/-- The compact form pair $`(\operatorname{id}, \operatorname{diag}(1, -1))` on $`\mathbb{k}^2`,
with shift $`\omega = 2`. -/
def diagOneNegOnePair :
    CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  idPair (diagForm ![1, -1]) (diagForm_hermitian _) 2 fun u ↦ by
    rw [re_diagForm_self, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg ‖u 0‖, sq_nonneg ‖u 1‖]

/-- The energy of $`\operatorname{diag}(1, -1)` is $`|u_1|^2 - |u_2|^2`. -/
theorem energy_diagOneNegOnePair (u : EuclideanSpace 𝕜 (Fin 2)) :
    diagOneNegOnePair.energy u = ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 := by
  rw [CompactFormPair.energy_def, diagOneNegOnePair, idPair_form, re_diagForm_self]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The energy of `diag(1, -1)` is not nonnegative: `q(e₂) = -1`. -/
example : diagOneNegOnePair.energy (EuclideanSpace.single (1 : Fin 2) (1 : 𝕜)) = -1 := by
  simp [energy_diagOneNegOnePair]

/-- `q(1, 1) = 0` for `diag(1, -1)`. -/
example : diagOneNegOnePair.energy (!₂[1, 1] : EuclideanSpace 𝕜 (Fin 2)) = 0 := by
  simp [energy_diagOneNegOnePair]

/-- `(1, 1)` is not in the form kernel of `diag(1, -1)`, although its energy vanishes. -/
example : (!₂[1, 1] : EuclideanSpace 𝕜 (Fin 2)) ∉ diagOneNegOnePair.formKernel := by
  rw [CompactFormPair.mem_formKernel]
  intro h
  have h1 := h (EuclideanSpace.single 0 1)
  simp [diagOneNegOnePair] at h1

/-! ### The zero form -/

/-- The compact form pair $`(\operatorname{id}, 0)` on $`\mathbb{k}^2`, with shift $`\omega = 1`. -/
def zeroPair : CompactFormPair 𝕜 (EuclideanSpace 𝕜 (Fin 2)) (EuclideanSpace 𝕜 (Fin 2)) :=
  idPair 0 (fun _ _ ↦ by simp) 1 fun _ ↦ by simp

/-- For the zero form, the form kernel is everything: $`N = V`. -/
theorem formKernel_zeroPair : (zeroPair (𝕜 := 𝕜)).formKernel = ⊤ := by
  ext u
  simp only [CompactFormPair.mem_formKernel, Submodule.mem_top, iff_true]
  simp [zeroPair]

/-- For the zero form, $`W = (j N)^\perp = 0`. -/
theorem formKernelImage_orthogonal_zeroPair : (zeroPair (𝕜 := 𝕜)).formKernelImageᗮ = ⊥ := by
  rw [Submodule.orthogonal_eq_bot_iff, eq_top_iff]
  intro x _
  rw [CompactFormPair.mem_formKernelImage, formKernel_zeroPair]
  exact ⟨x, Submodule.mem_top, by simp [zeroPair]⟩

/-- For the zero form, the constrained sphere `S_W` of `W = (j N)ᗮ` is empty, so the best
constant `δ` is not defined. -/
example : (zeroPair (𝕜 := 𝕜)).unitConstraint (zeroPair (𝕜 := 𝕜)).formKernelImageᗮ = ∅ := by
  rw [formKernelImage_orthogonal_zeroPair, Set.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hu, h1⟩ := CompactFormPair.mem_unitConstraint.1 hu
  rw [Submodule.mem_bot] at hu
  simp [hu] at h1

/-- The `W = 0` clause: `H` is finite dimensional. -/
example : FiniteDimensional 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  zeroPair.finiteDimensional_of_orthogonal_eq_bot formKernelImage_orthogonal_zeroPair

end TauCeti.FormKernelExamples
