/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# The trace formula between two different spaces

The trace formula $`\operatorname{Tr}(T_{K_1} T_{K_2}) = \int K_1(x, y) K_2(y, x)`
({name}`TauCeti.trace_integralOperatorL2_comp`) pairs a kernel on $`\Omega \times \Omega'` with a
kernel on $`\Omega' \times \Omega` for two different measure spaces. These Checks take
$`\Omega = \{1\}` and $`\Omega' = \{2\}` (as subtypes of $`\mathbb{N}`) with counting measure,
$`A = E_{12} : L^2(\{2\}) \to L^2(\{1\})` the integral operator of the kernel $`1_{(1, 2)}` and
$`C = E_{21} : L^2(\{1\}) \to L^2(\{2\})` that of $`1_{(2, 1)}`:

$`\operatorname{Tr}(A C) = 1 = k_A(1, 2) k_C(2, 1)`

({forward}`TauCeti.Examples.TwoSpace.trace_integralOperatorL2_kernelA_comp`).
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Lp

namespace TauCeti.Examples.TwoSpace

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The one-point space $`\Omega = \{1\}`. -/
abbrev Ω₁ : Type := ({1} : Set ℕ)

/-- The one-point space $`\Omega' = \{2\}`. -/
abbrev Ω₂ : Type := ({2} : Set ℕ)

/-- The point $`1 \in \Omega`. -/
def one : Ω₁ := ⟨1, rfl⟩

/-- The point $`2 \in \Omega'`. -/
def two : Ω₂ := ⟨2, rfl⟩

variable (𝕜) in
/-- The kernel $`1_{(1, 2)}` of $`A = E_{12} : L^2(\{2\}) \to L^2(\{1\})`. -/
def kernelA : Lp 𝕜 2 ((Measure.count : Measure Ω₁).prod (Measure.count : Measure Ω₂)) :=
  indicatorConstLp 2 (measurableSet_singleton (one, two)) (by simp) 1

variable (𝕜) in
/-- The kernel $`1_{(2, 1)}` of $`C = E_{21} : L^2(\{1\}) \to L^2(\{2\})`. -/
def kernelC : Lp 𝕜 2 ((Measure.count : Measure Ω₂).prod (Measure.count : Measure Ω₁)) :=
  indicatorConstLp 2 (measurableSet_singleton (two, one)) (by simp) 1

@[simp]
theorem kernelA_apply (p : Ω₁ × Ω₂) : kernelA 𝕜 p = 1 := by
  rw [kernelA, ae_iff_of_countable.1 indicatorConstLp_coeFn p (by simp)]
  simp [Subsingleton.elim p (one, two)]

@[simp]
theorem kernelC_apply (p : Ω₂ × Ω₁) : kernelC 𝕜 p = 1 := by
  rw [kernelC, ae_iff_of_countable.1 indicatorConstLp_coeFn p (by simp)]
  simp [Subsingleton.elim p (two, one)]

/-- *Check: the two-space trace formula.*
$`\operatorname{Tr}(E_{12} E_{21}) = 1 = k_{E_{12}}(1, 2) k_{E_{21}}(2, 1)` for
$`E_{12} : L^2(\{2\}) \to L^2(\{1\})` and $`E_{21} : L^2(\{1\}) \to L^2(\{2\})`. -/
theorem trace_integralOperatorL2_kernelA_comp :
    (integralOperatorL2 Measure.count Measure.count (kernelA 𝕜) ∘L
        integralOperatorL2 Measure.count Measure.count (kernelC 𝕜)).trace = 1 ∧
      kernelA 𝕜 (one, two) * kernelC 𝕜 (two, one) = 1 := by
  refine ⟨?_, by simp⟩
  rw [trace_integralOperatorL2_comp, integral_fintype .of_finite]
  simp [Measure.count_prod_count_real_singleton]

end TauCeti.Examples.TwoSpace
