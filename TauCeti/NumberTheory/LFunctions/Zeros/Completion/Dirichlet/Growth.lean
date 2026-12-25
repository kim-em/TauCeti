/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.FiniteOrder
public import TauCeti.NumberTheory.LSeries.HurwitzZeta.Growth

import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import scripts.DocRoles

set_option doc.verso true

/-!
# Order one of primitive Dirichlet completions

For a primitive nonprincipal Dirichlet character $`\chi` modulo $`N`, the completed function of the
record {name (full := TauCeti.LFunctions.dirichletData)}`dirichletData` for $`\chi` and its
primitivity proof is $`N^{s / 2}` times Mathlib's completed L-function. The polar terms
of Mathlib's Hurwitz decomposition cancel, so it is $`N^{s / 2}` times the entire periodic
completion {name}`ZMod.completedLFunction₀` of $`\chi`. This is $`N^{-s / 2}`
times a finite combination of entire parts of Hurwitz functional-equation pairs, whose kernels
decay exponentially.

The split Mellin estimates therefore give an explicit bound
$`\|\Lambda(s)\| \le \exp (C (1 + \|s\|) \log (2 + \|s\|))` on the whole plane. Hence the completion
has order at most one
({forward (full := TauCeti.LFunctions.dirichletData_completed_orderLE_one)}`dirichletData_completed_orderLE_one`,
the Dirichlet instance of the order bound for split Mellin integrals). Combining with
{name (full := TauCeti.LFunctions.orderLE_zetaEntireCompletion)}`orderLE_zetaEntireCompletion` at
conductor $`1` shows that the entireCompletion of
{name (full := TauCeti.LFunctions.dirichletData)}`dirichletData` applied to $`\chi` and the
primitivity proof hχ has order at most one
({forward (full := TauCeti.LFunctions.dirichletData_entireCompletion_orderLE_one)}`dirichletData_entireCompletion_orderLE_one`)
and the record itself has finite order
({forward (full := TauCeti.LFunctions.dirichletData_isFiniteOrder)}`dirichletData_isFiniteOrder`)
for every primitive Dirichlet character $`\chi`.

This route does not use Stirling's formula, partial summation or the functional equation.

## References

* H. Iwaniec and E. Kowalski, _Analytic Number Theory_, Chapter 5.
* H. Davenport, _Multiplicative Number Theory_, Chapter 12.
-/

public section

open Complex

namespace TauCeti.LFunctions

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-- The completed function of a primitive nonprincipal Dirichlet record is the conductor power
times the entire periodic completion. -/
theorem dirichletData_completed_eq_mul_completedLFunction₀ (hne : χ ≠ 1) (s : ℂ) :
    (dirichletData χ hχ).completed s = (N : ℂ) ^ (s / 2) * ZMod.completedLFunction₀ (χ ·) s := by
  rw [dirichletData_completed, χ.completedLFunction_eq_completedLFunction₀ hne]

/-- *Explicit order-one bound.* The completed function of a primitive nonprincipal Dirichlet
record satisfies $`\|\Lambda(s)\| \le \exp (C (1 + \|s\|) \log (2 + \|s\|))` on the whole plane. -/
theorem exists_norm_dirichletData_completed_le_exp_mul_log (hne : χ ≠ 1) :
    ∃ C > 0, ∀ s : ℂ, ‖(dirichletData χ hχ).completed s‖ ≤
      Real.exp (C * (1 + ‖s‖) * Real.log (2 + ‖s‖)) := by
  obtain ⟨C, hC, hb⟩ := ZMod.exists_norm_completedLFunction₀_le_exp_mul_log (χ ·)
  refine ⟨Real.log N + C, by positivity, fun s ↦ ?_⟩
  have hpow := norm_natCast_cpow_ofReal_mul_le_exp_mul_log (NeZero.ne N) (1 / 2) s
  rw [show ((1 / 2 : ℝ) : ℂ) * s = s / 2 by push_cast; ring,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_one_div_cancel two_ne_zero, one_mul] at hpow
  rw [dirichletData_completed_eq_mul_completedLFunction₀ χ hχ hne, norm_mul, add_mul, add_mul,
    Real.exp_add]
  exact mul_le_mul hpow (hb s) (norm_nonneg _) (Real.exp_pos _).le

/-- *Order at most one.* The completed function of a primitive nonprincipal Dirichlet record
is entire of order at most one. -/
theorem dirichletData_completed_orderLE_one (hne : χ ≠ 1) :
    OrderLE (dirichletData χ hχ).completed 1 := by
  obtain ⟨C, -, hC⟩ := exists_norm_dirichletData_completed_le_exp_mul_log χ hχ hne
  exact orderLE_one_of_norm_le_exp_mul_log hC

/-- *Order at most one.* The entire completion of any primitive Dirichlet record has growth order
at most $`1`. -/
theorem dirichletData_entireCompletion_orderLE_one :
    OrderLE (dirichletData χ hχ).entireCompletion 1 := by
  by_cases hN : N = 1
  · subst N
    rw [dirichletData_modOne, riemannZetaData_entireCompletion]
    exact orderLE_zetaEntireCompletion
  · have hne : χ ≠ 1 := mt hχ.eq_one_iff.mp hN
    rw [dirichletData_entireCompletion_of_ne_one χ hχ hne]
    exact dirichletData_completed_orderLE_one χ hχ hne

/-- Any primitive Dirichlet record has finite order. -/
theorem dirichletData_isFiniteOrder : (dirichletData χ hχ).IsFiniteOrder :=
  (dirichletData_entireCompletion_orderLE_one χ hχ).isFiniteOrder

end TauCeti.LFunctions
