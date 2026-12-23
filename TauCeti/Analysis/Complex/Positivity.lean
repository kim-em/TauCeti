/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantitative positivity bounds for entire functions from Taylor derivatives

If an entire function $`h : \mathbb{C} \to \mathbb{C}` has real nonnegative iterated derivatives at
$`0`, subtracting a single Taylor monomial $`a_0 \cdot z^n_0` with
$`a_0 \cdot n_0! \le \operatorname{Re}(\operatorname{iteratedDeriv}(n_0, h, 0))` preserves
nonnegativity of all Taylor derivatives at $`0`. Applying
{name}`Differentiable.nonneg_of_iteratedDeriv_nonneg` to the remainder gives the lower bound
$`a_0 \cdot x^{n_0} \le \operatorname{Re}(h(x))` for all $`x \ge 0`.

## Main results

* {forward}`Differentiable.mul_pow_le_re_of_iteratedDeriv_nonneg`: Taylor monomial lower bound on
  $`[0, \infty)` for entire functions with real nonnegative iterated derivatives at $`0`.
-/

public section

open Complex

namespace Differentiable

/-- An entire function {lean}`h` whose Taylor derivatives at $`0` are real and nonnegative satisfies
{lean}`a₀ * x ^ n₀ ≤ (h x).re` for all $`x \ge 0` whenever
$`a_0 \cdot n_0! \le \operatorname{Re}(\operatorname{iteratedDeriv}(n_0, h, 0))`.
-/
theorem mul_pow_le_re_of_iteratedDeriv_nonneg {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (hnonneg : ∀ n : ℕ, (iteratedDeriv n h 0).im = 0 ∧ 0 ≤ (iteratedDeriv n h 0).re)
    {n₀ : ℕ} {a₀ : ℝ} (ha₀ : a₀ * (n₀.factorial : ℝ) ≤ (iteratedDeriv n₀ h 0).re)
    {x : ℝ} (hx : 0 ≤ x) :
    a₀ * x ^ n₀ ≤ (h (x : ℂ)).re := by
  have hrem_diff : Differentiable ℂ (fun z : ℂ ↦ h z - (a₀ : ℂ) • z ^ n₀) :=
    hh.sub ((differentiable_id.pow n₀).const_smul (a₀ : ℂ))
  open scoped ComplexOrder in
  have hrem_deriv (n : ℕ) :
      0 ≤ iteratedDeriv n (fun z : ℂ ↦ h z - (a₀ : ℂ) • z ^ n₀) 0 := by
    rw [iteratedDeriv_fun_sub hh.contDiff.contDiffAt (by fun_prop),
      iteratedDeriv_fun_const_smul_field, iteratedDeriv_fun_pow_zero]
    split_ifs with hn
    · subst n
      have hc_eq : iteratedDeriv n₀ h 0 = (((iteratedDeriv n₀ h 0).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [(hnonneg n₀).1])
      rw [hc_eq, smul_eq_mul, Complex.nonneg_iff]
      exact ⟨by simpa using sub_nonneg.mpr ha₀, by simp⟩
    · simpa [Complex.nonneg_iff, eq_comm, and_comm] using hnonneg n
  open scoped ComplexOrder in
  have hrem_nonneg : (0 : ℂ) ≤ h (x : ℂ) - (a₀ : ℂ) • (x : ℂ) ^ n₀ :=
    hrem_diff.nonneg_of_iteratedDeriv_nonneg hrem_deriv (Complex.real_le_real.mpr hx)
  open scoped ComplexOrder in
  simpa [sub_nonneg, ← Complex.ofReal_pow] using (Complex.nonneg_iff.mp hrem_nonneg).1

end Differentiable
