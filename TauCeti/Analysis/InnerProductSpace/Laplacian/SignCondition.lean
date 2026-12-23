/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trigonometric
import scripts.DocRoles

set_option doc.verso true

/-!
# Necessity of the zeroth-order sign condition in the maximum principle

The weak maximum principle for $`-\Delta + c` in
{module -checked}`TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple` assumes
that the zeroth-order coefficient is nonnegative. This file records that the assumption is
essential: the principle fails for every negative constant coefficient.

Let $`c < 0` and $`a = \sqrt{-c}`. On the interval $`[0, \pi / a]`, the function
$`u(x) = \sin(a(x))` is positive in the interior, vanishes on the frontier, and satisfies

$`\Delta u = c u`,

by the eigenvalue identity {name}`TauCeti.laplacian_sin_const_mul` of
{module}`TauCeti.Analysis.InnerProductSpace.Laplacian.Trigonometric`.

Thus $`u` and the zero function are distinct solutions of the homogeneous Dirichlet problem for
$`-\Delta + c`, and the boundary estimate $`u \le 0` fails in the interior. In particular, both the
weak maximum principle and Dirichlet uniqueness fail for every negative constant zeroth-order
coefficient. Here $`u` is the first Dirichlet eigenfunction of $`-\Delta` on $`[0, \pi / a]`.

## Main declarations

* {forward}`TauCeti.exists_laplacian_eq_mul_eqOn_zero_frontier_pos_of_neg`: for every negative
  constant $`c`, a fully quantified counterexample to dropping the nonnegativity assumption from the
  zeroth-order maximum principle.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Set

/-- Every negative constant zeroth-order coefficient violates the weak maximum principle.

For every $`c < 0` there are a compact set $`K` and a function $`f`, continuous on $`K` and $`C^2`
on its interior, such that $`\Delta f = c f` in the interior and $`f = 0` on the frontier, but $`f`
is positive somewhere in $`K`. With $`a = \sqrt{-c}`, the witnesses are $`K = [0, \pi / a]` and
$`f(x) = \sin(a x)`.

Consequently, the nonnegativity hypothesis on {lean}`c` in
{name (scope := "TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple")}`TauCeti.le_of_mul_le_laplacian_le_frontier`
and
{name (scope := "TauCeti.Analysis.InnerProductSpace.Laplacian.ZerothOrderMaximumPrinciple")}`TauCeti.eqOn_of_laplacian_sub_mul_eq_of_eqOn_frontier`
cannot be weakened to allow any negative constant. -/
theorem exists_laplacian_eq_mul_eqOn_zero_frontier_pos_of_neg {c : ℝ} (hc : c < 0) :
    ∃ (K : Set ℝ) (f : ℝ → ℝ), IsCompact K ∧ ContinuousOn f K ∧
      (∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x) ∧
      (∀ ⦃x⦄, x ∈ interior K → Δ f x = c * f x) ∧ Set.EqOn f 0 (frontier K) ∧
      ∃ x ∈ K, 0 < f x := by
  have ha : 0 < √(-c) := Real.sqrt_pos.2 (neg_pos.2 hc)
  refine ⟨Icc 0 (Real.pi / √(-c)), fun x => Real.sin (√(-c) * x), isCompact_Icc, by fun_prop,
    fun _ _ => by fun_prop, fun x _ => ?_, ?_, Real.pi / (2 * √(-c)), ?_, ?_⟩
  · rw [laplacian_sin_const_mul, Real.sq_sqrt (neg_pos.2 hc).le, neg_neg]
  · rw [frontier_Icc (by positivity)]
    rintro x (rfl | rfl) <;> simp [mul_div_cancel₀ _ ha.ne']
  · exact ⟨by positivity, by gcongr; linarith⟩
  · have h : √(-c) * (Real.pi / (2 * √(-c))) = Real.pi / 2 := by field_simp
    simp [h]

end TauCeti

end
