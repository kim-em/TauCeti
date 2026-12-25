/-
Copyright (c) 2026 Matteo Cipollina and The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.NumberTheory.LFunctions.Dirichlet.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Riemann ξ-function

Riemann's ξ-function is $`\xi(s) = 1/2 + (1/2) s (s - 1) \Lambda_0(s)`, where $`\Lambda_0` is
Mathlib's entire pole-subtracted completion {name}`completedRiemannZeta₀`. It is the entire
extension of $`(1/2) s (s - 1) \pi^{-s/2} \Gamma(s/2) \zeta(s)` across the poles of the completed
zeta function, rather than the pointwise product, which would vanish at $`0` and $`1`: here
$`\xi(0) = \xi(1) = 1/2`.

## Main results

* {forward}`TauCeti.LFunctions.riemannXi`: the function $`\xi`.
* {forward}`TauCeti.LFunctions.differentiable_riemannXi`: $`\xi` is entire.
* {forward}`TauCeti.LFunctions.riemannXi_one_sub`: the reflection $`\xi(1 - s) = \xi(s)`.
* {forward}`TauCeti.LFunctions.logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion`: $`\xi` and
  $`2\xi` have the same logarithmic derivative.
* {forward}`TauCeti.LFunctions.riemannXi_eq_mul_completedRiemannZeta`,
  {forward}`TauCeti.LFunctions.riemannXi_eq_mul_Gammaℝ_mul_riemannZeta`: the product formulas away
  from the poles.
* {forward}`TauCeti.LFunctions.two_mul_riemannXi_eq_dirichletData_entireCompletion`: $`2\xi` is the
  entire completion of the L-function record of the character modulo $`1`.
* The values $`\xi(0) = \xi(1) = 1/2` and $`\xi(2) = \xi(-1) = \pi/6`, the latter using
  {name}`TauCeti.completedRiemannZeta_two`.

## References

* K. S. Kedlaya, _Notes on analytic number theory_, §5.1.

This file is adapted from the Prime Number Theorem and more project by Alex Kontorovich, Terence Tao
and contributors, specifically
[PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/CompletedXi.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/main/PrimeNumberTheoremAnd/Mathlib/Analysis/SpecialFunctions/CompletedXi.lean)
and
[PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaValues.lean](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/main/PrimeNumberTheoremAnd/Mathlib/NumberTheory/LSeries/RiemannZetaValues.lean);
the proofs here are rerouted through
{forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion`.
-/

public section

open Complex
open scoped Real

namespace TauCeti

namespace LFunctions

/-- Riemann's ξ-function $`\xi(s) = (s (s - 1) \Lambda_0(s) + 1) / 2`, the entire extension of
$`(1/2) s (s - 1) \Lambda(s)` across the poles of {forward_lean}`Λ = completedRiemannZeta` at $`0`
and $`1`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

theorem riemannXi_def (s : ℂ) :
    riemannXi s = (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 := (rfl)

/-- Twice the ξ-function is the explicit entire completion of zeta. -/
theorem two_mul_riemannXi (s : ℂ) : 2 * riemannXi s = zetaEntireCompletion s := by
  rw [riemannXi_def, zetaEntireCompletion_def]
  ring

/-- $`2\xi` is the entire completion of the L-function record of the character modulo $`1`. This
is an identity of entire functions, valid also at $`0` and $`1`. -/
theorem two_mul_riemannXi_eq_dirichletData_entireCompletion (χ : DirichletCharacter ℂ 1)
    (hχ : χ.IsPrimitive) (s : ℂ) :
    2 * riemannXi s = (dirichletData χ hχ).entireCompletion s := by
  rw [dirichletData_modOne, riemannZetaData_entireCompletion, two_mul_riemannXi]

/-- The ξ-function is entire. -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  have h : riemannXi = fun s ↦ zetaEntireCompletion s / 2 := by
    funext s
    rw [← two_mul_riemannXi]
    ring
  rw [h]
  exact differentiable_zetaEntireCompletion.div_const 2

/-- $`\xi` and $`\operatorname{zetaEntireCompletion} = 2\xi` have the same logarithmic derivative.
-/
theorem logDeriv_riemannXi_eq_logDeriv_zetaEntireCompletion :
    logDeriv riemannXi = logDeriv zetaEntireCompletion := by
  have hfun : riemannXi = fun z ↦ zetaEntireCompletion z * (1 / 2) := by
    funext z
    rw [← two_mul_riemannXi]
    ring
  funext s
  rw [hfun, logDeriv_mul_const _ _ (by norm_num)]

/-- The reflection $`\xi(1 - s) = \xi(s)`. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul_riemannXi, two_mul_riemannXi, zetaEntireCompletion_one_sub]

/-- Away from $`0` and $`1`, $`\xi(s) = s (s - 1) \Lambda(s) / 2`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [← zetaEntireCompletion_eq_mul hs0 hs1, ← two_mul_riemannXi]
  ring

/-- Away from $`1` and the poles $`0, -2, -4, \ldots` of $`\Gamma_{\mathbb{R}}`,
$`\xi(s) = s (s - 1) \pi^{-s/2} \Gamma(s/2) \zeta(s) / 2`. -/
theorem riemannXi_eq_mul_Gammaℝ_mul_riemannZeta {s : ℂ} (hs1 : s ≠ 1)
    (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    riemannXi s = s * (s - 1) * (Gammaℝ s * riemannZeta s) / 2 := by
  have hΓ : Gammaℝ s ≠ 0 := fun h ↦
    let ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
    hs n hn
  have hs0 : s ≠ 0 := by simpa using hs 0
  rw [riemannXi_eq_mul_completedRiemannZeta hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    mul_div_cancel₀ _ hΓ]

@[simp]
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi_def]

@[simp]
theorem riemannXi_one : riemannXi 1 = 1 / 2 := by
  simp [riemannXi_def]

@[simp]
theorem riemannXi_two : riemannXi 2 = (π : ℂ) / 6 := by
  rw [riemannXi_eq_mul_completedRiemannZeta two_ne_zero (by norm_num), completedRiemannZeta_two]
  ring

@[simp]
theorem riemannXi_neg_one : riemannXi (-1) = (π : ℂ) / 6 := by
  rw [← riemannXi_one_sub]
  norm_num

end LFunctions

end TauCeti
