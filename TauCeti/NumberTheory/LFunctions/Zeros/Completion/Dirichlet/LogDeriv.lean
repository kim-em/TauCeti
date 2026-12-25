/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DirichletCharacter.LFunction.Completed.LogDeriv
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Dirichlet.Basic

import TauCeti.NumberTheory.LFunctions.Dirichlet.LogDeriv

set_option doc.verso true

/-!
# Logarithmic derivatives of completed Dirichlet functions

Let $`\chi` be a primitive Dirichlet character of conductor $`N`, and write $`\Lambda_0`, the entire
completion of {name}`TauCeti.LFunctions.dirichletData` applied to $`\chi` and $`h\chi`. For
$`\chi \ne 1`, $`\Lambda_0 s = N^{s / 2} \Lambda(\chi, s)`. Away from the zeros of
$`L(\chi, \cdot)`,
$`\Lambda_0'/\Lambda_0 (s) = \tfrac{1}{2} \log N + \Gamma_\mathbb{R}'/\Gamma_\mathbb{R} (s + a) + L'/L (s, \chi)`,
where $`a` is $`0` for even and $`1` for odd characters; the gamma term equals
$`\psi((s + a)/2)/2 - \tfrac{1}{2} \log \pi`. These are the terms of the partial-fraction expansion
of $`\Lambda_0'/\Lambda_0` other than its sum over zeros.

For every primitive character $`\chi` (including conductor $`1`), the functional equation gives
$`\Lambda_0'/\Lambda_0(\chi, 1 - s) = -\Lambda_0'/\Lambda_0(\chi^{-1}, s)` and conjugation gives
$`\Lambda_0'/\Lambda_0(\chi^{-1}, \operatorname{conj}(s)) = \operatorname{conj}(\Lambda_0'/\Lambda_0(\chi, s))`.
Both hold at every $`s`, including zeros, where every logarithmic derivative involved is zero.
Together they reflect $`\Lambda_0'/\Lambda_0(\chi, \cdot)` across the critical line:
$`\Lambda_0'/\Lambda_0(\chi, 1 - \operatorname{conj}(s)) = -\operatorname{conj}(\Lambda_0'/\Lambda_0(\chi, s))`.
For a quadratic character $`\Lambda_0'/\Lambda_0` is therefore real on the real axis.

On each compact subset of the positive half-plane, away from the zeros of $`L(\chi, \cdot)`, the
difference $`\Lambda_0'/\Lambda_0 (s) - \tfrac{1}{2} \log N - L'/L (s, \chi)` is bounded for all
$`\chi \ne 1` by one constant, chosen before the modulus and the character. On $`[1, 2]` the
condition $`L(\chi, \sigma) \ne 0` holds automatically, so this compares
$`\operatorname{Re} \Lambda_0'/\Lambda_0(\sigma)` with
$`\tfrac{1}{2} \log N + \operatorname{Re} L'/L(\sigma, \chi)` everywhere there, as in the real-zero
estimates for Dirichlet L-functions.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., Chapters 12 and 14.
* H. L. Montgomery and R. C. Vaughan, _Multiplicative Number Theory I_ (2006), §§10.2 and 11.2.
-/

public section

open Complex ComplexConjugate Filter Topology

namespace TauCeti.LFunctions

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive)

/-- The conductor factor contributes $`\tfrac{1}{2} \log N` to the logarithmic derivative of the
entire completion. -/
theorem logDeriv_dirichletData_entireCompletion_eq_completed (hne : χ ≠ 1) {s : ℂ}
    (hs : χ.completedLFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      (Real.log N : ℂ) / 2 + logDeriv χ.completedLFunction s := by
  rw [dirichletData_entireCompletion_of_ne_one χ hχ hne,
    hχ.logDeriv_dirichletData_completed_eq_completed hs]

/-- Away from the zeros of a primitive nonprincipal $`L(\chi, \cdot)`, the logarithmic derivative of
its entire completion is
$`\tfrac{1}{2} \log N + \Gamma_\mathbb{R}'/\Gamma_\mathbb{R} (s + a) + L'/L (s, \chi)`, for parity
$`a`. -/
theorem logDeriv_dirichletData_entireCompletion (hne : χ ≠ 1) {s : ℂ}
    (hL : χ.LFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      (Real.log N : ℂ) / 2 + logDeriv χ.gammaFactor s + logDeriv χ.LFunction s := by
  have hN : N ≠ 1 := fun h ↦ hne (χ.level_one' h)
  have hΛ := (χ.completedLFunction_ne_zero_and_gammaFactor_ne_zero (.inr hN) hL).1
  rw [logDeriv_dirichletData_entireCompletion_eq_completed χ hχ hne hΛ,
    χ.logDeriv_completedLFunction (.inr hN) (.inr hne) hL, add_assoc]

/-- Away from the zeros of $`L(\chi, \cdot)`, the real part of the
entire completion's logarithmic derivative is the sum of the conductor, gamma and $`L'/L`
real parts. -/
theorem _root_.DirichletCharacter.re_logDeriv_dirichletData_entireCompletion
    (hne : χ ≠ 1) {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    (logDeriv (dirichletData χ hχ).entireCompletion s).re =
      Real.log N / 2 + (logDeriv χ.gammaFactor s).re + (logDeriv χ.LFunction s).re := by
  rw [logDeriv_dirichletData_entireCompletion χ hχ hne hL, add_re, add_re, div_ofNat_re,
    ofReal_re]

open scoped Classical in
/-- The logarithmic derivative of the completed Dirichlet function with the explicit digamma
form of its gamma term. -/
theorem logDeriv_dirichletData_entireCompletion_eq_digamma (hne : χ ≠ 1) {s : ℂ}
    (hL : χ.LFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      (Real.log N : ℂ) / 2 + (digamma ((s + if χ.Even then 0 else 1) / 2) / 2 -
        (Real.log Real.pi : ℂ) / 2) + logDeriv χ.LFunction s := by
  have hN : N ≠ 1 := fun h ↦ hne (χ.level_one' h)
  rw [dirichletData_entireCompletion_of_ne_one χ hχ hne,
    hχ.logDeriv_dirichletData_completed_eq_digamma (.inr hN) (.inr hne) hL]

/-- Away from the zeros of a primitive nonprincipal Dirichlet L-function, the logarithmic derivative
of its entire completion has a shifted real gamma term. The correction $`-(a - 1) / s`, with $`a` =
{lean}`χ.gammaPoleOffset`, accounts for the even gamma factor's pole at zero. -/
theorem _root_.DirichletCharacter.logDeriv_dirichletData_entireCompletion_eq_logDeriv_Gammaℝ_add
    (hne : χ ≠ 1) {s : ℂ} (hL : χ.LFunction s ≠ 0) :
    logDeriv (dirichletData χ hχ).entireCompletion s =
      (Real.log N : ℂ) / 2 + (logDeriv Gammaℝ (s + χ.gammaPoleOffset) -
        ((χ.gammaPoleOffset : ℂ) - 1) / s) + logDeriv χ.LFunction s := by
  have hN : N ≠ 1 := fun h ↦ hne (χ.level_one' h)
  have hΓ := (χ.completedLFunction_ne_zero_and_gammaFactor_ne_zero (.inr hN) hL).2
  rw [logDeriv_dirichletData_entireCompletion χ hχ hne hL,
    χ.logDeriv_gammaFactor_eq_logDeriv_Gammaℝ_add_sub_div hΓ]

/-- The functional equation reflects the logarithmic derivative of a primitive Dirichlet entire
completion to that of the inverse character. -/
theorem logDeriv_dirichletData_entireCompletion_one_sub (s : ℂ) :
    logDeriv (dirichletData χ hχ).entireCompletion (1 - s) =
      -logDeriv (dirichletData χ⁻¹ hχ.inv).entireCompletion s := by
  simpa only [dirichletData_dual] using
    (dirichletData_hasFunctionalEquation χ hχ).logDeriv_entireCompletion_one_sub
      (dirichletData_hasMeromorphicContinuation χ hχ) s

/-- Conjugation exchanges the logarithmic derivatives of the entire completions of a primitive
character and its inverse. -/
theorem logDeriv_dirichletData_entireCompletion_inv_conj (s : ℂ) :
    logDeriv (dirichletData χ⁻¹ hχ.inv).entireCompletion (conj s) =
      conj (logDeriv (dirichletData χ hχ).entireCompletion s) := by
  simpa only [dirichletData_dual] using
    (dirichletData_hasMeromorphicContinuation χ hχ).logDeriv_dual_entireCompletion_conj s

/-- The functional equation against $`\chi^{-1}` and conjugation together reflect the logarithmic
derivative across the critical line:
$`\Lambda_0'/\Lambda_0(1 - \operatorname{conj}(s)) = -\operatorname{conj}(\Lambda_0'/\Lambda_0(s))`.
-/
theorem logDeriv_dirichletData_entireCompletion_one_sub_conj (s : ℂ) :
    logDeriv (dirichletData χ hχ).entireCompletion (1 - conj s) =
      -conj (logDeriv (dirichletData χ hχ).entireCompletion s) := by
  rw [logDeriv_dirichletData_entireCompletion_one_sub χ hχ,
    logDeriv_dirichletData_entireCompletion_inv_conj χ hχ]

/-- For a primitive quadratic character, conjugation commutes with the logarithmic derivative of
the entire completion. -/
theorem logDeriv_dirichletData_entireCompletion_conj (hq : χ.IsQuadratic) (s : ℂ) :
    logDeriv (dirichletData χ hχ).entireCompletion (conj s) =
      conj (logDeriv (dirichletData χ hχ).entireCompletion s) := by
  have h := logDeriv_dirichletData_entireCompletion_inv_conj χ hχ s
  rwa [dirichletData_inv_of_inv_eq χ hχ hq.inv] at h

/-- For a primitive quadratic character, the logarithmic derivative of the entire completion is
real on the real axis. -/
theorem im_logDeriv_dirichletData_entireCompletion_ofReal (hq : χ.IsQuadratic)
    (σ : ℝ) : (logDeriv (dirichletData χ hχ).entireCompletion σ).im = 0 := by
  have h := logDeriv_dirichletData_entireCompletion_conj χ hχ hq σ
  rw [conj_ofReal] at h
  exact conj_eq_iff_im.mp h.symm

/-- The logarithmic derivative of the entire completion differs from $`\tfrac{1}{2} \log N + L'/L`
by at most one constant at every point of a compact subset of the positive half-plane where
$`L(\chi, s) \ne 0`, for every nonprincipal primitive character. The constant is chosen before the
modulus and the character. -/
theorem exists_norm_logDeriv_dirichletData_entireCompletion_sub_le (K : Set ℂ)
    (hK : IsCompact K) (hKre : K ⊆ {s : ℂ | 0 < s.re}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive),
      χ ≠ 1 → ∀ s ∈ K, χ.LFunction s ≠ 0 →
        ‖logDeriv (dirichletData χ hχ).entireCompletion s - (Real.log N : ℂ) / 2 -
          logDeriv χ.LFunction s‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := DirichletCharacter.exists_norm_logDeriv_gammaFactor_le K hK hKre
  refine ⟨C, hC0, fun χ hχ hne s hs hL ↦ ?_⟩
  rw [logDeriv_dirichletData_entireCompletion χ hχ hne hL]
  convert hC χ s hs using 2
  ring

/-- *The gamma term in real-zero estimates.* One absolute constant, chosen before the modulus, the
character and the point, bounds the difference between
$`\operatorname{Re} \Lambda_0'/\Lambda_0(\sigma)` and
$`\tfrac{1}{2} \log N + \operatorname{Re} L'/L(\sigma, \chi)` for $`\sigma \in [1, 2]`, for every
nonprincipal primitive character of either parity. -/
theorem exists_abs_re_logDeriv_dirichletData_entireCompletion_sub_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ.IsPrimitive),
      χ ≠ 1 → ∀ σ ∈ Set.Icc (1 : ℝ) 2,
        |(logDeriv (dirichletData χ hχ).entireCompletion σ).re - Real.log N / 2 -
          (logDeriv χ.LFunction σ).re| ≤ C := by
  have hK : IsCompact ((↑) '' Set.Icc (1 : ℝ) 2 : Set ℂ) :=
    isCompact_Icc.image continuous_ofReal
  obtain ⟨C, hC0, hC⟩ := exists_norm_logDeriv_dirichletData_entireCompletion_sub_le _ hK <| by
    rintro _ ⟨σ, hσ, rfl⟩
    simp only [Set.mem_ofPred_eq, ofReal_re]
    linarith [hσ.1]
  refine ⟨C, hC0, fun χ hχ hne σ hσ ↦ ?_⟩
  have hL : χ.LFunction σ ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inl hne) (by simpa using hσ.1)
  refine le_trans (le_of_eq ?_) ((abs_re_le_norm _).trans (hC χ hχ hne σ ⟨σ, hσ, rfl⟩ hL))
  rw [sub_re, sub_re, div_ofNat_re, ofReal_re]

end TauCeti.LFunctions
