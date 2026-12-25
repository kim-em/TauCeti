/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Hadamard.OrderOne
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import scripts.DocRoles

set_option doc.verso true

/-!
# Hadamard factorization and logarithmic derivative of the completed Riemann zeta function

Combining
{name (full := TauCeti.LFunctions.orderLE_zetaEntireCompletion)}`orderLE_zetaEntireCompletion`,
{forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion 0 = 1`, nonvanishing on
$`1 \le \operatorname{Re} s`
({name (full := TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re)}`zetaEntireCompletion_ne_zero_of_one_le_re`),
and the record-level real-part cancellation theorems of
{module}`TauCeti.NumberTheory.LFunctions.Zeros.Completion.Hadamard` specializes Hadamard
factorization and constant-free real-part expansion to twice Riemann's ξ-function
{forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion`:

* *Hadamard factorization*
  ({forward (full := TauCeti.LFunctions.zetaEntireCompletion_hadamard)}`zetaEntireCompletion_hadamard`):
  {forward_lean (ns := TauCeti.LFunctions)}`zetaEntireCompletion` factors globally as
  $`\exp (a + b \cdot s)` times the multipliable genus-one canonical product over its zeros.
* *Cancelled real-part expansion*
  ({forward (full := TauCeti.LFunctions.re_logDeriv_zetaEntireCompletion_zero)}`re_logDeriv_zetaEntireCompletion_zero`,
  {forward (full := TauCeti.LFunctions.re_logDeriv_zetaEntireCompletion_eq_tsum)}`re_logDeriv_zetaEntireCompletion_eq_tsum`):
  $`\operatorname{Re}(\operatorname{logDeriv}(\operatorname{zetaEntireCompletion})(0)) =`
  $`-\sum'_{\rho} m_\rho \cdot \operatorname{Re}(1 / \rho)`, so off the zeros
  $`\operatorname{Re}(\operatorname{logDeriv}(\operatorname{zetaEntireCompletion})(s))` equals
  $`\sum'_{\rho} m_\rho \cdot \operatorname{Re}(1 / (s - \rho))` with no additive constant.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., §11 and §12.
* H. L. Montgomery and R. C. Vaughan, _Multiplicative Number Theory I_ (2006), §10.2 and §11.1.
* E. C. Titchmarsh, rev. D. R. Heath-Brown, _The Theory of the Riemann Zeta-Function_, 2nd ed.,
  §2.12.
-/

public section

open Complex

namespace TauCeti.LFunctions

/-- *Hadamard product for {name}`zetaEntireCompletion`.* Twice Riemann's ξ-function factors globally
as $`\exp (a + b \cdot s)` times the multipliable genus-one canonical product over its zeros, with
{forward_lean}`exp a = zetaEntireCompletion 0` and
{forward_lean}`b = logDeriv zetaEntireCompletion 0`. -/
theorem zetaEntireCompletion_hadamard :
    ∃ a b : ℂ, exp a = zetaEntireCompletion 0 ∧ b = logDeriv zetaEntireCompletion 0 ∧ ∀ s : ℂ,
      Multipliable (fun ρ : ℂ ↦
        weierstrassFactor 1 (ρ⁻¹ * s) ^
          (MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat) ∧
      zetaEntireCompletion s = exp (a + b * s) * ∏' ρ : ℂ,
        weierstrassFactor 1 (ρ⁻¹ * s) ^
          (MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat :=
  hadamard_of_orderLE_one orderLE_zetaEntireCompletion differentiable_zetaEntireCompletion (by simp)

/-- The real part of the Hadamard linear constant {lean}`logDeriv zetaEntireCompletion 0` equals
$`-\sum'_{\rho} m_\rho \cdot \operatorname{Re}(1 / \rho)`. -/
theorem re_logDeriv_zetaEntireCompletion_zero :
    (logDeriv zetaEntireCompletion 0).re =
      -∑' ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support,
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) * (1 / (ρ : ℂ)).re := by
  rw [← riemannZetaData_entireCompletion]
  exact riemannZetaData_hasFunctionalEquation.re_logDeriv_entireCompletion_zero
    riemannZetaData_hasMeromorphicContinuation
    (by rw [riemannZetaData_entireCompletion]; exact orderLE_zetaEntireCompletion)
    (fun z hz ↦ by
      rw [riemannZetaData_entireCompletion]
      exact zetaEntireCompletion_ne_zero_of_one_le_re hz)

/-- Cancelled real-part partial-fraction expansion of {lean}`logDeriv zetaEntireCompletion` off the
zeros:
$`\operatorname{Re}(\operatorname{logDeriv}(\operatorname{zetaEntireCompletion})(s)) = \sum'_{\rho} m_\rho \cdot \operatorname{Re}(1 / (s - \rho))`.
-/
theorem re_logDeriv_zetaEntireCompletion_eq_tsum {s : ℂ} (hs : zetaEntireCompletion s ≠ 0) :
    (logDeriv zetaEntireCompletion s).re =
      ∑' ρ : (MeromorphicOn.divisor zetaEntireCompletion Set.univ).support,
        ((MeromorphicOn.divisor zetaEntireCompletion Set.univ ρ).toNat : ℝ) *
          (1 / (s - ρ)).re := by
  rw [← riemannZetaData_entireCompletion] at hs ⊢
  exact riemannZetaData_hasFunctionalEquation.re_logDeriv_entireCompletion_eq_tsum
    riemannZetaData_hasMeromorphicContinuation
    (by rw [riemannZetaData_entireCompletion]; exact orderLE_zetaEntireCompletion)
    (fun z hz ↦ by
      rw [riemannZetaData_entireCompletion]
      exact zetaEntireCompletion_ne_zero_of_one_le_re hz) hs

end TauCeti.LFunctions
