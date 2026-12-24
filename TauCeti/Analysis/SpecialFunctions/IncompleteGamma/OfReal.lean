/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower
import scripts.DocRoles

set_option doc.verso true

/-!
# The lower incomplete Gamma functions on the real line

For a positive real parameter and a nonnegative real argument, the complex lower and regularized
incomplete Gamma functions of {module}`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower`
agree with Tau Ceti's real {name}`TauCeti.lowerIncompleteGamma` and
{name}`TauCeti.regularizedGamma`.

## Main results

* {forward}`Complex.lowerIncompleteGamma_ofReal`: $`\gamma(s, x)` is the real
  {forward_lean}`TauCeti.lowerIncompleteGamma s x` for $`0 < s` and $`0 \le x`;
* {forward}`Complex.regularizedGamma_ofReal`: $`P(s, x)` is the real
  {forward_lean}`TauCeti.regularizedGamma s x` for $`0 < s` and $`0 \le x`.

For every real parameter and nonnegative argument, $`P` and the upper function are real:
{name}`Complex.regularizedGamma_ofReal_im` in
{module}`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Lower`, and
{name (scope := "TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper")}`Complex.upperIncompleteGamma_ofReal_im`,
with the real tail integral
{name (scope := "TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper")}`Complex.upperIncompleteGamma_ofReal_eq_ofReal_integral`,
in {module -checked}`TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Upper`. The reality of
Tricomi's $`\gamma\cdot(a, x)` for real $`a` and $`x` is
{name}`Complex.tricomiIncompleteGamma_ofReal_im`.

## References

* NIST Digital Library of Mathematical Functions, §8.2, {url}`https://dlmf.nist.gov/8.2`.

The proofs are adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`),
file
[DLMF/IncompleteGamma/Regularized.lean](https://github.com/bjbraams/lean-DLMF/blob/HEAD/DLMF/IncompleteGamma/Regularized.lean),
and restated on Tau Ceti's definitions.
-/

public section

noncomputable section

namespace Complex

/-- For $`0 < s` and $`0 \le x`, the complex lower incomplete Gamma function $`\gamma(s, x)` is Tau
Ceti's real {lean}`TauCeti.lowerIncompleteGamma s x`. -/
theorem lowerIncompleteGamma_ofReal {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    lowerIncompleteGamma s x = (TauCeti.lowerIncompleteGamma s x : ℂ) := by
  rw [lowerIncompleteGamma_ofReal_eq_partialGamma s (by simpa using hs) hx,
    TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma hx]

/-- For $`0 < s` and $`0 \le x`, the complex regularized Gamma function $`P(s, x)` is Tau Ceti's
real {lean}`TauCeti.regularizedGamma s x`. -/
theorem regularizedGamma_ofReal {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    regularizedGamma s x = (TauCeti.regularizedGamma s x : ℂ) := by
  have hG : Gamma (s : ℂ) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using hs)
  have h := lowerIncompleteGamma_ofReal hs hx
  rw [lowerIncompleteGamma_def] at h
  rw [TauCeti.regularizedGamma_eq_div, ofReal_div, ← h, ← Gamma_ofReal, mul_div_cancel_left₀ _ hG]

end Complex
