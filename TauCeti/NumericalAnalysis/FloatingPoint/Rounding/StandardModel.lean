/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FloatingPoint.Rounding.RelativeError
import scripts.DocRoles

set_option doc.verso true

/-!
# The standard model for addition

Let $`F` be a floating-point format with least positive number
$`\alpha = \operatorname{spacing}(F)`, least positive normal number
$`\beta^{\mathrm{emin}} = \operatorname{minNormal}(F)` and largest number
$`\Omega = \operatorname{maxFinite}(F)`, and let
$`u = \operatorname{unitRoundoff}(F, \mathit{mode})` be the unit roundoff of a rounding mode.

Every number of the format is an integral multiple of $`\alpha`, and below $`\beta^{\mathrm{emin}}`
every such multiple is a number. Hence a sum of two numbers of magnitude less than
$`\beta^{\mathrm{emin}}` is a number (*Hauser's lemma*): with gradual underflow, addition and
subtraction never round below the normal range. Together with the relative error bound on the normal
range, this gives the *standard model* for addition: for numbers $`a, b` with $`|a + b| \le \Omega`,
the rounded sum $`y` is finite and satisfies both $`y = (a + b)(1 + \delta)` and
$`a + b = y (1 + \varepsilon)` with $`|\delta|, |\varepsilon| \le u`, also when $`a + b` lies below
the normal range. Subtraction is the case of $`-b`, which is a number whenever $`b` is.

## Main results

* {forward}`TauCeti.FloatingPointFormat.IsRounding.hasRelativeError_add`: *the standard model for
  addition*, in both relative-error forms.
* {forward}`TauCeti.FloatingPointFormat.IsRounding.hasRelativeError_sub`: the standard model for
  subtraction.
* {forward}`TauCeti.FloatingPointFormat.IsRoundToNearest.hasRelativeError_add`: the standard model
  for addition, for a real-valued round-to-nearest function.

## References

* J.-M. Muller et al., _Handbook of Floating-Point Arithmetic_, 2nd ed., Birkhäuser, 2018,
  (2.6)–(2.7), p. 28.
* N. J. Higham, _Accuracy and Stability of Numerical Algorithms_, SIAM, 1996, (2.4), p. 44, and
  (2.5), p. 45.
* S. M. Rump, Verification methods: rigorous results using floating-point arithmetic,
  _Acta Numerica_ 19 (2010), 287–449, (2.4), p. 302.
-/

public section

namespace TauCeti

namespace FloatingPointFormat

variable {F : FloatingPointFormat} {mode : RoundingMode} {rnd : ℝ → EReal} {a b : ℝ}

/-- *The standard model for addition.* For numbers $`a, b` of the format with $`|a + b| \le \Omega`,
the rounded sum $`y` is finite and satisfies both relative-error models, $`y = (a + b)(1 + \delta)`
and $`a + b = y (1 + \varepsilon)` with $`|\delta|, |\varepsilon| \le u`, underflow notwithstanding:
below the normal range the sum is a number (Hauser's lemma) and is not rounded. -/
theorem IsRounding.hasRelativeError_add (h : F.IsRounding mode rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hab : |a + b| ≤ F.maxFinite) :
    ∃ y : ℝ, rnd (a + b) = y ∧ HasRelativeError (F.unitRoundoff mode) (a + b) y ∧
      HasRelativeError (F.unitRoundoff mode) y (a + b) := by
  rcases lt_or_ge |a + b| F.minNormal with hlt | hge
  · have hu := (F.unitRoundoff_pos mode).le
    exact ⟨a + b, h.eq_coe_of_mem (add_mem_numbers_of_abs_lt ha hb hlt),
      hasRelativeError_self hu, hasRelativeError_self hu⟩
  obtain ⟨y, hy, ⟨δ, hδ, hyδ⟩, hy', -⟩ := h.relativeError (F.mem_normalRange_iff.2 ⟨hge, hab⟩)
  exact ⟨y, hy, ⟨δ, hδ.le, hyδ⟩, hy'⟩

/-- *The standard model for subtraction.* For numbers $`a, b` of the format with
$`|a - b| \le \Omega`, the rounded difference $`y` is finite and satisfies both relative-error
models with the unit roundoff $`u`, underflow notwithstanding. -/
theorem IsRounding.hasRelativeError_sub (h : F.IsRounding mode rnd) (ha : a ∈ F.numbers)
    (hb : b ∈ F.numbers) (hab : |a - b| ≤ F.maxFinite) :
    ∃ y : ℝ, rnd (a - b) = y ∧ HasRelativeError (F.unitRoundoff mode) (a - b) y ∧
      HasRelativeError (F.unitRoundoff mode) y (a - b) := by
  simpa only [← sub_eq_add_neg] using
    h.hasRelativeError_add ha (F.neg_mem_numbers_iff.2 hb) (by rwa [← sub_eq_add_neg])

/-- *The standard model for addition*, for a real round-to-nearest function: if {lean}`a` and
{lean}`b` are numbers of the format and $`|a + b| \le \Omega`, then
$`\operatorname{rnd}(a + b) = (a + b)(1 + \delta)` and
$`a + b = \operatorname{rnd}(a + b, 1 + \varepsilon)` with $`|\delta|, |\varepsilon| \le u`. -/
theorem IsRoundToNearest.hasRelativeError_add {rnd : ℝ → ℝ} (h : F.IsRoundToNearest rnd)
    (ha : a ∈ F.numbers) (hb : b ∈ F.numbers) (hab : |a + b| ≤ F.maxFinite) :
    HasRelativeError (F.unitRoundoff .nearest) (a + b) (rnd (a + b)) ∧
      HasRelativeError (F.unitRoundoff .nearest) (rnd (a + b)) (a + b) := by
  obtain ⟨y, hy, h₁, h₂⟩ := (F.isRounding_nearest_coe h).hasRelativeError_add ha hb hab
  obtain rfl : rnd (a + b) = y := EReal.coe_eq_coe_iff.1 hy
  exact ⟨h₁, h₂⟩

end FloatingPointFormat

end TauCeti
