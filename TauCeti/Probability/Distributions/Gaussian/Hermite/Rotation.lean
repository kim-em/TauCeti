/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Real
import TauCeti.RingTheory.Polynomial.Hermite.Rotation
import scripts.DocRoles

set_option doc.verso true

/-!
# Gaussian averages of rotated Hermite polynomials

If $`c^2 + s^2 = 1` and $`Z` is a standard Gaussian, then
$`E\,\operatorname{He}_n(c a + s Z) = c^n \operatorname{He}_n(a)` for the probabilists' Hermite
polynomial $`\operatorname{He}_n`, which is {name}`Polynomial.hermite` applied to $`n`. With
$`c = e^{-t}` and $`s = \sqrt{1 - e^{-2t}}` this says that $`\operatorname{He}_n` is an
eigenfunction, with eigenvalue $`e^{-n t}`, of Mehler's averaging operator
$`f \mapsto (a \mapsto E\, f(e^{-t} a + \sqrt{1 - e^{-2t}}\, Z))`, which is the one-dimensional
Ornstein–Uhlenbeck semigroup.

The proof expands $`\operatorname{He}_n(c a + s z)` by the rotation formula
{name}`Polynomial.hermite_aeval_mul_add_mul` and integrates term by term: $`\operatorname{He}_m` has
mean zero under the standard Gaussian for $`m \ge 1`, by the orthogonality relation
{name}`TauCeti.integral_hermite_mul_hermite_gaussianReal` against $`\operatorname{He}_0 = 1`.

## Main statements

* {forward}`TauCeti.integral_aeval_hermite_mul_add_mul_gaussianReal`:
  $`E\,\operatorname{He}_n(c a + s Z) = c^n \operatorname{He}_n(a)` when $`c^2 + s^2 = 1`.

## References

* R. O'Donnell, _Analysis of Boolean Functions_, Cambridge University Press (2014),
  Proposition 11.33.
-/

public section

open MeasureTheory ProbabilityTheory Polynomial

namespace TauCeti

/-- *Gaussian average of a rotated Hermite polynomial.* If $`c^2 + s^2 = 1`, then the mean of
$`\operatorname{He}_n(c a + s Z)` for a standard Gaussian $`Z` is $`c^n \operatorname{He}_n(a)`. -/
theorem integral_aeval_hermite_mul_add_mul_gaussianReal {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1)
    (n : ℕ) (a : ℝ) :
    ∫ z, aeval (c * a + s * z) (hermite n) ∂gaussianReal 0 1 = c ^ n * aeval a (hermite n) := by
  have hint (m : ℕ) : Integrable (fun z : ℝ ↦ aeval z (hermite m)) (gaussianReal 0 1) := by
    simpa only [eval_hermiteℝ] using
      (memLp_eval_gaussianReal 0 1 (hermiteℝ m) ENNReal.one_ne_top).integrable le_rfl
  -- `Heₘ` has mean `δₘ₀`: it is orthogonal to `He₀ = 1`.
  have hmean (m : ℕ) : ∫ z, aeval z (hermite m) ∂gaussianReal 0 1 = if m = 0 then 1 else 0 := by
    simpa [eq_comm (a := m)] using integral_hermite_mul_hermite_gaussianReal m 0
  simp_rw [hermite_aeval_mul_add_mul h]
  rw [integral_finsetSum _ fun m _ ↦ (hint m).const_mul _]
  simp_rw [integral_const_mul, hmean]
  simp

end TauCeti
