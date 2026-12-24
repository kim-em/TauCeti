/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.J.Basic
import TauCeti.Analysis.SpecialFunctions.Struve.AngerWeber.Series
import scripts.DocRoles

set_option doc.verso true

/-!
# Bessel's integral for $`J_n`

At integer order the Anger function equals the Bessel function ({name}`Complex.angerJ_intCast`).
Evenness of cosine turns its defining integral into Bessel's integral
$`J_n(z) = \pi^{-1} \int_0^\pi \cos(z \sin\theta - n\theta)\, d\theta`
({forward}`Complex.besselJ_int_eq_integral`, DLMF 10.9.2).

## References

* G. N. Watson, _A Treatise on the Theory of Bessel Functions_, 2nd ed., Cambridge University
  Press, 1944, §2.2.
* NIST _Digital Library of Mathematical Functions_, 10.9.2, {url}`https://dlmf.nist.gov/10.9.E2`.

Adapted from B. Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`),
the file DLMF/Bessel/BesselIntegral.lean (the source's Bessel integral lemma for integer order).
-/

public section

open scoped Real

namespace Complex

/-- *Bessel's integral* (DLMF 10.9.2):
$`J_n(z) = \pi^{-1} \int_0^\pi \cos(z \sin\theta - n\theta)\, d\theta` for every integer {lean}`n`
and every complex {lean}`z`. -/
theorem besselJ_int_eq_integral (n : ℤ) (z : ℂ) :
    besselJ n z = (π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..π, cos (z * Real.sin θ - n * θ) := by
  rw [← angerJ_intCast n z, angerJ_def]
  refine congrArg ((π : ℂ)⁻¹ * ·) (intervalIntegral.integral_congr ?_)
  intro θ _
  dsimp only
  rw [← cos_neg, neg_sub]

end Complex
