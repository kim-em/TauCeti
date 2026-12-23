/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.InvariantDivisibility
import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# Discriminant bounds in the last branches of Tate's algorithm

In the triple-root branch of Tate's algorithm, the successive normal forms at Steps 8, 9, and 10
force the discriminant to be divisible by the eighth, ninth, and tenth powers of the uniformiser,
respectively. These are the lower bounds on the discriminant valuation used when the reduction
symbols $`\mathrm{IV}^*`, $`\mathrm{III}^*`, and $`\mathrm{II}^*` are assigned an algorithmic Ogg
exponent.

The bounds are polynomial identities and hold over an arbitrary commutative ring. In particular,
they do not need a discrete valuation ring, a perfect residue field, or minimality. The
normal-form constructions under those hypotheses are in the triple-root module of Tate's algorithm.

## Reference

J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, IV.9,
Steps 8–10 of Tate's algorithm.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)

/-- In the Step 8 normal form of Tate's algorithm, the discriminant is divisible by $`\varpi^8`.
The hypotheses on the coefficients are exactly those produced by the triple-root translation. -/
theorem pow_eight_dvd_Δ_of_stepEight (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ 2 ∣ W.a₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : ϖ ^ 4 ∣ W.a₆) :
    ϖ ^ 8 ∣ W.Δ := by
  obtain ⟨u, hu⟩ := W.pow_two_dvd_b₂ ϖ h₁ h₂
  obtain ⟨v, hv⟩ := W.pow_add_one_dvd_b₄ ϖ h₁ h₃ h₄
  obtain ⟨w, hw⟩ := W.pow_add_four_dvd_b₆ ϖ h₃ h₆
  obtain ⟨z, hz⟩ := W.pow_add_six_dvd_b₈ ϖ h₁ h₂ h₃ h₄ h₆
  refine ⟨-(ϖ ^ 2 * u ^ 2 * z) - 8 * ϖ * v ^ 3 - 27 * w ^ 2 +
    9 * ϖ * u * v * w, ?_⟩
  rw [Δ, hu, hv, hw, hz]
  ring

/-- In the Step 9 normal form of Tate's algorithm, the discriminant is divisible by $`\varpi^9`. The
stronger divisibility of {name}`a₃` and {name}`a₆` raises that of {name}`b₆` from $`\varpi^4` to
$`\varpi^5`. -/
theorem pow_nine_dvd_Δ_of_stepNine (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 3 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) :
    ϖ ^ 9 ∣ W.Δ := by
  obtain ⟨u, hu⟩ := W.pow_two_dvd_b₂ ϖ h₁ h₂
  have h₃' : ϖ ^ 2 ∣ W.a₃ := (pow_dvd_pow ϖ (by norm_num)).trans h₃
  have h₆' : ϖ ^ 4 ∣ W.a₆ := (pow_dvd_pow ϖ (by norm_num)).trans h₆
  obtain ⟨v, hv⟩ := W.pow_add_one_dvd_b₄ ϖ h₁ h₃' h₄
  obtain ⟨w, hw⟩ := W.pow_add_four_dvd_b₆ ϖ h₃ h₆
  obtain ⟨z, hz⟩ := W.pow_add_six_dvd_b₈ ϖ h₁ h₂ h₃' h₄ h₆'
  refine ⟨-(ϖ * u ^ 2 * z) - 8 * v ^ 3 - 27 * ϖ * w ^ 2 +
    9 * ϖ * u * v * w, ?_⟩
  rw [Δ, hu, hv, hw, hz]
  ring

/-- In the Step 10 normal form of Tate's algorithm, the discriminant is divisible by $`\varpi^{10}`.
The extra divisibility of {name}`a₄` raises the bounds on both {name}`b₄` and {name}`b₈`. -/
theorem pow_ten_dvd_Δ_of_stepTen (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ 3 ∣ W.a₃) (h₄ : ϖ ^ 4 ∣ W.a₄) (h₆ : ϖ ^ 5 ∣ W.a₆) :
    ϖ ^ 10 ∣ W.Δ := by
  obtain ⟨u, hu⟩ := W.pow_two_dvd_b₂ ϖ h₁ h₂
  obtain ⟨v, hv⟩ := W.pow_add_one_dvd_b₄ ϖ h₁ h₃ h₄
  obtain ⟨w, hw⟩ := W.pow_add_four_dvd_b₆ ϖ h₃ h₆
  obtain ⟨z, hz⟩ := W.pow_add_six_dvd_b₈ ϖ h₁ h₂ h₃ h₄ h₆
  refine ⟨-(ϖ * u ^ 2 * z) - 8 * ϖ ^ 2 * v ^ 3 - 27 * w ^ 2 +
    9 * ϖ * u * v * w, ?_⟩
  rw [Δ, hu, hv, hw, hz]
  ring

end WeierstrassCurve

end
