/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic.Ring

set_option doc.verso true

/-!
# Divisibility of Weierstrass invariants in Tate normal forms

The coefficient bounds in the late branches of Tate's algorithm imply these bounds on the
Weierstrass invariants. They are polynomial identities over any commutative ring. The bounds on
$`b_4`, $`b_6`, and $`b_8` carry an exponent shift $`n`, so that one statement covers both the Step
8 normal form and the stronger Step 10 normal form. The Step 8–10 discriminant bounds in
the module TateAlgorithm.LateDiscriminant use them.

## Reference

J. H. Silverman, _Advanced Topics in the Arithmetic of Elliptic Curves_, IV.9,
Steps 8–10 of Tate's algorithm.
-/

public section

namespace WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (ϖ : R)

/-- If $`\varpi \mid a_1` and $`\varpi^2 \mid a_2`, then $`\varpi^2 \mid b_2`. -/
theorem pow_two_dvd_b₂ (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂) :
    ϖ ^ 2 ∣ W.b₂ := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  refine ⟨u ^ 2 + 4 * v, ?_⟩
  rw [b₂, hu, hv]
  ring

/-- If $`\varpi \mid a_1`, $`\varpi^n \mid a_3`, and $`\varpi^{n+1} \mid a_4`, then
$`\varpi^{n+1} \mid b_4`. -/
theorem pow_add_one_dvd_b₄ {n : ℕ} (h₁ : ϖ ∣ W.a₁) (h₃ : ϖ ^ n ∣ W.a₃)
    (h₄ : ϖ ^ (n + 1) ∣ W.a₄) : ϖ ^ (n + 1) ∣ W.b₄ := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₃
  obtain ⟨w, hw⟩ := h₄
  refine ⟨2 * w + u * v, ?_⟩
  rw [b₄, hu, hv, hw]
  ring

/-- If $`\varpi^{n+2} \mid a_3` and $`\varpi^{n+4} \mid a_6`, then $`\varpi^{n+4} \mid b_6`. -/
theorem pow_add_four_dvd_b₆ {n : ℕ} (h₃ : ϖ ^ (n + 2) ∣ W.a₃) (h₆ : ϖ ^ (n + 4) ∣ W.a₆) :
    ϖ ^ (n + 4) ∣ W.b₆ := by
  obtain ⟨u, hu⟩ := h₃
  obtain ⟨v, hv⟩ := h₆
  refine ⟨ϖ ^ n * u ^ 2 + 4 * v, ?_⟩
  rw [b₆, hu, hv]
  ring

/-- If $`\varpi \mid a_1`, $`\varpi^2 \mid a_2`, $`\varpi^{n+2} \mid a_3`, $`\varpi^{n+3} \mid a_4`,
and $`\varpi^{n+4} \mid a_6`, then $`\varpi^{n+6} \mid b_8`. The case $`n = 0` is the Step 8 normal
form, and $`n = 1` is the Step 10 normal form. -/
theorem pow_add_six_dvd_b₈ {n : ℕ} (h₁ : ϖ ∣ W.a₁) (h₂ : ϖ ^ 2 ∣ W.a₂)
    (h₃ : ϖ ^ (n + 2) ∣ W.a₃) (h₄ : ϖ ^ (n + 3) ∣ W.a₄) (h₆ : ϖ ^ (n + 4) ∣ W.a₆) :
    ϖ ^ (n + 6) ∣ W.b₈ := by
  obtain ⟨u, hu⟩ := h₁
  obtain ⟨v, hv⟩ := h₂
  obtain ⟨w, hw⟩ := h₃
  obtain ⟨x, hx⟩ := h₄
  obtain ⟨y, hy⟩ := h₆
  refine ⟨u ^ 2 * y + 4 * v * y + ϖ ^ n * (v * w ^ 2 - u * w * x - x ^ 2), ?_⟩
  rw [b₈, hu, hv, hw, hx, hy]
  ring

end WeierstrassCurve

end
