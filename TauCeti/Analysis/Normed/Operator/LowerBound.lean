/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith
import scripts.DocRoles

set_option doc.verso true

/-!
# Lower bounds transferred by an approximate factorization

Let $`B : F \to E` and $`\pi : E \to G` be continuous linear maps such that $`\pi \circ B` is
bounded below, $`\|v\| \le m \|\pi (B v)\|`. If a vector $`w` of $`E` agrees with $`B(v)` up to an
error $`c \|v\|` that is small, $`m \|\pi\| c \le 1 / 2`, then $`\pi` bounds $`w` from below as
well: $`\|w\| \le (\|B\| + c) (2 m) \|\pi w\|`.

With $`B` the derivative of an inverse chart and $`w` a difference of two nearby points, this turns
a lower bound for $`\pi` on a tangent space into a Lipschitz bound for a set that is a graph over
the target of $`\pi`.

## Main results

* {forward}`TauCeti.norm_le_mul_norm_apply_of_norm_sub_le`: the transferred lower bound.
-/

public section

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
  [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- *A lower bound transferred by an approximate factorization.* If {lean}`w` is {lean}`B v` up to
an error $`c \|v\|`, and {lean}`π` bounds {lean}`v` from below through {lean}`B`,
$`\|v\| \le m \|\pi (B v)\|`, with $`m \|\pi\| c \le 1 / 2`, then {lean}`π` bounds {lean}`w` from
below: $`\|w\| \le (\|B\| + c) (2 m) \|\pi w\|`. -/
theorem norm_le_mul_norm_apply_of_norm_sub_le {B : F →L[𝕜] E} {π : E →L[𝕜] G} {c m : ℝ}
    (hc : 0 ≤ c) (hm0 : 0 ≤ m) (hmc : m * ‖π‖ * c ≤ 1 / 2) {w : E} {v : F}
    (hr : ‖w - B v‖ ≤ c * ‖v‖) (hv : ‖v‖ ≤ m * ‖π (B v)‖) :
    ‖w‖ ≤ (‖B‖ + c) * (2 * m) * ‖π w‖ := by
  -- The component of `v` seen by `π` controls it, up to the error.
  have hπr : ‖π (B v)‖ ≤ ‖π w‖ + ‖π‖ * (c * ‖v‖) := by
    have h₁ : π (B v) = π w - π (w - B v) := by
      rw [map_sub, sub_sub_cancel]
    rw [h₁]
    refine (norm_sub_le _ _).trans ?_
    gcongr
    exact (π.le_opNorm _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have hv' : ‖v‖ ≤ 2 * m * ‖π w‖ := by
    have h₂ : ‖v‖ ≤ m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by
      calc ‖v‖ ≤ m * (‖π w‖ + ‖π‖ * (c * ‖v‖)) :=
            hv.trans (mul_le_mul_of_nonneg_left hπr hm0)
        _ = m * ‖π w‖ + m * ‖π‖ * c * ‖v‖ := by ring
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_right hmc (norm_nonneg v)]
  calc ‖w‖ ≤ ‖B v‖ + c * ‖v‖ := by
        have := norm_le_insert' w (B v)
        linarith
    _ ≤ ‖B‖ * ‖v‖ + c * ‖v‖ := by gcongr; exact B.le_opNorm _
    _ = (‖B‖ + c) * ‖v‖ := by ring
    _ ≤ (‖B‖ + c) * (2 * m * ‖π w‖) := by gcongr
    _ = (‖B‖ + c) * (2 * m) * ‖π w‖ := by ring

end TauCeti
