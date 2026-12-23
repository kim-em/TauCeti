/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Ray
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.LocallyConvex.Separation
import scripts.DocRoles

set_option doc.verso true

/-!
# Short secants across a corner

Let $`\gamma_1` and $`\gamma_2` be two curves in a real normed space which meet at
$`\gamma_1 0 = \gamma_2 0`: think of $`\gamma_1` as the arc arriving at a corner, with left
derivative $`v_1` at $`0`, and of $`\gamma_2` as the arc leaving it, with right derivative $`v_2` at
$`0`. Suppose that $`v_1` and $`v_2` are nonzero and do not point in opposite directions,
$`\neg \operatorname{SameRay}_{\mathbb{R}}(v_1, -v_2)`, so that both tangents exist and the corner
is not a cusp; straight joins and corners of either sign are allowed. Then a single continuous
linear functional $`L` is positive on both tangent vectors and on every short secant
$`\gamma_2 (t + r) - \gamma_1 t`, $`-r \le t \le 0`, from the arriving arc to the leaving one across
the corner: all these secants lie in one open half-space.

These secants control the moving-average rounding of a corner. If the continuous curve $`\gamma` is
$`\gamma_1` on $`t \le 0` and $`\gamma_2` on $`t \ge 0`, then for $`\rho > 0` the $`C^1` curve
$`c(s) = (2\rho)^{-1} \int \gamma` over $`[s - \rho, s + \rho]` has velocity
$`c' s = (2\rho)^{-1} (\gamma (s + \rho) - \gamma (s - \rho))`; for $`|s| \le \rho` this is the
positive multiple $`(2\rho)^{-1}` of such a secant, with $`r = 2\rho` and $`t = s - \rho`. So once
$`2\rho < \delta`, the rounded curve has nonzero velocity near the corner, lying in the open
half-space $`\{L > 0\}`. For a curve in an oriented Euclidean plane this means that the tangent
direction of the rounded curve does not wind around the corner: its signed turning across the corner
is the angle in $`(-\pi, \pi)` between two secant directions tending to $`v_1` and $`v_2`. The same
secants appear in Hopf's secant proof of the theorem of turning tangents for planar curves with
corners.

## Main results

* {forward}`TauCeti.exists_strongDual_pos_secant_of_not_sameRay_neg`: the short secants across a
  corner lie in an open half-space containing both tangent vectors.

## References

* H. Hopf, _Über die Drehung der Tangenten und Sehnen ebener Kurven_, Compositio Math. 2
  (1935), 50–62.
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- *Short secants across a corner lie in an open half-space.* Let {lean}`γ₁` have left derivative
{lean}`v₁` and {lean}`γ₂` right derivative {lean}`v₂` at $`0`, with {lean}`γ₁ 0 = γ₂ 0`, and with
{lean}`v₁` and {lean}`v₂` nonzero and not pointing in opposite directions,
{lean}`¬SameRay ℝ v₁ (-v₂)`. Then there are $`\delta > 0` and a continuous linear functional $`L`,
positive on both tangent vectors, such that $`0 < L (\gamma_2 (t + r) - \gamma_1 t)` whenever
$`0 < r < \delta` and $`-r \le t \le 0`. -/
theorem exists_strongDual_pos_secant_of_not_sameRay_neg {γ₁ γ₂ : ℝ → E} {v₁ v₂ : E}
    (h₁ : HasDerivWithinAt γ₁ v₁ (Iic 0) 0) (h₂ : HasDerivWithinAt γ₂ v₂ (Ici 0) 0)
    (h₀ : γ₁ 0 = γ₂ 0) (hne : ¬SameRay ℝ v₁ (-v₂)) :
    ∃ δ > 0, ∃ L : StrongDual ℝ E, 0 < L v₁ ∧ 0 < L v₂ ∧
      ∀ r ∈ Ioo (0 : ℝ) δ, ∀ t ∈ Icc (-r) 0, 0 < L (γ₂ (t + r) - γ₁ t) := by
  obtain ⟨L, hL₁, hL₂⟩ := exists_strongDual_pos_of_not_sameRay_neg hne
  obtain ⟨a, ha, hlt₁⟩ := (nhdsLT_basis (0 : ℝ)).eventually_iff.mp
    ((L.hasFDerivAt.comp_hasDerivWithinAt 0 h₁).Iio_of_Iic.eventually_nhdsLT_lt_of_pos hL₁)
  obtain ⟨b, hb, hlt₂⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    ((L.hasFDerivAt.comp_hasDerivWithinAt 0 h₂).Ioi_of_Ici.eventually_nhdsGT_lt_of_pos hL₂)
  refine ⟨min (-a) b, lt_min (neg_pos.2 ha) hb, L, hL₁, hL₂, fun r hr t ht => ?_⟩
  have hra : r < -a := hr.2.trans_le (min_le_left _ _)
  have hrb : r < b := hr.2.trans_le (min_le_right _ _)
  have hL₀ : L (γ₁ 0) = L (γ₂ 0) := by rw [h₀]
  rw [map_sub, sub_pos]
  rcases ht.2.lt_or_eq with htlt | rfl
  · have h₁ : L (γ₁ t) < L (γ₁ 0) := hlt₁ ⟨by linarith [ht.1], htlt⟩
    rcases ht.1.lt_or_eq with htr | htr
    · have h₂ : L (γ₂ 0) < L (γ₂ (t + r)) := hlt₂ ⟨by linarith, by linarith⟩
      linarith
    · subst htr
      rw [neg_add_cancel]
      linarith
  · have h₂ : L (γ₂ 0) < L (γ₂ (0 + r)) := hlt₂ ⟨by linarith [hr.1], by linarith⟩
    linarith

end TauCeti
