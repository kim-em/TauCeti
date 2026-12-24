/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds for real-linear maps out of an {name}`RCLike` field

A continuous real-linear map $`L` out of an {name}`RCLike` field $`K` is determined by its values on
$`1` and $`I`, and these control its norm: $`\|L(z)\| \le (\|L(1)\| + \|L(I)\|) \cdot \|z\|`
({forward}`ContinuousLinearMap.norm_apply_le_norm_one_add_norm_I`). This estimate turns a
Cauchy--Riemann equation into a bound on the full differential: if $`L(I) = A(L(1))` with
$`\|A\| \le M`, then $`\|L(a)\| \le (1 + M) \cdot \|L(1)\| \cdot \|a\|`
({forward}`ContinuousLinearMap.norm_apply_le_of_apply_I_eq`); with $`\|L 1\| \le B` this bounds the
operator norm by $`(1 + M) \cdot B` ({forward}`ContinuousLinearMap.norm_le_of_apply_I_eq`), and such
an $`L` vanishes exactly when $`L(1)` does
({forward}`ContinuousLinearMap.eq_zero_iff_apply_one_eq_zero_of_apply_I_eq`), so two maps satisfying
the same equation are equal when they agree at $`1`
({forward}`ContinuousLinearMap.eq_of_apply_one_eq_of_apply_I_eq`). If moreover $`A^2 = -1`, then
$`L(I)` vanishes exactly when $`L(1)` does
({forward}`ContinuousLinearMap.apply_I_eq_zero_iff_apply_one_eq_zero_of_apply_I_eq`).

For $`K = \mathbb{R}` the imaginary unit is $`0` and the first bound reduces to
$`\|L(z)\| \le \|L(1)\| \cdot \|z\|`; the other two keep their factor $`1 + M`.
-/

public section

namespace ContinuousLinearMap

variable {K V : Type*} [RCLike K] [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bound a real-linear map on a vector of an {name}`RCLike` field by its values on $`1` and $`I`.
-/
theorem norm_apply_le_norm_one_add_norm_I (L : K →L[ℝ] V) (z : K) :
    ‖L z‖ ≤ (‖L 1‖ + ‖L RCLike.I‖) * ‖z‖ := by
  have hz : L z = RCLike.re z • L 1 + RCLike.im z • L RCLike.I := by
    conv_lhs => rw [← RCLike.re_add_im z]
    simp [RCLike.ofReal_alg]
  rw [hz, add_mul]
  grw [norm_add_le, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    RCLike.abs_re_le_norm, RCLike.abs_im_le_norm]
  simp [mul_comm]

/-- If a real-linear map out of an {name}`RCLike` field sends $`I` to {lean}`A (L 1)`, where
$`\|A\| \le M`, then {lean}`L 1` controls {lean}`L`: {lean}`‖L a‖ ≤ (1 + M) * ‖L 1‖ * ‖a‖`. -/
theorem norm_apply_le_of_apply_I_eq {L : K →L[ℝ] V} {A : V →L[ℝ] V} {M : ℝ}
    (hL : L RCLike.I = A (L 1)) (hA : ‖A‖ ≤ M) (a : K) : ‖L a‖ ≤ (1 + M) * ‖L 1‖ * ‖a‖ := by
  grw [L.norm_apply_le_norm_one_add_norm_I a, hL, A.le_of_opNorm_le hA (L 1)]
  exact le_of_eq (by ring)

/-- *Cauchy--Riemann bound.* If a real-linear map $`f : K \to V` out of an {name}`RCLike` field
satisfies {lean}`f RCLike.I = L (f 1)` with $`\|L\| \le M`, and {lean}`‖f 1‖ ≤ B`, then
$`\|f\| \le (1 + M) \cdot B`. -/
theorem norm_le_of_apply_I_eq (f : K →L[ℝ] V) {L : V →L[ℝ] V} {M B : ℝ}
    (hCR : f RCLike.I = L (f 1)) (hL : ‖L‖ ≤ M) (hreal : ‖f 1‖ ≤ B) : ‖f‖ ≤ (1 + M) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hreal
  have hM : 0 ≤ M := (norm_nonneg _).trans hL
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  grw [norm_apply_le_of_apply_I_eq hCR hL w, hreal]

/-- If a real-linear map $`f : K \to V` out of an {name}`RCLike` field satisfies
{lean}`f RCLike.I = L (f 1)`, then it vanishes exactly when {lean}`f 1` does. -/
theorem eq_zero_iff_apply_one_eq_zero_of_apply_I_eq {f : K →L[ℝ] V} {L : V →L[ℝ] V}
    (hCR : f RCLike.I = L (f 1)) : f = 0 ↔ f 1 = 0 := by
  refine ⟨fun h ↦ by simp [h], fun h ↦ ?_⟩
  ext z
  conv_lhs => rw [← RCLike.re_add_im z]
  simp [RCLike.ofReal_alg, hCR, h]

/-- Two real-linear maps out of an {name}`RCLike` field satisfying the same Cauchy--Riemann equation
{lean}`f RCLike.I = L (f 1)` are equal as soon as they agree at $`1`. -/
theorem eq_of_apply_one_eq_of_apply_I_eq {f g : K →L[ℝ] V} {L : V →L[ℝ] V}
    (hf : f RCLike.I = L (f 1)) (hg : g RCLike.I = L (g 1)) (h1 : f 1 = g 1) : f = g := by
  rw [← sub_eq_zero]
  refine (eq_zero_iff_apply_one_eq_zero_of_apply_I_eq (L := L) ?_).2 ?_
  · simp only [sub_apply, map_sub, hf, hg]
  · simp only [sub_apply, h1, sub_self]

/-- If a real-linear map $`f : K \to V` out of an {name}`RCLike` field satisfies
{lean}`f RCLike.I = L (f 1)` for a complex structure {lean}`L`, $`L^2 = -1`, then {lean}`f RCLike.I`
vanishes exactly when {lean}`f 1` does. -/
theorem apply_I_eq_zero_iff_apply_one_eq_zero_of_apply_I_eq {f : K →L[ℝ] V} {L : V →L[ℝ] V}
    (hL : L ∘L L = -ContinuousLinearMap.id ℝ V) (hCR : f RCLike.I = L (f 1)) :
    f RCLike.I = 0 ↔ f 1 = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [hCR, h, map_zero]⟩
  have h1 : f 1 + L (f RCLike.I) = 0 := by
    rw [hCR, ← comp_apply, hL]
    simp
  simpa [h] using h1

end ContinuousLinearMap

end
