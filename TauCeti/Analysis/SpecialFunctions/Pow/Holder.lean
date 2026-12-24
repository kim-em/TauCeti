/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.PowSign
import TauCeti.Basic.Real.Sign
import TauCeti.Topology.MetricSpace.Holder
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder continuity of real powers

For $`0 \le p \le 1` the power $`t \mapsto t^p` is $`p`-Hölder on $`[0, \infty)` with constant one:
$`|a^p - b^p| \le |a - b|^p` for $`a, b \ge 0`. This is the subadditivity
$`(a + b)^p \le a^p + b^p` of Mathlib's {name}`Real.rpow_add_le_add_rpow`, applied to $`b` and
$`a - b`. It is the estimate showing that cone-point functions such as $`\|z\|^p` are $`p`-Hölder.

The signed powers $`|x|^{\beta} \operatorname{sgn}(x)^j` are $`\beta`-Hölder on all of $`\mathbb{R}`
with constant $`2`, for $`\beta \le 1` ({forward}`TauCeti.holderWith_abs_rpow_mul_sign_pow`): on one
side of the origin this is the Hölder bound of the cusp $`|x|^{\beta}`
({name}`TauCeti.holderWith_norm_rpow`), and across it both values are at most $`|x - y|^{\beta}` in
absolute value ({name}`TauCeti.abs_abs_rpow_mul_sign_pow_le`, in
{module}`TauCeti.Analysis.SpecialFunctions.Pow.PowSign`). For $`j = 1` this is the odd power
$`\operatorname{sign}(x) |x|^{\beta}`. When $`0 < \beta \le 1` it is the derivative of
$`|x|^{\beta + 1} / (\beta + 1)`, which is therefore $`C^{1,\beta}`; at $`\beta = 0` that primitive
is $`|x|`, which is not differentiable at $`0`.

Conversely, on a nontrivial real normed space no exponent $`\beta > s` works for $`\|x\|^s`,
$`s \ne 0`, near the origin: a function equal to $`k + c \|x\|^s` with $`c \ne 0` on a neighbourhood
of the origin is $`\beta`-Hölder there for no $`\beta > s` and no constant
({forward}`TauCeti.not_holderOnWith_of_eqOn_add_mul_norm_rpow`).
-/

public section

open scoped NNReal Topology

namespace Real

/-- On $`[0, \infty)` the power $`t \mapsto t^p` is {lean}`p`-Hölder with constant one, for
$`0 \le p \le 1`. -/
theorem abs_rpow_sub_rpow_le {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this hb ha (le_of_not_ge hab)
  have h := rpow_add_le_add_rpow (sub_nonneg.mpr hab) hb hp hp1
  rw [sub_add_cancel] at h
  rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hb hab hp)),
    abs_of_nonneg (sub_nonneg.mpr hab)]
  linarith

end Real

namespace TauCeti

/-- For $`\beta \le 1`, the signed power $`|x|^{\beta} \operatorname{sgn}(x)^j` is {lean}`β`-Hölder
with constant $`2`. -/
theorem holderWith_abs_rpow_mul_sign_pow {β : ℝ≥0} (hβ1 : β ≤ 1) (j : ℕ) :
    HolderWith 2 β (fun x : ℝ ↦ |x| ^ (β : ℝ) * Real.sign x ^ j) := by
  refine holderOnWith_univ.mp (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat]
  have hxy : 0 ≤ |x - y| ^ (β : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hs : Real.sign x ^ j = Real.sign y ^ j
  · -- Equal signs: the Hölder bound of the cusp `|x| ^ β`.
    have hcusp := (holderWith_norm_rpow (E := ℝ) hβ1).dist_le x y
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, Real.norm_eq_abs,
      Real.norm_eq_abs] at hcusp
    rw [hs, ← sub_mul, abs_mul]
    calc |(|x| ^ (β : ℝ) - |y| ^ (β : ℝ))| * |Real.sign y ^ j|
        ≤ |(|x| ^ (β : ℝ) - |y| ^ (β : ℝ))| :=
          mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sign_pow_le_one y j)
      _ ≤ 2 * |x - y| ^ (β : ℝ) := by linarith
  · -- Different signs: `x` and `y` lie on opposite sides of `0`, so both are at most `|x - y|`.
    have hmul : x * y ≤ 0 := by
      by_contra h
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos (not_le.1 h) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact hs (by rw [Real.sign_of_pos hx, Real.sign_of_pos hy])
      · exact hs (by rw [Real.sign_of_neg hx, Real.sign_of_neg hy])
    have hx : |x| ≤ |x - y| := sq_le_sq.mp (by nlinarith)
    have hy : |y| ≤ |x - y| := sq_le_sq.mp (by nlinarith)
    calc |(|x| ^ (β : ℝ) * Real.sign x ^ j - |y| ^ (β : ℝ) * Real.sign y ^ j)|
        ≤ |(|x| ^ (β : ℝ) * Real.sign x ^ j)| + |(|y| ^ (β : ℝ) * Real.sign y ^ j)| :=
          abs_sub _ _
      _ ≤ |x| ^ (β : ℝ) + |y| ^ (β : ℝ) :=
          add_le_add (abs_abs_rpow_mul_sign_pow_le j x) (abs_abs_rpow_mul_sign_pow_le j y)
      _ ≤ |x - y| ^ (β : ℝ) + |x - y| ^ (β : ℝ) :=
          add_le_add (Real.rpow_le_rpow (abs_nonneg _) hx β.coe_nonneg)
            (Real.rpow_le_rpow (abs_nonneg _) hy β.coe_nonneg)
      _ = 2 * |x - y| ^ (β : ℝ) := by ring

/-- For $`s < \beta` with $`s \ne 0`, and $`c \ne 0`, a function equal to $`k + c \|x\|^s` on a
neighbourhood {lean}`S` of the origin of a nontrivial real normed space is not {lean}`β`-Hölder on
{lean}`S`, whatever the constant: it differs from its value at the origin by $`|c| t^s` at distance
$`t`. -/
theorem not_holderOnWith_of_eqOn_add_mul_norm_rpow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {s : ℝ} (hs : s ≠ 0) {β : ℝ≥0} (hβ : s < β) {S : Set E}
    (hS : S ∈ 𝓝 0) (k c : ℝ) (hc : c ≠ 0) {g : E → ℝ}
    (hg : Set.EqOn g (fun x ↦ k + c * ‖x‖ ^ s) S) (C : ℝ≥0) : ¬ HolderOnWith C β g S := by
  intro h
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hS
  have hc' : 0 < |c| := abs_pos.2 hc
  -- At distance `t ∈ (0, r / 2]` the Hölder bound reads `|c| t ^ s ≤ C t ^ β`.
  refine absurd (le_of_forall_mem_Ioc_rpow_le_mul_rpow (C := C / |c|) (half_pos hr)
    fun t ht ↦ ?_) (not_le.2 hβ)
  have hnorm : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
  have hmem : t • e ∈ S := hball (by
    rw [mem_ball_zero_iff, hnorm]
    linarith [ht.2])
  have hdist := h.dist_le hmem (mem_of_mem_nhds hS)
  rw [hg hmem, hg (mem_of_mem_nhds hS), dist_zero_right, hnorm, Real.dist_eq] at hdist
  simp only [hnorm, norm_zero, Real.zero_rpow hs, mul_zero, add_zero, add_sub_cancel_left,
    abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht.1 s)] at hdist
  rw [div_mul_eq_mul_div, le_div_iff₀ hc']
  linarith

end TauCeti
