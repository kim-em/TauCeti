/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.RestrictedIsometry
public import TauCeti.Statistics.HighDimensional.SparseRecovery.RestrictedEigenvalue.Basic
import TauCeti.Analysis.Normed.Module.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Restricted eigenvalues from restricted isometry

If $`n^{-1/2} X` has the restricted isometry property of order $`37 |S|` with constant $`1/2`, then
$`X` satisfies the restricted eigenvalue condition on the cone
$`C_3(S) = \{\delta \mid \|\delta_{S^c}\|_1 \le 3 \|\delta_S\|_1\}` with constant
$`\kappa_0 = ((2/3)(1/\sqrt{2} - \sqrt{6}/4))^2 \approx 0.003989`. For $`S = \emptyset` the cone is
$`\{0\}` and the condition holds trivially, so $`S` need not be nonempty.

The proof is the block argument, whose general form is
{name}`Matrix.HasRIP.mul_norm_le_mul_norm_toEuclideanLin` in
{module}`TauCeti.Analysis.Matrix.RestrictedIsometry`. The coordinates of $`v_{S^c}` are sorted by
decreasing absolute value and cut into blocks $`T_1, T_2, \ldots` of $`t` coordinates;
$`T_0 = S \cup T_1`. Every coordinate of a block is at most the average of the preceding block, so
on the cone $`C_L(S) = \{v \mid \|v_{S^c}\|_1 \le L \|v_S\|_1\}` with $`|S| \le s`,
$`\sqrt{t} \sum_{k \ge 2} \|v_{T_k}\| \le \|v_{S^c}\|_1 \le L \sqrt{s} \|v_{T_0}\|`. Restricted
isometry of order $`s + t` with constant $`\delta`, on $`v_{T_0}` and on each $`v_{T_k}`, gives by
the triangle inequality
$`\|A v\| \ge \sqrt{1 - \delta} \|v_{T_0}\| - \sqrt{1 + \delta} \sum_{k \ge 2} \|v_{T_k}\|`, while
$`\|v\| \le \|v_{T_0}\| + \sum_{k \ge 2} \|v_{T_k}\|`. With $`s = |S|`, $`t = 36 |S|`, $`L = 3` and
$`\delta = 1/2` this gives the constant $`(2/3)(1/\sqrt{2} - \sqrt{6}/4)` for $`A = n^{-1/2} X`.

## Main results

* {forward}`Matrix.HasRIP.hasRestrictedEigenvalue`: the general restricted eigenvalue condition for
  $`X` on $`C_L(S)` when $`n^{-1/2} X` has the restricted isometry property.
* {forward}`Matrix.HasRIP.mul_norm_le_norm_toEuclideanLin`: for $`A` with the restricted
  isometry property of order $`37 |S|` with constant $`1/2`,
  $`(2/3)(1/\sqrt{2} - \sqrt{6}/4) \|\delta\| \le \|A \delta\|` on $`C_3(S)`.
* {forward}`Matrix.hasRestrictedEigenvalue_of_rip`: the restricted eigenvalue condition for $`X`
  from the restricted isometry property of $`n^{-1/2} X`.

## References

* S. Foucart and H. Rauhut, _A Mathematical Introduction to Compressive Sensing_, Birkhäuser,
  2013, Lemma 6.10 and the proof of Thm 6.9 (p. 142), for the block decomposition.
-/

public section

noncomputable section

open Finset EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι] [DecidableEq ι]

/-- The constant $`1/\sqrt{2} - \sqrt{6}/4` of the block argument is nonnegative. -/
private theorem sqrt_six_div_four_le : √6 / 4 ≤ 1 / √2 := by
  have h2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have h12 : √6 * √2 ≤ 4 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num),
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 6]
  rw [le_div_iff₀ h2]
  linarith

/-- With $`s = k`, $`t = 36 k`, $`L = 3` and $`\delta = 1/2`, the coefficients
$`\sqrt{1 - \delta} \sqrt{t} - L \sqrt{s} \sqrt{1 + \delta}` and $`\sqrt{t} + L \sqrt{s}` of the
general block estimate are $`6 \sqrt{k} (1/\sqrt{2} - \sqrt{6}/4)` and $`9 \sqrt{k}`. -/
private theorem block_coefficients (k : ℕ) :
    √(1 - 1 / 2 : ℝ) * √((36 * k : ℕ) : ℝ) - 3 * √(k : ℝ) * √(1 + 1 / 2) =
      6 * √(k : ℝ) * (1 / √2 - √6 / 4) ∧
    √((36 * k : ℕ) : ℝ) + 3 * √(k : ℝ) = 9 * √(k : ℝ) := by
  have h36 : √((36 * k : ℕ) : ℝ) = 6 * √(k : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h₁ : √(1 - 1 / 2 : ℝ) = 1 / √2 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h₂ : √(1 + 1 / 2 : ℝ) = 2 * (√6 / 4) := by
    rw [show (1 : ℝ) + 1 / 2 = 6 / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h36, h₁, h₂]
  constructor <;> ring

namespace HasRIP

/-- *Restricted eigenvalues from restricted isometry, general form.* If $`n^{-1/2} X` has the
restricted isometry property of order $`s + t` with constant {lean}`δ`, {lean}`S` has at most
{lean}`s` elements and $`L \sqrt{s} \sqrt{1 + \delta} \le \sqrt{1 - \delta} \sqrt{t}`, then
{lean}`X` satisfies the restricted eigenvalue condition on the cone $`C_L(S)` with constant
$`((\sqrt{1 - \delta} \sqrt{t} - L \sqrt{s} \sqrt{1 + \delta}) / (\sqrt{t} + L \sqrt{s}))^2`. -/
theorem hasRestrictedEigenvalue {n : ℕ} {X : Matrix (Fin n) ι ℝ} {s t : ℕ} {δ : ℝ}
    (hX : ((√(n : ℝ))⁻¹ • X).HasRIP (s + t) δ) {S : Finset ι} (hS : #S ≤ s) {L : ℝ}
    (hc : L * √(s : ℝ) * √(1 + δ) ≤ √(1 - δ) * √(t : ℝ)) :
    X.HasRestrictedEigenvalue S L
      (((√(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)) / (√(t : ℝ) + L * √(s : ℝ))) ^ 2) := by
  rw [hasRestrictedEigenvalue_def]
  intro v hv
  -- `‖n^{-1/2} X v‖² = ‖X v‖² / n`.
  rw [← TauCeti.norm_inv_sqrt_smul_sq (Nat.cast_nonneg n), ← LinearMap.smul_apply, ← map_smul]
  set c := √(1 - δ) * √(t : ℝ) - L * √(s : ℝ) * √(1 + δ)
  set d := √(t : ℝ) + L * √(s : ℝ)
  set z := ‖toEuclideanLin ((√(n : ℝ))⁻¹ • X) v‖
  have h : (c * ‖v‖) ^ 2 ≤ (d * z) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hc) (norm_nonneg _))
      (hX.mul_norm_le_mul_norm_toEuclideanLin hS hv) 2
  rcases eq_or_ne d 0 with hd | hd
  · rw [hd, div_zero, zero_pow two_ne_zero, zero_mul]
    positivity
  calc (c / d) ^ 2 * ‖v‖ ^ 2 = (c * ‖v‖) ^ 2 / d ^ 2 := by field_simp
    _ ≤ (d * z) ^ 2 / d ^ 2 := by gcongr
    _ = z ^ 2 := by field_simp

/-- *The block argument.* If {lean}`A` has the restricted isometry property of order $`37 |S|` with
constant $`1/2`, then $`(2/3)(1/\sqrt{2} - \sqrt{6}/4) \|\delta\| \le \|A \delta\|` for every
{lean}`δ` in the cone $`\|\delta_{S^c}\|_1 \le 3 \|\delta_S\|_1`. For $`S = \emptyset` the cone is
$`\{0\}`. -/
theorem mul_norm_le_norm_toEuclideanLin {A : Matrix m ι ℝ} {S : Finset ι}
    (hA : A.HasRIP (37 * #S) (1 / 2)) {δ : EuclideanSpace ℝ ι}
    (hδ : δ.restrictedL1Norm Sᶜ ≤ 3 * δ.restrictedL1Norm S) :
    2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖ ≤ ‖toEuclideanLin A δ‖ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [restrictedL1Norm_empty, mul_zero, compl_empty] at hδ
    have h0 := restrictedL1Norm_eq_zero_iff.1 (le_antisymm hδ (restrictedL1Norm_nonneg _ _))
    obtain rfl : δ = 0 := by ext j; simpa using h0 j (mem_univ j)
    simp
  -- The general block estimate with `s = |S|`, `t = 36 |S|` and `L = 3`.
  have hA' : A.HasRIP (#S + 36 * #S) (1 / 2) := by rwa [show #S + 36 * #S = 37 * #S by ring]
  have h := hA'.mul_norm_le_mul_norm_toEuclideanLin le_rfl hδ
  rw [(block_coefficients #S).1, (block_coefficients #S).2] at h
  have hS0 : 0 < 9 * √(#S : ℝ) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (Nat.cast_pos.2 hS.card_pos))
  refine le_of_mul_le_mul_left ?_ hS0
  calc 9 * √(#S : ℝ) * (2 / 3 * (1 / √2 - √6 / 4) * ‖δ‖)
        = 6 * √(#S : ℝ) * (1 / √2 - √6 / 4) * ‖δ‖ := by ring
    _ ≤ 9 * √(#S : ℝ) * ‖toEuclideanLin A δ‖ := h

end HasRIP

/-- *Restricted eigenvalues from restricted isometry.* If $`n^{-1/2} X` has the restricted
isometry property of order $`37 |S|` with constant $`1/2`, then {lean}`X` satisfies the
restricted eigenvalue condition on the cone $`\|\delta_{S^c}\|_1 \le 3 \|\delta_S\|_1` with constant
$`((2/3)(1/\sqrt{2} - \sqrt{6}/4))^2`. -/
theorem hasRestrictedEigenvalue_of_rip {n : ℕ} (X : Matrix (Fin n) ι ℝ) {S : Finset ι}
    (hX : HasRIP ((√(n : ℝ))⁻¹ • X) (37 * S.card) (1 / 2)) :
    HasRestrictedEigenvalue X S 3 (((2 / 3) * (1 / √2 - √6 / 4)) ^ 2) := by
  -- For `S = ∅` the cone is `{0}`.
  rcases S.eq_empty_or_nonempty with rfl | hS
  · refine (hasRestrictedEigenvalue_def _ _ _ _).2 fun δ hδ ↦ ?_
    rcases eq_or_ne δ 0 with rfl | hδ0
    · simp
    exact absurd (restrictedL1Norm_pos_of_compl_le hδ0 hδ) (by simp)
  -- The general form with `s = |S|`, `t = 36 |S|`, `L = 3` and `δ = 1/2`.
  have hX' : ((√(n : ℝ))⁻¹ • X).HasRIP (#S + 36 * #S) (1 / 2) := by
    rwa [show #S + 36 * #S = 37 * #S by ring]
  obtain ⟨hc, hd⟩ := block_coefficients #S
  have hcoef : 3 * √(#S : ℝ) * √(1 + 1 / 2) ≤ √(1 - 1 / 2) * √((36 * #S : ℕ) : ℝ) := by
    rw [← sub_nonneg, hc]
    exact mul_nonneg (by positivity) (sub_nonneg.2 sqrt_six_div_four_le)
  have h := hX'.hasRestrictedEigenvalue (L := 3) le_rfl hcoef
  rwa [hc, hd, show 6 * √(#S : ℝ) * (1 / √2 - √6 / 4) / (9 * √(#S : ℝ)) =
    2 / 3 * (1 / √2 - √6 / 4) by field_simp; ring] at h

end Matrix
