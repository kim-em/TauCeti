/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity.Finset
import scripts.DocRoles

set_option doc.verso true

/-!
# The choice of parameters in the proof of Roth's theorem

The proof of Roth's theorem evaluates an auxiliary polynomial at good rational approximations
$`\beta_0, \ldots, \beta_{n-1}` of an algebraic number whose logarithmic heights $`h k = h(\beta_k)`
grow quickly: $`L \le h 0` and $`M \cdot h(k) \le h(k + 1)`. For a real number $`D` with
$`5 \cdot h(k) \le D`, the partial degrees of the auxiliary polynomial are bounded by
$`r k = \lfloor D / h k\rfloor_+`. Such sequences of approximations exist by
{name (scope := "TauCeti.Order.Northcott.Sequence")}`TauCeti.Northcott.exists_seq_mem_lt`.

This file proves the elementary inequalities between these parameters which put the auxiliary
polynomial in the range of Roth's index estimate. They are stated for an arbitrary real sequence
$`h`, which in the application is the sequence of heights of the approximations, and serve the
proofs of Roth's theorem over $`\mathbb{Q}` and over a number field.

## Main results

* {forward}`TauCeti.sum_range_floor_div_le_two_mul_div`: if $`M \ge 2`, then
  $`\sum_{k < n} r k \le 2 D / L`.
* {forward}`TauCeti.floor_div_lt_mul_floor_div`: if $`\sigma M \ge 2`, then
  $`r (k + 1) < \sigma r k`.
* {forward}`TauCeti.inv_mul_add_lt_floor_div_mul`: if $`e \ge 0`,
  $`L \ge \sigma^{-1}(5 C_1 / 2 + 5 n e)` and a height $`H` is at most $`C_1 \sum_{j < n} r j`, then
  $`\sigma^{-1}(H + 4 n \, r(0) \, e) < r(k) \, h(k)`.
* {forward}`TauCeti.floor_div_bounds`: for $`0 < x \le \varepsilon D` and $`\varepsilon \le 1 / 5`,
  $`5 x \le D`, $`\lfloor D / x\rfloor_+ > 0` and
  $`(1 - \varepsilon) D \le \lfloor D / x\rfloor_+ \cdot x \le D`.
* {forward}`TauCeti.two_mul_mul_rpow_inv_two_pow`:
  $`2 n \sigma^{1 / 2^{n - 1}} = 5 n \varepsilon / 2` for
  $`\sigma = (5 \varepsilon / 4)^{2^{n - 1}}`.
* {forward}`TauCeti.exists_pos_forall_le_mul_and_le_floor_div`: a multiple $`D` of $`h(m - 1)` with
  $`h k \le \varepsilon D` and $`\lfloor D / h k\rfloor_+` above a given bound for $`k < m`.
* {forward}`TauCeti.div_mul_sum_sum_le`: the height bound of the auxiliary polynomial over a number
  field at several points, made linear in the partial degrees.

The degree bounds are positive, $`1 \le r k`, by {name}`Nat.one_le_floor_iff` and
{name}`one_le_div`.

## References

* L. Pottmeyer, [_Diophantine Approximation_](https://esaga.uni-due.de/f/lukas.pottmeyer/DioApp.pdf)
  (2022), §3.5.2.
-/

public section

namespace TauCeti

open Finset Real

/-- If a sequence starts at $`h 0 \ge L > 0` and grows by a factor $`M \ge 2` at each of its first
{lean}`n` terms, then the sum of $`\lfloor D / h k\rfloor_+` over these terms is at most
{lean}`2 * D / L`.
-/
theorem sum_range_floor_div_le_two_mul_div {n : ℕ} {h : ℕ → ℝ} {D L M : ℝ} (hD : 0 ≤ D)
    (hL : 0 < L) (hM : 2 ≤ M) (h₀ : L ≤ h 0) (hh : ∀ k, k + 1 < n → M * h k ≤ h (k + 1)) :
    ∑ k ∈ range n, (⌊D / h k⌋₊ : ℝ) ≤ 2 * D / L := by
  have hk : ∀ k < n, 2 ^ k * L ≤ h k := fun k hk ↦ calc
    2 ^ k * L ≤ M ^ k * h 0 :=
      mul_le_mul (pow_le_pow_left₀ zero_le_two hM k) h₀ hL.le (pow_nonneg (by linarith) k)
    _ ≤ h k := geom_le (by linarith) k fun j hj ↦ hh j (by omega)
  calc ∑ k ∈ range n, (⌊D / h k⌋₊ : ℝ)
      ≤ ∑ k ∈ range n, D / L * (1 / 2) ^ k := by
        refine sum_le_sum fun k hkn ↦ ?_
        have h2k := hk k (mem_range.mp hkn)
        have hpos : 0 < 2 ^ k * L := by positivity
        calc (⌊D / h k⌋₊ : ℝ) ≤ D / h k := Nat.floor_le (div_nonneg hD (hpos.trans_le h2k).le)
          _ ≤ D / (2 ^ k * L) := div_le_div_of_nonneg_left hD hpos h2k
          _ = D / L * (1 / 2) ^ k := by rw [div_pow, one_pow]; field_simp
    _ = D / L * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by rw [mul_sum]
    _ ≤ D / L * 2 := by gcongr; exact sum_geometric_two_le n
    _ = 2 * D / L := by ring

/-- If $`y \ge M x > 0`, $`D \ge 2 x` and $`\sigma M \ge 2`, then
$`\lfloor D / y\rfloor_+ < \sigma \lfloor D / x\rfloor_+`. Applied to consecutive terms of a quickly
growing sequence, this makes consecutive degree bounds decrease by the factor {lean}`σ`. -/
theorem floor_div_lt_mul_floor_div {x y D M σ : ℝ} (hσ : 0 < σ) (hσM : 2 ≤ σ * M) (hx : 0 < x)
    (hxy : M * x ≤ y) (hD : 2 * x ≤ D) : (⌊D / y⌋₊ : ℝ) < σ * ⌊D / x⌋₊ := by
  have hM : 0 < M := pos_of_mul_pos_right (by linarith) hσ.le
  have hMx : 0 < M * x := mul_pos hM hx
  have hD₀ : 0 ≤ D := by linarith
  have hDx : 2 ≤ D / x := by rwa [le_div_iff₀ hx]
  calc (⌊D / y⌋₊ : ℝ) ≤ D / y := Nat.floor_le (div_nonneg hD₀ (hMx.trans_le hxy).le)
    _ ≤ D / (M * x) := div_le_div_of_nonneg_left hD₀ hMx hxy
    _ = (σ * M)⁻¹ * σ * (D / x) := by field_simp
    _ ≤ 2⁻¹ * σ * (D / x) := by gcongr
    _ ≤ σ * (D / x - 1) := by nlinarith
    _ < σ * ⌊D / x⌋₊ := by
        gcongr
        linarith [Nat.lt_floor_add_one (D / x)]

/-- The height condition of Roth's index estimate for the degree bounds
$`r j = \lfloor D / h j\rfloor_+`. Let $`e \ge 0` (the degree $`[K : \mathbb{Q}]` of the ground
field, in the application), and let {lean}`h` start at
$`h(0) \ge L \ge \sigma^{-1}(5 C_1 / 2 + 5 n e)` and grow by a factor $`M \ge 2` along its first
{lean}`n` terms. If $`5 h k \le D` and $`H \le C_1 \sum_{j < n} r j`, then
$`\sigma^{-1}(H + 4 n \, r(0) \, e) < r(k) \, h(k)`. -/
theorem inv_mul_add_lt_floor_div_mul {n k : ℕ} {h : ℕ → ℝ} {D L M σ C₁ H e : ℝ} (hσ : 0 < σ)
    (hL : 0 < L) (hM : 2 ≤ M) (h₀ : L ≤ h 0) (hh : ∀ j, j + 1 < n → M * h j ≤ h (j + 1))
    (hC₁ : 0 ≤ C₁) (he : 0 ≤ e) (hLC : σ⁻¹ * (5 * C₁ / 2 + 5 * n * e) ≤ L) (hk : 0 < h k)
    (hD : 5 * h k ≤ D) (hH : H ≤ C₁ * ∑ j ∈ range n, (⌊D / h j⌋₊ : ℝ)) :
    σ⁻¹ * (H + 4 * n * ⌊D / h 0⌋₊ * e) < ⌊D / h k⌋₊ * h k := by
  have hD₀ : 0 ≤ D := by linarith
  have hsum := sum_range_floor_div_le_two_mul_div hD₀ hL hM h₀ hh
  have hr₀ : (⌊D / h 0⌋₊ : ℝ) ≤ D / L :=
    (Nat.floor_le (div_nonneg hD₀ (hL.trans_le h₀).le)).trans
      (div_le_div_of_nonneg_left hD₀ hL h₀)
  have hrk : D - h k < ⌊D / h k⌋₊ * h k := by
    have hlt := Nat.lt_floor_add_one (D / h k)
    have hmul : D / h k * h k = D := div_mul_cancel₀ D hk.ne'
    nlinarith
  have hσL : 5 * C₁ / 2 + 5 * n * e ≤ σ * L := by rwa [inv_mul_le_iff₀ hσ] at hLC
  rw [inv_mul_lt_iff₀ hσ]
  calc H + 4 * n * ⌊D / h 0⌋₊ * e ≤ C₁ * (2 * D / L) + 4 * n * (D / L) * e := by
        gcongr
        exact hH.trans (mul_le_mul_of_nonneg_left hsum hC₁)
    _ = 4 / 5 * (5 * C₁ / 2 + 5 * n * e) * (D / L) := by ring
    _ ≤ 4 / 5 * (σ * L) * (D / L) := by gcongr
    _ = σ * (4 / 5 * D) := by field_simp
    _ < σ * (⌊D / h k⌋₊ * h k) := mul_lt_mul_of_pos_left (by linarith) hσ

/-- The degree bound $`\lfloor D / x\rfloor_+` of Roth's auxiliary polynomial, for a positive scalar
$`x \le \varepsilon D` with $`\varepsilon \le 1 / 5`: it is positive,
$`\lfloor D / x\rfloor_+ \cdot x` lies between $`(1 - \varepsilon) D` and {lean}`D`, and
$`5 x \le D`. -/
theorem floor_div_bounds {ε x D : ℝ} (hε : ε ≤ 1 / 5) (hx : 0 < x) (hD₀ : 0 < D)
    (hxD : x ≤ ε * D) :
    5 * x ≤ D ∧ 0 < ⌊D / x⌋₊ ∧ (⌊D / x⌋₊ : ℝ) * x ≤ D ∧ (1 - ε) * D ≤ ⌊D / x⌋₊ * x := by
  have h5D : 5 * x ≤ D := by nlinarith
  refine ⟨h5D, Nat.floor_pos.2 ((one_le_div hx).2 (by linarith)),
    (le_div_iff₀ hx).1 (Nat.floor_le (div_pos hD₀ hx).le), ?_⟩
  have hlt := Nat.lt_floor_add_one (D / x)
  have hmul : D / x * x = D := div_mul_cancel₀ D hx.ne'
  nlinarith

/-- The exponent $`2 n \sigma^{1 / 2^{n - 1}}` for $`\sigma = (5 \varepsilon / 4)^{2^{n - 1}}`
equals $`5 n \varepsilon / 2`. -/
theorem two_mul_mul_rpow_inv_two_pow {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    2 * (n : ℝ) * ((5 * ε / 4) ^ 2 ^ (n - 1)) ^ ((1 : ℝ) / 2 ^ (n - 1)) =
      5 * Fintype.card (Fin n) * ε / 2 := by
  rw [one_div, (by norm_cast : (2 : ℝ) ^ (n - 1) = ((2 ^ (n - 1) : ℕ) : ℝ)),
    pow_rpow_inv_natCast (by positivity) (pow_ne_zero _ two_ne_zero), Fintype.card_fin]
  ring

/-- For a positive monotone sequence {lean}`h`, $`0 < \varepsilon` and $`D_0 : \mathbb{N}`, the
multiple $`D = \max \varepsilon^{-1} D_0 \cdot h (m - 1)` is positive, and $`h i \le \varepsilon D`
and $`D_0 \le \lfloor D / h i\rfloor_+` for $`i < m`. -/
theorem exists_pos_forall_le_mul_and_le_floor_div {h : ℕ → ℝ} (hpos : ∀ k, 0 < h k)
    (hmono : Monotone h) {ε : ℝ} (hε₀ : 0 < ε) (D₀ m : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ i < m, h i ≤ ε * D ∧ D₀ ≤ ⌊D / h i⌋₊ := by
  have hE : 0 < max ε⁻¹ D₀ := lt_max_of_lt_left (inv_pos.2 hε₀)
  have h1 : 1 ≤ ε * max ε⁻¹ D₀ := by
    rw [← mul_inv_cancel₀ hε₀.ne']
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hε₀.le
  refine ⟨max ε⁻¹ D₀ * h (m - 1), mul_pos hE (hpos _), fun i hi ↦ ⟨?_, ?_⟩⟩
  · rw [← mul_assoc]
    exact (hmono (by omega)).trans (le_mul_of_one_le_left (hpos _).le h1)
  · refine Nat.le_floor ((le_div_iff₀ (hpos i)).2 ?_)
    exact mul_le_mul (le_max_right _ _) (hmono (by omega)) (hpos i).le hE.le

/-- The height bound of Roth's auxiliary polynomial at $`|A|` points, linear in the partial degrees:
if $`r > 0`, $`0 \le V \le 1`, $`r |A| V \le 1 / 2`, $`0 \le b + \delta` and $`0 \le g a` for every
$`a`, then
{lean}`r / (1 - r * ∑ _a : A, V) * ∑ a, ∑ j, V * (g a / r + b + δ) * d j ≤ (2 * ∑ a, g a + b + δ) * ∑ j, (d j : ℝ)`.
-/
theorem div_mul_sum_sum_le {A ι : Type*} [Fintype A] [Fintype ι] {r V b δ : ℝ}
    (hr : 0 < r) (hV₀ : 0 ≤ V) (hV₁ : V ≤ 1) (hrV : r * Fintype.card A * V ≤ 1 / 2)
    (hb : 0 ≤ b + δ) (g : A → ℝ) (hg : ∀ a, 0 ≤ g a) (d : ι → ℕ) :
    r / (1 - r * ∑ _a : A, V) * ∑ a, ∑ j, V * (g a / r + b + δ) * d j ≤
      (2 * ∑ a, g a + b + δ) * ∑ j, (d j : ℝ) := by
  have hG : 0 ≤ ∑ a, g a := sum_nonneg fun a _ ↦ hg a
  have hd : 0 ≤ ∑ j, (d j : ℝ) := by positivity
  have hsum : ∑ a, ∑ j, V * (g a / r + b + δ) * d j =
      V * ((∑ a, g a) / r + Fintype.card A * (b + δ)) * ∑ j, (d j : ℝ) := by
    simp only [← mul_sum, ← sum_mul, sum_add_distrib, ← sum_div, sum_const, card_univ,
      nsmul_eq_mul]
    ring
  rw [sum_const, card_univ, nsmul_eq_mul, hsum]
  have hu : 1 / 2 ≤ 1 - r * (Fintype.card A * V) := by linarith [mul_assoc r (Fintype.card A : ℝ) V]
  have hq : r / (1 - r * (Fintype.card A * V)) ≤ 2 * r := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hu)]
    nlinarith [hu, hr]
  have hX : 0 ≤ V * ((∑ a, g a) / r + Fintype.card A * (b + δ)) * ∑ j, (d j : ℝ) := by
    positivity
  calc r / (1 - r * (Fintype.card A * V)) *
        (V * ((∑ a, g a) / r + Fintype.card A * (b + δ)) * ∑ j, (d j : ℝ))
      ≤ 2 * r * (V * ((∑ a, g a) / r + Fintype.card A * (b + δ)) * ∑ j, (d j : ℝ)) :=
        mul_le_mul_of_nonneg_right hq hX
    _ = (2 * V * ∑ a, g a + 2 * (r * Fintype.card A * V) * (b + δ)) * ∑ j, (d j : ℝ) := by
        field_simp
    _ ≤ (2 * ∑ a, g a + b + δ) * ∑ j, (d j : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hd
        nlinarith

end TauCeti
