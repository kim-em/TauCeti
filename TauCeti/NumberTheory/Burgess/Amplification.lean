/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumberTheory.Burgess.MultiplicativeEnergy
public import TauCeti.NumberTheory.DirichletCharacter.IntervalSum
import TauCeti.Analysis.MeanInequalities
import scripts.DocRoles

set_option doc.verso true

/-!
# Burgess's amplification inequality

Let $`\chi` be a Dirichlet character of level $`q` with values in $`\mathbb{R}` or $`\mathbb{C}` (an
{name}`RCLike` field), let $`\mathcal{A}` be a finite set of natural numbers that are units modulo
$`q` (the multipliers), and let $`B` be a natural number. Burgess's method bounds an interval sum
$`S_{\chi}(M, N) = \sum_{M < n \le M + N} \chi n` by averaging it over the shifts $`h = a b` with
$`a \in \mathcal{A}` and $`1 \le b \le B`:

* shifting the interval by $`h` changes the sum by $`S_{\chi}(M, h) - S_{\chi}(M + N, h)`, the sums
  over the two short intervals the shift moves across;
* $`\chi(n + a b) = \chi(a) \chi(n a^{-1} + b)` and $`\|\chi a\| \le 1`, so the shifted sums average
  to at most $`\sum_x v(x) \|\sum_{1 \le b \le B} \chi (x + b)\|`, where $`v(x)` is the number of
  pairs $`(a, n)` with $`a \in \mathcal{A}`, $`M < n \le M + N` and
  $`n \equiv a(x, \operatorname{mod}(q))` ({name}`TauCeti.burgessCount`);
* Hölder's inequality with exponents $`r / (r - 1)`, $`2 r` and $`2 r` bounds this by
  $`V_1^{1 - 1 / r} V_2^{1 / (2 r)} W^{1 / (2 r)}`, where $`V_1 = \sum_x v(x) = \#\mathcal{A} N`,
  $`V_2` is the multiplicative energy $`\sum_x v(x)^2` ({name}`TauCeti.burgessEnergy`) and
  $`W = \sum_x \|\sum_{1 \le b \le B} \chi (x + b)\|^{2 r}` is the $`2 r`-th moment of the short
  sums.

With $`H = \#\mathcal{A} B` this gives
$`H \|S_{\chi}(M, N)\| \le V_1^{1 - 1 / r} V_2^{1 / (2 r)} W^{1 / (2 r)} + 2 \sum_{a, b} E(a b)`
whenever $`E(h)` bounds every interval sum of length $`h`. The energy $`V_2` is bounded in
{module}`TauCeti.NumberTheory.Burgess.MultiplicativeEnergy`; bounding the moment $`W` by Weil's
bound and the error term by induction on the length gives the explicit Burgess inequalities. Nothing
here needs $`\chi` to be nonprincipal or $`q` to be prime: those hypotheses enter only through the
bounds for $`V_2` and $`W`.

## Main statements

* {forward}`DirichletCharacter.card_mul_mul_norm_intervalSum_le`: the inequality multiplied out by
  $`H`, with the error term $`\sum_{a, b} (\|S_{\chi}(M, a b)\| + \|S_{\chi}(M + N, a b)\|)`; it
  holds also when $`H = 0`.
* {forward}`DirichletCharacter.norm_intervalSum_le_of_forall_norm_intervalSum_le`: the bound for
  $`\|S_{\chi}(M, N)\|` itself, for nonempty $`\mathcal{A}` and $`B \ne 0`, given a bound $`E(h)`
  for the interval sums of each length $`h = a b`.

## References

* D. A. Burgess, _On character sums and L-series_, Proc. London Math. Soc. (3) 12 (1962),
  193–206.
* E. Treviño, _The Burgess inequality and the least k-th power non-residue_, Int. J. Number
  Theory 11 (2015), displays (26)–(29).
* K. McGown, _Norm-Euclidean cyclic fields of prime degree_, Int. J. Number Theory 8 (2012),
  Lemma A.5.
-/

public section

open Finset TauCeti

namespace DirichletCharacter

variable {F : Type*} [RCLike F] {q : ℕ} [NeZero q] (χ : DirichletCharacter F q) {𝒜 : Finset ℕ}

/-- The shifted interval sums averaged over the multipliers $`a \in \mathcal{A}` and
$`1 \le b \le B` are at most $`\sum_x v(x) \|\sum_{1 \le b \le B} \chi (x + b)\|`, because
$`\chi(n + a b) = \chi(a) \chi(n a^{-1} + b)`. -/
private theorem norm_sum_sum_intervalSum_add_mul_le (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod q)) (M : ℤ)
    (N B : ℕ) :
    ‖∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B, χ.intervalSum (M + (a * b : ℕ)) N‖ ≤
      ∑ x : ZMod q, (burgessCount q 𝒜 (Ioc M (M + N)) x : ℝ) * ‖∑ b ∈ Icc 1 B, χ (x + b)‖ := by
  -- Each shifted sum is a sum over the original interval `(M, M + N]`.
  have hshift (a b : ℕ) (ha : IsUnit (a : ZMod q)) : χ.intervalSum (M + (a * b : ℕ)) N =
      χ a * ∑ n ∈ Ioc M (M + N), χ ((n : ZMod q) * (a : ZMod q)⁻¹ + b) := by
    rw [intervalSum_def, add_right_comm, ← map_add_right_Ioc, sum_map, mul_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    rw [← map_mul, addRightEmbedding_apply, mul_add, mul_left_comm, ZMod.mul_inv_of_unit _ ha,
      mul_one]
    congr 1
    push_cast
    ring
  calc ‖∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B, χ.intervalSum (M + (a * b : ℕ)) N‖
      = ‖∑ a ∈ 𝒜, χ a * ∑ n ∈ Ioc M (M + N),
          ∑ b ∈ Icc 1 B, χ ((n : ZMod q) * (a : ZMod q)⁻¹ + b)‖ := by
        refine congr_arg _ (sum_congr rfl fun a ha ↦ ?_)
        simp only [hshift _ _ (h𝒜 a ha), ← mul_sum]
        rw [sum_comm]
    _ ≤ ∑ a ∈ 𝒜, ∑ n ∈ Ioc M (M + N),
          ‖∑ b ∈ Icc 1 B, χ ((n : ZMod q) * (a : ZMod q)⁻¹ + b)‖ := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ ?_)
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (norm_sum_le _ _)
    _ = ∑ x : ZMod q, burgessCount q 𝒜 (Ioc M (M + N)) x • ‖∑ b ∈ Icc 1 B, χ (x + b)‖ := by
        rw [sum_burgessCount_smul 𝒜 _ h𝒜, sum_product]
    _ = ∑ x : ZMod q, (burgessCount q 𝒜 (Ioc M (M + N)) x : ℝ) *
          ‖∑ b ∈ Icc 1 B, χ (x + b)‖ := by
        simp only [nsmul_eq_mul]

/-- *Burgess's amplification inequality*, multiplied out. Let {lean}`𝒜` be a finite set of units
modulo {lean}`q`, {lean}`B` a natural number and $`r \ge 1`. With $`H = \#\mathcal{A} B`,
$`V_1 = \#\mathcal{A} N`, $`V_2` the multiplicative energy of {lean}`𝒜` and $`(M, M + N]` and
$`W = \sum_x \|\sum_{1 \le b \le B} \chi (x + b)\|^{2 r}`,
$`H \|S_{\chi}(M, N)\| \le V_1^{1 - 1 / r} V_2^{1 / (2 r)} W^{1 / (2 r)} +`
$`\sum_{a \in \mathcal{A}, 1 \le b \le B} (\|S_{\chi}(M, a b)\| + \|S_{\chi}(M + N, a b)\|)`. -/
theorem card_mul_mul_norm_intervalSum_le (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod q)) (M : ℤ)
    (N B : ℕ) {r : ℕ} (hr : r ≠ 0) :
    (#𝒜 * B : ℝ) * ‖χ.intervalSum M N‖ ≤
      (#𝒜 * N : ℝ) ^ (1 - (r : ℝ)⁻¹) *
          (burgessEnergy q 𝒜 (Ioc M (M + N)) : ℝ) ^ (2 * r : ℝ)⁻¹ *
          (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + b)‖ ^ (2 * r)) ^ (2 * r : ℝ)⁻¹ +
        ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B,
          (‖χ.intervalSum M (a * b)‖ + ‖χ.intervalSum (M + N) (a * b)‖) := by
  have hsum : ((#𝒜 * B : ℕ) : F) * χ.intervalSum M N =
      ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B, χ.intervalSum (M + (a * b : ℕ)) N +
        ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B,
          (χ.intervalSum M (a * b) - χ.intervalSum (M + N) (a * b)) := by
    rw [← sum_add_distrib]
    calc ((#𝒜 * B : ℕ) : F) * χ.intervalSum M N = ∑ _a ∈ 𝒜, ∑ _b ∈ Icc 1 B, χ.intervalSum M N := by
          simp [mul_assoc]
      _ = _ := sum_congr rfl fun a _ ↦ by
          rw [← sum_add_distrib]
          -- Shifting `(M, M + N]` by `h = a b` moves it across `(M, M + h]` and
          -- `(M + N, M + N + h]`.
          exact sum_congr rfl fun b _ ↦ by
            linear_combination χ.intervalSum_add_intervalSum_add_comm M N (a * b)
  -- Hölder's inequality for the count `v` and the short sums, with `p = r`.
  have hholder := Real.inner_le_weight_mul_sq_mul_Lp_of_nonneg univ
    (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hr))
    (fun x ↦ (burgessCount q 𝒜 (Ioc M (M + N)) x : ℝ)) (fun x ↦ ‖∑ b ∈ Icc 1 B, χ (x + b)‖)
    (fun _ ↦ Nat.cast_nonneg _) fun _ ↦ norm_nonneg _
  have hV₁ : ∑ x : ZMod q, (burgessCount q 𝒜 (Ioc M (M + N)) x : ℝ) = #𝒜 * N := by
    rw [← Nat.cast_sum, sum_burgessCount 𝒜 _ h𝒜, Int.card_Ioc]
    simp
  have hV₂ : ∑ x : ZMod q, (burgessCount q 𝒜 (Ioc M (M + N)) x : ℝ) ^ 2 =
      burgessEnergy q 𝒜 (Ioc M (M + N)) := by
    rw [burgessEnergy_def, Nat.cast_sum]
    simp only [Nat.cast_pow]
  have hW (x : ZMod q) : ‖∑ b ∈ Icc 1 B, χ (x + b)‖ ^ (2 * (r : ℝ)) =
      ‖∑ b ∈ Icc 1 B, χ (x + b)‖ ^ (2 * r) := by
    rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  simp only [hV₁, hV₂, hW] at hholder
  calc (#𝒜 * B : ℝ) * ‖χ.intervalSum M N‖ = ‖((#𝒜 * B : ℕ) : F) * χ.intervalSum M N‖ := by
        rw [norm_mul, RCLike.norm_natCast, Nat.cast_mul]
    _ ≤ _ := by
        rw [hsum]
        refine (norm_add_le _ _).trans (add_le_add
          ((norm_sum_sum_intervalSum_add_mul_le χ h𝒜 M N B).trans hholder) ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun a _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun b _ ↦ norm_sub_le _ _))

/-- *Burgess's amplification inequality.* Let {lean}`𝒜` be a nonempty finite set of units modulo
{lean}`q`, $`B \ge 1` a natural number and $`r \ge 1`, and let $`E(h)` bound the norm of every
interval sum of length $`h = a b` with $`a \in \mathcal{A}` and $`1 \le b \le B`. With
$`H = \#\mathcal{A} B`, $`V_1 = \#\mathcal{A} N`, $`V_2` the multiplicative energy of {lean}`𝒜` and
$`(M, M + N]` and $`W = \sum_x \|\sum_{1 \le b \le B} \chi (x + b)\|^{2 r}`,
$`\|S_{\chi}(M, N)\| \le H^{-1} V_1^{1 - 1 / r} V_2^{1 / (2 r)} W^{1 / (2 r)} + (2 / H) \sum_{a, b} E(a b)`.
-/
theorem norm_intervalSum_le_of_forall_norm_intervalSum_le (h𝒜 : ∀ a ∈ 𝒜, IsUnit (a : ZMod q))
    (h𝒜₀ : 𝒜.Nonempty) (M : ℤ) (N : ℕ) {B : ℕ} (hB : B ≠ 0) {r : ℕ} (hr : r ≠ 0) {E : ℕ → ℝ}
    (hE : ∀ a ∈ 𝒜, ∀ b ∈ Icc 1 B, ∀ K : ℤ, ‖χ.intervalSum K (a * b)‖ ≤ E (a * b)) :
    ‖χ.intervalSum M N‖ ≤
      (#𝒜 * B : ℝ)⁻¹ * ((#𝒜 * N : ℝ) ^ (1 - (r : ℝ)⁻¹) *
          (burgessEnergy q 𝒜 (Ioc M (M + N)) : ℝ) ^ (2 * r : ℝ)⁻¹ *
          (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + b)‖ ^ (2 * r)) ^ (2 * r : ℝ)⁻¹) +
        2 / (#𝒜 * B) * ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B, E (a * b) := by
  have hH : (0 : ℝ) < #𝒜 * B := by
    have := h𝒜₀.card_pos
    positivity
  have herr : ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B,
      (‖χ.intervalSum M (a * b)‖ + ‖χ.intervalSum (M + N) (a * b)‖) ≤
        2 * ∑ a ∈ 𝒜, ∑ b ∈ Icc 1 B, E (a * b) := by
    rw [mul_sum]
    refine sum_le_sum fun a ha ↦ ?_
    rw [mul_sum]
    exact sum_le_sum fun b hb ↦ by linarith [hE a ha b hb M, hE a ha b hb (M + N)]
  rw [div_mul_eq_mul_div, inv_mul_eq_div, ← add_div, le_div_iff₀ hH]
  linarith [χ.card_mul_mul_norm_intervalSum_le h𝒜 M N B hr]

end DirichletCharacter
