/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm bounds for Pochhammer polynomials

This file complements {module -checked}`Mathlib.Analysis.SpecialFunctions.Pochhammer` with norm
bounds for the evaluated ascending Pochhammer polynomial
$`\operatorname{eval}(x, \operatorname{ascPochhammer}(R, n)) = x (x + 1) \cdots (x + n - 1)` in a
seminormed ring satisfying $`\|(1 : R)\| = 1`. It also bounds the two endpoint factors on a complex
vertical line by the evaluated ascending Pochhammer polynomial, and shows that the rising factorial
$`(x + n)_k` is asymptotic to $`n^k` as $`n \to \infty`, and records that evaluating the complex
polynomial at a real point gives the cast of the real one.

## Main results

* {forward}`TauCeti.norm_ascPochhammer_eval_le_of_norm_le`: if $`\|x\| \le r`, then
  {lean}`∀ {R : Type} [SeminormedRing R] [NormOneClass R] (n : ℕ) (x : R) (r : ℝ), ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval r`.
* {forward}`TauCeti.norm_ascPochhammer_eval_le`:
  {lean}`∀ {R : Type} [SeminormedRing R] [NormOneClass R] (n : ℕ) (x : R), ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval ‖x‖`.
* {forward}`TauCeti.norm_ascPochhammer_eval_le_ascFactorial`: if $`\|x\| \le M` for
  $`M : \mathbb{N}`, then
  {lean}`∀ {R : Type} [SeminormedRing R] [NormOneClass R] (n M : ℕ) (x : R), ‖(ascPochhammer R n).eval x‖ ≤ (M.ascFactorial n : ℝ)`.
* {forward}`TauCeti.norm_ascPochhammer_eval_succ_sub_le`: if $`\|a\| \le r` and $`\|b\| \le r`, then
  $`\|(a)_{n+1} - (b)_{n+1}\| \le (n + 1) (r + 1)_n \|a - b\|`.
* {forward}`TauCeti.norm_ascPochhammer_eval_le_factorial_mul_pow`: if $`\|x\| \le M` for
  $`M : \mathbb{N}`, then
  {lean}`∀ {R : Type} [SeminormedRing R] [NormOneClass R] (n M : ℕ) (x : R), ‖(ascPochhammer R n).eval x‖ ≤ (Nat.factorial n : ℝ) * ((M + n : ℝ)) ^ M`.
* {forward}`TauCeti.norm_ascPochhammer_eval_le_pow`: if $`\|x + j\| \le M` for all $`j < k`, then
  $`\|(x)_k\| \le M^k`.
* {forward}`TauCeti.norm_ascPochhammer_eval_add_natCast_div_pow_le`: over $`\mathbb{R}` or
  $`\mathbb{C}`, if $`m + k \le n + 1`, then $`\|(x + m)_k / n^k\| \le (\|x\| + 1)^k`.
* {forward}`TauCeti.norm_endpoints_le_norm_ascPochhammer_eval`: the first and last factor norms are
  bounded by the polynomial norm when every intermediate real factor has absolute value at
  least one.
* {forward}`TauCeti.pow_le_norm_ascPochhammer_eval`: in a ring with multiplicative norm, if every
  factor $`x + k` of $`(x)_n` has norm at least $`d \ge 0`, then
  $`d^n \le \|(x)_n\|`.
* {forward}`TauCeti.mul_factorial_le_ascPochhammer_eval`: for real $`a \ge 1`,
  {lean}`∀ (n : ℕ) (a : ℝ), a * (Nat.factorial (n + 1) : ℝ) ≤ (ascPochhammer ℝ (n + 1)).eval a`.
* {forward}`TauCeti.mul_factorial_le_norm_ascPochhammer_eval`: the same lower bound for the norm
  after mapping to a normed real algebra with $`\|1\| = 1`.
* {forward}`TauCeti.tendsto_ascPochhammer_eval_add_natCast_div_pow`: over $`\mathbb{R}`,
  $`\mathbb{C}` or any topological field of characteristic zero with continuous
  $`\mathbb{Q}\ge0`-action, $`(x + n)_k / n^k \to 1` as $`n \to \infty`.
* {forward}`TauCeti.tendsto_ascPochhammer_eval_add_natCast_sub_div_pow`: the same limit for the
  shifted argument $`x + (n - j)`, for every fixed $`j : \mathbb{N}`.
* {forward}`Complex.ascPochhammer_eval_ofReal`: for real $`x`,
  $`(x)_n^{\mathbb{R}} = (x)_n^{\mathbb{C}}`.

The two norm lower bounds and their real-valued prerequisite are adapted from the Pochhammer bounds
in the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/Struve/RelativeBounds.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Struve/RelativeBounds.lean).
-/

public section

open scoped Nat

namespace TauCeti

/-- If $`\|x\| \le r` in a seminormed ring with $`\|1\| = 1`, then the evaluated ascending
Pochhammer polynomial $`(x)_n = x (x + 1) \cdots (x + n - 1)` has norm at most $`(r)_n`. -/
theorem norm_ascPochhammer_eval_le_of_norm_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {x : R} {r : ℝ} (hx : ‖x‖ ≤ r) :
    ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    exact (norm_mul_le _ _).trans <|
      mul_le_mul ih
        ((norm_add_le x (n : R)).trans
          (add_le_add hx (by simpa using Nat.norm_cast_le (α := R) n)))
        (norm_nonneg _) ((norm_nonneg _).trans ih)

/-- In a seminormed ring with $`\|1\| = 1`, the norm of the evaluated ascending Pochhammer
polynomial $`(x)_n = x (x + 1) \cdots (x + n - 1)` is bounded by $`(\|x\|)_n`. -/
theorem norm_ascPochhammer_eval_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) (x : R) :
    ‖(ascPochhammer R n).eval x‖ ≤ (ascPochhammer ℝ n).eval ‖x‖ :=
  norm_ascPochhammer_eval_le_of_norm_le n le_rfl

/-- If $`\|x\| \le M` for a natural number {lean}`M` in a seminormed ring with $`\|1\| = 1`, then
the evaluated ascending Pochhammer polynomial $`(x)_n` has norm at most the rising factorial
{lean}`M.ascFactorial n`. -/
theorem norm_ascPochhammer_eval_le_ascFactorial {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {x : R} {M : ℕ} (hx : ‖x‖ ≤ M) :
    ‖(ascPochhammer R n).eval x‖ ≤ M.ascFactorial n :=
  (norm_ascPochhammer_eval_le_of_norm_le n hx).trans_eq
    (ascPochhammer_nat_eq_natCast_ascFactorial ℝ M n)

/-- If $`\|a\| \le r` and $`\|b\| \le r` in a seminormed ring with $`\|1\| = 1`, then the evaluated
ascending Pochhammer polynomials satisfy
$`\|(a)_{n+1} - (b)_{n+1}\| \le (n + 1) (r + 1)_n \|a - b\|`: on the closed ball of radius
{lean}`r`, $`x \mapsto (x)_{n+1}` is Lipschitz with constant $`(n + 1) (r + 1)_n`. -/
theorem norm_ascPochhammer_eval_succ_sub_le {R : Type*} [SeminormedRing R] [NormOneClass R]
    (n : ℕ) {a b : R} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖(ascPochhammer R (n + 1)).eval a - (ascPochhammer R (n + 1)).eval b‖ ≤
      (n + 1) * (ascPochhammer ℝ n).eval (r + 1) * ‖a - b‖ := by
  have hr : 0 ≤ r := (norm_nonneg a).trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    -- `(a)ₙ₊₂ - (b)ₙ₊₂ = ((a)ₙ₊₁ - (b)ₙ₊₁) (a + n + 1) + (b)ₙ₊₁ (a - b)`, and
    -- `(b)ₙ₊₁` is bounded by `(r)ₙ₊₁ ≤ (r + 1)ₙ₊₁`.
    have hb' : ‖(ascPochhammer R (n + 1)).eval b‖ ≤ (ascPochhammer ℝ (n + 1)).eval (r + 1) := by
      refine (norm_ascPochhammer_eval_le_of_norm_le (n + 1) hb).trans ?_
      have h := norm_ascPochhammer_eval_le_of_norm_le (R := ℝ) (n + 1) (x := r) (r := r + 1)
        (by rw [Real.norm_of_nonneg hr]; linarith)
      exact (Real.le_norm_self _).trans h
    have hadd : ‖a + ((n + 1 : ℕ) : R)‖ ≤ r + (n + 1) :=
      (norm_add_le _ _).trans (add_le_add ha (by simpa using Nat.norm_cast_le (α := R) (n + 1)))
    have hpos : 0 ≤ (ascPochhammer ℝ n).eval (r + 1) := (ascPochhammer_pos n _ (by linarith)).le
    rw [ascPochhammer_succ_eval (n + 1) a, ascPochhammer_succ_eval (n + 1) b]
    calc _ = ‖((ascPochhammer R (n + 1)).eval a - (ascPochhammer R (n + 1)).eval b) *
            (a + ((n + 1 : ℕ) : R)) + (ascPochhammer R (n + 1)).eval b * (a - b)‖ := by
          congr 1
          noncomm_ring
      _ ≤ (n + 1) * (ascPochhammer ℝ n).eval (r + 1) * ‖a - b‖ * (r + (n + 1)) +
            (ascPochhammer ℝ (n + 1)).eval (r + 1) * ‖a - b‖ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_mul_le _ _).trans (mul_le_mul ih hadd (norm_nonneg _) (by positivity)))
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))))
      _ = _ := by
          rw [ascPochhammer_succ_eval n (r + 1)]
          push_cast
          ring

/-- If $`\|x\| \le M` for a natural number {lean}`M` in a seminormed ring with $`\|1\| = 1`, then
the evaluated ascending Pochhammer polynomial $`(x)_n` has norm at most $`n! (M + n)^M`: it grows
like $`n!` up to a polynomial factor. -/
theorem norm_ascPochhammer_eval_le_factorial_mul_pow {R : Type*} [SeminormedRing R]
    [NormOneClass R] (n : ℕ) {x : R} {M : ℕ} (hx : ‖x‖ ≤ M) :
    ‖(ascPochhammer R n).eval x‖ ≤ n ! * ((M : ℝ) + n) ^ M := by
  have h := norm_ascPochhammer_eval_le_ascFactorial n (M := M + 1)
    (hx.trans (by push_cast; linarith))
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hc : (M + n).choose n ≤ (M + n) ^ M := by
    rw [← Nat.choose_symm_add]
    exact Nat.choose_le_pow _ _
  calc ‖(ascPochhammer R n).eval x‖ ≤ ((n ! * (M + n).choose n : ℕ) : ℝ) := h
    _ ≤ ((n ! * (M + n) ^ M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ hc
    _ = n ! * ((M : ℝ) + n) ^ M := by push_cast; ring

/-- A rising factorial is bounded by the {lean}`k`th power of a bound for its factors: if
$`\|x + j\| \le M` for all $`j < k`, then $`\|(x)_k\| \le M^k`. -/
theorem norm_ascPochhammer_eval_le_pow {R : Type*} [SeminormedRing R] [NormOneClass R]
    {x : R} {M : ℝ} {k : ℕ} (h : ∀ j < k, ‖x + j‖ ≤ M) :
    ‖(ascPochhammer R k).eval x‖ ≤ M ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k k.lt_succ_self
    rw [ascPochhammer_succ_eval, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih fun j hj => h j (hj.trans k.lt_succ_self)) hk
      (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans hk) _))

/-- Over $`\mathbb{R}` or $`\mathbb{C}`, if $`m + k \le n + 1`, then every factor of the rising
factorial $`(x + m)_k` has norm at most $`\|x\| + n`, so $`\|(x + m)_k / n^k\| \le (\|x\| + 1)^k`.
-/
theorem norm_ascPochhammer_eval_add_natCast_div_pow_le {𝕜 : Type*} [RCLike 𝕜] (x : 𝕜)
    {m n k : ℕ} (h : m + k ≤ n + 1) :
    ‖(ascPochhammer 𝕜 k).eval (x + m) / (n : 𝕜) ^ k‖ ≤ (‖x‖ + 1) ^ k := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- for `n = 0` the left side is `0` unless `k = 0`, when both sides are `1`
    rcases k with _ | k
    · simp
    · rw [Nat.cast_zero, zero_pow k.succ_ne_zero, div_zero, norm_zero]
      positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hle := norm_ascPochhammer_eval_le_pow (x := x + m) (M := (‖x‖ + 1) * n) (k := k)
    fun j hj => by
      have hmj : ((m + j : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : m + j ≤ n)
      calc ‖x + m + j‖ = ‖x + ((m + j : ℕ) : 𝕜)‖ := by rw [Nat.cast_add, add_assoc]
        _ ≤ ‖x‖ + (m + j : ℕ) := (norm_add_le _ _).trans_eq (by rw [RCLike.norm_natCast])
        _ ≤ (‖x‖ + 1) * n := by nlinarith [norm_nonneg x]
  rw [norm_div, norm_pow, RCLike.norm_natCast, div_le_iff₀ (by positivity), ← mul_pow]
  exact hle

/-- If the intermediate real factors have absolute value at least one, the norm of the
ascending Pochhammer polynomial bounds the product of its first and last factor norms on a
vertical line. For $`j = 1` the intermediate condition is empty; the endpoint factors may vanish. -/
theorem norm_endpoints_le_norm_ascPochhammer_eval (j : ℕ) (hj : 1 ≤ j) (c t : ℝ)
    (hmid : ∀ k : ℕ, 0 < k → k < j → 1 ≤ |c + k|) :
    ‖(c : ℂ) + t * Complex.I‖ * ‖((c + j : ℝ) : ℂ) + t * Complex.I‖ ≤
      ‖(ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * Complex.I)‖ := by
  have hprefix : ∀ n : ℕ, 1 ≤ n → n ≤ j →
      ‖(c : ℂ) + t * Complex.I‖ ≤ ‖(ascPochhammer ℂ n).eval ((c : ℂ) + t * Complex.I)‖ := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro hn hnj
      rcases n.eq_zero_or_pos with rfl | hn0
      · simp
      have hfactor : 1 ≤ ‖(c : ℂ) + t * Complex.I + n‖ := by
        calc
          1 ≤ |c + n| := hmid n hn0 (by omega)
          _ ≤ ‖(c : ℂ) + t * Complex.I + n‖ := by
            simpa using Complex.abs_re_le_norm ((c : ℂ) + t * Complex.I + n)
      rw [ascPochhammer_succ_eval, norm_mul]
      exact (ih hn0 (by omega)).trans
        (le_mul_of_one_le_right (norm_nonneg _) hfactor)
  rw [ascPochhammer_succ_eval, norm_mul]
  have heq : (c : ℂ) + t * Complex.I + j = ((c + j : ℝ) : ℂ) + t * Complex.I := by
    push_cast
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_right (hprefix j hj le_rfl) (norm_nonneg _)

/-- In a seminormed ring with multiplicative norm and $`\|1\| = 1`, if every factor $`x + k`,
$`k < n`, of the evaluated ascending Pochhammer polynomial $`(x)_n = x (x + 1) \cdots (x + n - 1)`
has norm at least $`d \ge 0`, then $`d^n \le \|(x)_n\|`. -/
theorem pow_le_norm_ascPochhammer_eval {R : Type*} [SeminormedRing R] [NormOneClass R]
    [NormMulClass R] {x : R} {d : ℝ} (hd : 0 ≤ d) {n : ℕ} (hx : ∀ k < n, d ≤ ‖x + k‖) :
    d ^ n ≤ ‖(ascPochhammer R n).eval x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, pow_succ]
    exact mul_le_mul (ih fun k hk => hx k (Nat.lt_succ_of_lt hk)) (hx n n.lt_succ_self) hd
      (norm_nonneg _)

/-- For real $`a \ge 1`, the evaluated ascending Pochhammer polynomial
$`(a)_{n+1} = a (a + 1) \cdots (a + n)` satisfies $`a (n + 1)! \le (a)_{n+1}`. -/
theorem mul_factorial_le_ascPochhammer_eval {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a * ((n + 1)! : ℝ) ≤ (ascPochhammer ℝ (n + 1)).eval a := by
  have ha₀ : 0 ≤ a := zero_le_one.trans ha
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval (n + 1), Nat.factorial_succ, Nat.cast_mul]
    have hf : (0 : ℝ) ≤ ((n + 1)! : ℝ) := Nat.cast_nonneg _
    calc a * (((n + 1 + 1 : ℕ) : ℝ) * ((n + 1)! : ℝ))
        ≤ a * ((n + 1)! : ℝ) * (a + (n + 1 : ℝ)) := by
          push_cast
          nlinarith [mul_nonneg ha₀ hf]
      _ ≤ _ := by
        simpa only [Nat.cast_add, Nat.cast_one] using
          mul_le_mul_of_nonneg_right ih (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- For real $`a \ge 1`, the norm of the ascending Pochhammer polynomial evaluated at the image of
{lean}`a` in a normed real algebra with $`\|1\| = 1` is at least {lean}`a * ((n + 1)! : ℝ)`. -/
theorem mul_factorial_le_norm_ascPochhammer_eval {R : Type*} [SeminormedRing R]
    [NormedAlgebra ℝ R] [NormOneClass R] {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    a * ((n + 1)! : ℝ) ≤ ‖(ascPochhammer R (n + 1)).eval (algebraMap ℝ R a)‖ := by
  rw [ascPochhammer_eval₂ (algebraMap ℝ R), Polynomial.eval₂_at_apply, norm_algebraMap',
    Real.norm_eq_abs, abs_of_nonneg (ascPochhammer_pos _ _ (zero_lt_one.trans_le ha)).le]
  exact mul_factorial_le_ascPochhammer_eval ha n

open Filter Topology in
/-- In a topological field of characteristic zero in which $`1 / n \to 0` (such as $`\mathbb{R}` or
$`\mathbb{C}`), the rising factorial $`(x + n)_k = (x + n) (x + n + 1) \cdots (x + n + k - 1)` is
asymptotic to $`n^k`: $`(x + n)_k / n^k \to 1` as $`n \to \infty`, for every fixed {lean}`x` and
{lean}`k`. -/
theorem tendsto_ascPochhammer_eval_add_natCast_div_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousSMul ℚ≥0 𝕜] (x : 𝕜) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (ascPochhammer 𝕜 k).eval (x + n) / (n : 𝕜) ^ k) atTop (𝓝 1) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ k ih =>
    -- `(x + n)ₖ₊₁ / nᵏ⁺¹ = ((x + n)ₖ / nᵏ) (1 + (x + k) / n)`
    have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕜)).const_mul (x + k)).const_add 1
    rw [mul_zero, add_zero] at h
    refine (mul_one (1 : 𝕜) ▸ ih.mul h).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [ascPochhammer_succ_eval, pow_succ]
    field_simp
    ring

open Filter Topology in
/-- For fixed {lean}`x`, {lean}`j` and {lean}`k`, $`(x + (n - j))_k / n^k \to 1` as $`n \to \infty`,
where $`n - j` is truncated subtraction in $`\mathbb{N}`. -/
theorem tendsto_ascPochhammer_eval_add_natCast_sub_div_pow {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalSemiring 𝕜] [ContinuousSMul ℚ≥0 𝕜] (x : 𝕜) (j k : ℕ) :
    Tendsto (fun n : ℕ ↦ (ascPochhammer 𝕜 k).eval (x + (n - j : ℕ)) / (n : 𝕜) ^ k) atTop
      (𝓝 1) := by
  refine (tendsto_ascPochhammer_eval_add_natCast_div_pow (x - j) k).congr' ?_
  filter_upwards [eventually_ge_atTop j] with n hj
  have hx : x - j + n = x + ((n : 𝕜) - j) := by ring
  rw [Nat.cast_sub hj, hx]

end TauCeti

namespace Complex

/-- The cast to $`\mathbb{C}` of the real ascending Pochhammer polynomial evaluated at {lean}`x` is
the complex one evaluated at $`(x : \mathbb{C})`: $`((x)_n : \mathbb{R})` is $`(x)_n` computed in
$`\mathbb{C}`. -/
@[norm_cast]
theorem ascPochhammer_eval_ofReal (n : ℕ) (x : ℝ) :
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) :=
  ((ascPochhammer_eval₂ ofRealHom n (x : ℂ)).trans (Polynomial.eval₂_at_apply ofRealHom x)).symm

end Complex
