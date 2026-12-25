/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import TauCeti.Data.Nat.Interval
import scripts.DocRoles

set_option doc.verso true

/-!
# Dilating an arithmetic function by squares

For an arithmetic function $`f`, its dilation by squares $`f_\square` takes the value $`f(m)` at
$`m^2` and vanishes off the perfect squares. Dilation is multiplicative for the Dirichlet product,
$`(f * g)_\square = f_\square * g_\square`, and fixes the unit $`1`, because $`n \mapsto n^2` is an
injective monoid map under which a pair of squares $`(a^2, b^2)` has product $`m^2` exactly when
$`ab = m`. Thus $`\zeta_\square` is the indicator of the positive squares and $`\mu_\square` is its
Dirichlet inverse.

A convolution with a dilated function is a sum over the square divisors $`d^2 \mid n`, and its
summatory function is a sum over $`d \le \sqrt{N}`. These are the identities behind the relation
between the summatory functions of the Liouville and Möbius functions.

## Main declarations

* {forward}`ArithmeticFunction.dilateSq`: the dilation $`f_\square` of $`f` by squares.
* {forward}`ArithmeticFunction.dilateSq_mul`, {forward}`ArithmeticFunction.dilateSq_one`: dilation
  respects the Dirichlet product and fixes $`1`.
* {forward}`ArithmeticFunction.support_dilateSq_subset`: dilation keeps the support in a set of
  indices closed under squaring.
* {forward}`ArithmeticFunction.mul_dilateSq_apply`:
  $`(f * g_\square)(n) = \sum_{d^2 \mid n} f(n / d^2)\, g(d)`.
* {forward}`ArithmeticFunction.sum_Ioc_dilateSq_mul`:
  $`\sum_{0 < n \le N} (g_\square * f)(n) = \sum_{0 < d \le \sqrt{N}} g(d) \sum_{0 < k \le N / d^2} f(k)`.
* {forward}`ArithmeticFunction.sum_Ioc_dilateSq`:
  $`\sum_{0 < m \le N} g_\square(m) = \sum_{0 < d \le \sqrt{N}} g(d)`.
* {forward}`ArithmeticFunction.sum_Icc_natFloor_mul_dilateSq`: the same grouping up to a bound $`x`
  in a linearly ordered division ring with a floor,
  $`\sum_{n \le x} (f * g_\square)(n) = \sum_{w \le \sqrt{x}} g(w) \sum_{k \le x / w^2} f(k)`.
-/

public section

open Finset

namespace ArithmeticFunction

variable {R : Type*}

section Zero

variable [Zero R] (f : ArithmeticFunction R)

/-- The dilation of {lean}`f` by squares: the arithmetic function with value $`f(m)` at $`m^2` and
$`0` off the perfect squares. -/
def dilateSq : ArithmeticFunction R where
  toFun n := if IsSquare n then f n.sqrt else 0
  map_zero' := by simp

theorem dilateSq_apply (n : ℕ) : f.dilateSq n = if IsSquare n then f n.sqrt else 0 := (rfl)

@[simp]
theorem dilateSq_apply_sq (m : ℕ) : f.dilateSq (m ^ 2) = f m := by
  simp [dilateSq_apply, sq, Nat.sqrt_eq]

/-- The dilation keeps the value at $`1 = 1^2`. -/
@[simp]
theorem dilateSq_apply_one : f.dilateSq 1 = f 1 := by
  simpa only [one_pow] using f.dilateSq_apply_sq 1

theorem dilateSq_apply_of_not_isSquare {n : ℕ} (hn : ¬IsSquare n) : f.dilateSq n = 0 := by
  simp [dilateSq_apply, hn]

/-- A dilated function vanishes off the perfect squares. -/
theorem exists_eq_sq_of_dilateSq_apply_ne_zero {n : ℕ} (hn : f.dilateSq n ≠ 0) :
    ∃ m, n = m ^ 2 := by
  by_contra h
  refine hn (f.dilateSq_apply_of_not_isSquare ?_)
  rintro ⟨m, rfl⟩
  exact h ⟨m, (sq m).symm⟩

variable {f} in
/-- *Dilation by squares keeps supports closed under squaring.* The dilation $`f_\square` vanishes
off the squares $`m^2` of the indices $`m` with $`f(m) \ne 0`. -/
theorem support_dilateSq_subset {T : Set ℕ} (hT : ∀ m ∈ T, m ^ 2 ∈ T)
    (hf : Function.support f ⊆ T) : Function.support f.dilateSq ⊆ T := fun n hn ↦ by
  obtain ⟨m, rfl⟩ := f.exists_eq_sq_of_dilateSq_apply_ne_zero hn
  rw [Function.mem_support, dilateSq_apply_sq] at hn
  exact hT m (hf hn)

end Zero

/-- The summatory function of a dilated function is a sum over $`d \le \sqrt{N}`:
$`\sum_{0 < m \le N} g_\square(m) = \sum_{0 < d \le \sqrt{N}} g(d)`. -/
theorem sum_Ioc_dilateSq [AddCommMonoid R] (g : ArithmeticFunction R) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, g.dilateSq m = ∑ d ∈ Ioc 0 N.sqrt, g d := by
  simp only [← Icc_add_one_left_eq_Ioc, zero_add]
  rw [← sum_filter_of_ne fun n _ hn ↦ by_contra fun h ↦ hn (g.dilateSq_apply_of_not_isSquare h),
    Nat.sum_Icc_filter_isSquare_eq]
  exact sum_congr rfl fun d _ ↦ g.dilateSq_apply_sq d

section Semiring

variable [Semiring R]

@[simp]
theorem dilateSq_one : (1 : ArithmeticFunction R).dilateSq = 1 := by
  ext n
  by_cases hn : IsSquare n
  · obtain ⟨m, rfl⟩ := hn
    rw [← sq, dilateSq_apply_sq, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
    simp
  · rw [dilateSq_apply_of_not_isSquare _ hn, ArithmeticFunction.one_apply_ne]
    rintro rfl
    exact hn ⟨1, rfl⟩

/-- A pair {lean}`x` with {lean}`x.1 * x.2 = n` on which $`f_\square(x_1)\, g_\square(x_2) \ne 0` is
a pair of squares $`(a^2, b^2)`, and then $`n = (ab)^2`. -/
private theorem exists_eq_sq_of_dilateSq_mul_ne_zero {f g : ArithmeticFunction R} {n : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ n.divisorsAntidiagonal) (hne : f.dilateSq x.1 * g.dilateSq x.2 ≠ 0) :
    ∃ a b, x = (a ^ 2, b ^ 2) ∧ n = (a * b) ^ 2 := by
  obtain ⟨a, ha⟩ := f.exists_eq_sq_of_dilateSq_apply_ne_zero (left_ne_zero_of_mul hne)
  obtain ⟨b, hb⟩ := g.exists_eq_sq_of_dilateSq_apply_ne_zero (right_ne_zero_of_mul hne)
  rw [Nat.mem_divisorsAntidiagonal, ha, hb, ← mul_pow] at hx
  exact ⟨a, b, Prod.ext ha hb, hx.1.symm⟩

/-- Dilation by squares is multiplicative for the Dirichlet product:
$`(f * g)_\square = f_\square * g_\square`. -/
theorem dilateSq_mul (f g : ArithmeticFunction R) :
    (f * g).dilateSq = f.dilateSq * g.dilateSq := by
  ext n
  rw [ArithmeticFunction.mul_apply]
  by_cases hn : IsSquare n
  · obtain ⟨m, rfl⟩ := hn
    rw [← sq, dilateSq_apply_sq, ArithmeticFunction.mul_apply]
    refine sum_bij_ne_zero (fun x _ _ ↦ (x.1 ^ 2, x.2 ^ 2)) ?_ ?_ ?_ ?_
    · intro x hx _
      rw [Nat.mem_divisorsAntidiagonal] at hx ⊢
      exact ⟨by rw [← mul_pow, hx.1], pow_ne_zero 2 hx.2⟩
    · intro x _ _ y _ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Nat.pow_left_injective two_ne_zero h.1)
        (Nat.pow_left_injective two_ne_zero h.2)
    · intro y hy hne
      have hm := (Nat.mem_divisorsAntidiagonal.1 hy).2
      obtain ⟨a, b, rfl, hab⟩ := exists_eq_sq_of_dilateSq_mul_ne_zero hy hne
      refine ⟨(a, b), ?_, ?_, rfl⟩
      · rw [Nat.mem_divisorsAntidiagonal]
        exact ⟨Nat.pow_left_injective two_ne_zero hab.symm, by rintro rfl; simp at hm⟩
      · rwa [dilateSq_apply_sq, dilateSq_apply_sq] at hne
    · intro x _ _
      rw [dilateSq_apply_sq, dilateSq_apply_sq]
  · rw [dilateSq_apply_of_not_isSquare _ hn]
    refine (sum_eq_zero fun x hx ↦ ?_).symm
    by_contra hne
    obtain ⟨a, b, -, hab⟩ := exists_eq_sq_of_dilateSq_mul_ne_zero hx hne
    exact hn ⟨a * b, by rw [hab, sq]⟩

/-- A convolution with a dilated function is a sum over the square divisors:
$`(f * g_\square)(n) = \sum_{d^2 \mid n} f(n / d^2)\, g(d)`. -/
theorem mul_dilateSq_apply (f g : ArithmeticFunction R) (n : ℕ) :
    (f * g.dilateSq) n = ∑ d ∈ n.divisors with d ^ 2 ∣ n, f (n / d ^ 2) * g d := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' fun a b ↦ f a * g.dilateSq b]
  symm
  refine sum_bij_ne_zero (fun d _ _ ↦ d ^ 2) ?_ ?_ ?_ ?_
  · intro d hd _
    rw [mem_filter, Nat.mem_divisors] at hd
    exact Nat.mem_divisors.2 ⟨hd.2, hd.1.2⟩
  · intro d _ _ e _ _ h
    exact Nat.pow_left_injective two_ne_zero h
  · intro b hb hne
    obtain ⟨d, rfl⟩ := g.exists_eq_sq_of_dilateSq_apply_ne_zero (right_ne_zero_of_mul hne)
    have hd := Nat.mem_divisors.1 hb
    refine ⟨d, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨(dvd_pow_self d two_ne_zero).trans hd.1, hd.2⟩,
      hd.1⟩, ?_, rfl⟩
    rwa [dilateSq_apply_sq] at hne
  · intro d _ _
    rw [dilateSq_apply_sq]

/-- The summatory function of a convolution with a dilated function is a sum over $`d \le \sqrt{N}`:
$`\sum_{0 < n \le N} (g_\square * f)(n) = \sum_{0 < d \le \sqrt{N}} g(d) \sum_{0 < k \le N / d^2} f(k)`.
-/
theorem sum_Ioc_dilateSq_mul (f g : ArithmeticFunction R) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, (g.dilateSq * f) n =
      ∑ d ∈ Ioc 0 N.sqrt, g d * ∑ k ∈ Ioc 0 (N / d ^ 2), f k := by
  rw [sum_Ioc_mul_eq_sum_sum]
  symm
  refine sum_bij_ne_zero (fun d _ _ ↦ d ^ 2) ?_ ?_ ?_ ?_
  · intro d hd _
    rw [mem_Ioc] at hd ⊢
    exact ⟨pow_pos hd.1 2, Nat.le_sqrt'.1 hd.2⟩
  · intro d _ _ e _ _ h
    exact Nat.pow_left_injective two_ne_zero h
  · intro m hm hne
    obtain ⟨d, rfl⟩ := g.exists_eq_sq_of_dilateSq_apply_ne_zero (left_ne_zero_of_mul hne)
    rw [mem_Ioc] at hm
    refine ⟨d, mem_Ioc.2 ⟨pos_of_ne_zero ?_, Nat.le_sqrt'.2 hm.2⟩, ?_, rfl⟩
    · rintro rfl
      simp at hm
    · rwa [dilateSq_apply_sq] at hne
  · intro d _ _
    rw [dilateSq_apply_sq]

end Semiring

/-- Summing $`f * g_\square` over $`n \le x` and grouping by the square divisor $`w^2`:
$`\sum_{n \le x} (f * g_\square)(n) = \sum_{w \le \sqrt{x}} g(w) \sum_{k \le x / w^2} f(k)`, for
integer-valued {lean}`f` and {lean}`g` and {lean}`x` in a linearly ordered division ring with a
floor. -/
theorem sum_Icc_natFloor_mul_dilateSq {K : Type*} [DivisionRing K] [LinearOrder K]
    [IsStrictOrderedRing K] [FloorSemiring K] (f g : ArithmeticFunction ℤ) (x : K) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, ((f * g.dilateSq) n : K) =
      ∑ w ∈ Icc 1 (Nat.sqrt ⌊x⌋₊), (g w : K) * ∑ k ∈ Icc 1 ⌊x / w ^ 2⌋₊, (f k : K) := by
  have h := congrArg (Int.cast : ℤ → K) (sum_Ioc_dilateSq_mul f g ⌊x⌋₊)
  rw [mul_comm g.dilateSq f] at h
  push_cast at h
  simp only [← Icc_add_one_left_eq_Ioc, zero_add] at h
  rw [h]
  refine sum_congr rfl fun w hw ↦ ?_
  have hw2 : 0 < w ^ 2 := pow_pos (mem_Icc.1 hw).1 2
  have hfloor : ⌊x / (w : K) ^ 2⌋₊ = ⌊x⌋₊ / w ^ 2 := by
    refine eq_of_forall_le_iff fun n ↦ ?_
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    rw [Nat.le_div_iff_mul_le hw2, Nat.le_floor_iff' hn.ne', Nat.le_floor_iff' (by positivity),
      ← Nat.cast_pow, le_div_iff₀ (by exact_mod_cast hw2), Nat.cast_mul]
  rw [hfloor]

end ArithmeticFunction
