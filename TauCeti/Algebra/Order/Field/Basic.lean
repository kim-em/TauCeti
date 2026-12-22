/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Order.Ring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inequalities in ordered fields

This file records a bound on a sum of two reciprocals in a linearly ordered field. It turns a lower
bound on a reciprocal sum $`1 / b + 1 / c` with $`b \le c` into an upper bound on the smaller
denominator $`b`; the classifications of sorted triangle-group signatures use it to bound their
second parameter.

It also records an a priori bound from a difference of two quadratic penalties
$`b^2 / (2\tau) - a^2 / (2\tau_0)` with $`\tau < \tau_0`: if $`a \le R + b`, a bound on this
difference bounds $`a`. This is the arithmetic behind the equicoercivity of penalized energies in
Moreau–Yosida regularization.

It records that for $`0 < d`, $`0 < a` and $`e < a`, the time $`d \cdot e / a` lies strictly before
$`d`; this is where a timed piece of duration $`d` running across $`[0, a]` reaches $`e`.

It also records how to remove a term $`\varepsilon \cdot C` from a bound valid for every
$`\varepsilon \in (0, \delta_0]`, that a bound $`a \cdot r^2 \cdot t \le C` for every $`r > 0` with
$`0 < a` forces $`t \le 0`, and how to transfer bounds from maximizers of $`f + \varepsilon w` when
the barrier $`w` is bounded above.

Finally, it records the rescaling identity $`q |q x - m| = q^2 |x - m / q|` for $`q > 0`, which
converts between the two usual forms of an approximation $`x \approx m / q`.

It also records a perturbation bound for quotients, $`|x / a - y / b| \le 2 (e + y \delta) / b` when
$`(1 - \delta) b \le a \le b`, $`\delta \le 1 / 2` and $`|x - y| \le e`, the comparison
$`2 t / (t^2 + \rho^2) \le (2 t / r) (2 r / (r^2 + \rho^2))` for $`0 < t`, $`0 < r \le \rho`, which
compares the profiles $`2 t / (t^2 + \rho^2)` of two scales $`t` and $`r` outside the radius $`r`,
and the clearing bound $`a \cdot b \le 1` from $`a \le (1 + b)^{-1}` for $`0 \le b`, the identity
$`\min(1, y) \cdot \max(1, y^{-1}) = 1` for $`0 < y`, and an error-budget bound: if
$`0 \le \varepsilon`, $`0 < K` and $`K` dominates $`a + b` then
$`\varepsilon / (2 K) \cdot a + b \cdot (\varepsilon / (2 K)) \le \varepsilon / 2`. It also records
the absorption bound $`C (K_0 + N) \le 2 C (1 + \gamma) (K + N)` from
$`K_0 + N = K + \gamma N + 2 \beta e H`, $`H \le C (K_0 + N)` and $`2 C \beta e H \le H / 2`,
together with the bookkeeping bound $`C (M + N P + N) \le C (1 + P) (M + N)` for nonnegative $`C`,
$`M` and $`P`.

It records that $`(b - a)^{-1} \le 2 / b` for $`0 < b` and $`2 a < b`, and that
$`a / ((b - a) b) \le 2 a / b^2` for $`0 \le a` and $`2 a < b`, the form in which a kernel estimate
$`a / ((b - a) b)` outside a disc of radius $`a` becomes an inverse-square bound.

Finally, it records a polynomial barrier bound: if $`r \le M`, $`0 < \varepsilon`, $`1 \le c` and
$`n` is larger than $`M / \varepsilon`, then the barrier $`\varepsilon \cdot (c \cdot (1 + n^2))`
exceeds $`r`.

It also records that $`|p| \cdot (C_0 \cdot (\mathrm{Lam} / \mathrm{lam})) \le A` follows from
$`|p| \le A / (C_0 + 1) \cdot (\mathrm{lam} / \mathrm{Lam})`, the choice of exponent range in an
estimate where $`p` is multiplied by a constant $`C_0` times a ratio $`\mathrm{Lam} / \mathrm{lam}`
of ellipticity bounds.

It records that a quotient $`p / q` with $`0 < q` is bounded by $`c` in absolute value once
$`|p| \le c q` ({forward}`TauCeti.abs_div_le_of_abs_le`).

It also gives, for $`s < r`, a step $`0 < \delta \le 1` with $`s + \delta < r`
({forward}`TauCeti.exists_pos_le_one_add_lt`): inductions that shrink a window by a step at each
order, with constants that need the step to be at most one, take their steps this way.

It further records the power inequality
$`L \cdot r^{n - 1} \le 2^{n + 1} \cdot ((m + 1) \cdot (r / 2)^n)` from $`L / (2 r) < m + 1`, which
bounds the volume of a convex set containing a ball and a point.

It also records how to bound a sum $`U + Y` from $`U \le 2 Z + 2 M^2 Y` and
$`c / 2 \cdot Y \le a(Z) + b(W)`: solve the second estimate for $`Y` and substitute it into the
first.

It also records that the normalized position $`(c - a) / (b - a)` of a point $`c \in [a, b]` lies in
$`[0, 1]`, also when the interval is degenerate, and that for a finite family of nonnegative
elements the sum $`1 + \sum_{i \in s} x(i)^{-1}` is positive and bounds each reciprocal
$`(x j)^{-1}`. Finally, a nonnegative quantity bounded by $`A / t^k` with $`0 < t` forces
$`0 \le A`, and for nonnegative elements in a linearly ordered semifield the bounded-metric gauge
$`t \mapsto t / (1 + t)` is nonnegative, strictly below $`1`, monotone, subadditive, subhomogeneous
under factors $`\ge 1`, and zero only at $`0`; it also reflects the strict order on $`[0, \infty)`
({forward}`TauCeti.div_one_add_lt_div_one_add_iff`) and is comparable to {forward_lean}`min 1 t`:
$`\min 1 t / 2 \le t / (1 + t) \le \min 1 t`. For $`0 \le w` the truncation
$`w / (1 + \varepsilon w)` lies between $`0` and $`w` when $`0 \le \varepsilon`, and below
$`1 / \varepsilon` when $`0 < \varepsilon`. Finally, $`C x^2 \le F x` with $`0 < C` and
$`x, F \ge 0` gives $`x \le F / C`, the last step of an energy estimate.

It also records the quadratic absorption bound $`S \le ((M + B) / q + 1) \cdot P` from
$`q \cdot S^2 \le B \cdot P^2 + M \cdot S \cdot P` for positive $`q` and nonnegative $`B`, $`M`,
$`P`.

For $`0 < \varepsilon` and a natural number $`n` there is a radius $`0 < r \le \varepsilon` with
$`n r^2 < \varepsilon^2`, namely $`r = \varepsilon / (n + 1)`; with $`n` the dimension, this picks a
cube of side $`2 r` inside a ball of radius $`\varepsilon`.

## Main results

* {forward}`TauCeti.mul_le_iff_bounds`: characterize $`a \cdot t \le b` by the lower or upper bound
  on $`t` determined by the sign of $`a`, including the zero-coefficient case.
* {forward}`TauCeti.le_of_forall_mem_Ioc_mul_le`: if $`a \le m + \varepsilon \cdot C` for every
  $`\varepsilon \in (0, \delta_0]`, then $`a \le m`.
* {forward}`TauCeti.add_le_of_le_affine_sub`: an affine quadratic interpolation bound above its
  initial value forces the corresponding endpoint lower bound.
* {forward}`TauCeti.nonpos_of_forall_pos_mul_sq_mul_le`: if $`0 < a` and
  $`a \cdot r^2 \cdot t \le C` for every $`r > 0`, then $`t \le 0`.
* {forward}`BddAbove.le_of_forall_pos_exists_add_mul_le`: transfer a bound at maximizers of
  $`f + \varepsilon w` to $`f` when $`w` is bounded above.
* {forward}`TauCeti.one_div_add_one_div_le_two_div`: for $`0 < b \le c`, the sum $`1 / b + 1 / c` is
  at most $`2 / b`.
* {forward}`TauCeti.le_of_sq_div_sub_sq_div_le`: an upper bound on $`a` from $`a \le R + b` and an
  upper bound on $`b^2 / (2\tau) - a^2 / (2\tau_0)`, for $`0 < \tau < \tau_0`.
* {forward}`TauCeti.pos_of_mem_Ioo_neg_one_div`: if $`t \in (-1 / s, 1 / s)` then $`0 < s`.
* {forward}`TauCeti.mul_div_lt_self`: $`d \cdot e / a < d` for $`0 < d`, $`0 < a` and $`e < a`.
* {forward}`TauCeti.mul_abs_mul_sub_eq_sq_mul_abs_sub_div`: $`q |q x - m| = q^2 |x - m / q|` for
  $`q > 0`.
* {forward}`TauCeti.abs_div_sub_div_le`: $`|x / a - y / b| \le 2 (e + y \delta) / b` for a relative
  perturbation $`(1 - \delta) b \le a \le b` of the denominator with $`\delta \le 1 / 2` and
  $`|x - y| \le e`.
* {forward}`TauCeti.two_mul_div_add_sq_le_mul`:
  $`2 t / (t^2 + \rho^2) \le (2 t / r) (2 r / (r^2 + \rho^2))` for $`0 < t` and $`0 < r \le \rho`.
* {forward}`TauCeti.min_one_mul_max_one_inv`: $`\min(1, y) \cdot \max(1, y^{-1}) = 1` for $`0 < y`.
* {forward}`TauCeti.mul_le_one_of_le_inv_one_add`: $`a \cdot b \le 1` for $`0 \le b` and
  $`a \le (1 + b)^{-1}`.
* {forward}`TauCeti.pow_five_lt_of_mul_div_le`: $`\varepsilon^5 < g` from $`0 < \varepsilon`,
  $`\varepsilon \cdot n^2 < M`, $`0 < D \le n^2` and
  $`\varepsilon^2 \cdot \varepsilon^2 \cdot (M / D) \le g`.
* {forward}`TauCeti.sub_mul_mul_one_add_sq_neg_of_lt`: the strict inequality
  $`r - \varepsilon \cdot (c \cdot (1 + n^2)) < 0` for $`r \le M`, $`0 < \varepsilon`, $`1 \le c`
  and $`M / \varepsilon < n`.
* {forward}`TauCeti.sub_div_sub_mem_Icc`: $`(c - a) / (b - a) \in [0, 1]` for $`c \in [a, b]`.
* {forward}`TauCeti.one_add_sum_inv_pos`, {forward}`TauCeti.inv_le_one_add_sum_inv`: for nonnegative
  $`x(i)`, $`0 < 1 + \sum_{i \in s} x(i)^{-1}` and $`x(j)^{-1} \le 1 + \sum_{i \in s} x(i)^{-1}` for
  $`j \in s`.
* {forward}`TauCeti.nonneg_of_le_div_pow`: $`0 \le A` from $`0 \le a` and $`a \le A / t^k` with
  $`0 < t`.
* {forward}`TauCeti.div_mul_add_mul_div_le_half`:
  $`\varepsilon / (2 K) \cdot a + b \cdot (\varepsilon / (2 K)) \le \varepsilon / 2` when
  $`0 \le \varepsilon`, $`0 < K` and $`a + b \le K`.
* {forward}`TauCeti.inv_sub_le_two_div`: $`(b - a)^{-1} \le 2 / b` for $`0 < b` and $`2 a < b`.
* {forward}`TauCeti.div_sub_mul_le_two_mul_div_sq`: $`a / ((b - a) b) \le 2 a / b^2` for $`0 \le a`
  and $`2 a < b`.
* {forward}`TauCeti.mul_pow_le_two_pow_mul_succ_mul_pow`:
  $`L \cdot r^{n - 1} \le 2^{n + 1} \cdot ((m + 1) \cdot (r / 2)^n)` for $`0 < r`, $`1 \le n` and
  $`L / (2 r) < m + 1`.
* {forward}`TauCeti.add_le_mul_add_mul_of_le_of_le`:
  $`U + Y \le (2 + (2 M^2 + 1) (2 / c) (a + b)) (Z + W)` from $`U \le 2 Z + 2 M^2 Y` and
  $`c / 2 \cdot Y \le a(Z) + b(W)`.
* {forward}`TauCeti.le_two_mul_of_le_add_mul`: $`J \le 2 \cdot Y` from $`J \le Y + X \cdot J`,
  $`X \le 1 / 2` and $`0 \le J`.
* {forward}`TauCeti.le_div_of_le_add_mul`: $`x \le R / (1 - c)` from $`x \le R + c \cdot x` and
  $`c < 1`.
* {forward}`TauCeti.exists_pos_le_mul_and_mul_lt_mul_inv`: choosing a uniform cutoff constant
  $`c > 0` yielding both $`\delta \le \mathrm{cutoff}` and
  $`M \cdot L < \mathrm{weight} \cdot \delta^{-1}` from $`\delta \le c / L`.
* {forward}`TauCeti.ciSup_le_two_mul_of_le_add_mul`: the same absorption for the supremum of a
  bounded nonnegative family $`\Phi` with $`\Phi(i) \le X + c \cdot \Phi(f(i))` and $`c \le 1 / 2`.
* {forward}`TauCeti.div_one_add_nonneg`, {forward}`TauCeti.div_one_add_lt_one`,
  {forward}`TauCeti.div_one_add_le_one`, {forward}`TauCeti.div_one_add_mono`,
  {forward}`TauCeti.div_one_add_add_le`, {forward}`TauCeti.mul_div_one_add_mul_le`,
  {forward}`TauCeti.div_one_add_eq_zero_iff`: nonnegativity, unit bound, monotonicity,
  subadditivity, scaling bound, and zero characterization of the gauge $`t / (1 + t)` for
  $`0 \le t`.
* {forward}`TauCeti.div_one_add_mul_nonneg`, {forward}`TauCeti.div_one_add_mul_le_self`,
  {forward}`TauCeti.div_one_add_mul_le_one_div`: for $`0 \le w`, the truncation
  $`w / (1 + \varepsilon w)` lies between $`0` and $`w` when $`0 \le \varepsilon`, and is at most
  $`1 / \varepsilon` when $`0 < \varepsilon`.
* {forward}`TauCeti.two_mul_sq_inv_mul_lt_one_iff`: $`2 \cdot (r^2)^{-1} \cdot t < 1` iff
  $`t < r^2 / 2` for $`r \ne 0`.
* {forward}`TauCeti.exists_mem_Ioo_zero_one_sub_ne_intCast`: every element $`r` of a linearly
  ordered field admits $`\delta \in (0, 1)` such that $`r - \delta` is not an integer.
* {forward}`TauCeti.ne_intCast_of_mem_Ioo_zero_one`,
  {forward}`TauCeti.neg_ne_intCast_of_mem_Ioo_zero_one`: neither an element of $`(0, 1)` nor its
  negation is an integer.
* {forward}`TauCeti.ne_intCast_of_mem_Ioo_neg_one_zero`: an element of $`(-1, 0)` is never an
  integer.
* {forward}`TauCeti.ne_mul_intCast_of_mem_Ioo`: for $`0 < p`, an element of $`(p m, p (m + 1))` is
  not an integer multiple of $`p`.
* {forward}`TauCeti.add_mul_div_le_add`: $`t + m \cdot M / t \le m + M` for $`0 < t` and
  $`m \le t \le M`.
* {forward}`TauCeti.mul_le_sq_div_of_add_mul_le`: $`a \cdot b \le c^2 / (4 \cdot k)` for $`0 < k`
  and $`0 \le a + k \cdot b \le c`.
* {forward}`TauCeti.le_div_of_mul_sq_le_mul`: $`x \le F / C` from $`C x^2 \le F x` for $`0 < C`,
  $`0 \le F` and $`0 \le x`, the last step of an energy estimate.
* {forward}`TauCeti.le_div_of_mul_sq_le`: $`N \le Q \cdot D / c` from $`c G^2 \le D N` and
  $`N^2 \le Q G^2` for $`0 < c` and $`0 \le Q, D, N`, the arithmetic of a Lipschitz estimate.
* {forward}`TauCeti.mul_mem_Icc_inv_of_mem_Icc_mul_inv`: $`k a \in [0, c^{-1}]` from
  $`a \in [0, (k c)^{-1}]` for $`0 \le c`.
* {forward}`TauCeti.strictMonoOn_add_inv`: the sum of an element and its inverse increases on
  {lean}`Set.Ici 1`.
* {forward}`TauCeti.exists_pos_le_mul_sq_lt`: a radius $`0 < r \le \varepsilon` with
  $`n r^2 < \varepsilon^2`, for $`0 < \varepsilon` and a natural number $`n`.

It records that if $`P \cdot q` is a positive natural number, then $`1 / P \le q`
({forward}`TauCeti.one_div_le_of_pos_of_mul_eq_natCast`).
-/

public section

namespace TauCeti

/-- For $`0 < p \le q` and $`2 \le q^2`, the ratio $`q / (q^2 - 1)` is at most $`2 / p`. -/
theorem div_sq_sub_one_le_two_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {p q : K} (hp : 0 < p) (hpq : p ≤ q) (hq : 2 ≤ q ^ 2) : q / (q ^ 2 - 1) ≤ 2 / p := by
  apply (div_le_div_iff₀ (by linarith) hp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hpq (hp.le.trans hpq), hq]

/-- If $`q S^2 \le B P^2 + M S P` with $`q > 0` and $`B, M, P \ge 0`, then
$`S \le ((M + B) / q + 1) P`. -/
theorem le_mul_of_mul_sq_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {q B M S P : α} (hq : 0 < q) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hP : 0 ≤ P) (h : q * S ^ 2 ≤ B * P ^ 2 + M * S * P) : S ≤ ((M + B) / q + 1) * P := by
  by_contra hlt
  rw [not_le] at hlt
  have hA0 : 0 ≤ (M + B) / q := by positivity
  have hSP : P < S := by nlinarith
  have h1 := mul_lt_mul_of_pos_left hlt (mul_pos hq (hP.trans_lt hSP))
  have h3 : q * S * (((M + B) / q + 1) * P) = (M + B + q) * P * S := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left hSP.le (mul_nonneg hB hP),
    mul_nonneg (mul_nonneg hq.le hP) (hP.trans hSP.le)]

/-- Normalizing by a nonzero square converts a scale inequality into a bound on time. -/
theorem two_mul_sq_inv_mul_lt_one_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {r t : K} (hr : r ≠ 0) :
    2 * (r ^ 2)⁻¹ * t < 1 ↔ t < r ^ 2 / 2 := by
  rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one (sq_pos_of_ne_zero hr),
    lt_div_iff₀ zero_lt_two, mul_comm t]

/-- A scalar inequality is equivalent to its sign-dependent bounds: a negative coefficient
gives a lower bound, a positive coefficient gives an upper bound, and a zero coefficient
requires a nonnegative right-hand side. -/
theorem mul_le_iff_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b t : K} :
    a * t ≤ b ↔ (a = 0 → 0 ≤ b) ∧ (a < 0 → b / a ≤ t) ∧ (0 < a → t ≤ b / a) := by
  constructor
  · intro h
    refine ⟨?_, fun ha => (div_le_iff_of_neg' ha).mpr h,
      fun ha => (le_div_iff₀' ha).mpr h⟩
    intro ha
    simpa only [ha, zero_mul] using h
  · rintro ⟨hz, hlow, hupp⟩
    rcases lt_trichotomy a 0 with ha | ha | ha
    · exact (div_le_iff_of_neg' ha).mp (hlow ha)
    · simpa only [ha, zero_mul] using hz ha
    · exact (le_div_iff₀' ha).mp (hupp ha)

/-- If $`a \le m + \varepsilon \cdot C` for every $`\varepsilon \in (0, \delta_0]`, then $`a \le m`.
No sign assumption on {lean}`C` is needed. -/
theorem le_of_forall_mem_Ioc_mul_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a m C δ₀ : α} (hδ₀ : 0 < δ₀)
    (h : ∀ ε ∈ Set.Ioc 0 δ₀, a ≤ m + ε * C) : a ≤ m := by
  by_cases hC : 0 < C
  · by_contra! ham
    have hε := h (min δ₀ ((a - m) / (2 * C))) ⟨lt_min hδ₀ (by positivity), min_le_left _ _⟩
    have hle : min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / 2 :=
      calc min δ₀ ((a - m) / (2 * C)) * C ≤ (a - m) / (2 * C) * C := by
            gcongr
            exact min_le_right _ _
        _ = (a - m) / 2 := by field_simp
    linarith
  · have hε := h δ₀ ⟨hδ₀, le_rfl⟩
    nlinarith

/-- If a quadratic interpolation bound stays above its initial value {lean}`a`, its
endpoint value {lean}`b` is at least $`a + D`. -/
theorem add_le_of_le_affine_sub {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b D : K}
    (h : ∀ t ∈ Set.Ioo (0 : K) 1, a ≤ (1 - t) * a + t * b - t * (1 - t) * D) :
    a + D ≤ b := by
  apply le_of_forall_mem_Ioc_mul_le (C := D) (δ₀ := 1 / 2) (by positivity)
  intro t ht
  have hbound : a + (1 - t) * D ≤ b :=
    le_of_mul_le_mul_left (by linarith [h t ⟨ht.1, by linarith [ht.2]⟩]) ht.1
  linarith

/-- If $`a \le m + \varepsilon \cdot C` for every positive $`\varepsilon`, then $`a \le m`. No sign
assumption on {lean}`C` is needed. -/
theorem le_of_forall_pos_mul_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a m C : α} (h : ∀ ε : α, 0 < ε → a ≤ m + ε * C) : a ≤ m :=
  le_of_forall_mem_Ioc_mul_le one_pos fun ε hε ↦ h ε hε.1

/-- If $`0 < a` and $`a \cdot r^2 \cdot t \le C` for every $`r > 0`, then $`t \le 0`: for $`t > 0`
the left side is unbounded in $`r`. -/
theorem nonpos_of_forall_pos_mul_sq_mul_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a t C : α} (ha : 0 < a) (h : ∀ r : α, 0 < r → a * r ^ 2 * t ≤ C) :
    t ≤ 0 := by
  by_contra! ht
  have hat : 0 < a * t := mul_pos ha ht
  set r := max 1 ((|C| + 1) / (a * t))
  have hr1 : 1 ≤ r := le_max_left _ _
  have hr : |C| + 1 ≤ a * t * r := by
    rw [← div_le_iff₀' hat]
    exact le_max_right _ _
  nlinarith [h r (by linarith), le_abs_self C, mul_nonneg (mul_nonneg hat.le (by linarith : 0 ≤ r))
    (sub_nonneg.2 hr1)]

/-- For $`0 < b \le c`, the sum $`1 / b + 1 / c` is at most $`2 / b`. -/
theorem one_div_add_one_div_le_two_div {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {b c : α} (hb : 0 < b) (hbc : b ≤ c) :
    1 / b + 1 / c ≤ 2 / b := by
  have hcb : 1 / c ≤ 1 / b := one_div_le_one_div_of_le hb hbc
  rw [div_eq_mul_one_div (2 : α)]
  linarith

/-- If $`a \le R + b` and $`b^2 / (2\tau) - a^2 / (2\tau_0) \le D` with $`0 < \tau < \tau_0` and
$`R \ge 0`, then {lean}`a` is bounded by a constant depending only on {lean}`R`, {lean}`D`,
{lean}`τ` and {lean}`τ₀`. -/
theorem le_of_sq_div_sub_sq_div_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {τ τ₀ a b R D : α} (hτ : 0 < τ) (hττ₀ : τ < τ₀) (hR : 0 ≤ R) (hab : a ≤ R + b)
    (h : b ^ 2 / (2 * τ) - a ^ 2 / (2 * τ₀) ≤ D) :
    a ≤ R + 1 + (2 * τ₀ * R + 2 * τ * τ₀ * |D|) / (τ₀ - τ) := by
  have hτ₀ : 0 < τ₀ := hτ.trans hττ₀
  have hs : 0 < τ₀ - τ := sub_pos.2 hττ₀
  have hq : 0 ≤ (2 * τ₀ * R + 2 * τ * τ₀ * |D|) / (τ₀ - τ) := by positivity
  by_contra! ha
  have ha₁ : 1 ≤ a := by linarith
  have hb : (a - R) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  -- Clearing denominators, `τ₀ b² - τ a² ≤ 2ττ₀ |D|`.
  have h' : τ₀ * b ^ 2 - τ * a ^ 2 ≤ 2 * τ * τ₀ * |D| := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self D) (by positivity : (0 : α) ≤ τ * τ₀)]
  -- Hence `(τ₀ - τ) a² ≤ (2τ₀ R + 2ττ₀ |D|) a`, and dividing by `a ≥ 1` contradicts `ha`.
  have key : (τ₀ - τ) * a ≤ 2 * τ₀ * R + 2 * τ * τ₀ * |D| := by
    have : (τ₀ - τ) * a * a ≤ (2 * τ₀ * R + 2 * τ * τ₀ * |D|) * a := by
      nlinarith [mul_le_mul_of_nonneg_left hb hτ₀.le, mul_nonneg hτ₀.le (sq_nonneg R),
        mul_le_mul_of_nonneg_left ha₁ (by positivity : (0 : α) ≤ 2 * τ * τ₀ * |D|)]
    exact le_of_mul_le_mul_right this (by linarith)
  rw [← le_div_iff₀' hs] at key
  linarith

/-- For $`0 < d`, $`0 < a` and $`e < a`, scaling {lean}`d` by the fraction $`e / a < 1` gives
$`d \cdot e / a < d`. -/
theorem mul_div_lt_self {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {d e a : α} (hd : 0 < d) (ha : 0 < a) (hea : e < a) : d * e / a < d := by
  rw [mul_div_assoc]
  exact mul_lt_of_lt_one_right hd ((div_lt_one ha).2 hea)

/-- The rescaling identity $`q |q x - m| = q^2 |x - m / q|` for $`q > 0`. -/
theorem mul_abs_mul_sub_eq_sq_mul_abs_sub_div {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {q : α} (hq : 0 < q) (x m : α) :
    q * |q * x - m| = q ^ 2 * |x - m / q| := by
  have h : x - m / q = (q * x - m) / q := by field_simp
  rw [h, abs_div, abs_of_pos hq]
  field_simp

/-- A perturbation estimate for quotients: if $`(1 - \delta) b \le a \le b` with $`\delta \le 1 / 2`
and $`|x - y| \le e`, then $`|x / a - y / b| \le 2 (e + y \delta) / b`. -/
theorem abs_div_sub_div_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {x y a b e δ : α} (hb : 0 < b) (hy : 0 ≤ y) (hδ : δ ≤ 1 / 2)
    (hab : (1 - δ) * b ≤ a) (hab' : a ≤ b) (hxy : |x - y| ≤ e) :
    |x / a - y / b| ≤ 2 * (e + y * δ) / b := by
  have hδ0 : 0 ≤ δ := by nlinarith
  have ha : b ≤ 2 * a := by nlinarith
  have he : 0 ≤ e + y * δ := add_nonneg ((abs_nonneg _).trans hxy) (mul_nonneg hy hδ0)
  have h1 : |x * b - a * y| ≤ (e + y * δ) * b := by
    calc
      |x * b - a * y| = |(x - y) * b + y * (b - a)| := by ring_nf
      _ ≤ |(x - y) * b| + |y * (b - a)| := abs_add_le _ _
      _ = |x - y| * b + y * (b - a) := by
        rw [abs_mul, abs_of_pos hb, abs_of_nonneg (mul_nonneg hy (by linarith))]
      _ ≤ e * b + y * (δ * b) :=
        add_le_add (mul_le_mul_of_nonneg_right hxy hb.le)
          (mul_le_mul_of_nonneg_left (by linarith) hy)
      _ = (e + y * δ) * b := by ring
  rw [div_sub_div _ _ (by linarith : a ≠ 0) hb.ne', abs_div, abs_of_pos (by nlinarith : 0 < a * b),
    div_le_div_iff₀ (by nlinarith) hb]
  calc
    |x * b - a * y| * b ≤ (e + y * δ) * b * b := mul_le_mul_of_nonneg_right h1 hb.le
    _ ≤ (e + y * δ) * b * (2 * a) := mul_le_mul_of_nonneg_left ha (mul_nonneg he hb.le)
    _ = 2 * (e + y * δ) * (a * b) := by ring

/-- For $`0 < t` and $`0 < r \le \rho`, the profile $`2 t / (t^2 + \rho^2)` of scale {lean}`t` is at
most {lean}`2 * t / r` times the profile $`2 r / (r^2 + \rho^2)` of scale {lean}`r`. -/
theorem two_mul_div_add_sq_le_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {t r ρ : α} (ht : 0 < t) (hr : 0 < r) (hρ : r ≤ ρ) :
    2 * t / (t ^ 2 + ρ ^ 2) ≤ 2 * t / r * (2 * r / (r ^ 2 + ρ ^ 2)) := by
  rw [div_mul_div_comm, mul_comm r, ← mul_assoc, mul_div_mul_right _ _ hr.ne',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hρ hρ hr.le (hr.le.trans hρ)]

/-- For $`0 < y`, the factors {lean}`min 1 y` and {lean}`max 1 y⁻¹` are inverse to each other. -/
theorem min_one_mul_max_one_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {y : α} (hy : 0 < y) : min 1 y * max 1 y⁻¹ = 1 := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, max_eq_right ((one_le_inv₀ hy).2 h), mul_inv_cancel₀ hy.ne']
  · rw [min_eq_left h, max_eq_left (inv_le_one_of_one_le₀ h), one_mul]

/-- The sum of an element and its inverse is strictly increasing on {lean}`Set.Ici 1`. -/
theorem strictMonoOn_add_inv {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] :
    StrictMonoOn (fun x : α => x + x⁻¹) (Set.Ici 1) := by
  intro a ha b hb hab
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hp : 1 < a * b := by
    calc
      1 < b := lt_of_le_of_lt ha hab
      _ ≤ a * b := le_mul_of_one_le_left hb₀.le ha
  have hdiff : b + b⁻¹ - (a + a⁻¹) = (b - a) * (a * b - 1) / (a * b) := by
    field
  exact sub_pos.mp (hdiff ▸ div_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hp))
    (mul_pos ha₀ hb₀))

/-- If $`0 \le b` and $`a \le (1 + b)^{-1}`, then $`a \cdot b \le 1`. -/
theorem mul_le_one_of_le_inv_one_add {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (hb : 0 ≤ b) (ha : a ≤ (1 + b)⁻¹) :
    a * b ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right ha hb).trans ?_
  rw [inv_mul_eq_div, div_le_one (add_pos_of_pos_of_nonneg zero_lt_one hb)]
  exact le_add_of_nonneg_left zero_le_one

/-- The barrier $`\varepsilon \cdot (c \cdot (1 + n^2))` dominates an upper bound $`r \le M` once
the radius {lean}`n` exceeds $`M / \varepsilon`, for $`c \ge 1` and $`\varepsilon > 0`. -/
theorem sub_mul_mul_one_add_sq_neg_of_lt {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {c ε M r n : α} (hc : 1 ≤ c) (hε : 0 < ε)
    (hr : r ≤ M) (hn : M / ε < n) :
    r - ε * (c * (1 + n ^ 2)) < 0 := by
  have h2 : M < ε * n := by
    rw [← div_lt_iff₀' hε]
    linarith
  have h3 : n ≤ 1 + n ^ 2 := by
    nlinarith [sq_nonneg (n - 1)]
  have h4 : ε * (1 + n ^ 2) ≤ ε * (c * (1 + n ^ 2)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hc) hε.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hε.le]

/-- The normalized position $`(c - a) / (b - a)` of a point $`c \in [a, b]` lies in $`[0, 1]`. For a
degenerate interval $`a = b` it is $`0`. -/
theorem sub_div_sub_mem_Icc {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b c : α} (hc : c ∈ Set.Icc a b) : (c - a) / (b - a) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (sub_nonneg.2 hc.1) (sub_nonneg.2 (hc.1.trans hc.2)),
    div_le_one_of_le₀ (sub_le_sub_right hc.2 a) (sub_nonneg.2 (hc.1.trans hc.2))⟩

/-- If $`0 \le c` and {lean}`a` lies in $`[0, (k \cdot c)^{-1}]`, then $`k \cdot a` lies in
$`[0, c^{-1}]`. The factor {lean}`k` may have any sign: for $`k \cdot c \le 0` the first interval
contains no nonzero element. -/
theorem mul_mem_Icc_inv_of_mem_Icc_mul_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a c k : α} (hc : 0 ≤ c) (ha : a ∈ Set.Icc 0 (k * c)⁻¹) :
    k * a ∈ Set.Icc 0 c⁻¹ := by
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0` both intervals are `{0}`, since `0⁻¹ = 0`.
    obtain rfl : a = 0 := le_antisymm (by simpa using ha.2) ha.1
    simp
  have hk : 0 ≤ k := nonneg_of_mul_nonneg_left (inv_nonneg.1 (ha.1.trans ha.2)) hc
  refine ⟨mul_nonneg hk ha.1, ?_⟩
  exact mul_le_of_le_inv_mul₀ (inv_nonneg.2 hc.le) hk (by simpa only [mul_inv] using ha.2)

/-- For a finite family of nonnegative elements, {lean}`1 + ∑ i ∈ s, (x i)⁻¹` is positive. -/
theorem one_add_sum_inv_pos {α ι : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {s : Finset ι} {x : ι → α} (h : ∀ i ∈ s, 0 ≤ x i) : 0 < 1 + ∑ i ∈ s, (x i)⁻¹ :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i hi => inv_nonneg.2 (h i hi))

/-- For a finite family of nonnegative elements, each reciprocal {lean}`(x j)⁻¹` with $`j \in s` is
at most {lean}`1 + ∑ i ∈ s, (x i)⁻¹`. -/
theorem inv_le_one_add_sum_inv {α ι : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {s : Finset ι} {x : ι → α} (h : ∀ i ∈ s, 0 ≤ x i) {j : ι}
    (hj : j ∈ s) : (x j)⁻¹ ≤ 1 + ∑ i ∈ s, (x i)⁻¹ :=
  (Finset.single_le_sum (fun i hi => inv_nonneg.2 (h i hi)) hj).trans
    (le_add_of_nonneg_left zero_le_one)

/-- If $`0 < \varepsilon`, $`\varepsilon \cdot n^2 < M`, $`0 < D \le n^2` and
$`\varepsilon^2 \cdot \varepsilon^2 \cdot (M / D) \le g`, then $`\varepsilon^5 < g`: the gain
$`\varepsilon^2 \varepsilon^2 M / D` exceeds $`\varepsilon^5`. -/
theorem pow_five_lt_of_mul_div_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {ε M D n g : α} (hε : 0 < ε) (hD : 0 < D)
    (hDn : D ≤ n ^ 2) (hbad : ε * n ^ 2 < M) (hgain : ε ^ 2 * ε ^ 2 * (M / D) ≤ g) :
    ε ^ 5 < g := by
  have hn : 0 < n ^ 2 := hD.trans_le hDn
  have hM₀ : 0 ≤ M := hbad.le.trans' (by positivity)
  have hM : ε < M / D :=
    ((lt_div_iff₀ hn).2 hbad).trans_le (div_le_div_of_nonneg_left hM₀ hD hDn)
  have hε4 : 0 < ε ^ 2 * ε ^ 2 := by positivity
  nlinarith

/-- The error budget: for $`0 \le \varepsilon` and $`0 < K` dominating $`a + b`, the two error terms
{lean}`ε / (2 * K) * a` and {lean}`b * (ε / (2 * K))` sum to at most $`\varepsilon / 2`. -/
theorem div_mul_add_mul_div_le_half {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b K ε : α} (hε : 0 ≤ ε) (hK0 : 0 < K) (hK : a + b ≤ K) :
    ε / (2 * K) * a + b * (ε / (2 * K)) ≤ ε / 2 := by
  calc _ = ε / (2 * K) * (a + b) := by ring
    _ ≤ ε / (2 * K) * K :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε / 2 := by field_simp

/-- Beyond twice {lean}`a`, where $`b - a \ge b / 2`, the inverse $`(b - a)^{-1}` is at most
$`2 / b`. -/
theorem inv_sub_le_two_div {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (hb : 0 < b) (h : 2 * a < b) : (b - a)⁻¹ ≤ 2 / b := by
  rw [inv_le_iff_one_le_mul₀ (by linarith), div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

/-- Beyond twice $`a \ge 0`, where $`b - a \ge b / 2`, the quotient $`a / ((b - a) b)` is at most
$`2 a / b^2`. -/
theorem div_sub_mul_le_two_mul_div_sq {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (ha : 0 ≤ a) (h : 2 * a < b) :
    a / ((b - a) * b) ≤ 2 * a / b ^ 2 := by
  have hb : 0 < b := by linarith
  rw [div_le_div_iff₀ (mul_pos (by linarith) hb) (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb.le) (sub_nonneg.mpr h.le)]

/-- The inequality behind the volume bound for a convex set containing a ball and a point: if
$`L / (2 r) < m + 1` then $`L \cdot r^{n - 1} \le 2^{n + 1} \cdot ((m + 1) \cdot (r / 2)^n)`. -/
theorem mul_pow_le_two_pow_mul_succ_mul_pow {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {L r : α} {m n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hm : L / (2 * r) < m + 1) :
    L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
  have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : (2 : α) ^ (n + 1) * (r / 2) ^ n = 2 * r ^ n := by
    rw [div_pow, pow_succ]
    field_simp
  rw [div_lt_iff₀ (by positivity)] at hm
  calc L * r ^ (n - 1) ≤ (m + 1) * (2 * r) * r ^ (n - 1) := by gcongr
    _ = 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
      rw [mul_left_comm (2 ^ (n + 1) : α), h2, hrn]
      ring

/-- If $`U \le 2 Z + 2 M^2 Y` and $`c / 2 \cdot Y \le a(Z) + b(W)`, where $`a, b \ge 0`, $`c > 0`
and $`Z, W \ge 0`, then $`U + Y \le (2 + (2 M^2 + 1) (2 / c) (a + b)) (Z + W)`. -/
theorem add_le_mul_add_mul_of_le_of_le {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {U Y Z W M a b c : α} (hc : 0 < c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hZ : 0 ≤ Z) (hW : 0 ≤ W)
    (hX : U ≤ 2 * Z + 2 * M ^ 2 * Y) (hY : c / 2 * Y ≤ a * Z + b * W) :
    U + Y ≤ (2 + (2 * M ^ 2 + 1) * (2 / c) * (a + b)) * Z +
      (2 + (2 * M ^ 2 + 1) * (2 / c) * (a + b)) * W := by
  have hY' : Y ≤ 2 / c * (a * Z + b * W) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith
  have hk : 0 ≤ (2 * M ^ 2 + 1) * (2 / c) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hY' (by positivity : (0 : α) ≤ 2 * M ^ 2 + 1),
    mul_nonneg (mul_nonneg hk hb) hZ, mul_nonneg (mul_nonneg hk ha) hW,
    mul_nonneg (mul_nonneg hk ha) hZ, mul_nonneg (mul_nonneg hk hb) hW]

/-- Absorbing the term $`X \cdot J` with $`X \le 1 / 2` into the left side: $`J \le Y + X \cdot J`
gives $`J \le 2 \cdot Y` for $`0 \le J`. -/
theorem le_two_mul_of_le_add_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {J X Y : α} (hJ : 0 ≤ J) (hX : X ≤ 1 / 2) (h : J ≤ Y + X * J) : J ≤ 2 * Y := by
  nlinarith [mul_le_mul_of_nonneg_right hX hJ]

/-- Absorbing the term $`c \cdot x` with $`c < 1` into the left side: $`x \le R + c \cdot x` gives
$`x \le R / (1 - c)`. -/
theorem le_div_of_le_add_mul {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {x R c : α} (hc : c < 1) (h : x ≤ R + c * x) : x ≤ R / (1 - c) := by
  rw [le_div_iff₀ (sub_pos.2 hc)]
  linarith

/-- *Absorption of a supremum.* If $`\Phi \ge 0` is bounded above and every value of {lean}`Φ` is at
most {lean}`X` plus $`c \le 1 / 2` times another value, then the supremum of {lean}`Φ` is at most
{lean}`2 * X`. -/
theorem ciSup_le_two_mul_of_le_add_mul {α : Type*} [Field α] [ConditionallyCompleteLinearOrder α]
    [IsStrictOrderedRing α] {I : Sort*} [Nonempty I] {Φ : I → α} {X c : α}
    (hΦ : BddAbove (Set.range Φ)) (hΦ₀ : ∀ i, 0 ≤ Φ i) (hc : c ≤ 1 / 2) (f : I → I)
    (h : ∀ i, Φ i ≤ X + c * Φ (f i)) : ⨆ i, Φ i ≤ 2 * X := by
  have : ⨆ i, Φ i ≤ X + 1 / 2 * ⨆ i, Φ i := ciSup_le fun i ↦ (h i).trans <| by
    nlinarith [le_ciSup hΦ (f i), mul_nonneg (sub_nonneg.2 hc) (hΦ₀ (f i))]
  exact le_two_mul_of_le_add_mul
    ((hΦ₀ (Classical.arbitrary I)).trans (le_ciSup hΦ _)) le_rfl this

/-- The bookkeeping bound $`C (M + N P + N) \le C (1 + P) (M + N)` for nonnegative {lean}`C`,
{lean}`M` and {lean}`P`. -/
theorem mul_add_mul_add_le_mul_one_add_mul_add {R : Type*} [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {C M N P : R} (hC : 0 ≤ C) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    C * (M + N * P + N) ≤ C * (1 + P) * (M + N) := by
  have h : M + N * P + N ≤ (1 + P) * (M + N) := by
    calc M + N * P + N ≤ M + N * P + N + P * M := le_add_of_nonneg_right (mul_nonneg hP hM)
      _ = (1 + P) * (M + N) := by ring
  calc C * (M + N * P + N) ≤ C * ((1 + P) * (M + N)) := mul_le_mul_of_nonneg_left h hC
    _ = C * (1 + P) * (M + N) := by ring

/-- The absorption step of an a priori estimate: if $`K_0 + N = K + \gamma N + 2 \beta e H`, with
$`H \le C (K_0 + N)` and $`2 C \beta e H \le H / 2`, then
$`C (K_0 + N) \le 2 C (1 + \gamma) (K + N)`, for nonnegative {lean}`C`, {lean}`K`, {lean}`N` and
{lean}`γ`. -/
theorem mul_add_le_two_mul_one_add_mul_add {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] {C K N γ β e H K₀ : R} (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hN : 0 ≤ N) (hγ : 0 ≤ γ) (hK₀ : K₀ + N = K + γ * N + 2 * β * e * H)
    (hHle : H ≤ C * (K₀ + N)) (habs : 2 * C * β * e * H ≤ 1 / 2 * H) :
    C * (K₀ + N) ≤ 2 * C * (1 + γ) * (K + N) := by
  have hKγ : 0 ≤ C * (K + γ * N) := by positivity
  rw [hK₀] at hHle ⊢
  have hγN : K + γ * N ≤ (1 + γ) * (K + N) := by nlinarith
  have hsplit : C * (K + γ * N + 2 * β * e * H) = C * (K + γ * N) + 2 * C * β * e * H := by
    ring
  rw [hsplit] at hHle ⊢
  have hCγ : C * (K + γ * N) ≤ C * ((1 + γ) * (K + N)) :=
    mul_le_mul_of_nonneg_left hγN hC
  linarith

/-- A nonnegative quantity bounded by $`A / t^k` with $`t > 0` forces $`0 \le A`. -/
theorem nonneg_of_le_div_pow {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {a A t : α} {k : ℕ} (ht : 0 < t) (h : a ≤ A / t ^ k) (ha : 0 ≤ a) : 0 ≤ A := by
  simpa using (le_div_iff₀ (pow_pos ht k)).1 (ha.trans h)

/-- The interval $`(-1 / s, 1 / s)` is nonempty only for a positive scale {lean}`s`: it is empty for
$`s = 0` by the convention $`1 / 0 = 0`, and for $`s < 0` its endpoints are reversed. -/
theorem pos_of_mem_Ioo_neg_one_div {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {s t : K} (ht : t ∈ Set.Ioo (-1 / s) (1 / s)) : 0 < s :=
  one_div_pos.1 (neg_lt_self_iff.1 (by simpa only [neg_div] using ht.1.trans ht.2))

/-- Given positive {lean}`cutoff`, threshold {lean}`L₀`, {lean}`weight`, and {lean}`M`, there is
$`c > 0` with $`c \le \mathrm{cutoff} \cdot L_0` such that whenever $`0 < \delta`, $`L_0 \le L`, and
$`\delta \le c / L`, we have both $`\delta \le \mathrm{cutoff}` and
$`M \cdot L < \mathrm{weight} \cdot \delta^{-1}`. -/
theorem exists_pos_le_mul_and_mul_lt_mul_inv {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {cutoff L₀ weight M : α}
    (hcutoff : 0 < cutoff) (hL₀ : 0 < L₀) (hweight : 0 < weight) (hM : 0 < M) :
    ∃ c : α, 0 < c ∧ c ≤ cutoff * L₀ ∧
      ∀ {δ L : α}, 0 < δ → L₀ ≤ L → δ ≤ c / L →
        δ ≤ cutoff ∧ M * L < weight * δ⁻¹ := by
  refine ⟨min (cutoff * L₀) (weight / (2 * M)), by positivity, min_le_left _ _,
    fun {δ L} hδ hL hδc ↦ ?_⟩
  have hLpos : 0 < L := hL₀.trans_le hL
  refine ⟨hδc.trans (div_le_of_le_mul₀ hLpos.le hcutoff.le
    ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hL hcutoff.le))), ?_⟩
  rw [lt_mul_inv_iff₀ hδ]
  calc M * L * δ ≤ M * L * (weight / (2 * M) / L) := by
        gcongr
        exact hδc.trans (div_le_div_of_nonneg_right (min_le_right _ _) hLpos.le)
    _ = weight / 2 := by field_simp
    _ < weight := half_lt_self hweight

/-- For $`0 \le t`, the bounded-metric gauge $`t / (1 + t)` is nonnegative. -/
theorem div_one_add_nonneg {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : 0 ≤ t / (1 + t) :=
  div_nonneg ht (add_nonneg zero_le_one ht)

/-- For $`0 \le t`, the bounded-metric gauge $`t / (1 + t)` is strictly less than $`1`. -/
theorem div_one_add_lt_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) < 1 := by
  rw [div_lt_one (add_pos_of_pos_of_nonneg zero_lt_one ht)]
  exact lt_add_of_pos_left t zero_lt_one

/-- For $`0 \le t`, the bounded-metric gauge $`t / (1 + t)` is at most $`1`. -/
theorem div_one_add_le_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) ≤ 1 :=
  (div_one_add_lt_one ht).le

/-- The bounded-metric gauge $`t \mapsto t / (1 + t)` is monotone on $`[0, \infty)`. -/
theorem div_one_add_mono {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (ha : 0 ≤ a) (hab : a ≤ b) : a / (1 + a) ≤ b / (1 + b) := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ha)
    (add_pos_of_pos_of_nonneg zero_lt_one (ha.trans hab))]
  rw [mul_add, mul_one, mul_add, mul_one, mul_comm b a]
  gcongr

/-- The bounded-metric gauge $`t \mapsto t / (1 + t)` is subadditive on $`[0, \infty)`. -/
theorem div_one_add_add_le {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / (1 + (a + b)) ≤ a / (1 + a) + b / (1 + b) := by
  have h1a : 0 < 1 + a := add_pos_of_pos_of_nonneg zero_lt_one ha
  have h1b : 0 < 1 + b := add_pos_of_pos_of_nonneg zero_lt_one hb
  calc (a + b) / (1 + (a + b))
      = a / (1 + (a + b)) + b / (1 + (a + b)) := add_div a b _
    _ ≤ a / (1 + a) + b / (1 + b) :=
        add_le_add
          (div_le_div_of_nonneg_left ha h1a (by rw [← add_assoc]; exact le_add_of_nonneg_right hb))
          (div_le_div_of_nonneg_left hb h1b (by rw [add_left_comm]; exact le_add_of_nonneg_left ha))

/-- For $`1 \le c` and $`0 \le t`, scaling the argument of the bounded-metric gauge by {lean}`c`
satisfies $`c \cdot t / (1 + c \cdot t) \le c \cdot (t / (1 + t))`. -/
theorem mul_div_one_add_mul_le {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {c t : α} (hc : 1 ≤ c) (ht : 0 ≤ t) :
    c * t / (1 + c * t) ≤ c * (t / (1 + t)) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg (zero_le_one.trans hc) ht)
    (add_pos_of_pos_of_nonneg zero_lt_one ht)
    (add_le_add le_rfl (le_mul_of_one_le_left ht hc))

/-- For $`0 \le t`, $`t / (1 + t) = 0` if and only if $`t = 0`. -/
theorem div_one_add_eq_zero_iff {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) = 0 ↔ t = 0 :=
  div_eq_zero_iff.trans (or_iff_left (add_pos_of_pos_of_nonneg zero_lt_one ht).ne')

/-- On $`[0, \infty)`, the bounded-metric gauge $`t \mapsto t / (1 + t)` is strictly monotone and
reflects the strict order. -/
theorem div_one_add_lt_div_one_add_iff {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a / (1 + a) < b / (1 + b) ↔ a < b := by
  rw [div_lt_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one ha)
    (add_pos_of_pos_of_nonneg zero_lt_one hb)]
  rw [mul_add, mul_one, mul_add, mul_one, mul_comm b a, add_lt_add_iff_right]

/-- For $`0 \le t`, the bounded-metric gauge $`t / (1 + t)` is at most {lean}`min 1 t`. -/
theorem div_one_add_le_min_one {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {t : α} (ht : 0 ≤ t) : t / (1 + t) ≤ min 1 t :=
  le_min (div_one_add_le_one ht) (div_le_self ht (le_add_of_nonneg_right ht))

/-- For $`0 \le t`, {lean}`min 1 t / 2` is at most the bounded-metric gauge $`t / (1 + t)`. -/
theorem min_one_div_two_le_div_one_add {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {t : α} (ht : 0 ≤ t) : min 1 t / 2 ≤ t / (1 + t) := by
  rw [div_le_div_iff₀ two_pos (add_pos_of_pos_of_nonneg zero_lt_one ht)]
  rcases le_total t 1 with h | h
  · rw [min_eq_right h, ← one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl h) ht
  · rw [min_eq_left h, one_mul, mul_two]
    exact add_le_add h le_rfl

/-- An element of $`(0, 1)` is never an integer. -/
theorem ne_intCast_of_mem_Ioo_zero_one {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (0 : R) 1)
    (m : ℤ) : δ ≠ m := fun hm ↦ by
  have h1 : 0 < m := Int.cast_pos.mp (hm ▸ hδ.1)
  have h2 : m < (1 : ℤ) := Int.cast_lt (R := R).mp (by rw [Int.cast_one, ← hm]; exact hδ.2)
  omega

/-- The negation of an element of $`(0, 1)` is never an integer. -/
theorem neg_ne_intCast_of_mem_Ioo_zero_one {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (0 : R) 1)
    (m : ℤ) : -δ ≠ m := fun hm ↦
  ne_intCast_of_mem_Ioo_zero_one hδ (-m) (by rw [Int.cast_neg, ← hm, neg_neg])

/-- An element of $`(-1, 0)` is never an integer. -/
theorem ne_intCast_of_mem_Ioo_neg_one_zero {R : Type*} [AddCommGroupWithOne R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {δ : R} (hδ : δ ∈ Set.Ioo (-1) 0)
    (m : ℤ) : δ ≠ m := by
  simpa only [neg_neg] using neg_ne_intCast_of_mem_Ioo_zero_one (δ := -δ)
    ⟨neg_pos.mpr hδ.2, by simpa only [neg_neg] using neg_lt_neg_iff.mpr hδ.1⟩ m

/-- For $`0 < p`, an element strictly between the consecutive multiples {lean}`p * m` and
$`p(m + 1)` of {lean}`p` is not an integer multiple of {lean}`p`. -/
theorem ne_mul_intCast_of_mem_Ioo {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {p c : R} (hp : 0 < p) {m : ℤ} (hc : c ∈ Set.Ioo (p * m) (p * (m + 1))) (k : ℤ) :
    c ≠ p * k := by
  rintro rfl
  have h₁ : (m : R) < k := lt_of_mul_lt_mul_left hc.1 hp.le
  have h₂ : (k : R) < m + 1 := lt_of_mul_lt_mul_left hc.2 hp.le
  norm_cast at h₁ h₂
  omega

/-- For any element {lean}`r` of a linearly ordered field, there exists $`\delta \in (0, 1)` such
that $`r - \delta` is not an integer. -/
theorem exists_mem_Ioo_zero_one_sub_ne_intCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (r : K) :
    ∃ δ ∈ Set.Ioo (0 : K) 1, ∀ m : ℤ, r - δ ≠ m := by
  by_cases h : ∃ m : ℤ, r = (m : K) + 1 / 2
  · obtain ⟨m₀, hm₀⟩ := h
    have h14 : (1 / 4 : K) < 1 := by linarith [zero_lt_one' K]
    refine ⟨1 / 4, ⟨by positivity, h14⟩, fun m hm ↦ ?_⟩
    exact ne_intCast_of_mem_Ioo_zero_one ⟨by positivity, h14⟩ (m - m₀) (by push_cast; linarith)
  · have h12 : (1 / 2 : K) < 1 := by linarith [zero_lt_one' K]
    exact ⟨1 / 2, ⟨by positivity, h12⟩, fun m hm ↦ h ⟨m, by linarith⟩⟩

/-- For $`0 < t` with $`m \le t \le M`, $`t + m \cdot M / t \le m + M`: this is
$`(t - m) \cdot (t - M) \le 0` divided by {lean}`t`. -/
theorem add_mul_div_le_add {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {t m M : K} (ht : 0 < t) (hmt : m ≤ t) (htM : t ≤ M) : t + m * M / t ≤ m + M := by
  have key : m + M - (t + m * M / t) = (M - t) * (t - m) / t := by field_simp; ring
  rw [← sub_nonneg, key]
  exact div_nonneg (mul_nonneg (sub_nonneg.2 htM) (sub_nonneg.2 hmt)) ht.le

/-- If $`0 < k` and $`0 \le a + k \cdot b \le c`, then $`a \cdot b \le c^2 / (4 \cdot k)`: the
inequality of arithmetic and geometric means for {lean}`a` and $`k \cdot b`. -/
theorem mul_le_sq_div_of_add_mul_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a b c k : K} (hk : 0 < k) (h₀ : 0 ≤ a + k * b)
    (h : a + k * b ≤ c) : a * b ≤ c ^ 2 / (4 * k) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (a - k * b), mul_self_le_mul_self h₀ h]

/-- The last step of an energy estimate: from $`C x^2 \le F x` with $`0 < C` and $`0 \le x`,
$`0 \le F`, the bound $`x \le F / C`. -/
theorem le_div_of_mul_sq_le_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x C F : K} (hC : 0 < C) (hF : 0 ≤ F) (hx : 0 ≤ x) (h : C * x ^ 2 ≤ F * x) : x ≤ F / C := by
  rcases hx.eq_or_lt with rfl | hpos
  · positivity
  · rw [le_div_iff₀ hC]
    nlinarith

/-- The arithmetic of a Lipschitz estimate: if $`c > 0`, $`Q, D, N \ge 0`, $`c G^2 \le D N` and
$`N^2 \le Q G^2`, then $`N \le Q D / c`. -/
theorem le_div_of_mul_sq_le {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c G D N Q : K} (hc : 0 < c) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hmono : c * G ^ 2 ≤ D * N) (hnorm : N ^ 2 ≤ Q * G ^ 2) : N ≤ Q * D / c :=
  -- `c N² ≤ c Q G² ≤ Q D N`.
  le_div_of_mul_sq_le_mul hc (mul_nonneg hQ hD) hN <| by
    nlinarith [mul_le_mul_of_nonneg_left hnorm hc.le, mul_le_mul_of_nonneg_left hmono hQ]

/-- The truncation $`w / (1 + \varepsilon w)` of $`w \ge 0`, $`\varepsilon \ge 0`, is nonnegative.
-/
theorem div_one_add_mul_nonneg {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {w ε : α} (hw : 0 ≤ w) (hε : 0 ≤ ε) : 0 ≤ w / (1 + ε * w) :=
  div_nonneg hw (add_nonneg zero_le_one (mul_nonneg hε hw))

/-- The truncation $`w / (1 + \varepsilon w)` of $`w \ge 0`, $`\varepsilon \ge 0`, is at most
{lean}`w`. -/
theorem div_one_add_mul_le_self {α : Type*} [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {w ε : α} (hw : 0 ≤ w) (hε : 0 ≤ ε) : w / (1 + ε * w) ≤ w :=
  div_le_self hw (le_add_of_nonneg_right (mul_nonneg hε hw))

/-- The truncation $`w / (1 + \varepsilon w)` of $`w \ge 0`, $`\varepsilon > 0`, is at most
$`1 / \varepsilon`. -/
theorem div_one_add_mul_le_one_div {α : Type*} [Semifield α] [LinearOrder α]
    [IsStrictOrderedRing α] {w ε : α} (hw : 0 ≤ w) (hε : 0 < ε) : w / (1 + ε * w) ≤ 1 / ε := by
  rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hε.le hw)) hε, one_mul,
    mul_comm]
  exact le_add_of_nonneg_left zero_le_one

/-- A quotient with positive denominator {lean}`q` is bounded by {lean}`c` in absolute value as soon
as its numerator is bounded by $`c \cdot q`. -/
theorem abs_div_le_of_abs_le {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {p q c : α} (hq : 0 < q) (h : |p| ≤ c * q) : |p / q| ≤ c := by
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact h

/-- For $`0 < \varepsilon` and a natural number {lean}`n` there is a radius $`0 < r \le \varepsilon`
with $`n r^2 < \varepsilon^2`, namely $`r = \varepsilon / (n + 1)`. -/
theorem exists_pos_le_mul_sq_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {ε : α} (hε : 0 < ε) (n : ℕ) : ∃ r > 0, r ≤ ε ∧ (n : α) * r ^ 2 < ε ^ 2 :=
  ⟨ε / (n + 1), by positivity, div_le_self hε.le (le_add_of_nonneg_left (Nat.cast_nonneg n)),
    mul_sq_lt_sq_of_mul_add_one_le (Nat.cast_nonneg n) (by positivity) hε
      (div_mul_cancel₀ ε (by positivity)).le⟩

/-- A step $`0 < \delta \le 1` with $`s + \delta < r`, for $`s < r`. -/
theorem exists_pos_le_one_add_lt {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    {s r : α} (hs : s < r) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ s + δ < r :=
  ⟨min 1 ((r - s) / 2), lt_min one_pos (by linarith), min_le_left _ _,
    by linarith [min_le_right 1 ((r - s) / 2)]⟩

/-- If $`P \cdot q` is a positive natural number in an ordered field, then {lean}`q` is at least
$`1 / P`. Positivity of {lean}`P` is derived from the hypotheses. -/
theorem one_div_le_of_pos_of_mul_eq_natCast {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (P t : ℕ) (q : K) (ht : 0 < t)
    (h : (P : K) * q = t) : (1 : K) / P ≤ q := by
  have hP : (0 : K) < P := Nat.cast_pos.2 <|
    Nat.pos_of_ne_zero <| by
      exact_mod_cast left_ne_zero_of_mul (h ▸ Nat.cast_ne_zero.2 ht.ne' : (P : K) * q ≠ 0)
  rw [one_div, inv_le_iff_one_le_mul₀' hP, h]
  exact Nat.one_le_cast.2 ht

end TauCeti

/-- If {lean}`w` is bounded above on {lean}`K` and every positive $`\varepsilon` admits a point
$`z \in K` with $`f z \le m` and $`f(x) + \varepsilon \cdot w(x) \le f(z) + \varepsilon \cdot w(z)`,
then {lean}`f x ≤ m`. No sign condition on the barrier or its upper bound is needed. -/
theorem BddAbove.le_of_forall_pos_exists_add_mul_le {X α : Type*}
    [Field α] [LinearOrder α] [IsStrictOrderedRing α] {K : Set X} {w : X → α}
    (hw : BddAbove (w '' K)) {f : X → α} {m : α} {x : X}
    (H : ∀ ε : α, 0 < ε → ∃ z ∈ K, f x + ε * w x ≤ f z + ε * w z ∧ f z ≤ m) :
    f x ≤ m := by
  obtain ⟨C, hC⟩ := hw
  refine TauCeti.le_of_forall_pos_mul_le (C := C - w x) fun ε hε => ?_
  obtain ⟨z, hzK, hxz, hfz⟩ := H ε hε
  have hwzC := mul_le_mul_of_nonneg_left (hC (Set.mem_image_of_mem w hzK)) hε.le
  nlinarith
