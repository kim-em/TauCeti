/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# Division estimates in $`\mathbb{R}\ge0\infty`

For $`a \le b` in $`\mathbb{R}\ge0\infty` the difference $`1 - a / b` lies in $`[0, 1]`, and it is
read in $`\mathbb{R}` as $`1 - \operatorname{toReal}(a) / \operatorname{toReal}(b)`; when $`a < b`
it is positive. With $`a = n` the dimension and $`b = p` an integrability exponent, this is the
Hölder exponent $`1 - n / p` of Morrey's embedding, which is $`1` for $`p = \infty`.

The file also records exhaustion of an extended nonnegative function by its positive level sets,
and the absorption step of elliptic estimates: a finite quantity bounded by $`b` plus half of itself
is at most $`2 b`. Finally, an upper bound $`x \le y` may be checked against the finite values above
$`y`, dually to Mathlib's {name}`ENNReal.le_of_forall_nnreal_lt`.

## Main declarations

* {forward}`ENNReal.toReal_one_sub_div`:
  $`\operatorname{toReal}(1 - a / b) = 1 - \operatorname{toReal}(a) / \operatorname{toReal}(b)` for
  $`a \le b`.
* {forward}`ENNReal.toReal_one_sub_descFactorial_div_pow`:
  $`\operatorname{toReal}(1 - \operatorname{descFactorial}(n, m) / n^m) = 1 - (\operatorname{descFactorial}(n, m) : \mathbb{R}) / n^m`
  for any $`n m : \mathbb{N}`.
* {forward}`ENNReal.one_sub_one_div_toReal_nonneg`: for $`1 \le p`, the Hölder exponent
  $`1 - 1 / \operatorname{toReal}(p)` is nonnegative.
* {forward}`ENNReal.one_le_toReal_sub_one`: a finite exponent $`2 \le r` has
  $`1 \le \operatorname{toReal}(r) - 1`.
* {forward}`ENNReal.one_le_coe_of_two_le`: an exponent $`2 \le q` in $`\mathbb{R}\ge0` satisfies
  $`1 \le q` in $`\mathbb{R}\ge0\infty`.
* {forward}`ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`: for $`0 < p \le q`, the exponent
  $`1 / \operatorname{toReal}(p) - 1 / \operatorname{toReal}(q)` is nonnegative.
* {forward}`ENNReal.one_div_toReal_inj`: on nonzero exponents,
  {lean}`fun s : ENNReal => 1 / s.toReal` is injective.
* {forward}`ENNReal.two_le_of_toReal_inv_le`: an exponent $`r \ne 0` with $`1 / r \le 1 / 2`
  satisfies $`2 \le r`; conversely {forward}`ENNReal.toReal_inv_le_of_two_le`: an exponent
  $`2 \le r` has $`1 / r \le 1 / 2`. Together, {forward}`ENNReal.image_toReal_inv_Ici_two`: the
  reciprocals of the exponents $`2 \le r` fill $`[0, 1/2]`.
* {forward}`ENNReal.toReal_inv_eq_zero_iff`, {forward}`ENNReal.toReal_inv_eq_inv_natCast_iff`,
  {forward}`ENNReal.toReal_inv_le_inv_natCast_iff`: for $`r \ne 0`, $`1 / r = 0` exactly when
  $`r = \infty`, and for $`n \ne 0`, $`1 / r = 1 / n` exactly when $`r = n` and $`1 / r \le 1 / n`
  exactly when $`n \le r`.
* {forward}`ENNReal.one_sub_one_div_toReal_nonneg`, {forward}`ENNReal.toReal_inv_lt_one`: for
  $`1 \le p` (resp. $`1 < p`), the Hölder exponent $`1 - 1 / \operatorname{toReal}(p)` is
  nonnegative (resp. $`\operatorname{toReal}(p)^{-1} < 1`).
* {forward}`ENNReal.toReal_inv_lt_toReal_inv`: for $`0 < a < b`, the reciprocal exponents satisfy
  $`\operatorname{toReal}(b)^{-1} < \operatorname{toReal}(a)^{-1}`.
* {forward}`ENNReal.one_div_toReal_sub_one_div_toReal_nonneg`,
  {forward}`ENNReal.toReal_inv_sub_toReal_inv_le_one`,
  {forward}`ENNReal.toReal_inv_sub_toReal_inv_lt_one`: bounds in $`[0, 1]` and $`[0, 1)` on the
  reciprocal exponent gap $`\operatorname{toReal}(p)^{-1} - \operatorname{toReal}(q)^{-1}`.
* {forward}`ENNReal.inv_lt_inv_add_inv_of_le`: $`b^{-1} < c^{-1} + a^{-1}` for $`0 < a \le b` and
  finite $`c`.
* {forward}`ENNReal.natCast_div_toReal_mem_Icc`: for $`n \le p`, the exponent
  $`n / \operatorname{toReal}(p)`, such as $`d / p` for the dimension $`d`, lies in $`[0, 1]`.
* {forward}`ENNReal.natCast_lt_natCast_mul_iff`:
  $`(n : \mathbb{R}\ge0\infty) < k \cdot p \iff (n : \mathbb{R}) \cdot \operatorname{toReal}(p)^{-1} < k`
  for $`p \ne 0`.
* {forward}`ENNReal.toNNReal_one_sub_div_pos`: $`0 < \operatorname{toNNReal}(1 - a / b)` for
  $`a < b`.
* {forward}`ENNReal.coe_toNNReal_one_sub_div`, {forward}`ENNReal.one_sub_toReal_div_toReal_pos`: for
  $`a \le b`,
  $`(\operatorname{toNNReal}(1 - a / b) : \mathbb{R}) = 1 - \operatorname{toReal}(a) / \operatorname{toReal}(b)`,
  which is positive when $`a < b`.
* {forward}`ENNReal.inv_le_inv_mul_add_and_inv_mul_le_inv`: for $`n \le (j + 1) p`, the exponent
  $`q = (j + 1) p` satisfies $`1/p \le 1/q + j/n` and $`1/q \le 1/p`.
* {forward}`ENNReal.exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one`: for $`r > 1` and $`n > 0`
  with $`n (2 - r) < 2 r`, a finite exponent $`t \ge 2` with $`1/2 - 1/t < 1/n` and
  $`1/r + 1/t \le 1`.
* {forward}`ENNReal.exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff`: for $`0 < q < 2`, an
  exponent $`s` with $`q^{-1} < s^{-1} + 2^{-1}` and $`p^{-1} + s^{-1} \le q^{-1}` exists exactly
  when $`2 < p`.
* {forward}`ENNReal.exists_le_lt_lt_add`: for $`a \le 1`, $`\nu < 1`, $`b \ne 0` and $`a < b + \nu`,
  some $`t` with $`a \le t \le 1` and $`\nu < t < b + \nu`.
* {forward}`ENNReal.le_mul_two_of_le_add_div_two`: the absorption step
  $`a \le b + a / 2 \to a \le 2 b` for finite $`a`, as used in elliptic estimates.
* {forward}`ENNReal.ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul`: the cancellation
  $`\operatorname{ofReal}(d^n / n) / m \cdot \operatorname{ofReal}(n a) = \operatorname{ofReal}(a d^n / \operatorname{toReal}(m))`
  for $`m` finite and nonzero.
* {forward}`ENNReal.inv_four_add_inv_four`: the Hölder exponent identity $`1/4 + 1/4 = 1/2`.
* {forward}`ENNReal.inv_four_div_natCast`, {forward}`ENNReal.inv_eight_div_natCast`: the reciprocals
  of the exponents $`4 / d` and $`8 / d` are $`d / 4` and $`(d / 4) / 2`.
* {forward}`ENNReal.inv_two_add_four_div_natCast`: the reciprocal of the exponent $`2 + 4 / d` is
  $`(d / (d + 2)) / 2`.
* {forward}`ENNReal.two_add_four_div_natCast_eq`: the exponent $`2 + 4 / n` equals $`m` when
  $`2 n + 4 = m n`.
* {forward}`ENNReal.one_lt_one_add_two_div_natCast`,
  {forward}`ENNReal.one_add_two_div_natCast_ne_top`: the exponent $`1 + 2 / d` lies in
  $`(1, \infty)` for $`d \ne 0`.
* {forward}`TauCeti.fact_one_le_four_ennreal`, {forward}`TauCeti.fact_one_le_six_ennreal`:
  $`1 \le 4` and $`1 \le 6`, recorded as {name}`Fact`s for use with
  {name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces.
* {forward}`TauCeti.fact_one_le_two_add_four_div_natCast`,
  {forward}`TauCeti.fact_one_le_one_add_two_div_natCast`: $`1 \le 2 + 4 / d` and $`1 \le 1 + 2 / d`,
  recorded as {name}`Fact`s for use with
  {name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces.
* {forward}`ENNReal.inv_mul_inv_mul_cancel`: the Hölder exponent $`(c \cdot (p \cdot c)^{-1})^{-1}`
  of $`c` factors in $`L^{p \cdot c}` is $`p`, for $`c` finite and nonzero.
* {forward}`ENNReal.le_of_forall_nnreal_gt`: $`x \le y` follows from $`x \le r` for every finite
  $`r > y`, the dual of Mathlib's {name}`ENNReal.le_of_forall_nnreal_lt`.
* {forward}`ENNReal.exists_pow_lt_le_pow_succ`: a finite $`t > 1` lies between consecutive natural
  powers of $`N > 1`, the natural-exponent form of Mathlib's {name}`ENNReal.exists_mem_Ioc_zpow`.
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- A positive finite denominator cancels from the ratio of two quotients. -/
theorem div_div_div_cancel_right {u v t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    u / t / (v / t) = u / v := by
  simpa only [div_eq_mul_inv] using
    ENNReal.mul_div_mul_right u v (ENNReal.inv_ne_zero.mpr ht') (ENNReal.inv_ne_top.mpr ht)

/-- Restricting a nonnegative function to the levels above $`1 / (n + 1)` is monotone in $`n`. -/
theorem monotone_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    Monotone (fun n : ℕ => {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f) := by
  intro m n hmn
  exact Set.indicator_le_indicator_of_subset
    (fun x hx => (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hx)
    (fun _ => bot_le)

/-- The restrictions to the levels above $`1 / (n + 1)` exhaust any nonnegative function. -/
theorem iSup_indicator_inv_natCast_add_one_le {X : Type*} (f : X → ℝ≥0∞) :
    (fun x => ⨆ n : ℕ, {x | (n + 1 : ℝ≥0∞)⁻¹ ≤ f x}.indicator f x) = f := by
  classical
  funext x
  apply le_antisymm
  · exact iSup_le fun n => Set.indicator_le_self _ f x
  · by_cases hx : f x = 0
    · simp [hx]
    obtain ⟨n, hn⟩ := exists_inv_nat_lt hx
    have hxn : (n + 1 : ℝ≥0∞)⁻¹ ≤ f x :=
      (ENNReal.inv_le_inv.mpr (le_add_of_nonneg_right zero_le)).trans hn.le
    exact le_iSup_of_le n (by simp [hxn])

/-- For $`a \le b`, the difference $`1 - a / b` is read in $`\mathbb{R}` as
{lean}`1 - a.toReal / b.toReal`. -/
@[simp]
theorem toReal_one_sub_div {a b : ℝ≥0∞} (hab : a ≤ b) :
    (1 - a / b).toReal = 1 - a.toReal / b.toReal := by
  rw [toReal_sub_of_le (div_le_of_le_mul (by simpa using hab)) one_ne_top, toReal_div, toReal_one]

/-- For any $`n m : \mathbb{N}`, the real value of {lean}`1 - n.descFactorial m / n ^ m` in
$`\mathbb{R}\ge0\infty` is {lean}`1 - (n.descFactorial m : ℝ) / n ^ m`. -/
@[simp]
theorem toReal_one_sub_descFactorial_div_pow (n m : ℕ) :
    (1 - (n.descFactorial m : ℝ≥0∞) / (n : ℝ≥0∞) ^ m).toReal =
      1 - (n.descFactorial m : ℝ) / (n : ℝ) ^ m := by
  have hle : (n.descFactorial m : ℝ≥0∞) ≤ (n : ℝ≥0∞) ^ m := by
    exact_mod_cast Nat.descFactorial_le_pow n m
  simp [hle]

/-- For $`a < b`, the difference $`1 - a / b` is positive, even after truncation to
$`\mathbb{R}\ge0`. -/
theorem toNNReal_one_sub_div_pos {a b : ℝ≥0∞} (hab : a < b) : 0 < (1 - a / b).toNNReal :=
  toNNReal_pos (tsub_pos_of_lt (div_lt_of_lt_mul (by simpa using hab))).ne'
    (sub_ne_top one_ne_top)

/-- For $`a \le b`, the truncation of $`1 - a / b` to $`\mathbb{R}\ge0` is read in $`\mathbb{R}` as
{lean}`1 - a.toReal / b.toReal`. -/
theorem coe_toNNReal_one_sub_div {a b : ℝ≥0∞} (hab : a ≤ b) :
    ((1 - a / b).toNNReal : ℝ) = 1 - a.toReal / b.toReal := by
  rw [coe_toNNReal_eq_toReal, toReal_one_sub_div hab]

/-- For $`a < b`, the real number {lean}`1 - a.toReal / b.toReal` is positive. -/
theorem one_sub_toReal_div_toReal_pos {a b : ℝ≥0∞} (hab : a < b) :
    0 < 1 - a.toReal / b.toReal :=
  coe_toNNReal_one_sub_div hab.le ▸ NNReal.coe_pos.2 (toNNReal_one_sub_div_pos hab)

/-- For $`1 \le p`, the Hölder exponent $`1 - 1 / p` is nonnegative (with $`p = \infty` giving
$`1`). -/
theorem one_sub_one_div_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) : 0 ≤ 1 - 1 / p.toReal := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp
  · have h1p : (1 : ℝ) ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp_top hp
    exact sub_nonneg.2 (div_le_one_of_le₀ h1p (by positivity))

/-- A finite exponent $`2 \le r` has $`1 \le r - 1`, read in $`\mathbb{R}`. -/
theorem one_le_toReal_sub_one {r : ℝ≥0∞} (hr : r ≠ ∞) (hr2 : 2 ≤ r) : 1 ≤ r.toReal - 1 := by
  have := toReal_mono hr hr2
  simp only [toReal_ofNat] at this
  linarith

/-- If $`2 \le q` in $`\mathbb{R}\ge0`, then $`1 \le q` in $`\mathbb{R}\ge0\infty`. This gives the
{lean}`Fact (1 ≤ q)` instance that $`L^q` needs in order to be a normed space. -/
theorem one_le_coe_of_two_le {q : ℝ≥0} (hq : 2 ≤ q) : (1 : ℝ≥0∞) ≤ q :=
  one_le_coe_iff.2 (one_le_two.trans hq)

/-- For $`0 < p \le q`, the difference $`1 / p - 1 / q` of reciprocal exponents is nonnegative (with
$`1 / \infty` read as $`0`). It is the exponent of the measure factor in the inclusion
$`L^q \subseteq L^p` on a finite measure space. -/
theorem one_div_toReal_sub_one_div_toReal_nonneg {p q : ℝ≥0∞} (hp : p ≠ 0) (hpq : p ≤ q) :
    0 ≤ 1 / p.toReal - 1 / q.toReal := by
  simpa only [one_div, toReal_inv, sub_nonneg] using
    toReal_mono (inv_ne_top.2 hp) (ENNReal.inv_le_inv.2 hpq)

/-- On nonzero exponents, {lean}`fun s : ENNReal => 1 / s.toReal` is injective (with $`1 / \infty`
read as $`0`). -/
theorem one_div_toReal_inj {s t : ℝ≥0∞} (hs : s ≠ 0) (ht : t ≠ 0) :
    1 / s.toReal = 1 / t.toReal ↔ s = t := by
  rw [one_div, one_div, ← toReal_inv, ← toReal_inv,
    toReal_eq_toReal_iff' (inv_ne_top.2 hs) (inv_ne_top.2 ht), inv_inj]

/-- An exponent $`r \ne 0` with $`1 / r \le 1 / 2` satisfies $`2 \le r`. Along a Strichartz
admissible pair this is the fact that the space exponent {lean}`r` lies on the $`L^r` side of
$`L^2`. -/
theorem two_le_of_toReal_inv_le {r : ℝ≥0∞} (hr : r ≠ 0) (h : (r⁻¹).toReal ≤ 2⁻¹) : 2 ≤ r := by
  rw [← ENNReal.inv_le_inv, ← ofReal_toReal (inv_ne_top.2 hr),
    ← ofReal_toReal (a := 2⁻¹) (by simp)]
  exact ofReal_le_ofReal (h.trans_eq (by simp))

/-- An exponent $`2 \le r` satisfies $`1 / r \le 1 / 2`, read in $`\mathbb{R}` (with $`1 / \infty`
read as $`0`). This is the converse of {name}`ENNReal.two_le_of_toReal_inv_le`. -/
theorem toReal_inv_le_of_two_le {r : ℝ≥0∞} (hr : 2 ≤ r) : (r⁻¹).toReal ≤ 2⁻¹ := by
  rw [← ENNReal.toReal_ofNat, ← ENNReal.toReal_inv]
  exact ENNReal.toReal_mono (by simp) (ENNReal.inv_le_inv.2 hr)

/-- The reciprocals $`1 / t`, read in $`\mathbb{R}` (with $`1 / \infty` read as $`0`), of the
exponents $`2 \le t` are exactly the reals in $`[0, 1/2]`. -/
theorem image_toReal_inv_Ici_two :
    (fun t : ℝ≥0∞ ↦ (t⁻¹).toReal) '' Set.Ici 2 = Set.Icc 0 2⁻¹ := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨(ENNReal.ofReal x)⁻¹, ?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨toReal_nonneg, toReal_inv_le_of_two_le ht⟩
  · refine two_le_of_toReal_inv_le (ENNReal.inv_ne_zero.2 ofReal_ne_top) ?_
    rw [inv_inv, toReal_ofReal hx.1]
    exact hx.2
  · simp only [inv_inv, toReal_ofReal hx.1]

/-- An exponent $`r \ne 0` has $`1 / r = 0`, read in $`\mathbb{R}`, exactly when $`r = \infty`. -/
theorem toReal_inv_eq_zero_iff {r : ℝ≥0∞} (hr : r ≠ 0) : (r⁻¹).toReal = 0 ↔ r = ∞ := by
  rw [toReal_eq_zero_iff, ENNReal.inv_eq_zero, ENNReal.inv_eq_top]
  exact ⟨fun h ↦ h.resolve_right hr, Or.inl⟩

/-- For $`n \ne 0`, an exponent {lean}`r` has $`1 / r = 1 / n`, read in $`\mathbb{R}`, exactly when
$`r = n`. -/
theorem toReal_inv_eq_inv_natCast_iff {r : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) :
    (r⁻¹).toReal = (n : ℝ)⁻¹ ↔ r = n := by
  have hn' : (n : ℝ≥0∞)⁻¹ ≠ ∞ := inv_ne_top.2 (Nat.cast_ne_zero.2 hn)
  have hnr : (n : ℝ)⁻¹ = ((n : ℝ≥0∞)⁻¹).toReal := by simp
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hnr.symm⟩
  have hr : r⁻¹ ≠ ∞ := fun h' ↦ by
    rw [h', toReal_top] at h
    exact inv_ne_zero (Nat.cast_ne_zero.2 hn) h.symm
  rw [hnr, toReal_eq_toReal_iff' hr hn'] at h
  exact inv_inj.1 h

/-- For $`n \ne 0`, an exponent $`r \ne 0` has $`1 / r \le 1 / n`, read in $`\mathbb{R}`, exactly
when $`n \le r`. -/
theorem toReal_inv_le_inv_natCast_iff {r : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) :
    (r⁻¹).toReal ≤ (n : ℝ)⁻¹ ↔ (n : ℝ≥0∞) ≤ r := by
  rw [← toReal_natCast, ← toReal_inv, toReal_le_toReal (by simpa) (by simpa)]
  simp [ENNReal.inv_le_inv]

/-- For $`1 < p`, the reciprocal exponent {lean}`p.toReal⁻¹` is strictly less than $`1` (with
$`p = \infty` giving $`0`). -/
theorem toReal_inv_lt_one {p : ℝ≥0∞} (hp : 1 < p) : p.toReal⁻¹ < 1 := by
  simpa only [toReal_inv, toReal_one] using
    (toReal_lt_toReal (inv_ne_top.2 (zero_lt_one.trans hp).ne') one_ne_top).2
      (ENNReal.inv_lt_one.2 hp)

/-- For $`a \ne 0` and $`a < b`, the reciprocal exponents read in $`\mathbb{R}` satisfy
{lean}`b.toReal⁻¹ < a.toReal⁻¹` (with $`b = \infty` giving $`0`). -/
theorem toReal_inv_lt_toReal_inv {a b : ℝ≥0∞} (ha : a ≠ 0) (hab : a < b) :
    b.toReal⁻¹ < a.toReal⁻¹ := by
  simpa only [toReal_inv] using toReal_strict_mono (inv_ne_top.2 ha) (ENNReal.inv_lt_inv' hab)

/-- For $`1 \le p` and any {lean}`q`, the difference {lean}`p.toReal⁻¹ - q.toReal⁻¹` is at most
$`1`. -/
theorem toReal_inv_sub_toReal_inv_le_one {p : ℝ≥0∞} (hp : 1 ≤ p) (q : ℝ≥0∞) :
    p.toReal⁻¹ - q.toReal⁻¹ ≤ 1 := by
  have hp1 : p.toReal⁻¹ ≤ 1 := by
    simpa only [one_div, sub_nonneg] using one_sub_one_div_toReal_nonneg hp
  have hq0 : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 toReal_nonneg
  linarith

/-- When $`1 \le p`, $`q \ne 0`, and $`\neg (p = 1 \land q = \infty)`, the reciprocal gap
{lean}`p.toReal⁻¹ - q.toReal⁻¹` is strictly below $`1`. -/
theorem toReal_inv_sub_toReal_inv_lt_one {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : q ≠ 0)
    (hp1q : ¬ (p = 1 ∧ q = ∞)) : p.toReal⁻¹ - q.toReal⁻¹ < 1 := by
  have hq0 : 0 ≤ q.toReal⁻¹ := inv_nonneg.2 toReal_nonneg
  refine (toReal_inv_sub_toReal_inv_le_one hp q).lt_of_ne fun h1 => hp1q ?_
  have hp_eq : p = 1 := by
    by_contra hp_ne
    linarith [toReal_inv_lt_one (hp.lt_of_ne' hp_ne)]
  refine ⟨hp_eq, ?_⟩
  by_contra hq_ne
  have hq_pos : 0 < q.toReal⁻¹ := inv_pos.2 (toReal_pos hq hq_ne)
  subst hp_eq
  simp only [toReal_one, inv_one] at h1
  linarith

/-- For $`n \le p` in $`\mathbb{R}\ge0\infty`, the exponent {lean}`n / p.toReal` lies in $`[0, 1]`
(with {lean}`∞.toReal = 0`). -/
theorem natCast_div_toReal_mem_Icc {n : ℕ} {p : ℝ≥0∞} (hnp : (n : ℝ≥0∞) ≤ p) :
    (n / p.toReal : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  rcases eq_or_ne p ∞ with rfl | hpt
  · simp
  · exact div_le_one_of_le₀ (by simpa using toReal_mono hpt hnp) toReal_nonneg

/-- For $`p \ne 0` in $`\mathbb{R}\ge0\infty` and natural numbers {lean}`n` and {lean}`k`,
$`(n : \mathbb{R}\ge0\infty) < k \cdot p` holds if and only if {lean}`(n : ℝ) * p.toReal⁻¹ < k`
(with {lean}`∞.toReal⁻¹ = 0`). -/
theorem natCast_lt_natCast_mul_iff {n k : ℕ} {p : ℝ≥0∞} (hp : p ≠ 0) :
    (n : ℝ≥0∞) < k * p ↔ (n : ℝ) * p.toReal⁻¹ < k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [not_lt.2 (mul_nonneg (Nat.cast_nonneg n) (inv_nonneg.2 toReal_nonneg))]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · simp [ENNReal.mul_top (Nat.cast_ne_zero.2 hk0), Nat.pos_of_ne_zero hk0]
  rw [← toReal_lt_toReal (natCast_ne_top _) (mul_ne_top (natCast_ne_top _) hp_top),
    toReal_natCast, toReal_mul, toReal_natCast, ← div_lt_iff₀ (toReal_pos hp hp_top),
    div_eq_mul_inv]

/-- *Absorption*: a finite quantity bounded by {lean}`b` plus half of itself is at most $`2 b`. -/
theorem le_mul_two_of_le_add_div_two {a b : ℝ≥0∞} (ha : a ≠ ∞) (h : a ≤ b + a / 2) :
    a ≤ b * 2 := by
  rw [← ENNReal.div_le_iff two_ne_zero ofNat_ne_top, ← ENNReal.sub_half ha]
  exact tsub_le_iff_right.2 h

/-- *The equal-step exponent ladder.* For $`n \le (j + 1) p`, the exponent $`q = (j + 1) p`
satisfies $`1/p \le 1/q + j/n` and $`1/q \le 1/p`: the ladder from $`1/p` down to $`1/q` in
{lean}`j` equal steps $`1/q` has every step at most $`1/n`. These are the exponent hypotheses of the
Sobolev embedding $`W^{j+1,p} \to W^{1,q}`. -/
theorem inv_le_inv_mul_add_and_inv_mul_le_inv {n j : ℕ} {p : ℝ≥0}
    (hkp : (n : ℝ≥0) ≤ (j + 1 : ℕ) * p) :
    (p : ℝ≥0∞)⁻¹ ≤ (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (n : ℝ≥0∞)⁻¹ ∧
      (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ (p : ℝ≥0∞)⁻¹ := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hkp0 : ((j + 1 : ℕ) * p : ℝ≥0) ≠ 0 := mul_ne_zero (by positivity) hp0
  have heq : (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ + j * (((j + 1 : ℕ) * p : ℝ≥0) : ℝ≥0∞)⁻¹ =
      (p : ℝ≥0∞)⁻¹ := by
    rw [← ENNReal.coe_inv hkp0, ← ENNReal.coe_inv hp0]
    norm_cast
    field_simp
    push_cast
    ring
  refine ⟨heq.symm.le.trans ?_, le_self_add.trans_eq heq⟩
  gcongr
  exact_mod_cast hkp

/-- *A finite exponent $`t \ge 2` complementing {lean}`r`.* For $`n > 0` and $`r > 1` with
$`n (2 - r) < 2 r`, there is a finite exponent $`t \ge 2` with $`1/2 - 1/t < 1/n` and
$`1/r + 1/t \le 1`: take {forward_lean}`1/t = min (1/2) (1 - 1/r)`. -/
theorem exists_nnreal_two_le_inv_sub_lt_and_inv_add_le_one {n : ℝ} (hn : 0 < n) {r : ℝ≥0}
    (hr : 1 < r) (hrn : n * (2 - r) < 2 * r) :
    ∃ t : ℝ≥0, 0 < t ∧ (2 : ℝ≥0∞) ≤ t ∧ 2⁻¹ - (t : ℝ)⁻¹ < n⁻¹ ∧
      (r : ℝ)⁻¹ + (t : ℝ)⁻¹ ≤ 1 := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast hr
  have h2r : (r : ℝ)⁻¹ < 2⁻¹ + n⁻¹ := by
    field_simp
    linarith
  set τ : ℝ := min 2⁻¹ (1 - (r : ℝ)⁻¹)
  have hτ0 : 0 < τ := lt_min (by norm_num) (sub_pos.2 (inv_lt_one_of_one_lt₀ hr1))
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, (t : ℝ)⁻¹ = τ :=
    ⟨τ⁻¹.toNNReal, by rw [Real.coe_toNNReal _ (inv_nonneg.2 hτ0.le), inv_inv]⟩
  have ht0 : (0 : ℝ) < t := inv_pos.1 (ht ▸ hτ0)
  refine ⟨t, mod_cast ht0, ?_, ht ▸ sub_lt_comm.1 (lt_min ?_ ?_),
    ht ▸ le_sub_iff_add_le'.1 (min_le_right _ _)⟩
  · have : (2 : ℝ) ≤ t := by rw [← inv_le_inv₀ ht0 two_pos, ht]; exact min_le_left _ _
    exact_mod_cast this
  · linarith [inv_pos.2 hn]
  · linarith

/-- For $`0 < q < 2`, an exponent $`s` with $`q^{-1} < s^{-1} + 2^{-1}` and
$`p^{-1} + s^{-1} \le q^{-1}` exists exactly when $`2 < p`: at $`p = 2` the two conditions would
force $`q^{-1} < q^{-1}`.

This is the exponent bookkeeping for the compactness of multiplication by $`\alpha \in L^p` from
$`W^{1,q}` to $`L^q` in dimension two, for $`1 < q < 2` on a compact surface or a bounded domain
with Lipschitz boundary (the local form of McDuff–Salamon, *J-holomorphic Curves and Symplectic
Topology*, Lemma C.2.2). There $`W^{1,q}` embeds compactly in $`L^s` for every $`s` below the
Sobolev exponent $`2q/(2-q)`, that is for $`q^{-1} < s^{-1} + 2^{-1}`, and Hölder's inequality on
the finite measure space maps $`L^p \times L^s` to $`L^q` when $`p^{-1} + s^{-1} \le q^{-1}`. The
arithmetic itself needs neither a domain nor $`1 < q`. -/
theorem exists_inv_lt_inv_add_inv_two_and_inv_add_inv_le_iff {p q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hq2 : q < 2) :
    (∃ s : ℝ≥0∞, q⁻¹ < s⁻¹ + 2⁻¹ ∧ p⁻¹ + s⁻¹ ≤ q⁻¹) ↔ 2 < p := by
  have hqtop : q⁻¹ ≠ ∞ := inv_ne_top.2 hq0
  have h2q : (2 : ℝ≥0∞)⁻¹ < q⁻¹ := ENNReal.inv_lt_inv.2 hq2
  constructor
  · rintro ⟨s, hlt, hle⟩
    have hstop : s⁻¹ ≠ ∞ := ne_top_of_le_ne_top hqtop (le_add_self.trans hle)
    have h : s⁻¹ + p⁻¹ < s⁻¹ + 2⁻¹ := by rw [add_comm]; exact hle.trans_lt hlt
    exact ENNReal.inv_lt_inv.1 ((ENNReal.add_lt_add_iff_left hstop).1 h)
  · intro hp
    have hp2 : p⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hp
    have hpq : p⁻¹ ≤ q⁻¹ := (hp2.trans h2q).le
    refine ⟨(q⁻¹ - p⁻¹)⁻¹, ?_, ?_⟩
    · rw [inv_inv]
      calc q⁻¹ = q⁻¹ - p⁻¹ + p⁻¹ := (tsub_add_cancel_of_le hpq).symm
        _ < q⁻¹ - p⁻¹ + 2⁻¹ := ENNReal.add_lt_add_left (sub_ne_top hqtop) hp2
    · rw [inv_inv, add_tsub_cancel_of_le hpq]

/-- *An exponent between two bounds.* If $`a \le 1`, $`\nu < 1`, $`b \ne 0` and $`a < b + \nu`, some
$`t` with $`a \le t \le 1` lies strictly between {lean}`ν` and $`b + \nu`. Read through
$`t = p'^{-1}`, this lowers an exponent $`p` to an exponent $`p'` with a finite Sobolev exponent,
losing none of the margin $`p^{-1} < q^{-1} + \nu`. -/
theorem exists_le_lt_lt_add {a b ν : ℝ≥0∞} (ha : a ≤ 1) (hν : ν < 1) (hb : b ≠ 0)
    (hab : a < b + ν) : ∃ t, a ≤ t ∧ t ≤ 1 ∧ ν < t ∧ t < b + ν := by
  rcases lt_or_ge ν a with h | h
  · exact ⟨a, le_rfl, ha, h, hab⟩
  obtain ⟨t, h₁, h₂⟩ := exists_between
    (lt_min hν (add_comm ν b ▸ ENNReal.lt_add_right hν.ne_top hb))
  exact ⟨t, h.trans h₁.le, (h₂.trans_le (min_le_left _ _)).le, h₁, h₂.trans_le (min_le_right _ _)⟩

/-- *Every finite exponent clears a supercritical one.* If $`a \le b` and $`a \ne 0`, then
$`b^{-1} < c^{-1} + a^{-1}` for every finite {lean}`c`. Read with $`a = n` the dimension, $`b = p`
and $`c = q`, this is the Rellich–Kondrachov condition $`1/p < 1/q + 1/n` for one derivative when
$`p \ge n`. -/
theorem inv_lt_inv_add_inv_of_le {a b c : ℝ≥0∞} (hab : a ≤ b) (ha : a ≠ 0) (hc : c ≠ ∞) :
    b⁻¹ < c⁻¹ + a⁻¹ :=
  (ENNReal.inv_le_inv.2 hab).trans_lt
    (add_comm a⁻¹ c⁻¹ ▸ ENNReal.lt_add_right (ENNReal.inv_ne_top.2 ha) (ENNReal.inv_ne_zero.2 hc))

/-- Cancelling a finite nonzero denominator {lean}`m` against the factor {lean}`n` of a product:
{lean}`ENNReal.ofReal (d ^ n / n) / m * ENNReal.ofReal (n * a) = ENNReal.ofReal (a * d ^ n / m.toReal)`.
-/
theorem ofReal_pow_div_natCast_div_mul_ofReal_natCast_mul {n : ℕ} {d a : ℝ} {m : ℝ≥0∞}
    (hn : 0 < n) (hd : 0 ≤ d) (hm₀ : m ≠ 0) (hm_top : m ≠ ∞) :
    ENNReal.ofReal (d ^ n / n) / m * ENNReal.ofReal (n * a) =
      ENNReal.ofReal (a * d ^ n / m.toReal) := by
  have hmpos : 0 < m.toReal := toReal_pos hm₀ hm_top
  conv_lhs => rw [← ofReal_toReal hm_top]
  rw [← ENNReal.ofReal_div_of_pos hmpos, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- Two reciprocal exponents $`1/4` add up to $`1/2`: the Hölder exponents of a product of two
$`L^4` functions in $`L^2`. Compare Mathlib's {name}`ENNReal.inv_two_add_inv_two`. -/
theorem inv_four_add_inv_four : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  norm_num

/-- The reciprocal of the exponent $`4 / d` is $`d / 4`, written with {name}`ENNReal.ofReal` so that
it can serve as an interpolation parameter. -/
theorem inv_four_div_natCast (n : ℕ) : (4 / n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n / 4) := by
  rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos four_pos]
  simp

/-- The reciprocal of the exponent $`8 / d` is $`(d / 4) / 2`: the interpolation parameter $`d / 4`
times the reciprocal of $`2`. -/
theorem inv_eight_div_natCast (n : ℕ) : (8 / n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n / 4) * 2⁻¹ := by
  rw [ENNReal.inv_div (by simp) (by simp), ENNReal.ofReal_div_of_pos four_pos]
  simp [div_eq_mul_inv, mul_assoc, ← ENNReal.mul_inv]
  norm_num

/-- The reciprocal of the exponent $`2 + 4 / d`, $`d \ne 0`, is $`(d / (d + 2)) / 2`: the
interpolation parameter $`d / (d + 2)` times the reciprocal of $`2`. -/
theorem inv_two_add_four_div_natCast {n : ℕ} (hn : n ≠ 0) :
    (2 + 4 / n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n / (n + 2)) * 2⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_div_of_pos hn', ← ENNReal.ofReal_add zero_le_two (by positivity),
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos two_pos,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

/-- The exponent $`2 + 4 / n` equals the natural number {lean}`m` when $`2 n + 4 = m n`, as for the
diagonal Strichartz exponents $`6`, $`4` and $`3` in dimensions $`1`, $`2` and $`4`. -/
theorem two_add_four_div_natCast_eq {n m : ℕ} (hn : n ≠ 0) (h : 2 * n + 4 = m * n) :
    (2 + 4 / n : ℝ≥0∞) = m := by
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp [hn]) (by simp),
    ENNReal.toReal_add (by simp) (by simp [hn])]
  simp
  field_simp
  norm_cast
  linarith

/-- The exponent $`1 + 2 / d` is greater than $`1`. -/
theorem one_lt_one_add_two_div_natCast (n : ℕ) : 1 < 1 + 2 / (n : ℝ≥0∞) :=
  ENNReal.lt_add_right one_ne_top (ENNReal.div_pos two_ne_zero (natCast_ne_top n)).ne'

/-- The exponent $`1 + 2 / d` is finite for $`d \ne 0`. -/
theorem one_add_two_div_natCast_ne_top {n : ℕ} (hn : n ≠ 0) : 1 + 2 / (n : ℝ≥0∞) ≠ ∞ :=
  add_ne_top.2 ⟨one_ne_top, div_ne_top ofNat_ne_top (Nat.cast_ne_zero.2 hn)⟩

/-- *Equal Hölder exponents.* For {lean}`c` finite and nonzero, {lean}`c` reciprocal exponents
$`(p \cdot c)^{-1}` add up to the reciprocal exponent $`p^{-1}`. -/
theorem inv_mul_inv_mul_cancel {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) (p : ℝ≥0∞) :
    (c * (p * c)⁻¹)⁻¹ = p := by
  rw [ENNReal.mul_inv (.inr hc) (.inr hc₀), mul_left_comm, ENNReal.mul_inv_cancel hc₀ hc, mul_one,
    inv_inv]

/-- An upper bound in $`\mathbb{R}\ge0\infty` may be checked against the finite values above it:
$`x \le y` follows from $`x \le r` for every $`r : \mathbb{R}\ge0` with $`y < r`. This is the dual
of {name}`ENNReal.le_of_forall_nnreal_lt`. -/
theorem le_of_forall_nnreal_gt {x y : ℝ≥0∞} (h : ∀ r : ℝ≥0, y < r → x ≤ r) : x ≤ y :=
  le_of_forall_gt_imp_ge_of_dense fun b hb ↦ by
    obtain ⟨r, hyr, hrb⟩ := lt_iff_exists_nnreal_btwn.1 hb
    exact (h r hyr).trans hrb.le

/-- A finite $`t > 1` lies between consecutive natural powers of $`N > 1`: $`N^k < t \le N^{k+1}`
for some $`k : \mathbb{N}`. This is the natural-exponent form of
{name}`ENNReal.exists_mem_Ioc_zpow`; Mathlib's {name}`exists_nat_pow_near` needs an Archimedean
semiring. -/
theorem exists_pow_lt_le_pow_succ {N t : ℝ≥0∞} (hN : 1 < N) (ht : 1 < t) (htop : t ≠ ∞) :
    ∃ k : ℕ, N ^ k < t ∧ t ≤ N ^ (k + 1) := by
  obtain ⟨n, hlt, hle⟩ := exists_mem_Ioc_zpow (zero_lt_one.trans ht).ne' htop hN
  -- The integer exponent is nonnegative, since `N ^ (n + 1) ≥ t > 1 = N ^ 0`.
  have hn : 0 ≤ n := by
    by_contra! hn
    exact (hle.trans (zpow_le_of_le hN.le (show n + 1 ≤ 0 by omega))).not_gt (by simpa using ht)
  lift n to ℕ using hn
  exact ⟨n, by simpa using hlt, by simpa [← zpow_natCast] using hle⟩

end ENNReal

namespace TauCeti

/-- $`(1 : \mathbb{R}\ge0\infty) \le 4`, recorded as a {name}`Fact` for use with
{name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces. Compare
Mathlib's {name}`fact_one_le_two_ennreal`. -/
instance fact_one_le_four_ennreal : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- $`(1 : \mathbb{R}\ge0\infty) \le 6`, recorded as a {name}`Fact` for use with
{name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces. -/
instance fact_one_le_six_ennreal : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩

/-- $`1 \le 2 + 4 / d`, recorded as a {name}`Fact` for use with
{name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces. -/
instance fact_one_le_two_add_four_div_natCast (n : ℕ) : Fact (1 ≤ 2 + 4 / (n : ℝ≥0∞)) :=
  ⟨le_add_right one_le_two⟩

/-- $`1 \le 1 + 2 / d`, recorded as a {name}`Fact` for use with
{name (scope := "Mathlib.MeasureTheory.Function.LpSpace.Basic")}`MeasureTheory.Lp` spaces. -/
instance fact_one_le_one_add_two_div_natCast (n : ℕ) : Fact (1 ≤ 1 + 2 / (n : ℝ≥0∞)) :=
  ⟨le_self_add⟩

end TauCeti
