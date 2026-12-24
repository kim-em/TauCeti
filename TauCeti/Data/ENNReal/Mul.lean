/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Operations
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Inv
import scripts.DocRoles

set_option doc.verso true

/-!
# Bounds by products in $`\mathbb{R}\ge0\infty`

A bound $`L \le a \cdot b` in $`\mathbb{R}\ge0\infty` holds trivially when one factor is infinite
and none vanishes. So when $`L` vanishes whenever a factor does, it suffices to prove the bound for
finite factors. This is the shape of estimates such as $`\|B(f, g)\| \le C \|B\| \|f\| \|g\|` with
extended norms. The file also records how real linear combinations convert to
$`\mathbb{R}\ge0\infty` via {name}`ENNReal.ofReal`, and how a strict inequality between two ratios
is separated by a rational number.

## Main declarations

* {forward}`ENNReal.exists_rat_mul_lt_of_mul_lt_mul`: a strict inequality $`a \cdot d < c \cdot b`
  with finite $`a` and $`d` is witnessed by a rational $`q` with $`a < q \cdot b` and
  $`q \cdot d < c`.
* {forward}`ENNReal.lt_two_mul_of_le`: $`a < 2 p` whenever $`a \le p` with $`p` finite and nonzero.
* {forward}`ENNReal.fact_one_le_coe_two_mul`: the instance
  {forward_lean (ns := ENNReal)}`Fact (1 ≤ 2 * p)` from {forward_lean}`Fact (1 ≤ p)`, for exponents
  $`p \in \mathbb{R}\ge0`, so that $`L^{2p}` and $`W^{1,2p}` are normed spaces.
* {forward}`ENNReal.le_mul_of_ne_top_imp_le`: the reduction of $`L \le a \cdot b` to finite $`a` and
  $`b`.
* {forward}`ENNReal.le_mul_mul_of_ne_top_imp_le`: the reduction of $`L \le c \cdot a \cdot b` to
  finite $`c`, $`a` and $`b`.
* {forward}`ENNReal.mul_mul_pow_le_mul_div_pow_mul`: a coefficient bound absorbs division by a
  finite positive factor in a natural power.
* {forward}`ENNReal.one_le_of_le_mul_left`: a factor $`a` with $`b \le a \cdot b` for a finite
  nonzero $`b` is at least $`1`.
* {forward}`ENNReal.eq_zero_of_forall_le_mul`: a quantity bounded by a fixed finite multiple of
  every positive $`\varepsilon` vanishes.
* {forward}`ENNReal.coe_inv_mul_mul_coe_mul`: cancels a nonzero $`\mathbb{R}\ge0` scale across an
  extended-real factor, including when that factor is infinite.
* {forward}`ENNReal.mul_le_mul_sq_add_inv_mul_sq`: Young's inequality $`x y \le k x^2 + k^{-1} y^2`
  for every $`k`.
* {forward}`ENNReal.add_le_coe_mul`, {forward}`ENNReal.coe_mul_le_coe_mul`,
  {forward}`ENNReal.le_coe_mul_of_le_mul_mul`, {forward}`ENNReal.le_coe_mul_add_of_le_mul_add_mul`,
  {forward}`ENNReal.le_coe_mul_add_add_of_le_mul_add_mul_add_mul`,
  {forward}`ENNReal.coe_mul_le_coe_add_mul_add_mul`, {forward}`ENNReal.sum_natCast_mul_le_coe_mul`:
  bookkeeping for linear bounds $`x \le c A` with coefficients in $`\mathbb{R}\ge0`.
* {forward}`ENNReal.sum_le_ofReal_card_mul`: a sum of $`\#s` terms, each at most
  {forward_lean (ns := ENNReal)}`ENNReal.ofReal c`, is at most {name}`ENNReal.ofReal`
  $`(\#s \cdot c)`.
* {forward}`ENNReal.le_mul_add_mul_of_le`: combines a chain of $`\mathbb{R}\ge0\infty` bounds
  $`X \le L Y`, $`Y \le C_0 (g' + W w')`, $`g' \le L g`, $`W \le c V`, and $`w' \le L w` (with
  $`1 \le c`) into $`X \le L^2 C_0 c (g + V w)`.
* {forward}`ENNReal.le_ofReal_mul_add_ofReal_mul_of_toReal_le`: a real linear bound between finite
  extended reals, read in $`\mathbb{R}\ge0\infty` with coefficients
  {forward_lean}`ENNReal.ofReal c`.
* {forward}`ENNReal.mul_ofReal_mul_add_ofReal_mul_le_ofReal`: conversely, a real upper bound for a
  finite multiple of such a linear combination, read in $`\mathbb{R}\ge0\infty`.
* {forward}`ENNReal.add_le_add_one_mul`: if $`k \ne 0`, $`A` is at most the share $`1 / (k + 1)` of
  a finite $`A + B`, and $`B \le k P`, then $`A + B \le (k + 1) P`.
* {forward}`ENNReal.ofReal_mul_add_mul`: {name}`ENNReal.ofReal` distributes over
  $`c \cdot (x + y \cdot z)` for nonnegative $`x`, $`y` and $`z`.
* {forward}`ENNReal.ofReal_le_coe_mul_ofReal_iff`: a real bound $`a \le C b` with
  $`C : \mathbb{R}\ge0` and $`0 \le b`, read in $`\mathbb{R}\ge0\infty`.
* {forward}`ENNReal.mul_sum_choose_mul_mul_ne_top`: a Leibniz-type bound
  $`c \sum_{i \le k} \binom{k}{i} s_i t_{k-i}` with finite factors is finite.

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open scoped ENNReal NNReal

namespace ENNReal

/-- A strict inequality $`a \cdot d < c \cdot b` in $`\mathbb{R}\ge0\infty`, with {lean}`a` and
{lean}`d` finite, is witnessed by a rational $`q` separating the ratios $`a / b` and $`c / d`, in
the cross-multiplied form $`a < q \cdot b` and $`q \cdot d < c`. -/
theorem exists_rat_mul_lt_of_mul_lt_mul {a b c d : ℝ≥0∞} (ha : a ≠ ∞) (hd : d ≠ ∞)
    (h : a * d < c * b) : ∃ q : ℚ, a < ENNReal.ofReal q * b ∧ ENNReal.ofReal q * d < c := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at h
  have hc0 : c ≠ 0 := by rintro rfl; simp at h
  have hlt : a / b < c / d := by
    rcases eq_or_ne b ∞ with rfl | hb
    · simpa using ENNReal.div_pos hc0 hd
    rw [ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)]
    rcases eq_or_ne d 0 with rfl | hd0
    · simpa [ENNReal.div_zero hc0, ENNReal.top_mul hb0] using ha.lt_top
    · rwa [← ENNReal.mul_div_right_comm, ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl hd)]
  obtain ⟨q, -, hq₁, hq₂⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  rw [ENNReal.ofNNReal_toNNReal] at hq₁ hq₂
  refine ⟨q, ?_, ENNReal.mul_lt_of_lt_div hq₂⟩
  rcases eq_or_ne b ∞ with rfl | hb
  · rw [ENNReal.mul_top (pos_of_gt hq₁).ne']
    exact ha.lt_top
  · exact (ENNReal.div_lt_iff (Or.inl hb0) (Or.inl hb)).1 hq₁

/-- A finite nonzero {lean}`p` is less than {lean}`2 * p`, and so is everything up to {lean}`p`. -/
theorem lt_two_mul_of_le {a p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (h : a ≤ p) : a < 2 * p :=
  h.trans_lt (by
    rw [two_mul]
    exact lt_add_right hp_top hp0)

/-- The exponent {lean}`2 * p` is at least $`1` whenever {lean}`p` is: the instance that makes
$`L^{2p}` and $`W^{1,2p}` normed spaces, for instance in the Sobolev embedding
$`W^{2,p} \to W^{1,2p}`. -/
instance fact_one_le_coe_two_mul {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] :
    Fact (1 ≤ ((2 * p : ℝ≥0) : ℝ≥0∞)) :=
  ⟨(Fact.out : (1 : ℝ≥0∞) ≤ p).trans (by
    rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
    exact le_mul_of_one_le_left zero_le one_le_two)⟩

/-- To bound {lean}`L` by $`a \cdot b`, it suffices to treat finite {lean}`a` and {lean}`b`,
provided {lean}`L` vanishes when {lean}`a` or {lean}`b` does: otherwise the right side is infinite.
-/
theorem le_mul_of_ne_top_imp_le {L a b : ℝ≥0∞} (ha : a = 0 → L = 0) (hb : b = 0 → L = 0)
    (hfin : a ≠ ∞ → b ≠ ∞ → L ≤ a * b) : L ≤ a * b := by
  by_cases ha0 : a = 0
  · exact (ha ha0).le.trans zero_le
  by_cases hb0 : b = 0
  · exact (hb hb0).le.trans zero_le
  by_cases hat : a = ∞
  · rw [hat, top_mul hb0]
    exact le_top
  by_cases hbt : b = ∞
  · rw [hbt, mul_top ha0]
    exact le_top
  exact hfin hat hbt

/-- To bound {lean}`L` by $`c \cdot a \cdot b`, it suffices to treat finite {lean}`c`, {lean}`a` and
{lean}`b`, provided {lean}`L` vanishes when {lean}`c`, {lean}`a` or {lean}`b` does: otherwise the
right side is infinite. -/
theorem le_mul_mul_of_ne_top_imp_le {L c a b : ℝ≥0∞} (hc : c = 0 → L = 0) (ha : a = 0 → L = 0)
    (hb : b = 0 → L = 0) (hfin : c ≠ ∞ → a ≠ ∞ → b ≠ ∞ → L ≤ c * a * b) : L ≤ c * a * b := by
  refine le_mul_of_ne_top_imp_le (fun h => (mul_eq_zero.1 h).elim hc ha) hb fun hca hbt => ?_
  by_cases ha0 : a = 0
  · exact (ha ha0).le.trans zero_le
  by_cases hc0 : c = 0
  · exact (hc hc0).le.trans zero_le
  exact hfin (fun h => hca (by rw [h, top_mul ha0])) (fun h => hca (by rw [h, mul_top hc0])) hbt

/-- If $`c \cdot C^n \le a`, dividing the power's base by a finite positive {lean}`C` absorbs the
coefficient {lean}`c` into {lean}`a`, even when the base or an additional factor is infinite. -/
theorem mul_mul_pow_le_mul_div_pow_mul (V : ℝ≥0∞) {c a r : ℝ≥0∞} {C : ℝ≥0} {n : ℕ}
    (hC : C ≠ 0) (hca : c * (C : ℝ≥0∞) ^ n ≤ a) :
    c * V * r ^ n ≤ a * ((r / (C : ℝ≥0∞)) ^ n * V) := by
  have hcancel : (C : ℝ≥0∞) ^ n * (r / (C : ℝ≥0∞)) ^ n = r ^ n := by
    rw [← mul_pow, ENNReal.mul_div_cancel (coe_ne_zero.2 hC) coe_ne_top]
  calc
    c * V * r ^ n = c * ((C : ℝ≥0∞) ^ n * (r / (C : ℝ≥0∞)) ^ n) * V := by
      rw [hcancel]
      ac_rfl
    _ = (c * (C : ℝ≥0∞) ^ n) * ((r / (C : ℝ≥0∞)) ^ n * V) := by ac_rfl
    _ ≤ _ := mul_le_mul_left hca _

/-- A factor {lean}`a` with $`b \le a \cdot b` for some finite nonzero {lean}`b` is at least $`1`.
-/
theorem one_le_of_le_mul_left {a b : ℝ≥0∞} (hb₀ : b ≠ 0) (hb : b ≠ ∞) (h : b ≤ a * b) :
    1 ≤ a :=
  (ENNReal.mul_le_mul_iff_left hb₀ hb).1 (by rwa [one_mul])

/-- If $`x \le C \cdot \varepsilon` for every nonzero $`\varepsilon` and a finite constant
{lean}`C`, then $`x = 0`. -/
theorem eq_zero_of_forall_le_mul {x C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ ε ≠ 0, x ≤ C * ε) :
    x = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  rw [zero_add]
  rcases eq_or_ne C 0 with rfl | hC0
  · exact (h 1 one_ne_zero).trans (by rw [zero_mul]; exact zero_le)
  · calc x ≤ C * (δ / C) := h _ (ENNReal.div_ne_zero.2 ⟨by exact_mod_cast hδ.ne', hC⟩)
      _ = δ := ENNReal.mul_div_cancel hC0 hC

/-- *Young's inequality with a parameter*: $`x y \le k x^2 + k^{-1} y^2` for every {lean}`k`. -/
theorem mul_le_mul_sq_add_inv_mul_sq (k x y : ℝ≥0∞) : x * y ≤ k * x ^ 2 + k⁻¹ * y ^ 2 := by
  rcases eq_or_ne k 0 with rfl | hk
  · rcases eq_or_ne y 0 with rfl | hy
    · simp
    · simp [hy]
  rcases eq_or_ne k ∞ with rfl | hk'
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · simp [hx]
  rcases le_total x (k⁻¹ * y) with h | h
  · calc x * y ≤ k⁻¹ * y * y := mul_le_mul_left h y
      _ = k⁻¹ * y ^ 2 := by rw [mul_assoc, sq]
      _ ≤ _ := le_add_self
  · have hy : y ≤ k * x := by
      calc y = k * (k⁻¹ * y) := by rw [← mul_assoc, ENNReal.mul_inv_cancel hk hk', one_mul]
        _ ≤ k * x := mul_le_mul_right h k
    calc x * y ≤ x * (k * x) := mul_le_mul_right hy x
      _ = k * x ^ 2 := by ring
      _ ≤ _ := le_self_add

/-- Cancel a nonzero $`\mathbb{R}\ge0` scale across an arbitrary extended-real factor. -/
theorem coe_inv_mul_mul_coe_mul {b : ℝ≥0} (hb : b ≠ 0) (D : ℝ≥0) (X : ℝ≥0∞) :
    (b⁻¹ : ℝ≥0) * X * (D * b : ℝ≥0) = D * X := by
  rw [mul_right_comm, ← ENNReal.coe_mul, mul_comm D b, inv_mul_cancel_left₀ hb]

/-- Adding two linear bounds $`x \le c A` and $`y \le d A`, with coefficients in $`\mathbb{R}\ge0`.
-/
theorem add_le_coe_mul {x y A : ℝ≥0∞} {c d : ℝ≥0} (hx : x ≤ c * A) (hy : y ≤ d * A) :
    x + y ≤ ↑(c + d) * A := by
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add hx hy

/-- Scaling a linear bound $`x \le c A` by $`d \in \mathbb{R}\ge0`. -/
theorem coe_mul_le_coe_mul {x A : ℝ≥0∞} {c d : ℝ≥0} (hx : x ≤ c * A) :
    ↑d * x ≤ ↑(d * c) * A := by
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_right hx _

/-- Combining a product bound $`x \le C a b` with $`a \le M` and $`b \le c A` into a linear bound
$`x \le (C M c) A`, with coefficients in $`\mathbb{R}\ge0`. -/
theorem le_coe_mul_of_le_mul_mul {x a b A : ℝ≥0∞} {C M c : ℝ≥0} (h : x ≤ C * a * b)
    (ha : a ≤ M) (hb : b ≤ c * A) : x ≤ ↑(C * M * c) * A := by
  refine h.trans ?_
  rw [show (↑(C * M * c) : ℝ≥0∞) * A = C * M * (c * A) by push_cast; ring]
  gcongr

/-- Combining $`X \le L \cdot Y`, $`Y \le C_0 \cdot (g' + W \cdot w')`, $`g' \le L \cdot g`,
$`W \le c \cdot V` and $`w' \le L \cdot w` with $`1 \le c` into
$`X \le L^2 \cdot C_0 \cdot c \cdot (g + V \cdot w)`. -/
theorem le_mul_add_mul_of_le {X Y g g' W V w w' L C₀ c : ℝ≥0∞} (hc : 1 ≤ c)
    (hX : X ≤ L * Y) (hY : Y ≤ C₀ * (g' + W * w')) (hg : g' ≤ L * g) (hW : W ≤ c * V)
    (hw : w' ≤ L * w) :
    X ≤ L ^ 2 * C₀ * c * (g + V * w) := by
  have hsum : L * g + c * V * (L * w) ≤ L * c * (g + V * w) := by
    rw [mul_add]
    refine add_le_add ?_ (le_of_eq (by ring))
    calc L * g = L * 1 * g := by rw [mul_one]
      _ ≤ L * c * g := by gcongr
  calc X ≤ L * (C₀ * (L * g + c * V * (L * w))) :=
        hX.trans (mul_le_mul_right (hY.trans (mul_le_mul_right
          (add_le_add hg (mul_le_mul' hW hw)) _)) _)
    _ ≤ L * (C₀ * (L * c * (g + V * w))) := by gcongr
    _ = L ^ 2 * C₀ * c * (g + V * w) := by ring

/-- Absorbing a finite weight {lean}`W` into a linear bound: {lean}`x ≤ C * (a' + W * b')` with
$`a' \le a` and $`b' \le b` gives $`x \le (C \max 1 W) (a + b)`, with coefficient in
$`\mathbb{R}\ge0`. -/
theorem le_coe_mul_add_of_le_mul_add_mul {x a a' b b' W : ℝ≥0∞} {C : ℝ≥0} (hW : W ≠ ∞)
    (hx : x ≤ C * (a' + W * b')) (ha : a' ≤ a) (hb : b' ≤ b) :
    x ≤ ↑(C * (max 1 W).toNNReal) * (a + b) := by
  rw [ENNReal.coe_mul, coe_toNNReal (max_ne_top one_ne_top hW)]
  calc x ≤ C * (a' + W * b') := hx
    _ ≤ C * (max 1 W * a + max 1 W * b) := by
        gcongr
        · exact ha.trans (le_mul_of_one_le_left' (le_max_left _ _))
        · exact le_max_right _ _
    _ = C * max 1 W * (a + b) := by ring

/-- Absorbing two finite weights {lean}`V` and {lean}`W` into a linear bound:
{lean}`x ≤ C * (a' + V * b' + W * c')` with $`a' \le a`, $`b' \le b` and $`c' \le c` gives
$`x \le (C \max 1 (\max V W)) (a + b + c)`, with coefficient in $`\mathbb{R}\ge0`. -/
theorem le_coe_mul_add_add_of_le_mul_add_mul_add_mul {x a a' b b' c c' V W : ℝ≥0∞} {C : ℝ≥0}
    (hV : V ≠ ∞) (hW : W ≠ ∞) (hx : x ≤ C * (a' + V * b' + W * c')) (ha : a' ≤ a) (hb : b' ≤ b)
    (hc : c' ≤ c) : x ≤ ↑(C * (max 1 (max V W)).toNNReal) * (a + b + c) := by
  rw [ENNReal.coe_mul, coe_toNNReal (max_ne_top one_ne_top (max_ne_top hV hW))]
  calc x ≤ C * (a' + V * b' + W * c') := hx
    _ ≤ C * (max 1 (max V W) * a + max 1 (max V W) * b + max 1 (max V W) * c) := by
        gcongr
        · exact ha.trans (le_mul_of_one_le_left' (le_max_left _ _))
        · exact (le_max_left _ _).trans (le_max_right _ _)
        · exact (le_max_right _ _).trans (le_max_right _ _)
    _ = C * max 1 (max V W) * (a + b + c) := by ring

/-- A coefficient {lean}`C = A * x + B * (y * z)` is at most {lean}`(A + B) * (x + y * z)`, so
$`C N \le (A + B) (x + y z) N`, with coefficients in $`\mathbb{R}\ge0`. -/
theorem coe_mul_le_coe_add_mul_add_mul {A B C x y z : ℝ≥0} (h : C = A * x + B * (y * z))
    (N : ℝ≥0∞) : (C : ℝ≥0∞) * N ≤ ((A + B : ℝ≥0) : ℝ≥0∞) * (x + y * z) * N := by
  gcongr
  norm_cast
  rw [h, add_mul, mul_add, mul_add]
  exact add_le_add (le_add_of_nonneg_right zero_le) (le_add_of_nonneg_left zero_le)

/-- Adding up termwise bounds $`x_i \le (A_i M^{ai} B_i M^{bi}) A_0` whose exponents satisfy
$`a_i + b_i = N`, with multiplicities $`C_i \in \mathbb{N}`, into the linear bound
$`\sum_i C_i x_i \le ((\sum_i C_i A_i B_i) M^N) A_0` with coefficients in $`\mathbb{R}\ge0`. -/
theorem sum_natCast_mul_le_coe_mul {ι : Type*} {s : Finset ι} (C : ι → ℕ) {x : ι → ℝ≥0∞}
    {A B : ι → ℝ≥0} {M : ℝ≥0} {N : ℕ} (a b : ι → ℕ) {A₀ : ℝ≥0∞}
    (hab : ∀ i ∈ s, a i + b i = N)
    (h : ∀ i ∈ s, x i ≤ ↑(A i * M ^ a i * (B i * M ^ b i)) * A₀) :
    ∑ i ∈ s, (C i : ℝ≥0∞) * x i ≤ ↑((∑ i ∈ s, C i * (A i * B i)) * M ^ N) * A₀ := by
  rw [Finset.sum_mul, ofNNReal_finsetSum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc (C i : ℝ≥0∞) * x i ≤ C i * (↑(A i * M ^ a i * (B i * M ^ b i)) * A₀) := by
        gcongr
        exact h i hi
    _ = _ := by
        rw [← hab i hi, pow_add]
        push_cast
        ring

/-- A sum of terms each at most {forward_lean (ns := ENNReal)}`ENNReal.ofReal c` is at most
{name}`ENNReal.ofReal` $`(\#s \cdot c)`. -/
theorem sum_le_ofReal_card_mul {ι : Type*} {s : Finset ι} {f : ι → ℝ≥0∞} {c : ℝ}
    (h : ∀ i ∈ s, f i ≤ ENNReal.ofReal c) : ∑ i ∈ s, f i ≤ ENNReal.ofReal (s.card * c) := by
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- The real value of {lean}`ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B`, for finite {lean}`A`,
{lean}`B` and $`c_1, c_2 \ge 0`. -/
theorem toReal_ofReal_mul_add_ofReal_mul {A B : ℝ≥0∞} {c₁ c₂ : ℝ} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B).toReal = c₁ * A.toReal + c₂ * B.toReal := by
  rw [toReal_add (mul_ne_top ofReal_ne_top hA) (mul_ne_top ofReal_ne_top hB),
    toReal_ofReal_mul _ _ hc₁, toReal_ofReal_mul _ _ hc₂]

/-- A real bound $`x \le c_1 A + c_2 B` between finite extended reals, with $`c_1, c_2 \ge 0`, as
the linear bound {lean}`x ≤ ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B` in
$`\mathbb{R}\ge0\infty`. -/
theorem le_ofReal_mul_add_ofReal_mul_of_toReal_le {x A B : ℝ≥0∞} {c₁ c₂ : ℝ} (hx : x ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : x.toReal ≤ c₁ * A.toReal + c₂ * B.toReal) :
    x ≤ ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B :=
  ofReal_toReal hx ▸ ofReal_le_of_le_toReal
    (h.trans_eq (toReal_ofReal_mul_add_ofReal_mul hA hB hc₁ hc₂).symm)

/-- A real bound $`k (c_1 A + c_2 B) \le X`, with {lean}`k`, {lean}`A`, {lean}`B` finite and
$`c_1, c_2 \ge 0`, as the bound
{lean}`k * (ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B) ≤ ENNReal.ofReal X` in
$`\mathbb{R}\ge0\infty`. -/
theorem mul_ofReal_mul_add_ofReal_mul_le_ofReal {k A B : ℝ≥0∞} {c₁ c₂ X : ℝ} (hk : k ≠ ∞)
    (hA : A ≠ ∞) (hB : B ≠ ∞) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h : k.toReal * (c₁ * A.toReal + c₂ * B.toReal) ≤ X) :
    k * (ENNReal.ofReal c₁ * A + ENNReal.ofReal c₂ * B) ≤ ENNReal.ofReal X := by
  rw [← toReal_ofReal_mul_add_ofReal_mul hA hB hc₁ hc₂, ← toReal_mul] at h
  exact (le_ofReal_iff_toReal_le (mul_ne_top hk (add_ne_top.2
    ⟨mul_ne_top ofReal_ne_top hA, mul_ne_top ofReal_ne_top hB⟩)) (toReal_nonneg.trans h)).2 h

/-- Distribute {name}`ENNReal.ofReal` over a scaled nonnegative affine combination
$`c \cdot (x + y \cdot z)`. -/
theorem ofReal_mul_add_mul {c x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ENNReal.ofReal (c * (x + y * z)) =
      ENNReal.ofReal c * (ENNReal.ofReal x + ENNReal.ofReal y * ENNReal.ofReal z) := by
  by_cases hc : 0 ≤ c
  · rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add hx (mul_nonneg hy hz), ENNReal.ofReal_mul hy]
  · have hle : c * (x + y * z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc)
      (add_nonneg hx (mul_nonneg hy hz))
    rw [ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_of_nonpos (le_of_not_ge hc), zero_mul]

/-- A real bound $`a \le C \cdot b` with a coefficient $`C : \mathbb{R}\ge0` and nonnegative
{lean}`b`, read in $`\mathbb{R}\ge0\infty`. -/
theorem ofReal_le_coe_mul_ofReal_iff {a b : ℝ} {C : ℝ≥0} (hb : 0 ≤ b) :
    ENNReal.ofReal a ≤ C * ENNReal.ofReal b ↔ a ≤ C * b := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg hb)]

/-- A Leibniz-type bound $`c \sum_{i \le k} \binom{k}{i} s_i t_{k-i}` is finite when {lean}`c` and
every $`s_i` and $`t_i` are. -/
theorem mul_sum_choose_mul_mul_ne_top {c : ℝ≥0∞} {s t : ℕ → ℝ≥0∞} (hc : c ≠ ∞)
    (hs : ∀ i, s i ≠ ∞) (ht : ∀ i, t i ≠ ∞) (k : ℕ) :
    c * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ≥0∞) * s i * t (k - i) ≠ ∞ :=
  mul_ne_top hc (sum_ne_top.2 fun i _ ↦ mul_ne_top (mul_ne_top (natCast_ne_top _) (hs i)) (ht _))

/-- If $`(k + 1) A \le A + B` with $`A + B` finite, and $`B \le k P` with {lean}`k` nonzero, then
$`A + B \le (k + 1) P`: for finite {lean}`k` the first bound says $`k A \le B`, so that $`A \le P`.
-/
theorem add_le_add_one_mul {k A B P : ℝ≥0∞} (hk : k ≠ 0) (hAB : A + B ≠ ∞)
    (hA : (k + 1) * A ≤ A + B) (hB : B ≤ k * P) : A + B ≤ (k + 1) * P := by
  obtain ⟨hA', hB'⟩ := ENNReal.add_ne_top.1 hAB
  have hkA : k * A ≤ B := by
    rw [add_one_mul, add_comm] at hA
    exact ENNReal.le_of_add_le_add_left hA' hA
  have hAP : A ≤ P :=
    ((ENNReal.le_div_iff_mul_le (Or.inl hk) (Or.inr hB')).2
      (by rw [mul_comm]; exact hkA)).trans (ENNReal.div_le_of_le_mul' hB)
  rw [add_one_mul, add_comm]
  exact add_le_add hB hAP

end ENNReal
