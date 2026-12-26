/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.WithTop.Untop0
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.Order.Monoid.Unbundled.WithTop
import TauCeti.Analysis.Normed.Ring.UnitBall
import scripts.DocRoles

set_option doc.verso true

/-!
# Real additive valuations attached to ultrametric norms and base-change comparisons

For a multiplicative ultrametric seminorm with $`\|1\| = 1` and a base $`b > 1`,
{forward}`AddValuation.ofNorm` is the real additive valuation sending $`x` to
$`-\log_b \|x\| = -\log \|x\| / \log b` when $`\|x\| \ne 0` and to {lean}`(⊤ : WithTop ℝ)` when
$`\|x\| = 0`. At $`b = \exp 1` it takes the natural-logarithm form $`-\log \|x\|` away from elements
of norm zero ({forward}`AddValuation.ofNorm_exp_one_of_norm_ne_zero`). It reverses the order of the
norm and recovers it through $`\|x\| = b^{-v x}`.

Two real additive valuations recovering the same norm with specified bases greater than one differ
by the ratio of the logarithms of those bases. The comparison includes zero, whose value remains
infinity. In particular, fixing the base determines the additive valuation uniquely
({forward}`AddValuation.eq_of_norm_eq_rpow`, {forward}`AddValuation.eq_ofNorm_of_norm_eq_rpow`); no
choice of scale is installed as a global instance. Under norm recovery, the sphere
$`\|x\| = b^{\sigma}` is the level set $`v x = -\sigma` ({forward}`AddValuation.norm_eq_rpow_iff`),
the points of valuation at most $`t` are those of norm at least $`b^{-t}`
({forward}`AddValuation.le_coe_iff_rpow_neg_le_norm`), and the open unit ball is the set of positive
valuation ({forward}`AddValuation.norm_lt_one_iff`). Hence a null family has only finitely many
terms of valuation at most $`t` ({forward}`AddValuation.finite_setOf_le_of_tendsto_zero`). A norm
recovered from an additive valuation with base at least one is ultrametric
({forward}`AddValuation.isUltrametricDist`).

On a discrete valuation ring $`O` mapped into the closed unit ball, with a uniformiser of norm
$`b^{-1}`, the base-$`b` valuation is the normalised valuation
{name}`IsDiscreteValuationRing.addVal` of $`O` ({forward}`AddValuation.ofNorm_map_eq_addVal`). This
identifies the coefficient heights of a power series over the valuation ring of a discretely valued
field with their normalised valuations.

## Main definitions

* {forward}`AddValuation.ofNorm`: the base-$`b` real additive valuation
  $`-\operatorname{logb}(b, \|x\|)` attached to a multiplicative ultrametric seminorm with
  $`\|1\| = 1` and $`1 < b`.

## Main results

* {forward}`AddValuation.eq_div_of_map_pow_eq_coe`: the finite valuation of a positive power
  determines the valuation of its base.
* {forward}`AddValuation.ofNorm_eq_coe_iff` and {forward}`AddValuation.norm_eq_rpow_neg_ofNorm`:
  norm recovery $`\operatorname{ofNorm}(b, hb, x) = t \iff \|x\| = b^{-t}`.
* {forward}`AddValuation.ofNorm_le_ofNorm_iff`, {forward}`AddValuation.coe_le_ofNorm_iff`, and
  {forward}`AddValuation.coe_lt_ofNorm_iff`: order reversal and ball descriptions.
* {forward}`AddValuation.eq_of_norm_eq_rpow` and {forward}`AddValuation.eq_ofNorm_of_norm_eq_rpow`:
  uniqueness of the real additive valuation recovering a norm at a fixed base $`b > 1`.
* {forward}`AddValuation.eq_map_of_norm_eq_rpow` and {forward}`AddValuation.ofNorm_eq_map_ofNorm`:
  changing base from $`b` to $`b'` scales values by {forward_lean}`Real.log b / Real.log b'`.
* {forward}`AddValuation.ofNorm_map_eq_addVal`: at the base $`\|\pi\|^{-1}` of a uniformiser $`\pi`,
  the restriction to a discrete valuation ring is its normalised valuation.
* {forward}`AddValuation.ofNorm_algebraMap`, {forward}`AddValuation.comap_ofNorm`, and
  {forward}`AddValuation.ofNorm_algebraMap_eq`: scalar restriction of {forward}`AddValuation.ofNorm`
  along a normed algebra map.
-/

public section

namespace AddValuation

/-- A finite real valuation of a positive power determines the valuation of its base. -/
theorem eq_div_of_map_pow_eq_coe {R : Type*} [Ring R] (v : AddValuation R (WithTop ℝ))
    {a : R} {n : ℕ} {r : ℝ} (hn : 0 < n) (h : v (a ^ n) = (r : WithTop ℝ)) :
    v a = ((r / (n : ℝ) : ℝ) : WithTop ℝ) := by
  apply nsmul_right_injective (M := WithTop ℝ) hn.ne'
  dsimp only
  rw [← v.map_pow a n, h, ← WithTop.coe_nsmul, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)]

variable {K : Type*} [NormedDivisionRing K]

/-- Changing the base in norm recovery scales a real additive valuation by the ratio
of the logarithms. At zero the comparison maps infinity to infinity. -/
theorem eq_map_of_norm_eq_rpow (v w : AddValuation K (WithTop ℝ))
    {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b')
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hw : ∀ x ≠ 0, ‖x‖ = b' ^ (-(w x).untop₀)) (x : K) :
    w x = WithTop.map (fun t => (Real.log b / Real.log b') * t) (v x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hlog := congrArg Real.log ((hv x hx).symm.trans (hw x hx))
  rw [Real.log_rpow (zero_lt_one.trans hb), Real.log_rpow (zero_lt_one.trans hb')] at hlog
  rw [← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx),
    ← WithTop.coe_untop₀_of_ne_top (w.ne_top_iff.mpr hx),
    WithTop.map_coe, WithTop.coe_eq_coe]
  rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt (Real.log_pos hb'))]
  nlinarith

/-- For a fixed base greater than one, norm recovery uniquely specifies the real
additive valuation. -/
theorem eq_of_norm_eq_rpow (v w : AddValuation K (WithTop ℝ))
    {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀))
    (hw : ∀ x ≠ 0, ‖x‖ = b ^ (-(w x).untop₀)) : w = v := by
  ext x
  have h := v.eq_map_of_norm_eq_rpow w hb hb hv hw x
  have hid : (fun t : ℝ => (Real.log b / Real.log b) * t) = id := by
    ext t
    simp [ne_of_gt (Real.log_pos hb)]
  rw [hid, WithTop.map_id] at h
  exact h

/-- Under norm recovery with base $`b > 1`, the points of norm $`b^{\sigma}` are exactly those of
valuation $`-\sigma`. Zero lies on neither side. -/
theorem norm_eq_rpow_iff (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {x : K} {σ : ℝ} :
    ‖x‖ = b ^ σ ↔ v x = ((-σ : ℝ) : WithTop ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, map_zero]
    exact iff_of_false (Real.rpow_pos_of_pos (zero_lt_one.trans hb) σ).ne WithTop.top_ne_coe
  rw [hv x hx, Real.rpow_right_inj (zero_lt_one.trans hb) hb.ne',
    ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx), WithTop.coe_eq_coe,
    WithTop.untop₀_coe, neg_eq_iff_eq_neg]

/-- Under norm recovery with base $`b > 1`, the points of norm less than one are exactly those of
positive valuation, zero included. -/
theorem norm_lt_one_iff (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {x : K} : ‖x‖ < 1 ↔ 0 < v x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [hv x hx, ← Real.rpow_zero b, Real.rpow_lt_rpow_left_iff hb, neg_lt_zero,
    ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx), WithTop.coe_pos, WithTop.untop₀_coe]

/-- Under norm recovery with base $`b > 1`, the points of valuation at most {lean}`t` are exactly
those of norm at least $`b^{-t}`. Zero lies on neither side. -/
theorem le_coe_iff_rpow_neg_le_norm (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {x : K} {t : ℝ} :
    v x ≤ t ↔ b ^ (-t) ≤ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [norm_zero, map_zero]
    exact iff_of_false (by simp) (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).not_ge
  rw [hv x hx, Real.rpow_le_rpow_left_iff hb, neg_le_neg_iff,
    ← WithTop.coe_untop₀_of_ne_top (v.ne_top_iff.mpr hx), WithTop.coe_le_coe, WithTop.untop₀_coe]

open Filter Topology in
/-- Under norm recovery with base $`b > 1`, only finitely many terms of a family tending to zero
along the cofinite filter have valuation at most {lean}`t`. -/
theorem finite_setOf_le_of_tendsto_zero (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) {ι : Type*} {d : ι → K}
    (hd : Tendsto d cofinite (𝓝 0)) (t : ℝ) : {i | v (d i) ≤ t}.Finite := by
  have hpos : 0 < b ^ (-t) := Real.rpow_pos_of_pos (zero_lt_one.trans hb) _
  refine (eventually_cofinite.1 ((tendsto_zero_iff_norm_tendsto_zero.1 hd).eventually
    (gt_mem_nhds hpos))).subset fun i hi ↦ ?_
  simpa [v.le_coe_iff_rpow_neg_le_norm hb hv] using hi

/-- A norm that is given by an additive valuation, $`\|x\| = b^{-v x}` for $`x \ne 0` with
$`1 \le b`, is ultrametric. -/
theorem isUltrametricDist (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 ≤ b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) : IsUltrametricDist K := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hxy : x + y = 0
  · simp [hxy]
  have hvxy := v.ne_top_iff.mpr hxy
  have hmin := v.map_add x y
  rw [hv _ hx, hv _ hy, hv _ hxy]
  rcases le_total (v x) (v y) with h | h
  · rw [min_eq_left h] at hmin
    exact le_max_of_le_left (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg (WithTop.untop₀_le_untop₀ hvxy hmin)))
  · rw [min_eq_right h] at hmin
    exact le_max_of_le_right (Real.rpow_le_rpow_of_exponent_le hb
      (neg_le_neg (WithTop.untop₀_le_untop₀ hvxy hmin)))

section OfNorm

section SeminormedRing

variable {R : Type*} [SeminormedRing R]

open scoped Classical in
/-- Auxiliary function $`-\log_b \|x\|` with {lean}`(⊤ : WithTop ℝ)` at elements of norm zero. -/
private noncomputable def negLogbNorm (b : ℝ) (x : R) : WithTop ℝ :=
  if ‖x‖ = 0 then ⊤ else ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ)

private theorem negLogbNorm_of_norm_eq_zero (b : ℝ) {x : R} (hx : ‖x‖ = 0) :
    negLogbNorm b x = ⊤ := by
  simp [negLogbNorm, hx]

private theorem negLogbNorm_of_norm_ne_zero (b : ℝ) {x : R} (hx : ‖x‖ ≠ 0) :
    negLogbNorm b x = ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) := by
  simp [negLogbNorm, hx]

private theorem negLogbNorm_le_negLogbNorm_iff {b : ℝ} (hb : 1 < b) {x y : R} :
    negLogbNorm b x ≤ negLogbNorm b y ↔ ‖y‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ = 0
  · rw [negLogbNorm_of_norm_eq_zero b hx, hx, top_le_iff]
    by_cases hy : ‖y‖ = 0 <;> simp [negLogbNorm, hy, (norm_nonneg y).ge_iff_eq']
  by_cases hy : ‖y‖ = 0
  · simp [negLogbNorm_of_norm_eq_zero b hy, hy]
  rw [negLogbNorm_of_norm_ne_zero b hx, negLogbNorm_of_norm_ne_zero b hy, WithTop.coe_le_coe,
    neg_le_neg_iff, Real.logb_le_logb hb ((norm_nonneg y).lt_of_ne' hy)
      ((norm_nonneg x).lt_of_ne' hx)]

private theorem min_le_negLogbNorm_add [IsUltrametricDist R] {b : ℝ} (hb : 1 < b) (x y : R) :
    min (negLogbNorm b x) (negLogbNorm b y) ≤ negLogbNorm b (x + y) := by
  simp only [min_le_iff, negLogbNorm_le_negLogbNorm_iff hb]
  exact le_max_iff.1 (IsUltrametricDist.norm_add_le_max x y)

private theorem negLogbNorm_mul [NormMulClass R] (b : ℝ) (x y : R) :
    negLogbNorm b (x * y) = negLogbNorm b x + negLogbNorm b y := by
  by_cases hx : ‖x‖ = 0
  · rw [negLogbNorm_of_norm_eq_zero b hx, WithTop.top_add,
      negLogbNorm_of_norm_eq_zero b (by rw [norm_mul, hx, zero_mul])]
  by_cases hy : ‖y‖ = 0
  · rw [negLogbNorm_of_norm_eq_zero b hy, WithTop.add_top,
      negLogbNorm_of_norm_eq_zero b (by rw [norm_mul, hy, mul_zero])]
  rw [negLogbNorm_of_norm_ne_zero b hx, negLogbNorm_of_norm_ne_zero b hy,
    negLogbNorm_of_norm_ne_zero b (by rw [norm_mul]; exact mul_ne_zero hx hy), norm_mul,
    Real.logb_mul hx hy, neg_add, WithTop.coe_add]

variable [IsUltrametricDist R] [NormMulClass R] [NormOneClass R]

/-- The *base-{lean}`b` real additive valuation* $`-\log_b \|x\| = -\log \|x\| / \log b` attached to
a multiplicative ultrametric seminorm with $`\|1\| = 1` and $`1 < b`, taking the value
{lean}`(⊤ : WithTop ℝ)` on elements of norm zero. -/
noncomputable def ofNorm (b : ℝ) (hb : 1 < b) : AddValuation R (WithTop ℝ) :=
  AddValuation.of (negLogbNorm b) (negLogbNorm_of_norm_eq_zero b norm_zero)
    (by simp [negLogbNorm]) (min_le_negLogbNorm_add hb) (negLogbNorm_mul b)

/-- Explicit {tactic}`if`-expression for {name}`AddValuation.ofNorm`. -/
theorem ofNorm_apply {b : ℝ} (hb : 1 < b) (x : R) [Decidable (‖x‖ = 0)] :
    ofNorm b hb x = if ‖x‖ = 0 then ⊤ else ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) := by
  rw [ofNorm, AddValuation.of_apply, negLogbNorm]
  congr

/-- {name}`AddValuation.ofNorm` is {lean}`(⊤ : WithTop ℝ)` precisely on elements of norm zero. -/
@[simp]
theorem ofNorm_eq_top_iff {b : ℝ} (hb : 1 < b) {x : R} :
    ofNorm b hb x = ⊤ ↔ ‖x‖ = 0 := by
  classical
  rw [ofNorm_apply]
  split_ifs with h <;> simp [h]

private theorem ofNorm_of_norm_eq_zero {b : ℝ} (hb : 1 < b) {x : R} (hx : ‖x‖ = 0) :
    ofNorm b hb x = ⊤ :=
  (ofNorm_eq_top_iff hb).2 hx

/-- On an element of nonzero norm, {name}`AddValuation.ofNorm` equals {lean}`-Real.logb b ‖x‖`. -/
theorem ofNorm_of_norm_ne_zero {b : ℝ} (hb : 1 < b) {x : R} (hx : ‖x‖ ≠ 0) :
    ofNorm b hb x = ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) := by
  classical
  simp [ofNorm_apply, hx]

/-- {name}`WithTop.untop₀` of {lean}`AddValuation.ofNorm b hb x` is {lean}`-Real.logb b ‖x‖` for
every {lean}`x`, including elements of norm zero where both sides vanish. -/
@[simp]
theorem untop₀_ofNorm {b : ℝ} (hb : 1 < b) (x : R) :
    (ofNorm b hb x).untop₀ = -Real.logb b ‖x‖ := by
  by_cases hx : ‖x‖ = 0
  · simp [ofNorm_of_norm_eq_zero hb hx, hx]
  · rw [ofNorm_of_norm_ne_zero hb hx, WithTop.untop₀_coe]

/-- At base {lean}`Real.exp 1`, {name}`AddValuation.ofNorm` equals {lean}`-Real.log ‖x‖` on elements
of nonzero norm. -/
theorem ofNorm_exp_one_of_norm_ne_zero {x : R} (hx : ‖x‖ ≠ 0) :
    ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one) x =
      ((-Real.log ‖x‖ : ℝ) : WithTop ℝ) := by
  rw [ofNorm_of_norm_ne_zero _ hx, Real.logb, Real.log_exp, div_one]

/-- At base {lean}`Real.exp 1`, {name}`WithTop.untop₀` of {name}`AddValuation.ofNorm` is
{lean}`-Real.log ‖x‖`. -/
theorem untop₀_ofNorm_exp_one (x : R) :
    (ofNorm (Real.exp 1) (Real.one_lt_exp_iff.2 zero_lt_one) x).untop₀ = -Real.log ‖x‖ := by
  rw [untop₀_ofNorm, Real.logb, Real.log_exp, div_one]

/-- *Norm recovery*: {lean}`ofNorm b hb x` equals the finite value {lean}`t` if and only if
$`\|x\| = b^{-t}`. -/
theorem ofNorm_eq_coe_iff {b : ℝ} (hb : 1 < b) {x : R} {t : ℝ} :
    ofNorm b hb x = t ↔ ‖x‖ = b ^ (-t) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  by_cases hx : ‖x‖ = 0
  · simp [ofNorm_of_norm_eq_zero hb hx, hx, (Real.rpow_pos_of_pos hb0 (-t)).ne]
  · rw [ofNorm_of_norm_ne_zero hb hx, WithTop.coe_eq_coe, neg_eq_iff_eq_neg,
      Real.logb_eq_iff_rpow_eq hb0 hb.ne' ((norm_nonneg x).lt_of_ne' hx), eq_comm]

/-- Every element of nonzero norm recovers its norm as {lean}`b ^ (-(ofNorm b hb x).untop₀)`. -/
theorem norm_eq_rpow_neg_ofNorm {b : ℝ} (hb : 1 < b) {x : R} (hx : ‖x‖ ≠ 0) :
    ‖x‖ = b ^ (-(ofNorm b hb x).untop₀) :=
  (ofNorm_eq_coe_iff hb).1
    (WithTop.coe_untop₀_of_ne_top ((ofNorm_eq_top_iff hb).not.2 hx)).symm

/-- {name}`AddValuation.ofNorm` reverses the order of the norm. -/
theorem ofNorm_le_ofNorm_iff {b : ℝ} (hb : 1 < b) {x y : R} :
    ofNorm b hb x ≤ ofNorm b hb y ↔ ‖y‖ ≤ ‖x‖ := by
  rw [ofNorm, AddValuation.of_apply, AddValuation.of_apply]
  exact negLogbNorm_le_negLogbNorm_iff hb

/-- {name}`AddValuation.ofNorm` strictly reverses the order of the norm. -/
theorem ofNorm_lt_ofNorm_iff {b : ℝ} (hb : 1 < b) {x y : R} :
    ofNorm b hb x < ofNorm b hb y ↔ ‖y‖ < ‖x‖ := by
  rw [lt_iff_not_ge, ofNorm_le_ofNorm_iff hb, not_le]

/-- {lean}`ofNorm b hb x` is at least {lean}`t` if and only if {lean}`x` lies in the closed ball
$`\|x\| \le b^{-t}`. -/
theorem coe_le_ofNorm_iff {b : ℝ} (hb : 1 < b) {x : R} {t : ℝ} :
    (t : WithTop ℝ) ≤ ofNorm b hb x ↔ ‖x‖ ≤ b ^ (-t) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  by_cases hx : ‖x‖ = 0
  · simp [ofNorm_of_norm_eq_zero hb hx, hx, (Real.rpow_pos_of_pos hb0 (-t)).le]
  · rw [ofNorm_of_norm_ne_zero hb hx, WithTop.coe_le_coe, le_neg,
      Real.logb_le_iff_le_rpow hb ((norm_nonneg x).lt_of_ne' hx)]

/-- {lean}`ofNorm b hb x` is at most {lean}`t` if and only if $`b^{-t} \le \|x\|`. -/
theorem ofNorm_le_coe_iff {b : ℝ} (hb : 1 < b) {x : R} {t : ℝ} :
    ofNorm b hb x ≤ t ↔ b ^ (-t) ≤ ‖x‖ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  by_cases hx : ‖x‖ = 0
  · simp [ofNorm_of_norm_eq_zero hb hx, hx, Real.rpow_pos_of_pos hb0 (-t)]
  · rw [ofNorm_of_norm_ne_zero hb hx, WithTop.coe_le_coe, neg_le,
      Real.le_logb_iff_rpow_le hb ((norm_nonneg x).lt_of_ne' hx)]

/-- {lean}`ofNorm b hb x` exceeds {lean}`t` if and only if {lean}`x` lies in the open ball
$`\|x\| < b^{-t}`. -/
theorem coe_lt_ofNorm_iff {b : ℝ} (hb : 1 < b) {x : R} {t : ℝ} :
    (t : WithTop ℝ) < ofNorm b hb x ↔ ‖x‖ < b ^ (-t) := by
  rw [lt_iff_not_ge, ofNorm_le_coe_iff hb, not_le]

/-- Elements of equal norm in any two rings have the same {name}`AddValuation.ofNorm` at base
{lean}`b`. -/
theorem ofNorm_eq_of_norm_eq {S : Type*} [SeminormedRing S] [IsUltrametricDist S]
    [NormMulClass S] [NormOneClass S] {b : ℝ} (hb : 1 < b) {x : R} {y : S} (h : ‖x‖ = ‖y‖) :
    ofNorm b hb x = ofNorm b hb y := by
  classical
  simp only [ofNorm_apply, h]

/-- Changing the base from {lean}`b` to {lean}`b'` scales {name}`AddValuation.ofNorm` by
{lean}`Real.log b / Real.log b'`. -/
theorem ofNorm_eq_map_ofNorm {b b' : ℝ} (hb : 1 < b) (hb' : 1 < b') (x : R) :
    ofNorm b' hb' x = WithTop.map (fun t ↦ (Real.log b / Real.log b') * t) (ofNorm b hb x) := by
  by_cases hx : ‖x‖ = 0
  · simp [ofNorm_of_norm_eq_zero hb hx, ofNorm_of_norm_eq_zero hb' hx]
  rw [ofNorm_of_norm_ne_zero hb hx, ofNorm_of_norm_ne_zero hb' hx, WithTop.map_coe,
    WithTop.coe_eq_coe, Real.logb, Real.logb]
  have hlog : Real.log b ≠ 0 := (Real.log_pos hb).ne'
  field_simp [hlog]

/-- *Comparison with a discrete valuation ring.* Let {lean}`φ : O →+* R` map a discrete valuation
ring into the closed unit ball and an irreducible {lean}`π` to an element of norm $`b^{-1}`, as for
the inclusion of the valuation ring of a discretely valued field with $`b = \|\pi\|^{-1}`. Then
{name}`AddValuation.ofNorm` at base {lean}`b` restricts along {lean}`φ` to the normalised valuation
{lean}`IsDiscreteValuationRing.addVal O`, with its values in {lean}`ℕ∞` read in {lean}`WithTop ℝ`.
-/
theorem ofNorm_map_eq_addVal {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (φ : O →+* R) (hφ : ∀ a, ‖φ a‖ ≤ 1) {b : ℝ} (hb : 1 < b) {π : O} (hπ : Irreducible π)
    (hπb : ‖φ π‖ = b⁻¹) (a : O) :
    ofNorm b hb (φ a) = (IsDiscreteValuationRing.addVal O a).map ((↑) : ℕ → ℝ) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hu : ofNorm b hb (φ u) = ((0 : ℝ) : WithTop ℝ) := by
    rw [ofNorm_eq_coe_iff, neg_zero, Real.rpow_zero]
    exact TauCeti.norm_map_eq_one_of_isUnit hφ u.isUnit
  have hπ' : ofNorm b hb (φ π) = ((1 : ℝ) : WithTop ℝ) := by
    rw [ofNorm_eq_coe_iff, Real.rpow_neg_one, hπb]
  rw [IsDiscreteValuationRing.addVal_def' u hπ n, _root_.map_mul, _root_.map_pow,
    AddValuation.map_mul, AddValuation.map_pow, hu, hπ']
  norm_cast
  simp

end SeminormedRing

section NormedRing

variable {R : Type*} [NormedRing R] [IsUltrametricDist R] [NormMulClass R] [NormOneClass R]

/-- On a nonzero element of a normed ring, {name}`AddValuation.ofNorm` equals
{lean}`-Real.logb b ‖x‖`. -/
theorem ofNorm_of_ne_zero {b : ℝ} (hb : 1 < b) {x : R} (hx : x ≠ 0) :
    ofNorm b hb x = ((-Real.logb b ‖x‖ : ℝ) : WithTop ℝ) :=
  ofNorm_of_norm_ne_zero hb (norm_ne_zero_iff.2 hx)

/-- On a nonzero element of a normed ring, {lean}`‖x‖ = b ^ (-(ofNorm b hb x).untop₀)`. -/
theorem norm_eq_rpow_neg_ofNorm_of_ne_zero {b : ℝ} (hb : 1 < b) {x : R} (hx : x ≠ 0) :
    ‖x‖ = b ^ (-(ofNorm b hb x).untop₀) :=
  norm_eq_rpow_neg_ofNorm hb (norm_ne_zero_iff.2 hx)

end NormedRing

/-- A real additive valuation on a normed division ring recovering the norm with base $`b > 1`
equals {lean}`AddValuation.ofNorm (R := K) b hb`. -/
theorem eq_ofNorm_of_norm_eq_rpow {K : Type*} [NormedDivisionRing K] [IsUltrametricDist K]
    (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) : v = ofNorm b hb :=
  eq_of_norm_eq_rpow (ofNorm b hb) v hb (fun _ ↦ norm_eq_rpow_neg_ofNorm_of_ne_zero hb) hv

section NormedAlgebra

variable {K A : Type*} [NormedField K]
  [SeminormedRing A] [IsUltrametricDist A] [NormMulClass A] [NormOneClass A] [NormedAlgebra K A]

/-- On a normed {lean}`K`-algebra {lean}`A` with multiplicative ultrametric seminorm and
$`\|1\| = 1`, {name}`AddValuation.ofNorm` restricts on {lean}`K` to {name}`AddValuation.ofNorm`. -/
@[simp]
theorem ofNorm_algebraMap [IsUltrametricDist K] {b : ℝ} (hb : 1 < b) (c : K) :
    ofNorm (R := A) b hb (algebraMap K A c) = ofNorm b hb c :=
  ofNorm_eq_of_norm_eq hb (norm_algebraMap' A c)

/-- Pulling {name}`AddValuation.ofNorm` on a normed {lean}`K`-algebra {lean}`A` back to {lean}`K`
gives {name}`AddValuation.ofNorm` on {lean}`K`. -/
@[simp]
theorem comap_ofNorm [IsUltrametricDist K] {b : ℝ} (hb : 1 < b) :
    (ofNorm (R := A) b hb).comap (algebraMap K A) = ofNorm b hb :=
  AddValuation.ext (ofNorm_algebraMap hb)

/-- On a normed {lean}`K`-algebra {lean}`A` with multiplicative ultrametric seminorm and
$`\|1\| = 1`, {name}`AddValuation.ofNorm` restricts on {lean}`K` to any real additive valuation
{lean}`v` recovering the norm of {lean}`K` at base {lean}`b`. -/
theorem ofNorm_algebraMap_eq (v : AddValuation K (WithTop ℝ)) {b : ℝ} (hb : 1 < b)
    (hv : ∀ x ≠ 0, ‖x‖ = b ^ (-(v x).untop₀)) (c : K) :
    ofNorm (R := A) b hb (algebraMap K A c) = v c := by
  have : IsUltrametricDist K := v.isUltrametricDist hb.le hv
  rw [ofNorm_algebraMap hb c, ← v.eq_ofNorm_of_norm_eq_rpow hb hv]

end NormedAlgebra

end OfNorm

end AddValuation
