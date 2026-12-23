/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Lp
public import TauCeti.Analysis.OperatorIdeal.SymmetricGauge.Weighted
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Asymptotics.Sum.Rpow
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lorentz gauges

For a real exponent $`p \ge 1` the weights $`(j + 1)^{1 / p - 1}` are antitone with first term $`1`.
Their weighted symmetric gauge ({name}`TauCeti.SymmetricGauge.weightedGauge`) is the *Lorentz gauge*
{forward_lean}`TauCeti.SymmetricGauge.lorentzGauge p`, whose operator ideal is the Lorentz ideal
$`L^{p,1}`. The Lorentz gauges decrease as $`p` grows, and at $`p = 1` every weight is $`1`, so the
Lorentz gauge is the $`\mathcal{l}^1` gauge
({forward (full := TauCeti.SymmetricGauge.lorentzGauge_one)}`lorentzGauge_one`).

On an antitone sequence the Lorentz gauge interpolates between the $`\mathcal{l}^1` sum and the
first term: cutting the series after $`N = \lfloor (\sum_j a_j) / a_0 \rfloor` terms, the head is at
most $`p N^{1/p} a 0` and the tail at most $`(N + 1)^{1/p - 1} \sum_j a(j)`, which are at most $`p`
times and once $`(\sum_j a(j))^{1/p} (a(0))^{1 - 1/p}` respectively.

## Main definitions

* {forward}`TauCeti.SymmetricGauge.lorentzGauge`: the Lorentz gauge
  $`\sum_j (j + 1)^{1/p - 1} a^*_j`.

## Main results

* {forward}`TauCeti.SymmetricGauge.sum_range_lorentzWeight_le`: the first $`N` Lorentz weights sum
  to at most $`p N^{1/p}`.
* {forward}`TauCeti.SymmetricGauge.not_summable_lorentzWeight`: the Lorentz weights are not
  summable.
* {forward}`TauCeti.SymmetricGauge.extend_lorentzGauge`: on antitone sequences the extended Lorentz
  gauge is the weighted series.
* {forward}`TauCeti.SymmetricGauge.lorentzGauge_le_of_le`,
  {forward}`TauCeti.SymmetricGauge.extend_lorentzGauge_le_of_le`: the Lorentz gauges decrease in
  $`p`.
* {forward}`TauCeti.SymmetricGauge.lorentzGauge_one`: the Lorentz gauge at $`p = 1` is the
  $`\mathcal{l}^1` gauge.
* {forward}`TauCeti.SymmetricGauge.extend_lorentzGauge_le_tsum_rpow_mul_rpow`: on an antitone
  sequence $`a` the extended Lorentz gauge is at most
  $`(p + 1) (\sum_j a(j))^{1/p} (a(0))^{1 - 1/p}`, the trace-class interpolation estimate for
  $`L^{p,1}`.

## References

* D. Voiculescu, _Some results on norm-ideal perturbations of Hilbert space operators_,
  J. Operator Theory 2 (1979), §1, for the ideals $`L^{p,1}`.
-/

public section

open scoped NNReal ENNReal

namespace TauCeti.SymmetricGauge

/-! ### The Lorentz gauges -/

/-- The Lorentz weights $`(j + 1)^{1 / p - 1}` are antitone for $`p \ge 1`. -/
theorem antitone_lorentzWeight {p : ℝ} (hp : 1 ≤ p) :
    Antitone fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1) := fun i j hij ↦
  NNReal.rpow_le_rpow_of_nonpos (by positivity) (by gcongr)
    (sub_nonpos.2 (div_le_one_of_le₀ hp (zero_le_one.trans hp)))

/-- A Lorentz weight $`(j + 1)^{1 / p - 1}`, coerced to $`\mathbb{R}\ge0\infty`, is
{name}`ENNReal.ofReal` of the same real power. -/
theorem coe_lorentzWeight_eq_ofReal (p : ℝ) (j : ℕ) :
    ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) =
      ENNReal.ofReal (((j : ℝ) + 1) ^ (1 / p - 1)) := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_rpow]
  norm_cast

/-- *The first {lean}`N` Lorentz weights* sum to at most $`p N^{1/p}`:
$`\sum_{j<N} (j + 1)^{1 / p - 1} \le p N^{1/p}`. -/
theorem sum_range_lorentzWeight_le {p : ℝ} (hp : 1 ≤ p) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h := TauCeti.sum_range_add_one_rpow_le (α := 1 / p - 1)
    (by linarith [one_div_pos.2 hp0]) (sub_nonpos.2 (div_le_one_of_le₀ hp hp0.le)) N
  simp only [coe_lorentzWeight_eq_ofReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
  exact ENNReal.ofReal_le_ofReal (by simpa [div_div_eq_mul_div, mul_comm] using h)

/-- The Lorentz weights $`(j + 1)^{1 / p - 1}` are not summable for $`p \ge 1`: the exponent
$`1 / p - 1` is greater than $`-1`. -/
theorem not_summable_lorentzWeight {p : ℝ} (hp : 1 ≤ p) :
    ¬Summable fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1) := by
  rw [← NNReal.summable_coe]
  push_cast
  have hp' : -1 < 1 / p - 1 := by linarith [one_div_pos.2 (zero_lt_one.trans_le hp)]
  exact_mod_cast (summable_nat_add_iff 1 (f := fun n : ℕ ↦ (n : ℝ) ^ (1 / p - 1))).not.2
    (Real.summable_nat_rpow.not.2 hp'.not_gt)

/-- The Lorentz weights decrease in the exponent: for $`1 \le p \le q`,
$`(j + 1)^{1 / q - 1} \le (j + 1)^{1 / p - 1}`. -/
theorem lorentzWeight_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q) (j : ℕ) :
    ((j : ℝ≥0) + 1) ^ (1 / q - 1) ≤ ((j : ℝ≥0) + 1) ^ (1 / p - 1) :=
  -- The base `j + 1` is at least `1` and the exponent `1 / q - 1` is at most `1 / p - 1`.
  NNReal.rpow_le_rpow_of_exponent_le (by simp) (by gcongr)

/-- The *Lorentz gauge* of a real exponent $`p \ge 1`: the weighted symmetric gauge of the weights
$`(j + 1)^{1 / p - 1}`, so that $`a \mapsto \sum_j (j + 1)^{1/p - 1} a^*_j`. Applied to
approximation numbers it gives the norm of the Lorentz ideal $`L^{p,1}`. -/
noncomputable def lorentzGauge (p : ℝ) (hp : 1 ≤ p) : SymmetricGauge :=
  weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1)) (antitone_lorentzWeight hp) (by simp)

/-- The Lorentz gauge is the weighted gauge of the Lorentz weights $`(j + 1)^{1 / p - 1}`. -/
theorem lorentzGauge_def (p : ℝ) (hp : 1 ≤ p) :
    lorentzGauge p hp = weightedGauge (fun j : ℕ ↦ ((j : ℝ≥0) + 1) ^ (1 / p - 1))
      (antitone_lorentzWeight hp) (by simp) := (rfl)

/-- The Lorentz gauge is the supremum over permutations $`\sigma` of $`\mathbb{N}` of the weighted
sums $`\sum_n (\sigma(n) + 1)^{1/p - 1} a(n)`. -/
theorem lorentzGauge_apply (p : ℝ) (hp : 1 ≤ p) (a : ℕ →₀ ℝ≥0) :
    lorentzGauge p hp a =
      ⨆ σ : Equiv.Perm ℕ, a.sum fun n x ↦ (((σ n : ℕ) : ℝ≥0) + 1) ^ (1 / p - 1) * x :=
  weightedGauge_apply _ _ a

/-- *The Lorentz gauge of an antitone sequence* is the series
{lean}`∑' j, (j + 1) ^ (1 / p - 1) * a j`, including when it is infinite. -/
theorem extend_lorentzGauge (p : ℝ) (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞} (ha : Antitone a) :
    (lorentzGauge p hp).extend a = ∑' j : ℕ, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a j :=
  extend_weightedGauge _ _ ha

/-- *The Lorentz gauges decrease in the exponent.* For $`1 \le p \le q`, the Lorentz {lean}`q` gauge
of a finitely supported sequence is at most its Lorentz {lean}`p` gauge. -/
theorem lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ →₀ ℝ≥0) : lorentzGauge q hq a ≤ lorentzGauge p hp a :=
  weightedGauge_mono _ _ _ _ (lorentzWeight_le_of_le hp hpq) a

/-- *The extended Lorentz gauges decrease in the exponent.* For $`1 \le p \le q` and every sequence
{lean}`a`, the extended Lorentz {lean}`q` gauge of {lean}`a` is at most its extended Lorentz
{lean}`p` gauge. -/
theorem extend_lorentzGauge_le_of_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≤ q)
    (a : ℕ → ℝ≥0∞) : (lorentzGauge q hq).extend a ≤ (lorentzGauge p hp).extend a :=
  extend_weightedGauge_mono _ _ _ _ (lorentzWeight_le_of_le hp hpq) a

/-- *The Lorentz gauge at $`p = 1` is the $`\mathcal{l}^1` gauge*: every Lorentz weight equals $`1`.
-/
theorem lorentzGauge_one : lorentzGauge 1 le_rfl = lpGauge 1 le_rfl := by
  ext a
  rw [lorentzGauge_apply, lpGauge_apply]
  simp only [div_one, sub_self, NNReal.rpow_zero, one_mul, NNReal.rpow_one, ciSup_const]

/-! ### The trace-class interpolation estimate -/

/-- *Splitting the Lorentz series.* For an antitone sequence {lean}`a` and any cut {lean}`N`, the
Lorentz series $`\sum_j (j + 1)^{1/p - 1} a(j)` is at most
$`p N^{1/p} a(0) + (N + 1)^{1/p - 1} \sum_j a(j)`: the first {lean}`N` weights sum to at most
$`p N^{1/p}` against terms at most {lean}`a 0`, and every later weight is at most
$`(N + 1)^{1/p - 1}`. -/
private theorem tsum_lorentzWeight_mul_le_add {p : ℝ} (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞}
    (ha : Antitone a) (N : ℕ) :
    ∑' j : ℕ, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a j ≤
      ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * a 0 +
        ENNReal.ofReal (((N : ℝ) + 1) ^ (1 / p - 1)) * ∑' j, a j := by
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := N)]
  gcongr ?_ + ?_
  · -- The head: `N` terms, each at most `a 0`, against weights summing to at most `p N^(1/p)`.
    calc ∑ j ∈ Finset.range N, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a j
        ≤ ∑ j ∈ Finset.range N, ((((j : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a 0 := by
          gcongr with j
          exact ha (Nat.zero_le j)
      _ ≤ ENNReal.ofReal (p * (N : ℝ) ^ (1 / p)) * a 0 := by
          rw [← Finset.sum_mul]
          gcongr
          exact sum_range_lorentzWeight_le hp N
  · -- The tail: every weight is at most the `N`-th one, and the shifted sum is at most the sum.
    calc ∑' j, ((((((j + N : ℕ) : ℝ≥0) + 1) ^ (1 / p - 1)) : ℝ≥0) : ℝ≥0∞) * a (j + N)
        ≤ ∑' j, ((((N : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * a (j + N) :=
          tsum_le_tsum fun j ↦ mul_le_mul_of_nonneg_right
            (ENNReal.coe_le_coe.2 (antitone_lorentzWeight hp (Nat.le_add_left N j))) zero_le
      _ = ((((N : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * ∑' j, a (j + N) :=
          ENNReal.tsum_mul_left
      _ ≤ ((((N : ℝ≥0) + 1) ^ (1 / p - 1) : ℝ≥0) : ℝ≥0∞) * ∑' j, a j :=
          mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_injective (add_left_injective N) a)
            zero_le
      _ = ENNReal.ofReal (((N : ℝ) + 1) ^ (1 / p - 1)) * ∑' j, a j := by
          rw [coe_lorentzWeight_eq_ofReal]

/-- *Choice of the cut.* For $`0 < m \le s` and the cut $`N = \lfloor s / m\rfloor_+`, the split
bound $`p N^{1/p} m + (N + 1)^{1/p - 1} s` is at most $`(p + 1) s^{1/p} m^{1 - 1/p}`. -/
private theorem mul_floor_rpow_add_le {p m s : ℝ} (hp : 1 ≤ p) (hm : 0 < m) (hms : m ≤ s) :
    p * (⌊s / m⌋₊ : ℝ) ^ (1 / p) * m + ((⌊s / m⌋₊ : ℝ) + 1) ^ (1 / p - 1) * s ≤
      (p + 1) * s ^ (1 / p) * m ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hs : 0 < s := hm.trans_le hms
  have ht : 0 < s / m := div_pos hs hm
  -- Both parts are at most `(s / m)^(1/p) m = s^(1/p) m^(1 - 1/p)`.
  have hkey : (s / m) ^ (1 / p) * m = s ^ (1 / p) * m ^ (1 - 1 / p) := by
    rw [Real.div_rpow hs.le hm.le, Real.rpow_sub hm, Real.rpow_one]
    field_simp
  have h₁ : (⌊s / m⌋₊ : ℝ) ^ (1 / p) ≤ (s / m) ^ (1 / p) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht.le) (one_div_pos.2 hp0).le
  have h₂ : ((⌊s / m⌋₊ : ℝ) + 1) ^ (1 / p - 1) ≤ (s / m) ^ (1 / p - 1) :=
    Real.rpow_le_rpow_of_nonpos ht (Nat.lt_floor_add_one _).le
      (sub_nonpos.2 (div_le_one_of_le₀ hp hp0.le))
  have h₃ : (s / m) ^ (1 / p - 1) * s = (s / m) ^ (1 / p) * m := by
    rw [Real.rpow_sub_one ht.ne']
    field_simp
  calc p * (⌊s / m⌋₊ : ℝ) ^ (1 / p) * m + ((⌊s / m⌋₊ : ℝ) + 1) ^ (1 / p - 1) * s
      ≤ p * (s / m) ^ (1 / p) * m + (s / m) ^ (1 / p - 1) * s := by gcongr
    _ = (p + 1) * s ^ (1 / p) * m ^ (1 - 1 / p) := by rw [h₃, mul_assoc (p + 1), ← hkey]; ring

/-- *The trace-class interpolation estimate for the Lorentz gauge.* For $`p \ge 1` and an antitone
sequence {lean}`a`, the extended Lorentz gauge is at most
$`(p + 1) (\sum_j a(j))^{1/p} (a(0))^{1 - 1/p}`. Applied to approximation numbers this bounds
$`\|T\|_{p,1}` by $`(p + 1) \|T\|_1^{1/p} \|T\|^{1 - 1/p}`.
-/
theorem extend_lorentzGauge_le_tsum_rpow_mul_rpow (p : ℝ) (hp : 1 ≤ p) {a : ℕ → ℝ≥0∞}
    (ha : Antitone a) :
    (lorentzGauge p hp).extend a ≤
      ENNReal.ofReal (p + 1) * (∑' j, a j) ^ (1 / p) * a 0 ^ (1 - 1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have h1p : 0 < 1 / p := one_div_pos.2 hp0
  have h0S : a 0 ≤ ∑' j, a j := le_tsum a 0
  rw [extend_lorentzGauge p hp ha]
  rcases eq_zero_or_pos (a 0) with h0 | h0
  · -- A vanishing first term forces every term to vanish.
    have hzero (j : ℕ) : a j = 0 := le_antisymm (h0 ▸ ha (Nat.zero_le j)) bot_le
    simp [hzero]
  by_cases hS : ∑' j, a j = ∞
  · -- An infinite sum with a nonzero first term makes the right-hand side infinite.
    refine le_top.trans_eq ?_
    rw [hS, ENNReal.top_rpow_of_pos h1p, ENNReal.mul_top (by simpa using hp0.trans (lt_add_one p)),
      ENNReal.top_mul]
    rw [Ne, ENNReal.rpow_eq_zero_iff]
    push Not
    exact ⟨fun h ↦ absurd h h0.ne', fun _ ↦ sub_nonneg.2 (div_le_one_of_le₀ hp hp0.le)⟩
  have h0top : a 0 ≠ ∞ := ne_top_of_le_ne_top hS h0S
  set m := (a 0).toReal
  set s := (∑' j, a j).toReal
  have hm : 0 < m := ENNReal.toReal_pos h0.ne' h0top
  have hms : m ≤ s := ENNReal.toReal_mono hS h0S
  -- Transfer the real inequality `mul_floor_rpow_add_le` through `ENNReal.ofReal`.
  have hlhs : ENNReal.ofReal (p * (⌊s / m⌋₊ : ℝ) ^ (1 / p)) * a 0 +
      ENNReal.ofReal (((⌊s / m⌋₊ : ℝ) + 1) ^ (1 / p - 1)) * ∑' j, a j =
        ENNReal.ofReal
          (p * (⌊s / m⌋₊ : ℝ) ^ (1 / p) * m + ((⌊s / m⌋₊ : ℝ) + 1) ^ (1 / p - 1) * s) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := p * _) (by positivity), ENNReal.ofReal_mul (p := (_ + 1) ^ _)
        (by positivity), ENNReal.ofReal_toReal h0top, ENNReal.ofReal_toReal hS]
  have hrhs : ENNReal.ofReal (p + 1) * (∑' j, a j) ^ (1 / p) * a 0 ^ (1 - 1 / p) =
      ENNReal.ofReal ((p + 1) * s ^ (1 / p) * m ^ (1 - 1 / p)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (hm.trans_le hms).le h1p.le, ← ENNReal.ofReal_rpow_of_pos hm,
      ENNReal.ofReal_toReal h0top, ENNReal.ofReal_toReal hS]
  refine (tsum_lorentzWeight_mul_le_add hp ha ⌊s / m⌋₊).trans ?_
  rw [hlhs, hrhs]
  exact ENNReal.ofReal_le_ofReal (mul_floor_rpow_add_le hp hm hms)

end TauCeti.SymmetricGauge
