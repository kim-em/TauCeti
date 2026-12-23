/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Basic.Real.ConjExponents
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.SpecialFunctions.Pow.Absorb
import TauCeti.Topology.ContinuousOn.CompactDomination
import scripts.DocRoles

set_option doc.verso true

/-!
# A uniform strict power mean inequality

For $`1 \le q` and nonnegative $`s`, $`t`, the power mean inequality
$`(s + t)^q \le 2^{q - 1} \cdot (s^q + t^q)` is {name}`NNReal.rpow_add_le_mul_rpow_add_rpow`. So
$`u^q \le 2^{q - 1} \cdot (s^q + t^q)` for every $`0 \le u \le s + t`. For $`1 < q` this inequality
for $`u^q` is strict unless $`s = t` and $`u = s + t`: if $`s \ne t`, by strict convexity of
$`t \mapsto t^q`, and if $`u < s + t`, because $`t \mapsto t^q` is strictly increasing.

The improvement is uniform once $`u` is bounded away from $`2 \cdot s`: for each $`0 < \delta` there
is $`\kappa > 0` with $`u^q \le (1 - \kappa) \cdot 2^{q - 1} \cdot (s^q + t^q)` whenever $`0 \le s`,
$`0 \le t`, $`0 \le u \le s + t` and $`u \le (2 - \delta) \cdot s`. Since
$`(2 - \delta) \cdot s \le s` for $`\delta \ge 1`, it is enough to treat $`0 < \delta \le 1`. The
right-hand side is symmetric in $`s` and $`t`, and the cutoff is not, but it survives passing to the
larger scale: if $`s \le t`, then $`u \le (2 - \delta) \cdot s \le (2 - \delta) \cdot t` because
$`2 - \delta \ge 0`. So it is enough to treat $`t \le s`. If $`s = 0`, then $`t = u = 0` and both
sides vanish. Otherwise, rescaling to $`s = 1`, the strict inequality holds at
$`u = \min (1 + r) (2 - \delta)` for every ratio $`r = t / s \in [0, 1]`: by strict convexity when
$`r < 1`, and because $`2 - \delta < 2` when $`r = 1`. Compactness of $`[0, 1]` makes the gap a
uniform fraction of the right-hand side. This is the scalar step of
{name (scope := "TauCeti.Analysis.Convex.Uniform.Rpow")}`TauCeti.exists_forall_norm_add_rpow_le`: in
a uniformly convex space, the power mean inequality for $`\|a + b\|^q` improves by a uniform factor
below $`1` when $`a` and $`b` are separated relative to their size,
$`\eta (\|a\|^q + \|b\|^q) \le \|a - b\|^q` with $`\eta > 0`. Without such a relative separation
there is no uniform improvement.

## Main results

* {forward}`Real.rpow_add_le_mul_rpow_add_rpow`: the power mean inequality
  $`(s + t)^q \le 2^{q - 1} \cdot (s^q + t^q)` for $`1 \le q`, $`0 \le s` and $`0 \le t`, in
  $`\mathbb{R}`.
* {forward}`Real.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`: the bound
  $`(s + t)^q \le 2^{\max q 1 - 1} \cdot (s^q + t^q)`, valid for every $`0 \le q`.
* {forward}`Real.rpow_le_mul_rpow_add_rpow_of_le_add`: hence
  $`u^q \le 2^{q - 1} \cdot (a^q \cdot x^q + b^q \cdot y^q)` whenever $`0 \le u \le a x + b y`, for
  nonnegative $`a`, $`b`, $`x` and $`y`.
* {forward}`Real.rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add`:
  $`u^q < 2^{q - 1} \cdot (s^q + t^q)` for $`1 < q`, $`0 \le s`, $`0 \le t` and
  $`0 \le u \le s + t`, when $`s \ne t` or $`u < s + t`.
* {forward}`Real.exists_rpow_le_of_le_add_of_le_two_sub_mul`: for $`1 < q` and $`0 < \delta` there
  is $`\kappa > 0` with $`u^q \le (1 - \kappa) \cdot 2^{q - 1} \cdot (s^q + t^q)` whenever
  $`0 \le s`, $`0 \le t`, $`0 \le u \le s + t` and $`u \le (2 - \delta) \cdot s`.
* {forward}`Real.le_mul_sum_rpow_rpow_of_le_sum_mul`: for Hölder conjugates $`r` and $`q`, the
  bounds $`S \le \sum_i a(i) b(i)` and $`\sum_i b(i)^r \le c \cdot S^{r - 1}` give
  $`S \le c \cdot \left(\sum_i a(i)^q\right)^{r - 1}`, by Hölder's inequality and absorbing the
  resulting power of $`S`.
* {forward}`ENNReal.le_two_rpow_mul_add_of_rpow_le`: for $`0 < \rho \le 1`, the $`\rho`-triangle
  inequality $`c^{\rho} \le a^{\rho} + b^{\rho}` in $`\mathbb{R}\ge0\infty` gives
  $`c \le 2^{\rho^{-1} - 1} \cdot (a + b)`, by the power mean inequality
  {name}`ENNReal.rpow_add_le_mul_rpow_add_rpow` with the exponent $`\rho^{-1} \ge 1`.
-/

public section

namespace Real

/-- *The power mean inequality for two reals.* For $`1 \le q`, $`0 \le s` and $`0 \le t`,
$`(s + t)^q \le 2^{q - 1} \cdot (s^q + t^q)`. This is {name}`NNReal.rpow_add_le_mul_rpow_add_rpow`
in $`\mathbb{R}`. -/
theorem rpow_add_le_mul_rpow_add_rpow {q s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hq : 1 ≤ q) :
    (s + t) ^ q ≤ 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow ⟨s, hs⟩ ⟨t, ht⟩ hq

/-- *The power mean inequality for every nonnegative exponent.* For $`0 \le q`, $`0 \le s` and
$`0 \le t`, {lean}`(s + t) ^ q ≤ 2 ^ (max q 1 - 1) * (s ^ q + t ^ q)`. For $`1 \le q` this is
{name}`Real.rpow_add_le_mul_rpow_add_rpow`, and for $`q \le 1` the constant is $`1` and this is
Mathlib's {name}`Real.rpow_add_le_add_rpow`. This is the real form of
{name (scope := "TauCeti.Analysis.SpecialFunctions.Pow.NNReal")}`ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow`.
-/
theorem rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow {q s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hq : 0 ≤ q) : (s + t) ^ q ≤ 2 ^ (max q 1 - 1) * (s ^ q + t ^ q) := by
  rcases le_total 1 q with h | h
  · rw [max_eq_left h]
    exact rpow_add_le_mul_rpow_add_rpow hs ht h
  · rw [max_eq_right h, sub_self, rpow_zero, one_mul]
    exact rpow_add_le_add_rpow hs ht hq h

/-- *The power mean inequality below a weighted sum.* For $`1 \le q`, nonnegative {lean}`a`,
{lean}`b`, {lean}`x` and {lean}`y`, and $`0 \le u \le a x + b y`,
$`u^q \le 2^{q - 1} \cdot (a^q \cdot x^q + b^q \cdot y^q)`. -/
theorem rpow_le_mul_rpow_add_rpow_of_le_add {q u a b x y : ℝ} (hq : 1 ≤ q) (hu : 0 ≤ u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : u ≤ a * x + b * y) :
    u ^ q ≤ 2 ^ (q - 1) * (a ^ q * x ^ q + b ^ q * y ^ q) := by
  rw [← mul_rpow ha hx, ← mul_rpow hb hy]
  exact (rpow_le_rpow hu h (zero_le_one.trans hq)).trans
    (rpow_add_le_mul_rpow_add_rpow (mul_nonneg ha hx) (mul_nonneg hb hy) hq)

/-- *A strict power mean inequality.* For $`1 < q`, $`0 \le s`, $`0 \le t` and $`0 \le u \le s + t`,
$`u^q < 2^{q - 1} \cdot (s^q + t^q)` unless $`s = t` and $`u = s + t`. -/
theorem rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add (u : ℝ) {q s t : ℝ} (hq : 1 < q)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hu : 0 ≤ u) (hus : u ≤ s + t) (hne : s ≠ t ∨ u < s + t) :
    u ^ q < 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  have hq0 : 0 < q := by linarith
  rcases eq_or_ne s t with rfl | hst
  · -- Equal inputs: then `u < s + s`, and the power mean inequality finishes.
    calc u ^ q < (s + s) ^ q := rpow_lt_rpow hu (hne.resolve_left fun h ↦ h rfl) hq0
      _ ≤ 2 ^ (q - 1) * (s ^ q + s ^ q) := rpow_add_le_mul_rpow_add_rpow hs hs hq.le
  · -- Distinct inputs: strict convexity at the midpoint `(s + t) / 2`.
    have hstrict := (strictConvexOn_rpow hq).2 (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht) hst
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    calc u ^ q ≤ (s + t) ^ q := rpow_le_rpow hu hus hq0.le
      _ = 2 ^ q * (1 / 2 * s + 1 / 2 * t) ^ q := by
        rw [← mul_rpow zero_le_two (by positivity)]
        ring_nf
      _ < 2 ^ q * (1 / 2 * s ^ q + 1 / 2 * t ^ q) := by gcongr
      _ = 2 ^ (q - 1) * (s ^ q + t ^ q) := by
        rw [rpow_sub_one two_ne_zero]
        ring

/-- The normalized gap behind {forward}`Real.exists_rpow_le_of_le_add_of_le_two_sub_mul`: for
$`1 < q` and $`0 < \delta \le 2`, at $`s = 1` and $`t = r \in [0, 1]`, the {lean}`q`-th power of the
largest admissible $`u = \min (1 + r) (2 - \delta)` is a uniform fraction below the power mean
bound. -/
private theorem exists_min_rpow_le_one_sub_mul {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ)
    (hδ2 : δ ≤ 2) :
    ∃ κ, 0 < κ ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1,
      min (1 + r) (2 - δ) ^ q ≤ (1 - κ) * (2 ^ (q - 1) * (1 + r ^ q)) := by
  have hq0 : 0 < q := by linarith
  set f : ℝ → ℝ := fun r ↦ 2 ^ (q - 1) * (1 + r ^ q)
  set m : ℝ → ℝ := fun r ↦ min (1 + r) (2 - δ)
  -- Pointwise the bound `f r` strictly exceeds `m r ^ q`, so the gap is positive.
  have hgap (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) : m r ^ q < f r := by
    have hne : (1 : ℝ) ≠ r ∨ m r < 1 + r :=
      (ne_or_eq 1 r).imp_right fun h ↦ (min_le_right _ _).trans_lt (by linarith)
    have h := (m r).rpow_lt_mul_rpow_add_rpow_of_le_add_of_ne_or_lt_add hq zero_le_one hr.1
      (le_min (by linarith [hr.1]) (by linarith)) (min_le_left _ _) hne
    rwa [one_rpow] at h
  have := continuous_rpow_const hq0.le
  have hfc : Continuous f := by fun_prop
  have hmc : Continuous fun r ↦ m r ^ q := by fun_prop
  -- On the compact `[0, 1]`, `f` is dominated by a multiple `A` of the gap.
  obtain ⟨A, hA, hAf⟩ := isCompact_Icc.exists_pos_forall_lt_mul hfc.continuousOn
    (hfc.sub hmc).continuousOn (fun r hr ↦ (sub_pos.2 (hgap r hr)).le)
    (fun r hr h0 ↦ absurd h0 (sub_pos.2 (hgap r hr)).ne')
  refine ⟨A⁻¹, inv_pos.2 hA, fun r hr ↦ ?_⟩
  have h : A⁻¹ * f r < f r - m r ^ q := by
    rw [inv_mul_lt_iff₀ hA]
    exact hAf r hr
  have h' : m r ^ q ≤ (1 - A⁻¹) * f r := by linarith
  simpa only [m, f] using h'

/-- *A uniform strict power mean inequality.* For $`1 < q` and $`0 < \delta` there is $`\kappa > 0`
such that $`u^q \le (1 - \kappa) \cdot 2^{q - 1} \cdot (s^q + t^q)` whenever $`0 \le s`, $`0 \le t`
and $`0 \le u \le \min(s + t, (2 - \delta) \cdot s)`. This is the scalar part of
{name (scope := "TauCeti.Analysis.Convex.Uniform.Rpow")}`TauCeti.exists_forall_norm_add_rpow_le`. -/
theorem exists_rpow_le_of_le_add_of_le_two_sub_mul {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) :
    ∃ κ, 0 < κ ∧ ∀ s t u : ℝ, 0 ≤ s → 0 ≤ t → 0 ≤ u → u ≤ s + t → u ≤ (2 - δ) * s →
      u ^ q ≤ (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q) := by
  -- For `δ > 1` the bound `u ≤ (2 - δ) * s` implies the case `δ = 1`.
  wlog hδ1 : δ ≤ 1 generalizing δ
  · obtain ⟨κ, hκ, h⟩ := this one_pos le_rfl
    refine ⟨κ, hκ, fun s t u hs ht hu hus hu2 ↦ h s t u hs ht hu hus ?_⟩
    nlinarith [not_le.1 hδ1]
  have hq0 : 0 < q := by linarith
  obtain ⟨κ, hκ, hgap⟩ := exists_min_rpow_le_one_sub_mul hq hδ (by linarith)
  refine ⟨κ, hκ, fun s t u hs ht hu hus hu2 ↦ ?_⟩
  -- The bound is symmetric in `s` and `t`, and `u ≤ (2 - δ) * s` persists when `s` grows.
  wlog hts : t ≤ s generalizing s t
  · have hst := (not_le.1 hts).le
    have h := this t s ht hs (by linarith)
      (hu2.trans (mul_le_mul_of_nonneg_left hst (by linarith))) hst
    rwa [add_comm (t ^ q)] at h
  rcases hs.eq_or_lt with rfl | hs
  · obtain rfl : t = 0 := le_antisymm hts ht
    obtain rfl : u = 0 := le_antisymm (by simpa using hus) hu
    simp [zero_rpow hq0.ne']
  -- Rescale to `s = 1` with ratio `r = t / s ∈ [0, 1]`.
  set r := t / s with hr_def
  have hr : r ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht hs.le, div_le_one_of_le₀ hts hs.le⟩
  have hv : u / s ≤ min (1 + r) (2 - δ) := by
    refine le_min ?_ ?_ <;> rw [div_le_iff₀ hs]
    · rw [hr_def, add_mul, div_mul_cancel₀ _ hs.ne', one_mul]
      exact hus
    · linarith
  have hsq : 0 < s ^ q := rpow_pos_of_pos hs q
  calc u ^ q = s ^ q * (u / s) ^ q := by
        rw [div_rpow hu hs.le, mul_div_cancel₀ _ hsq.ne']
    _ ≤ s ^ q * min (1 + r) (2 - δ) ^ q :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow (div_nonneg hu hs.le) hv hq0.le) hsq.le
    _ ≤ s ^ q * ((1 - κ) * (2 ^ (q - 1) * (1 + r ^ q))) :=
        mul_le_mul_of_nonneg_left (hgap r hr) hsq.le
    _ = (1 - κ) * 2 ^ (q - 1) * (s ^ q + t ^ q) := by
        rw [hr_def, div_rpow ht hs.le]
        field_simp

/-- *Absorbing Hölder's inequality for finite sums.* Let {lean}`r` and {lean}`q` be Hölder
conjugate, let {lean}`a` and {lean}`b` be nonnegative on {lean}`s` and let $`0 \le c`. If
{lean}`S ≤ ∑ i ∈ s, a i * b i` and {lean}`∑ i ∈ s, b i ^ r ≤ c * S ^ (r - 1)`, then
{lean}`S ≤ c * (∑ i ∈ s, a i ^ q) ^ (r - 1)`. -/
theorem le_mul_sum_rpow_rpow_of_le_sum_mul {ι : Type*} {s : Finset ι} {a b : ι → ℝ}
    {r q c S : ℝ} (hrq : r.HolderConjugate q) (hc : 0 ≤ c) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, 0 ≤ b i) (h₁ : S ≤ ∑ i ∈ s, a i * b i)
    (h₂ : ∑ i ∈ s, b i ^ r ≤ c * S ^ (r - 1)) :
    S ≤ c * (∑ i ∈ s, a i ^ q) ^ (r - 1) := by
  have hA : 0 ≤ ∑ i ∈ s, a i ^ q := Finset.sum_nonneg fun i hi ↦ rpow_nonneg (ha i hi) q
  rcases le_or_gt S 0 with hS | hS
  · exact hS.trans (by positivity)
  have hr := hrq.lt
  -- Hölder's inequality gives `S ≤ N * (c * S ^ (r - 1)) ^ (1 / r)`.
  set N := (∑ i ∈ s, a i ^ q) ^ (1 / q)
  have hN : 0 ≤ N := by positivity
  have hle : S ≤ N * (c * S ^ (r - 1)) ^ (1 / r) :=
    h₁.trans ((inner_le_Lp_mul_Lq_of_nonneg s hrq.symm ha hb).trans
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (Finset.sum_nonneg fun i hi ↦
        rpow_nonneg (hb i hi) r) h₂ (by positivity)) hN))
  have hNr : N ^ r = (∑ i ∈ s, a i ^ q) ^ (r - 1) := by
    rw [← rpow_mul hA, one_div_mul_eq_div, hrq.div_conj_eq_sub_one]
  -- Absorb the factor `S ^ (1 - 1 / r)` on the right.
  have h₃ : (c * S ^ (r - 1)) ^ (1 / r) = c ^ r⁻¹ * S ^ (1 - r⁻¹) := by
    rw [one_div, mul_rpow hc (rpow_nonneg hS.le _), ← rpow_mul hS.le, sub_mul,
      mul_inv_cancel₀ (by linarith), one_mul]
  rw [← hNr, mul_comm]
  exact le_rpow_mul_of_le_mul_rpow_mul_rpow (by linarith) hN hc (h₃ ▸ hle)

end Real

namespace ENNReal

/-- For $`0 < \rho \le 1`, the constant $`2^{\rho^{-1} - 1}` of the power mean inequality with the
exponent $`\rho^{-1}` is at least $`1`. -/
theorem one_le_two_rpow_inv_sub_one {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    (1 : ℝ≥0∞) ≤ 2 ^ (ρ⁻¹ - 1) := by
  rcases (sub_nonneg.2 (one_le_inv₀ hρ₀ |>.2 hρ₁)).eq_or_lt with h | h
  · rw [← h, ENNReal.rpow_zero]
  · exact ENNReal.one_le_rpow one_le_two h

/-- The {lean}`ρ`-triangle inequality $`c^{\rho} \le a^{\rho} + b^{\rho}`, $`0 < \rho \le 1`, gives
$`c \le 2^{\rho^{-1} - 1} (a + b)`. -/
theorem le_two_rpow_mul_add_of_rpow_le {a b c : ℝ≥0∞} {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (h : c ^ ρ ≤ a ^ ρ + b ^ ρ) : c ≤ 2 ^ (ρ⁻¹ - 1) * (a + b) := by
  calc c = (c ^ ρ) ^ ρ⁻¹ := (ENNReal.rpow_rpow_inv hρ₀.ne' c).symm
    _ ≤ (a ^ ρ + b ^ ρ) ^ ρ⁻¹ := ENNReal.rpow_le_rpow h (inv_nonneg.2 hρ₀.le)
    _ ≤ 2 ^ (ρ⁻¹ - 1) * ((a ^ ρ) ^ ρ⁻¹ + (b ^ ρ) ^ ρ⁻¹) :=
      ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ (one_le_inv₀ hρ₀ |>.2 hρ₁)
    _ = 2 ^ (ρ⁻¹ - 1) * (a + b) := by
      rw [ENNReal.rpow_rpow_inv hρ₀.ne', ENNReal.rpow_rpow_inv hρ₀.ne']

end ENNReal
