/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.FunctionalSpaces.ModulusOfSmoothness
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Algebra.Order.Interval.Set.Monoid
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli of smoothness on an interval

For a function $`f : \mathbb{R} \to F`, an exponent $`p`, an order $`r` and an interval $`[a, b]`,
the modulus of smoothness of $`f` on $`[a, b]` is

$`\omega_r(f, t)_{p,[a,b]} = \sup_{0 < h \le t} \|\Delta_h^r f\|_{L^p[a, b - r h]}`,

where $`\Delta_h^r f = \sum_{k=0}^r (-1)^{r-k} C(r, k) f(\cdot + k h)` is Mathlib's {name}`fwdDiff`
iterated $`r` times. The difference $`\Delta_h^r f (x)` involves the values of $`f` at
$`x, x + h, \ldots, x + r h`, so on $`[a, b - r h]` it only sees $`f` on $`[a, b]`; steps with
$`b - r h < a` contribute $`0`. Unlike the modulus {name}`MeasureTheory.Measure.modulusOfSmoothness`
on a whole group, no translation of $`[a, b]` stays inside $`[a, b]`, and the bounds below rest
instead on the fact that translating by $`v \ge 0` carries $`[a, c - v]` into $`[a, c]`. This
modulus measures the smoothness of functions on an interval in $`L^p` for every $`0 < p \le \infty`,
which is how Besov spaces on an interval and the Jackson and inverse inequalities for splines are
stated.

This file proves the elementary properties of the interval modulus, with $`\rho = \min 1 p`: it
vanishes for $`t \le 0`, is the $`L^p[a, b]` seminorm of $`f` for the order $`0` and $`t > 0`, is
monotone in $`t`, constant for $`t \ge (b - a) / r` when $`r \ne 0`, and only depends on the class
of $`f` almost everywhere on $`[a, b]`; its $`\rho`-th power is subadditive in $`f`; it is
homogeneous; $`\omega_{r+k}(f, t)_{p,[a,b]}^{\rho} \le 2^k \omega_r(f, t)_{p,[a,b]}^{\rho}` and
$`\omega_r(f, t)_{p,[a,b]}^{\rho} \le 2^r \|f\|_{L^p[a,b]}^{\rho}`, together with their unpowered
forms; and $`\omega_r(f, m t)_{p,[a,b]}^{\rho} \le m^r \omega_r(f, t)_{p,[a,b]}^{\rho}` for
$`m \ne 0`. It is bounded by the modulus on $`\mathbb{R}` both of $`f` and of its extension by zero
outside $`[a, b]`, and for $`p < \infty`, $`r \ne 0` and $`f \in L^p[a, b]` it tends to zero with
$`t`.

## Main declarations

* {forward}`TauCeti.intervalModulus`: the modulus of smoothness $`\omega_r(f, t)_{p,[a,b]}` on
  $`[a, b]`.
* {forward}`TauCeti.eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le`: an iterated difference of order
  $`k` with step $`h \ge 0` has
  $`\|\Delta_h^k g\|_{L^p[a, c - k h]}^{\rho} \le 2^k \|g\|_{L^p[a, c]}^{\rho}`.
* {forward}`MeasureTheory.AEStronglyMeasurable.fwdDiff_iter_restrict_Icc`: the iterated difference
  $`\Delta_h^k g`, $`h \ge 0`, is almost everywhere strongly measurable on $`[a, c - k h]` when $`g`
  is on $`[a, c]`.
* {forward}`Filter.EventuallyEq.fwdDiff_iter_restrict_Icc`: the iterated differences $`\Delta_h^k f`
  and $`\Delta_h^k g`, $`h \ge 0`, agree almost everywhere on $`[a, c - k h]` when $`f` and $`g`
  agree on $`[a, c]`.
* {forward}`TauCeti.intervalModulus_congr_ae`: the modulus only depends on $`f` almost everywhere on
  $`[a, b]`.
* {forward}`TauCeti.intervalModulus_add_rpow_min_le`: $`\rho`-subadditivity in $`f`.
* {forward}`TauCeti.intervalModulus_order_add_rpow_min_le`,
  {forward}`TauCeti.intervalModulus_rpow_min_le_two_pow_mul`,
  {forward}`TauCeti.intervalModulus_order_add_le`,
  {forward}`TauCeti.intervalModulus_le_two_pow_rpow_inv_mul`: raising the order and the bound by the
  function.
* {forward}`TauCeti.intervalModulus_mul_rpow_min_le`: the dilation bound for integer factors.
* {forward}`TauCeti.intervalModulus_le_modulusOfSmoothness_indicator`,
  {forward}`TauCeti.tendsto_intervalModulus_zero`: comparison with the modulus on $`\mathbb{R}` of
  the extension by zero, and the limit $`\omega_r(f, t)_{p,[a,b]} \to 0` as $`t \to 0` for
  $`p < \infty`, $`r \ne 0` and $`f \in L^p[a, b]`.

## References

* R. A. DeVore, G. G. Lorentz, _Constructive Approximation_, Grundlehren 303, Springer, 1993,
  Chapter 2, §7.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal fwdDiff

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞}

section Differences

/-- An iterated difference of order {lean}`k` with step $`h \ge 0` of a function almost everywhere
strongly measurable on $`[a, c]` is almost everywhere strongly measurable on $`[a, c - k h]`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fwdDiff_iter_restrict_Icc {g : ℝ → F} {a c : ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Icc a c))) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    AEStronglyMeasurable (Δ_[h]^[k] g) (volume.restrict (Icc a (c - k * h))) := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hc : c - ((k + 1 : ℕ) : ℝ) * h + h = c - k * h := by push_cast; ring
    exact (ih.comp_add_right_restrict_of_mapsTo (mapsTo_add_const_Icc hh hc.le)).sub
      (ih.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl (by linarith)) le_rfl))

/-- Iterated differences of order {lean}`k` with step $`h \ge 0` of functions equal almost
everywhere on $`[a, c]` are equal almost everywhere on $`[a, c - k h]`. -/
theorem _root_.Filter.EventuallyEq.fwdDiff_iter_restrict_Icc {G : Type*} [AddCommGroup G]
    {f g : ℝ → G} {a c : ℝ}
    (hfg : f =ᵐ[volume.restrict (Icc a c)] g) {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    Δ_[h]^[k] f =ᵐ[volume.restrict (Icc a (c - k * h))] Δ_[h]^[k] g := by
  induction k with
  | zero => simpa using hfg
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hc : c - ((k + 1 : ℕ) : ℝ) * h + h = c - k * h := by push_cast; ring
    exact (ih.comp_add_right_restrict_of_mapsTo (mapsTo_add_const_Icc hh hc.le)).sub
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl (by linarith)) ih)

/-- A forward difference with step $`h \ge 0` at most doubles the $`\rho`-th power,
$`\rho = \min 1 p`, of the $`L^p` seminorm, from $`[a, c]` to $`[a, c - h]`:
$`\|\Delta_h g\|_{L^p[a, c - h]}^{\rho} \le 2 \|g\|_{L^p[a, c]}^{\rho}`. -/
theorem eLpNorm_fwdDiff_restrict_Icc_rpow_min_le (g : ℝ → F) {h : ℝ} (hh : 0 ≤ h) (a c : ℝ) :
    eLpNorm (Δ_[h] g) p (volume.restrict (Icc a (c - h))) ^ (min 1 p).toReal ≤
      2 * eLpNorm g p (volume.restrict (Icc a c)) ^ (min 1 p).toReal := by
  have hsplit : Δ_[h] g = (fun x ↦ g (x + h)) + -g := by
    ext x
    simp [fwdDiff, sub_eq_add_neg]
  rw [hsplit, two_mul]
  refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_)
  · gcongr
    exact (measurePreserving_add_right volume h).eLpNorm_comp_restrict_le_of_mapsTo
      measurableSet_Icc (mapsTo_add_const_Icc hh (by linarith)) g p
  · rw [eLpNorm_neg]
    gcongr
    linarith

/-- An iterated forward difference of order {lean}`k` with step $`h \ge 0` multiplies the $`\rho`-th
power, $`\rho = \min 1 p`, of the $`L^p` seminorm by at most $`2^k`, from $`[a, c]` to
$`[a, c - k h]`: $`\|\Delta_h^k g\|_{L^p[a, c - k h]}^{\rho} \le 2^k \|g\|_{L^p[a, c]}^{\rho}`. -/
theorem eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le (g : ℝ → F) {h : ℝ} (hh : 0 ≤ h)
    (a c : ℝ) (k : ℕ) :
    eLpNorm (Δ_[h]^[k] g) p (volume.restrict (Icc a (c - k * h))) ^ (min 1 p).toReal ≤
      2 ^ k * eLpNorm g p (volume.restrict (Icc a c)) ^ (min 1 p).toReal := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : c - ((k + 1 : ℕ) : ℝ) * h = c - k * h - h := by push_cast; ring
    rw [Function.iterate_succ_apply', hc, pow_succ', mul_assoc]
    exact (eLpNorm_fwdDiff_restrict_Icc_rpow_min_le _ hh a _).trans (by gcongr)

end Differences

section Modulus

variable (p : ℝ≥0∞) (r : ℕ) (a b : ℝ) (f : ℝ → F) {t : ℝ}

/-- The *modulus of smoothness on an interval* $`\omega_r(f, t)_{p,[a,b]}` of order {lean}`r` of a
function $`f : \mathbb{R} \to F`: the supremum over the steps $`0 < h \le t` of the $`L^p` seminorm
on $`[a, b - r h]` of the iterated forward difference
$`\Delta_h^r f = \sum_{k=0}^r (-1)^{r-k} C(r, k) f(\cdot + k h)`. It only depends on {lean}`f` on
$`[a, b]` and takes values in $`\mathbb{R}\ge0\infty`. -/
def intervalModulus (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : ℝ) (_ : h ∈ Ioc 0 t), eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h)))

/-- The modulus on $`[a, b]` is the supremum over the steps $`0 < h \le t` of $`\|\Delta_h^r f\|_p`
on $`[a, b - r h]`. -/
theorem intervalModulus_def (t : ℝ) :
    intervalModulus p r a b f t =
      ⨆ (h : ℝ) (_ : h ∈ Ioc 0 t), eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) :=
  (rfl)

variable {p r a b f}

/-- Each difference with a step $`0 < h \le t` is bounded on $`[a, b - r h]` by the modulus at
{lean}`t`. -/
theorem eLpNorm_fwdDiff_iter_le_intervalModulus {h : ℝ} (hh : h ∈ Ioc 0 t) :
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ≤
      intervalModulus p r a b f t :=
  le_iSup₂ (f := fun h (_ : h ∈ Ioc 0 t) ↦
    eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h)))) h hh

/-- The modulus at {lean}`t` is at most {lean}`c` exactly when every difference with a step
$`0 < h \le t` is, on $`[a, b - r h]`. -/
theorem intervalModulus_le_iff {c : ℝ≥0∞} :
    intervalModulus p r a b f t ≤ c ↔
      ∀ h ∈ Ioc 0 t, eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ≤ c :=
  iSup₂_le_iff

/-- For $`0 < s`, the {lean}`s`-th power of the modulus at {lean}`t` is at most {lean}`c` exactly
when the {lean}`s`-th power of every difference with a step $`0 < h \le t` is, on $`[a, b - r h]`.
-/
theorem intervalModulus_rpow_le_iff {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞} :
    intervalModulus p r a b f t ^ s ≤ c ↔
      ∀ h ∈ Ioc 0 t, eLpNorm (Δ_[h]^[r] f) p (volume.restrict (Icc a (b - r * h))) ^ s ≤ c := by
  simp only [intervalModulus, ENNReal.iSup_rpow_of_pos hs, iSup₂_le_iff]

/-- The modulus vanishes for $`t \le 0`: there is no admissible step. -/
@[simp]
theorem intervalModulus_of_nonpos (ht : t ≤ 0) : intervalModulus p r a b f t = 0 :=
  le_antisymm (intervalModulus_le_iff.2 fun _ hh ↦ absurd (hh.1.trans_le hh.2) ht.not_gt) bot_le

/-- The modulus of order $`0` at $`t > 0` is the $`L^p` seminorm of {lean}`f` on $`[a, b]`. -/
@[simp]
theorem intervalModulus_order_zero (ht : 0 < t) :
    intervalModulus p 0 a b f t = eLpNorm f p (volume.restrict (Icc a b)) := by
  refine le_antisymm (intervalModulus_le_iff.2 fun _ _ ↦ by simp) ?_
  simpa using eLpNorm_fwdDiff_iter_le_intervalModulus (r := 0) (a := a) (b := b) (f := f) (p := p)
    (h := t) ⟨ht, le_rfl⟩

/-- The modulus is monotone in $`t`. -/
theorem intervalModulus_mono : Monotone (intervalModulus p r a b f) :=
  fun _ _ hst ↦ intervalModulus_le_iff.2 fun _ hh ↦
    eLpNorm_fwdDiff_iter_le_intervalModulus ⟨hh.1, hh.2.trans hst⟩

/-- The modulus of positive order is constant for $`t \ge (b - a) / r`, since the steps
$`h > (b - a) / r` have the empty interval $`[a, b - r h]`. -/
theorem intervalModulus_of_div_le (hr : r ≠ 0) (ht : (b - a) / r ≤ t) :
    intervalModulus p r a b f t = intervalModulus p r a b f ((b - a) / r) := by
  refine le_antisymm (intervalModulus_le_iff.2 fun h hh ↦ ?_) (intervalModulus_mono ht)
  rcases le_or_gt h ((b - a) / r) with hba | hba
  · exact eLpNorm_fwdDiff_iter_le_intervalModulus ⟨hh.1, hba⟩
  · have hr' : (0 : ℝ) < r := Nat.cast_pos.2 (Nat.pos_of_ne_zero hr)
    rw [div_lt_iff₀ hr'] at hba
    rw [Icc_eq_empty (by linarith), Measure.restrict_empty, eLpNorm_measure_zero]
    exact bot_le

/-- The modulus on $`[a, b]` only depends on {lean}`f` almost everywhere on $`[a, b]`: the
differences $`\Delta_h^k f`, $`h \ge 0`, only see {lean}`f` on $`[a, b]` from $`[a, b - k h]`. -/
theorem intervalModulus_congr_ae {g : ℝ → F} (hfg : f =ᵐ[volume.restrict (Icc a b)] g) (t : ℝ) :
    intervalModulus p r a b f t = intervalModulus p r a b g t := by
  simp only [intervalModulus_def]
  exact iSup_congr fun h ↦ iSup_congr fun hh ↦
    eLpNorm_congr_ae (hfg.fwdDiff_iter_restrict_Icc hh.1.le r)

variable (f) in
/-- *$`\rho`-subadditivity of the modulus*, $`\rho = \min 1 p`:
$`\omega_r(f + g, t)_{p,[a,b]}^{\rho} \le \omega_r(f, t)_{p,[a,b]}^{\rho} + \omega_r(g, t)_{p,[a,b]}^{\rho}`.
-/
theorem intervalModulus_add_rpow_min_le (g : ℝ → F) (t : ℝ) :
    intervalModulus p r a b (f + g) t ^ (min 1 p).toReal ≤
      intervalModulus p r a b f t ^ (min 1 p).toReal +
        intervalModulus p r a b g t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [fwdDiff_iter_add]
  refine (eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_) <;>
    gcongr <;> exact eLpNorm_fwdDiff_iter_le_intervalModulus hh

variable (f) in
/-- *Homogeneity of the modulus*:
$`\omega_r(c \cdot f, t)_{p,[a,b]} = \|c\| \omega_r(f, t)_{p,[a,b]}`. -/
@[simp]
theorem intervalModulus_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (t : ℝ) :
    intervalModulus p r a b (c • f) t = ‖c‖ₑ * intervalModulus p r a b f t := by
  simp only [intervalModulus, fwdDiff_iter_const_smul, eLpNorm_const_smul, ENNReal.mul_iSup]

variable (f) in
/-- The modulus of $`-f` on $`[a, b]` is that of {lean}`f`. -/
@[simp]
theorem intervalModulus_neg (t : ℝ) :
    intervalModulus p r a b (-f) t = intervalModulus p r a b f t := by
  have hneg (h : ℝ) : Δ_[h]^[r] (-f) = -Δ_[h]^[r] f := by
    simpa using fwdDiff_iter_const_smul h (-1 : ℤ) f r
  simp only [intervalModulus, hneg, eLpNorm_neg]

variable (f) in
/-- *Raising the order of the modulus* by {lean}`k` multiplies its $`\rho`-th power,
$`\rho = \min 1 p`, by at most $`2^k`:
$`\omega_{r+k}(f, t)_{p,[a,b]}^{\rho} \le 2^k \omega_r(f, t)_{p,[a,b]}^{\rho}`. -/
theorem intervalModulus_order_add_rpow_min_le (r k : ℕ) (t : ℝ) :
    intervalModulus p (r + k) a b f t ^ (min 1 p).toReal ≤
      2 ^ k * intervalModulus p r a b f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  have hc : b - ((r + k : ℕ) : ℝ) * h = b - r * h - k * h := by push_cast; ring
  rw [add_comm r k, Function.iterate_add_apply, add_comm k r, hc]
  refine (eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le _ hh.1.le a _ k).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_intervalModulus hh

variable (f) in
/-- *The modulus is bounded by the function*:
$`\omega_r(f, t)_{p,[a,b]}^{\rho} \le 2^r \|f\|_{L^p[a,b]}^{\rho}`, $`\rho = \min 1 p`. -/
theorem intervalModulus_rpow_min_le_two_pow_mul (r : ℕ) (t : ℝ) :
    intervalModulus p r a b f t ^ (min 1 p).toReal ≤
      2 ^ r * eLpNorm f p (volume.restrict (Icc a b)) ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  exact (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦
    eLpNorm_fwdDiff_iter_restrict_Icc_rpow_min_le f hh.1.le a b r

variable (f) in
/-- *Raising the order of the modulus* by {lean}`k` costs at most a factor $`2^{k / \rho}`,
$`\rho = \min 1 p`: $`\omega_{r+k}(f, t)_{p,[a,b]} \le 2^{k / \rho} \omega_r(f, t)_{p,[a,b]}`. For
$`p = 0` the factor $`(2^k)^{\rho^{-1}}` is $`1`. -/
theorem intervalModulus_order_add_le (r k : ℕ) (t : ℝ) :
    intervalModulus p (r + k) a b f t ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * intervalModulus p r a b f t := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    refine intervalModulus_le_iff.2 fun h hh ↦ ?_
    by_cases hm : AEStronglyMeasurable (Δ_[h]^[r] f) (volume.restrict (Icc a (b - r * h)))
    · have hc : b - ((r + k : ℕ) : ℝ) * h = b - r * h - k * h := by push_cast; ring
      rw [add_comm r k, Function.iterate_add_apply, add_comm k r, hc,
        eLpNorm_exponent_zero (hm.fwdDiff_iter_restrict_Icc hh.1.le k)]
      exact bot_le
    · exact (eLpNorm_of_not_aestronglyMeasurable hm).symm.trans_le
        (eLpNorm_fwdDiff_iter_le_intervalModulus hh) |>.trans' le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (intervalModulus_order_add_rpow_min_le f r k t)

variable (f) in
/-- *The modulus is bounded by the function*:
$`\omega_r(f, t)_{p,[a,b]} \le 2^{r / \rho} \|f\|_{L^p[a,b]}`, $`\rho = \min 1 p`. For $`p = 0` the
factor $`(2^r)^{\rho^{-1}}` is $`1`. -/
theorem intervalModulus_le_two_pow_rpow_inv_mul (r : ℕ) (t : ℝ) :
    intervalModulus p r a b f t ≤
      (2 ^ r) ^ (min 1 p).toReal⁻¹ * eLpNorm f p (volume.restrict (Icc a b)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    by_cases hm : AEStronglyMeasurable f (volume.restrict (Icc a b))
    · refine ((intervalModulus_le_iff (c := 0)).2 fun h hh ↦ ?_).trans bot_le
      exact (eLpNorm_exponent_zero
        (hm.fwdDiff_iter_restrict_Icc hh.1.le r)).le
    · rw [eLpNorm_of_not_aestronglyMeasurable hm]
      exact le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (intervalModulus_rpow_min_le_two_pow_mul f r t)

variable (f) in
/-- *The dilation bound*
$`\omega_r(f, m t)_{p,[a,b]}^{\rho} \le m^r \omega_r(f, t)_{p,[a,b]}^{\rho}`, $`\rho = \min 1 p`,
for $`m \ne 0`. -/
theorem intervalModulus_mul_rpow_min_le (r : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    intervalModulus p r a b f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * intervalModulus p r a b f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm) : (1 : ℝ≥0∞) ≤ m)
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  refine (intervalModulus_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h' hh' ↦ ?_
  -- write the step as `m • h` with `0 < h ≤ t`
  set h := h' / m with hh_def
  have hh : h ∈ Ioc 0 t :=
    ⟨div_pos hh'.1 hm', (div_le_iff₀ hm').2 (by rw [mul_comm]; exact hh'.2)⟩
  have hmh : h' = m • h := by rw [nsmul_eq_mul, hh_def, mul_div_cancel₀ _ hm'.ne']
  have hsum : Δ_[h']^[r] f =
      ∑ i : Fin r → Fin m, fun x ↦ Δ_[h]^[r] f (x + (∑ j, (i j : ℕ)) • h) := by
    ext x
    rw [hmh, fwdDiff_iter_nsmul_eq_sum, Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_rpow_min_le hp _ _).trans ?_
  -- `Δ_{m h}^r f` is a sum of `m ^ r` translates `Δ_h^r f (· + s h)` with `0 ≤ s ≤ r (m - 1)`,
  -- and translating by `s h` carries `[a, b - r m h]` into `[a, b - r h]`
  have hterm (i : Fin r → Fin m) :
      eLpNorm (fun x ↦ Δ_[h]^[r] f (x + (∑ j, (i j : ℕ)) • h)) p
          (volume.restrict (Icc a (b - r * h'))) ^ (min 1 p).toReal ≤
        intervalModulus p r a b f t ^ (min 1 p).toReal := by
    have hs : ∑ j, ((i j : ℕ) + 1) ≤ ∑ _j : Fin r, m :=
      Finset.sum_le_sum fun j _ ↦ (i j).isLt
    rw [Finset.sum_add_distrib] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
    have hs' : ((∑ j, (i j : ℕ) : ℕ) : ℝ) + r ≤ r * m := by exact_mod_cast hs
    gcongr
    refine ((measurePreserving_add_right volume _).eLpNorm_comp_restrict_le_of_mapsTo
      measurableSet_Icc (mapsTo_add_const_Icc (nsmul_nonneg hh.1.le _) ?_) _ p).trans
        (eLpNorm_fwdDiff_iter_le_intervalModulus hh)
    rw [nsmul_eq_mul, hmh, nsmul_eq_mul]
    nlinarith [hh.1]
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ hterm i).trans_eq ?_
  simp [Finset.card_univ, nsmul_eq_mul]

end Modulus

section Comparison

variable {r : ℕ} {a b : ℝ} {f : ℝ → F}

/-- The modulus on $`[a, b]` is bounded by the modulus of {lean}`f` on $`\mathbb{R}`:
$`\omega_r(f, t)_{p,[a,b]} \le \omega_r(f, t)_p`. -/
theorem intervalModulus_le_modulusOfSmoothness (t : ℝ) :
    intervalModulus p r a b f t ≤ volume.modulusOfSmoothness p r f t :=
  intervalModulus_le_iff.2 fun _ hh ↦ Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness
    ((Real.norm_of_nonneg hh.1.le).trans_le hh.2) _

/-- The modulus on $`[a, b]` is bounded by the modulus on $`\mathbb{R}` of the extension of
{lean}`f` by zero outside $`[a, b]`: $`\omega_r(f, t)_{p,[a,b]} \le \omega_r(1_{[a,b]} f, t)_p`. -/
theorem intervalModulus_le_modulusOfSmoothness_indicator (t : ℝ) :
    intervalModulus p r a b f t ≤ volume.modulusOfSmoothness p r ((Icc a b).indicator f) t := by
  refine intervalModulus_le_iff.2 fun h hh ↦ ?_
  -- on `[a, b - r h]` the differences only see `[a, b]`, where `f` and its extension agree
  rw [eLpNorm_congr_ae ((indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet).symm
    |>.fwdDiff_iter_restrict_Icc hh.1.le r)]
  exact Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness
    ((Real.norm_of_nonneg hh.1.le).trans_le hh.2) _

/-- *The modulus tends to zero*: for $`p < \infty`, $`f \in L^p[a, b]` and an order $`r \ne 0`,
$`\omega_r(f, t)_{p,[a,b]} \to 0` as $`t \to 0`. -/
theorem tendsto_intervalModulus_zero (hp : p ≠ ∞) (hr : r ≠ 0)
    (hf : MemLp f p (volume.restrict (Icc a b))) :
    Tendsto (intervalModulus p r a b f) (𝓝 0) (𝓝 0) := by
  have hg : MemLp ((Icc a b).indicator f) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (Measure.tendsto_modulusOfSmoothness_zero hp hr hg) (fun _ ↦ bot_le)
    fun t ↦ intervalModulus_le_modulusOfSmoothness_indicator t

end Comparison

end TauCeti
