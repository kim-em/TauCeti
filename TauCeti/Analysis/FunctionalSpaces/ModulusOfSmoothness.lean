/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.Algebra.Group.ForwardDiff
import TauCeti.Analysis.Normed.Group.AddCircle.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.Basic.ENNReal.Real
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality
import scripts.DocRoles

set_option doc.verso true

/-!
# Moduli of smoothness

For a function $`f : G \to F` on a normed additive group $`G` with a measure $`\mu`, an exponent
$`p` and an order $`r`, the modulus of smoothness

$`\omega_r(f, t)_p = \sup_{\|h\| \le t} \|\Delta_h^r f\|_p`

measures the smoothness of $`f` in $`L^p(\mu)` by its iterated forward differences
$`\Delta_h^r f = \sum_{k=0}^r (-1)^{r-k} C(r, k) f(\cdot + k h)`, Mathlib's {name}`fwdDiff` iterated
$`r` times ({name}`fwdDiff_iter_eq_sum_shift` is the binomial expansion). The model cases are a
finite-dimensional real inner product space with Lebesgue measure and the torus with its Haar
measure. The modulus takes values in $`\mathbb{R}\ge0\infty`, and $`f` need not lie in $`L^p`. It is
unrelated to the modulus of smoothness of a normed space,
{name (scope := "TauCeti.Analysis.Convex.Uniform.Smoothness")}`TauCeti.modulusOfSmoothness`, which
measures the geometry of its unit ball.

The interesting range of exponents is $`0 < p \le \infty`. For $`p < 1` the $`L^p` seminorm is only
a quasi-seminorm, but it is a $`\rho`-seminorm with $`\rho = \min 1 p`
({name}`TauCeti.eLpNorm_add_rpow_min_le`), so the bounds below are stated for $`\rho`-th powers, the
form in which they combine and iterate for every $`p`. For $`1 \le p` they are the familiar bounds
of the modulus itself.

This file proves the elementary properties of the modulus: the modulus of positive order vanishes
for $`t \le 0`; the modulus is monotone in $`t`; its $`\rho`-th power is subadditive in $`f`; it is
homogeneous; and, when $`\mu` is invariant under translation,
$`\omega_{r+k}(f, t)_p^{\rho} \le 2^k \omega_r(f, t)_p^{\rho}`,
$`\omega_r(f, t)_p^{\rho} \le 2^r \|f\|_p^{\rho}` (for $`p \ne 0` equivalently
$`\omega_{r+k}(f, t)_p \le 2^{k / \rho} \omega_r(f, t)_p` and
$`\omega_r(f, t)_p \le 2^{r / \rho} \|f\|_p`; for $`p = 0` the $`\rho`-th powers are all $`1`, the
factor $`2^{k / \rho}` is $`(2^k)^{\rho^{-1}} = 1` in Lean, and the unpowered bounds hold because
$`\|\cdot\|_0` only records measurability) and, on a real normed space or on the torus,
$`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}` for $`m \ne 0`. For $`p < \infty` and
$`f \in L^p`, the modulus of every positive order tends to zero with $`t`, by the continuity of
translation in $`L^p`.

For an order $`r \ne 0` and a real dilation factor $`a \ge 0` the bound
$`\omega_r(f, a t)_p \le r^{1/p - 1}_+ (1 + a)^{r + (1/p - 1)_+} \omega_r(f, t)_p` holds, again on a
real normed space and on the torus; in Lean the exponent $`(1/p - 1)_+` is
{forward_lean}`(p⁻¹ - 1 : ENNReal).toReal`. For $`p < 1` its exponent of $`1 + a` is $`r - 1 + 1/p`,
as in Kolomoitsev–Tikhonov, Section 2, rather than the $`r / p` that iterating the $`\rho`-triangle
inequality gives. It rests on the identity
$`\Delta_{m h}^r f = \sum_{i \in \{0, \dots, m - 1\}^r} \Delta_h^r f(\cdot + (i_1 + \dots + i_r) h)`:
of its $`m^r` translates at most $`r(m - 1) + 1` are distinct, and the $`\rho`-triangle inequality
is needed only across distinct translates. Rounding $`a` up to an integer $`m \le 1 + a` then gives
the bound. For $`1 \le p` it reads $`\omega_r(f, a t)_p \le (1 + a)^r \omega_r(f, t)_p`.

## Main declarations

* {forward}`MeasureTheory.Measure.modulusOfSmoothness`: the modulus of smoothness
  $`\omega_r(f, t)_p`.
* {forward}`MeasureTheory.Measure.eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness`: a
  difference with a step of norm at most $`t`, measured on any set, is bounded by the modulus at
  $`t`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_add_rpow_min_le`: $`\rho`-subadditivity in
  $`f`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_const_smul`,
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_neg`: homogeneity in $`f`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_order_add_rpow_min_le`: raising the order by
  $`k` costs at most a factor $`2^k` in the $`\rho`-th power.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_rpow_min_le_two_pow_mul`: the bound by
  $`\|f\|_p`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_order_add_le`,
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_le_two_pow_rpow_inv_mul`: the same two bounds
  for the modulus itself, $`\omega_{r+k}(f, t)_p \le 2^{k / \rho} \omega_r(f, t)_p` and
  $`\omega_r(f, t)_p \le 2^{r / \rho} \|f\|_p`, where the factors $`(2^k)^{\rho^{-1}}` and
  $`(2^r)^{\rho^{-1}}` are $`1` for $`p = 0`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`: the dilation bound
  $`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}` on a real normed space, from the
  general
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq` and
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq`.
* {forward}`TauCeti.eLpNorm_fwdDiff_iter_nsmul_le`:
  $`\|\Delta_{m h}^r f\|_p \le (r (m - 1) + 1)^{1/p - 1}_+ m^r \|\Delta_h^r f\|_p`, from the bound
  {name}`TauCeti.eLpNorm_sum_comp_add_le` for sums of translates with few distinct shifts.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_le`: the dilation bound
  $`\omega_r(f, a t)_p \le r^{1/p - 1}_+ (1 + a)^{r + (1/p - 1)_+} \omega_r(f, t)_p` for $`r \ne 0`
  and real $`a \ge 0` on a real normed space, from the general
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq`.
* {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus` and
  {forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_le_unitAddTorus`: both dilation bounds on
  the torus $`(\mathbb{R} / \mathbb{Z})^{\iota}`, where every step of norm at most $`m t` is $`m`
  times a step of norm at most $`t` ({name}`UnitAddTorus.exists_nsmul_eq_and_norm_eq_div`).
* {forward}`MeasureTheory.Measure.tendsto_modulusOfSmoothness_zero`: $`\omega_r(f, t)_p \to 0` as
  $`t \to 0` for $`f \in L^p`, $`p < \infty` and $`r \ge 1`.

## References

* R. A. DeVore, G. G. Lorentz, _Constructive Approximation_, Chapter 2, §7.
* Yu. Kolomoitsev, S. Tikhonov, _Properties of moduli of smoothness in $`L_p(\mathbb{R}^d)`_,
  J. Approx. Theory 257 (2020), Section 2.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal NNReal fwdDiff

namespace TauCeti

variable {G F : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] {μ : MeasureTheory.Measure G} [μ.IsAddRightInvariant] {p : ℝ≥0∞}

open MeasureTheory

/-- Iterated forward differences of an almost everywhere strongly measurable function are almost
everywhere strongly measurable, for a translation-invariant measure. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.fwdDiff_iter {f : G → F}
    (hf : AEStronglyMeasurable f μ) (h : G) (r : ℕ) :
    AEStronglyMeasurable (Δ_[h]^[r] f) μ := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.comp_measurePreserving (measurePreserving_add_right μ h)).sub ih

/-- A forward difference at most doubles the $`\rho`-th power of the $`L^p` seminorm,
$`\rho = \min 1 p`, for a translation-invariant measure:
$`\|\Delta_h f\|_p^{\rho} \le 2 \|f\|_p^{\rho}`. -/
theorem eLpNorm_fwdDiff_rpow_min_le (f : G → F) (h : G) :
    eLpNorm (Δ_[h] f) p μ ^ (min 1 p).toReal ≤ 2 * eLpNorm f p μ ^ (min 1 p).toReal := by
  have hsplit : Δ_[h] f = (fun x ↦ f (x + h)) + -f := by
    ext x
    simp [fwdDiff, sub_eq_add_neg]
  rw [hsplit, two_mul]
  refine (eLpNorm_add_rpow_min_le _ _).trans_eq ?_
  rw [eLpNorm_comp_add_right, eLpNorm_neg]

/-- A forward difference of order {lean}`k` multiplies the $`\rho`-th power of the $`L^p` seminorm,
$`\rho = \min 1 p`, by at most $`2^k`, for a translation-invariant measure. -/
theorem eLpNorm_fwdDiff_iter_rpow_min_le (f : G → F) (h : G) (k : ℕ) :
    eLpNorm (Δ_[h]^[k] f) p μ ^ (min 1 p).toReal ≤ 2 ^ k * eLpNorm f p μ ^ (min 1 p).toReal := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (eLpNorm_fwdDiff_rpow_min_le _ h).trans (mul_le_mul_right ih _)

/-- A forward difference of order {lean}`r` with step $`m \cdot h` is controlled by the one with
step {lean}`h`: $`\|\Delta_{m h}^r f\|_p^{\rho} \le m^r \|\Delta_h^r f\|_p^{\rho}`,
$`\rho = \min 1 p`, for $`p \ne 0` and a translation-invariant measure. Each factor $`\Delta_{m h}`
is a sum of {lean}`m` translates of $`\Delta_h`. -/
theorem eLpNorm_fwdDiff_iter_nsmul_rpow_min_le (hp : p ≠ 0) (f : G → F) (h : G) (m r : ℕ) :
    eLpNorm (Δ_[m • h]^[r] f) p μ ^ (min 1 p).toReal ≤
      m ^ r * eLpNorm (Δ_[h]^[r] f) p μ ^ (min 1 p).toReal := by
  induction r generalizing f with
  | zero => simp
  | succ r ih =>
    -- `Δ_{m h}^{r+1} f` is the sum over `i < m` of the translates by `i • h` of
    -- `Δ_{m h}^r (Δ_h f)`.
    have hsum : Δ_[m • h]^[r + 1] f =
        ∑ i ∈ Finset.range m, fun x ↦ Δ_[m • h]^[r] (Δ_[h] f) (x + i • h) := by
      have hstep : Δ_[m • h] f = ∑ i ∈ Finset.range m, fun x ↦ Δ_[h] f (x + i • h) := by
        ext x
        rw [fwdDiff_nsmul_eq_sum, Finset.sum_apply]
      rw [Function.iterate_succ_apply, hstep, fwdDiff_iter_finsetSum]
      exact Finset.sum_congr rfl fun i _ ↦ funext (fwdDiff_iter_comp_add _ _ _ _)
    calc eLpNorm (Δ_[m • h]^[r + 1] f) p μ ^ (min 1 p).toReal
        ≤ ∑ i ∈ Finset.range m,
            eLpNorm (fun x ↦ Δ_[m • h]^[r] (Δ_[h] f) (x + i • h)) p μ ^ (min 1 p).toReal := by
          rw [hsum]
          exact eLpNorm_sum_rpow_min_le hp _ _
      _ = m * eLpNorm (Δ_[m • h]^[r] (Δ_[h] f)) p μ ^ (min 1 p).toReal := by
          simp [eLpNorm_comp_add_right]
      _ ≤ m * (m ^ r * eLpNorm (Δ_[h]^[r + 1] f) p μ ^ (min 1 p).toReal) := by
          rw [Function.iterate_succ_apply]
          exact mul_le_mul_right (ih _) _
      _ = m ^ (r + 1) * eLpNorm (Δ_[h]^[r + 1] f) p μ ^ (min 1 p).toReal := by
          rw [pow_succ', mul_assoc]

open Finset in
/-- *The step bound for differences with few distinct shifts*: for a translation-invariant measure,
$`\|\Delta_{m h}^r f\|_p \le (r (m - 1) + 1)^{1/p - 1}_+ m^r \|\Delta_h^r f\|_p`. The difference
$`\Delta_{m h}^r f` is a sum of $`m^r` translates of $`\Delta_h^r f` with at most $`r(m - 1) + 1`
distinct shifts ({name}`TauCeti.fwdDiff_iter_nsmul_eq_sum`). For $`1 \le p` the factor is $`m^r`;
for $`p < 1`, $`r \ge 2` and $`m \ge 2` it is smaller than the factor $`m^{r / p}` of
{name}`TauCeti.eLpNorm_fwdDiff_iter_nsmul_rpow_min_le`. -/
theorem eLpNorm_fwdDiff_iter_nsmul_le (f : G → F) (h : G) (m r : ℕ) :
    eLpNorm (Δ_[m • h]^[r] f) p μ ≤
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * m ^ r *
        eLpNorm (Δ_[h]^[r] f) p μ := by
  classical
  have hsum : Δ_[m • h]^[r] f =
      ∑ i : Fin r → Fin m, fun x ↦ Δ_[h]^[r] f (x + (∑ j, (i j : ℕ)) • h) := by
    ext x
    simp only [fwdDiff_iter_nsmul_eq_sum, Finset.sum_apply]
  -- The shifts are the multiples `k • h` with `k ≤ r (m - 1)`.
  have hcard : #((univ : Finset (Fin r → Fin m)).image
      fun i ↦ (∑ j, (i j : ℕ)) • h) ≤ r * (m - 1) + 1 := by
    have hsub : (univ : Finset (Fin r → Fin m)).image (fun i ↦ (∑ j, (i j : ℕ)) • h) ⊆
        (range (r * (m - 1) + 1)).image fun k ↦ k • h := by
      intro w hw
      obtain ⟨i, -, rfl⟩ := mem_image.1 hw
      refine mem_image_of_mem (· • h) (mem_range.2 (Nat.lt_succ_of_le ?_))
      calc ∑ j, (i j : ℕ) ≤ ∑ _j : Fin r, (m - 1) :=
            sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (i j).isLt
        _ = r * (m - 1) := by simp
    exact (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  rw [hsum]
  refine (eLpNorm_sum_comp_add_le _ _ _).trans ?_
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  -- the number of distinct shifts is compared by `hcard`, which `gcongr` uses as an assumption
  gcongr

end TauCeti

namespace MeasureTheory.Measure

variable {G F : Type*} [NormedAddCommGroup G] [MeasurableSpace G] [NormedAddCommGroup F]
  (μ : Measure G) (p : ℝ≥0∞) (r : ℕ) (f : G → F) {t : ℝ}

/-- The *modulus of smoothness* $`\omega_r(f, t)_p = \sup_{\|h\| \le t} \|\Delta_h^r f\|_p` of order
{lean}`r` of a function {lean}`f` on a normed additive group with a measure {lean}`μ`, where
$`\Delta_h^r f` is the iterated forward difference
$`\Delta_h^r f = \sum_{k=0}^r (-1)^{r-k} C(r, k) f(\cdot + k h)`. It takes values in
$`\mathbb{R}\ge0\infty`. -/
def modulusOfSmoothness (t : ℝ) : ℝ≥0∞ :=
  ⨆ (h : G) (_ : ‖h‖ ≤ t), eLpNorm (Δ_[h]^[r] f) p μ

/-- The modulus of smoothness is the supremum of $`\|\Delta_h^r f\|_p` over the steps $`h` of norm
at most {lean}`t`. -/
theorem modulusOfSmoothness_def (t : ℝ) :
    μ.modulusOfSmoothness p r f t = ⨆ (h : G) (_ : ‖h‖ ≤ t), eLpNorm (Δ_[h]^[r] f) p μ :=
  (rfl)

variable {μ p r f}

/-- Each difference with a step of norm at most {lean}`t` is bounded by the modulus at {lean}`t`. -/
theorem eLpNorm_fwdDiff_iter_le_modulusOfSmoothness {h : G} (hh : ‖h‖ ≤ t) :
    eLpNorm (Δ_[h]^[r] f) p μ ≤ μ.modulusOfSmoothness p r f t :=
  le_iSup₂ (f := fun h (_ : ‖h‖ ≤ t) ↦ eLpNorm (Δ_[h]^[r] f) p μ) h hh

/-- Each difference with a step of norm at most {lean}`t`, measured on any set {lean}`s`, is bounded
by the modulus at {lean}`t`. -/
theorem eLpNorm_fwdDiff_iter_restrict_le_modulusOfSmoothness {h : G} (hh : ‖h‖ ≤ t) (s : Set G) :
    eLpNorm (Δ_[h]^[r] f) p (μ.restrict s) ≤ μ.modulusOfSmoothness p r f t :=
  (eLpNorm_mono_measure _ restrict_le_self).trans (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh)

/-- The modulus at {lean}`t` is at most {lean}`c` exactly when every difference with a step of norm
at most {lean}`t` is. -/
theorem modulusOfSmoothness_le_iff {c : ℝ≥0∞} :
    μ.modulusOfSmoothness p r f t ≤ c ↔ ∀ h : G, ‖h‖ ≤ t → eLpNorm (Δ_[h]^[r] f) p μ ≤ c :=
  iSup₂_le_iff

/-- For $`0 < s`, the {lean}`s`-th power of the modulus at {lean}`t` is at most {lean}`c` exactly
when the {lean}`s`-th power of every difference with a step of norm at most {lean}`t` is. -/
theorem modulusOfSmoothness_rpow_le_iff {s : ℝ} (hs : 0 < s) {c : ℝ≥0∞} :
    μ.modulusOfSmoothness p r f t ^ s ≤ c ↔
      ∀ h : G, ‖h‖ ≤ t → eLpNorm (Δ_[h]^[r] f) p μ ^ s ≤ c := by
  simp only [modulusOfSmoothness, ENNReal.iSup_rpow_of_pos hs, iSup₂_le_iff]

/-- The modulus of positive order vanishes for $`t \le 0`: every admissible step is $`0`. -/
theorem modulusOfSmoothness_of_nonpos (hr : r ≠ 0) (ht : t ≤ 0) :
    μ.modulusOfSmoothness p r f t = 0 := by
  refine le_antisymm (modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_) bot_le
  obtain rfl : h = 0 := norm_le_zero_iff.1 (hh.trans ht)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  have hzero : Δ_[(0 : G)] f = 0 := by
    ext x
    simp [fwdDiff]
  rw [Function.iterate_succ_apply, hzero,
    Function.iterate_fixed (by ext; simp [fwdDiff]), eLpNorm_zero]

/-- The modulus of order $`0` at $`t \ge 0` is the $`L^p` seminorm of {lean}`f`. -/
@[simp]
theorem modulusOfSmoothness_order_zero (ht : 0 ≤ t) :
    μ.modulusOfSmoothness p 0 f t = eLpNorm f p μ :=
  le_antisymm (modulusOfSmoothness_le_iff.2 fun _ _ ↦ le_rfl)
    (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness (r := 0) (h := (0 : G)) (by simpa using ht))

/-- The modulus of smoothness is monotone in $`t`. -/
theorem modulusOfSmoothness_mono : Monotone (μ.modulusOfSmoothness p r f) :=
  fun _ _ hst ↦ modulusOfSmoothness_le_iff.2 fun _ hh ↦
    eLpNorm_fwdDiff_iter_le_modulusOfSmoothness (hh.trans hst)

variable (f) in
/-- *$`\rho`-subadditivity of the modulus*, $`\rho = \min 1 p`:
$`\omega_r(f + g, t)_p^{\rho} \le \omega_r(f, t)_p^{\rho} + \omega_r(g, t)_p^{\rho}`. -/
theorem modulusOfSmoothness_add_rpow_min_le (g : G → F) (t : ℝ) :
    μ.modulusOfSmoothness p r (f + g) t ^ (min 1 p).toReal ≤
      μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal +
        μ.modulusOfSmoothness p r g t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [fwdDiff_iter_add]
  refine (TauCeti.eLpNorm_add_rpow_min_le _ _).trans (add_le_add ?_ ?_) <;>
    gcongr <;> exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh

variable (f) in
/-- *Homogeneity of the modulus*: $`\omega_r(c \cdot f, t)_p = \|c\| \omega_r(f, t)_p`. -/
@[simp]
theorem modulusOfSmoothness_const_smul {𝕜 : Type*} [NormedDivisionRing 𝕜] [Module 𝕜 F]
    [NormSMulClass 𝕜 F] (c : 𝕜) (t : ℝ) :
    μ.modulusOfSmoothness p r (c • f) t = ‖c‖ₑ * μ.modulusOfSmoothness p r f t := by
  simp only [modulusOfSmoothness, fwdDiff_iter_const_smul, eLpNorm_const_smul, ENNReal.mul_iSup]

variable (f) in
/-- The modulus of smoothness of $`-f` is that of {lean}`f`. -/
@[simp]
theorem modulusOfSmoothness_neg (t : ℝ) :
    μ.modulusOfSmoothness p r (-f) t = μ.modulusOfSmoothness p r f t := by
  have hneg (h : G) : Δ_[h]^[r] (-f) = -Δ_[h]^[r] f := by
    simpa using fwdDiff_iter_const_smul h (-1 : ℤ) f r
  simp only [modulusOfSmoothness, hneg, eLpNorm_neg]

section Invariant

variable [MeasurableAdd G] [μ.IsAddRightInvariant]

variable (f) in
/-- *Raising the order of the modulus* by {lean}`k` multiplies its $`\rho`-th power,
$`\rho = \min 1 p`, by at most $`2^k`:
$`\omega_{r+k}(f, t)_p^{\rho} \le 2^k \omega_r(f, t)_p^{\rho}`, for a translation-invariant measure.
-/
theorem modulusOfSmoothness_order_add_rpow_min_le (r k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p (r + k) f t ^ (min 1 p).toReal ≤
      2 ^ k * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  rw [add_comm r k, Function.iterate_add_apply]
  refine (TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le _ h k).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh

variable (f) in
/-- *The modulus is bounded by the function*: $`\omega_r(f, t)_p^{\rho} \le 2^r \|f\|_p^{\rho}`,
$`\rho = \min 1 p`, for a translation-invariant measure. -/
theorem modulusOfSmoothness_rpow_min_le_two_pow_mul (r : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal ≤
      2 ^ r * eLpNorm f p μ ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (one_le_two : (1 : ℝ≥0∞) ≤ 2)
  exact (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h _ ↦
    TauCeti.eLpNorm_fwdDiff_iter_rpow_min_le f h r

variable (f) in
/-- *Raising the order of the modulus* by {lean}`k` costs at most a factor $`2^{k / \rho}`,
$`\rho = \min 1 p`: $`\omega_{r+k}(f, t)_p \le 2^{k / \rho} \omega_r(f, t)_p`, for a
translation-invariant measure. For $`p = 0` the factor $`(2^k)^{\rho^{-1}}` is $`1`. -/
theorem modulusOfSmoothness_order_add_le (r k : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p (r + k) f t ≤
      (2 ^ k) ^ (min 1 p).toReal⁻¹ * μ.modulusOfSmoothness p r f t := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    refine modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_
    by_cases hm : AEStronglyMeasurable (Δ_[h]^[r] f) μ
    · rw [add_comm r k, Function.iterate_add_apply, eLpNorm_exponent_zero (hm.fwdDiff_iter h k)]
      exact bot_le
    · exact (eLpNorm_of_not_aestronglyMeasurable hm).symm.trans_le
        (eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh) |>.trans' le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (modulusOfSmoothness_order_add_rpow_min_le f r k t)

variable (f) in
/-- *The modulus is bounded by the function*: $`\omega_r(f, t)_p \le 2^{r / \rho} \|f\|_p`,
$`\rho = \min 1 p`, for a translation-invariant measure. For $`p = 0` the factor
$`(2^r)^{\rho^{-1}}` is $`1`. -/
theorem modulusOfSmoothness_le_two_pow_rpow_inv_mul (r : ℕ) (t : ℝ) :
    μ.modulusOfSmoothness p r f t ≤ (2 ^ r) ^ (min 1 p).toReal⁻¹ * eLpNorm f p μ := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- for `p = 0` the seminorm only records measurability, which differences preserve
    simp only [_root_.min_zero, ENNReal.toReal_zero, inv_zero, ENNReal.rpow_zero, one_mul]
    by_cases hm : AEStronglyMeasurable f μ
    · exact ((modulusOfSmoothness_le_iff (c := 0)).2 fun h _ ↦
        (eLpNorm_exponent_zero (hm.fwdDiff_iter h r)).le).trans bot_le
    · rw [eLpNorm_of_not_aestronglyMeasurable hm]
      exact le_top
  exact ENNReal.le_rpow_inv_mul_of_rpow_le_mul_rpow (ENNReal.toReal_min_one_pos hp)
    (modulusOfSmoothness_rpow_min_le_two_pow_mul f r t)

variable (f) in
/-- *The dilation bound* $`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}`,
$`\rho = \min 1 p`, for $`p \ne 0`, a translation-invariant measure and $`m \in \mathbb{N}`,
provided every step of norm at most $`m t` is {lean}`m` times a step of norm at most {lean}`t`. On a
real normed space and on the torus this always holds
({forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`,
{forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq (hp : p ≠ 0) (r m : ℕ) (t : ℝ)
    (hdiv : ∀ h : G, ‖h‖ ≤ m * t → ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  refine (modulusOfSmoothness_rpow_le_iff (ENNReal.toReal_min_one_pos hp)).2 fun h hh ↦ ?_
  obtain ⟨h', hh', rfl⟩ := hdiv h hh
  refine (TauCeti.eLpNorm_fwdDiff_iter_nsmul_rpow_min_le hp f h' m r).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh'

omit [MeasurableSpace G] [MeasurableAdd G] in
/-- If every {lean}`h` is {lean}`m` times an element of norm at most $`\|h\| / m`, $`m \ne 0`, then
every step of norm at most $`m t` is {lean}`m` times a step of norm at most {lean}`t`. -/
private theorem exists_nsmul_eq_of_norm_le_mul {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (hdiv : ∀ h : G, ∃ h' : G, m • h' = h ∧ ‖h'‖ ≤ ‖h‖ / m) {h : G} (hh : ‖h‖ ≤ m * t) :
    ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h := by
  obtain ⟨h', rfl, hh'⟩ := hdiv h
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  exact ⟨h', hh'.trans ((div_le_iff₀ hm').2 (by rwa [mul_comm])), rfl⟩

variable (f) in
/-- *The dilation bound* $`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}`,
$`\rho = \min 1 p`, for $`m \ne 0` and a translation-invariant measure, provided every $`h` is
{lean}`m` times an element of norm at most $`\|h\| / m`. This holds on a real normed space
({forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le`) and on the torus
({forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_rpow_min_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq (r : ℕ) {m : ℕ}
    (hm : m ≠ 0) (t : ℝ) (hdiv : ∀ h : G, ∃ h' : G, m • h' = h ∧ ‖h'‖ ≤ ‖h‖ / m) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal := by
  rcases eq_or_ne p 0 with rfl | hp
  · simpa using one_le_pow₀ (Nat.one_le_cast.2 (Nat.pos_of_ne_zero hm) : (1 : ℝ≥0∞) ≤ m)
  exact modulusOfSmoothness_mul_rpow_min_le_of_exists_nsmul_eq f hp r m t fun _ ↦
    exists_nsmul_eq_of_norm_le_mul hm hdiv

variable (f) in
/-- *The dilation bound on a real normed space*:
$`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}`, $`\rho = \min 1 p`, for $`m \ne 0` and
a translation-invariant measure. -/
theorem modulusOfSmoothness_mul_rpow_min_le [NormedSpace ℝ G] (r : ℕ) {m : ℕ} (hm : m ≠ 0)
    (t : ℝ) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal :=
  modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq f r hm t fun h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hm).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

variable (f) in
/-- *The dilation bound for integer factors*
$`\omega_r(f, m t)_p \le (r (m - 1) + 1)^{1/p - 1}_+ m^r \omega_r(f, t)_p`, for a
translation-invariant measure and $`m \in \mathbb{N}`, provided every step of norm at most $`m t` is
{lean}`m` times a step of norm at most {lean}`t`. For $`1 \le p` the factor is $`m^r`. -/
theorem modulusOfSmoothness_mul_le_of_exists_nsmul_eq (r m : ℕ) (t : ℝ)
    (hdiv : ∀ h : G, ‖h‖ ≤ m * t → ∃ h' : G, ‖h'‖ ≤ t ∧ m • h' = h) :
    μ.modulusOfSmoothness p r f (m * t) ≤
      ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * m ^ r *
        μ.modulusOfSmoothness p r f t := by
  refine modulusOfSmoothness_le_iff.2 fun h hh ↦ ?_
  obtain ⟨h', hh', rfl⟩ := hdiv h hh
  refine (TauCeti.eLpNorm_fwdDiff_iter_nsmul_le f h' m r).trans ?_
  gcongr
  exact eLpNorm_fwdDiff_iter_le_modulusOfSmoothness hh'

variable (f) in
/-- *The dilation bound*
$`\omega_r(f, a t)_p \le r^{1/p - 1}_+ (1 + a)^{r + (1/p - 1)_+} \omega_r(f, t)_p` for every real
$`a \ge 0`, order $`r \ne 0` and translation-invariant measure, provided every $`h` is $`n` times an
element of norm at most $`\|h\| / n`, for each $`n \ne 0`. For $`1 \le p` it reads
$`\omega_r(f, a t)_p \le (1 + a)^r \omega_r(f, t)_p`. The hypothesis holds on a real normed space
({forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_le`) and on the torus
({forward}`MeasureTheory.Measure.modulusOfSmoothness_mul_le_unitAddTorus`). -/
theorem modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq {r : ℕ} (hr : r ≠ 0)
    (a : ℝ≥0) (t : ℝ) (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ h : G, ∃ h' : G, n • h' = h ∧ ‖h'‖ ≤ ‖h‖ / n) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t := by
  set e := (p⁻¹ - 1).toReal
  rcases lt_or_ge t 0 with ht | ht
  · rw [modulusOfSmoothness_of_nonpos hr (mul_nonpos_of_nonneg_of_nonpos a.coe_nonneg ht.le)]
    exact bot_le
  -- Round the factor up to the integer `m = ⌈a⌉₊ ≤ 1 + a`.
  set m := ⌈a⌉₊
  rcases eq_or_ne m 0 with hm | hm
  · rw [Nat.ceil_eq_zero, nonpos_iff_eq_zero] at hm
    rw [hm, NNReal.coe_zero, zero_mul, modulusOfSmoothness_of_nonpos hr le_rfl]
    exact bot_le
  have ham : (a : ℝ) ≤ m := by exact_mod_cast Nat.le_ceil a
  have hma : (m : ℝ≥0∞) ≤ 1 + a := by
    rw [add_comm]
    exact_mod_cast (Nat.ceil_lt_add_one (by positivity)).le
  have hcard : ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ≤ r * (1 + a) := by
    calc ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ≤ ((r * m : ℕ) : ℝ≥0∞) := by
          gcongr
          calc r * (m - 1) + 1 ≤ r * (m - 1) + r := by omega
            _ = r * m := by rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hm)]
      _ ≤ r * (1 + a) := by
          rw [Nat.cast_mul]
          gcongr
  calc μ.modulusOfSmoothness p r f (a * t) ≤ μ.modulusOfSmoothness p r f (m * t) :=
        modulusOfSmoothness_mono (mul_le_mul_of_nonneg_right ham ht)
    _ ≤ ((r * (m - 1) + 1 : ℕ) : ℝ≥0∞) ^ e * m ^ r * μ.modulusOfSmoothness p r f t :=
        modulusOfSmoothness_mul_le_of_exists_nsmul_eq f r m t fun _ ↦
          exists_nsmul_eq_of_norm_le_mul hm (hdiv m hm)
    _ ≤ (r * (1 + (a : ℝ≥0∞))) ^ e * (1 + (a : ℝ≥0∞)) ^ r * μ.modulusOfSmoothness p r f t := by
        gcongr
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, add_comm (r : ℝ),
          ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_natCast]
        ring

variable (f) in
/-- *The dilation bound on a real normed space*
$`\omega_r(f, a t)_p \le r^{1/p - 1}_+ (1 + a)^{r + (1/p - 1)_+} \omega_r(f, t)_p` for every real
$`a \ge 0`, order $`r \ne 0` and translation-invariant measure. -/
theorem modulusOfSmoothness_mul_le [NormedSpace ℝ G] {r : ℕ} (hr : r ≠ 0) (a : ℝ≥0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t :=
  modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq f hr a t fun _ hn h ↦
    (TauCeti.exists_nsmul_eq_and_norm_eq_div h hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

/-- *The modulus tends to zero*: for $`p < \infty`, $`f \in L^p` and an order $`r \ne 0`,
$`\omega_r(f, t)_p \to 0` as $`t \to 0`, for a translation-invariant, locally finite measure on a
Borel space that is inner regular for compact sets on sets of finite measure. These hypotheses give
the continuity of translation in $`L^p`. -/
theorem tendsto_modulusOfSmoothness_zero [BorelSpace G] [μ.InnerRegularCompactLTTop]
    [IsLocallyFiniteMeasure μ] (hp : p ≠ ∞) (hr : r ≠ 0) (hf : MemLp f p μ) :
    Tendsto (μ.modulusOfSmoothness p r f) (𝓝 0) (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · refine tendsto_const_nhds.congr fun t ↦ (le_antisymm
      (modulusOfSmoothness_le_iff.2 fun h _ ↦ ?_) bot_le).symm
    exact (eLpNorm_exponent_zero (hf.aestronglyMeasurable.fwdDiff_iter h r)).le
  have hρ := ENNReal.toReal_min_one_pos hp0
  -- The modulus of order one tends to zero by the continuity of translation in `Lᵖ`.
  have hone : Tendsto (μ.modulusOfSmoothness p 1 f) (𝓝 0) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (ENNReal.tendsto_nhds_zero.1 (hf.tendsto_eLpNorm_comp_add_sub hp) ε hε)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
    refine modulusOfSmoothness_le_iff.2 fun h hh ↦ hball ?_
    rw [dist_zero_right]
    exact hh.trans_lt ((le_abs_self t).trans_lt (by simpa using ht))
  -- Higher orders are controlled by the first: `ω_r ^ ρ ≤ 2 ^ (r - 1) ω_1 ^ ρ`.
  have hpow : Tendsto (fun t ↦ μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal) (𝓝 0) (𝓝 0) := by
    have hlim : Tendsto (fun t ↦ 2 ^ (r - 1) * μ.modulusOfSmoothness p 1 f t ^ (min 1 p).toReal)
        (𝓝 0) (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 2 ^ (r - 1)) (hone.ennrpow_const (min 1 p).toReal)
        (Or.inr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))
      rwa [ENNReal.zero_rpow_of_pos hρ, mul_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun t ↦ ?_
    have hr1 : 1 + (r - 1) = r := by omega
    simpa only [hr1] using modulusOfSmoothness_order_add_rpow_min_le f 1 (r - 1) t
  simpa [ENNReal.rpow_rpow_inv hρ.ne', ENNReal.zero_rpow_of_pos (inv_pos.2 hρ)] using
    hpow.ennrpow_const (min 1 p).toReal⁻¹

end Invariant

section Torus

variable {ι : Type*} [Fintype ι] {μ : Measure (UnitAddTorus ι)} [μ.IsAddRightInvariant]

variable (f : UnitAddTorus ι → F)

/-- *The dilation bound on the torus* $`\omega_r(f, m t)_p^{\rho} \le m^r \omega_r(f, t)_p^{\rho}`,
$`\rho = \min 1 p`, for $`m \ne 0` and a translation-invariant measure on
$`(\mathbb{R} / \mathbb{Z})^{\iota}`. -/
theorem modulusOfSmoothness_mul_rpow_min_le_unitAddTorus (r : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (m * t) ^ (min 1 p).toReal ≤
      m ^ r * μ.modulusOfSmoothness p r f t ^ (min 1 p).toReal :=
  modulusOfSmoothness_mul_rpow_min_le_of_forall_exists_nsmul_eq f r hm t fun h ↦
    (h.exists_nsmul_eq_and_norm_eq_div hm).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

/-- *The dilation bound on the torus*
$`\omega_r(f, a t)_p \le r^{1/p - 1}_+ (1 + a)^{r + (1/p - 1)_+} \omega_r(f, t)_p` for every real
$`a \ge 0`, order $`r \ne 0` and translation-invariant measure on
$`(\mathbb{R} / \mathbb{Z})^{\iota}`. -/
theorem modulusOfSmoothness_mul_le_unitAddTorus {r : ℕ} (hr : r ≠ 0) (a : ℝ≥0) (t : ℝ) :
    μ.modulusOfSmoothness p r f (a * t) ≤
      (r : ℝ≥0∞) ^ (p⁻¹ - 1).toReal * (1 + (a : ℝ≥0∞)) ^ ((r : ℝ) + (p⁻¹ - 1).toReal) *
        μ.modulusOfSmoothness p r f t :=
  modulusOfSmoothness_mul_le_of_forall_exists_nsmul_eq f hr a t fun _ hn h ↦
    (h.exists_nsmul_eq_and_norm_eq_div hn).imp fun _ hh ↦ ⟨hh.1, hh.2.le⟩

end Torus

end MeasureTheory.Measure
