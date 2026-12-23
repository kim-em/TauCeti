/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PositiveDefinite.Kernel.MaximumMeanDiscrepancy
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Statistics.Samples.UStatistic
import scripts.DocRoles

set_option doc.verso true

/-!
# The MMD statistics

For a kernel $`k : X \to X \to \mathbb{R}` and a sample $`z : \operatorname{Fin}(n) \to X \times X`
of pairs $`z_i = (x_i, y_i)`, the two-sample statistics of Gretton et al. are built from the kernel
on pairs

$`h(z, z') = k(x, x') + k(y, y') - k(x, y') - k(x', y)`

({forward}`TauCeti.mmdKernel`): the unbiased statistic {forward_lean (ns := TauCeti)}`mmdU k n` is
the U-statistic of $`h` and the biased statistic
$`\operatorname{mmdV}(k, n, z) = n^{-2} \sum_{i,j} h(z_i, z_j)` is its V-statistic.

For a positive-definite kernel with feature map $`\Phi`,
$`h(z, z') = \langle \Phi x - \Phi y, \Phi x' - \Phi y' \rangle`, and the biased statistic is the
squared maximum mean discrepancy of the empirical laws of the $`x_i` and of the $`y_i` when
singletons are measurable ({forward}`Matrix.PosSemidef.mmdV_eq_mmd_sq`); in any case it is
nonnegative ({forward}`Matrix.PosSemidef.mmdV_nonneg`). The two statistics differ by the diagonal
terms:
$`n \cdot \operatorname{mmdV} = (n - 1) \cdot \operatorname{mmdU} + n^{-1} \sum_i h(z_i, z_i)`
({forward}`TauCeti.natCast_mul_mmdV`). For $`n \le 1` there are no pairs of distinct indices, and
{forward_lean (ns := TauCeti)}`mmdU = 0`.

## Main definitions

* {forward_lean}`TauCeti.mmdKernel k`: the kernel $`h` on pairs.
* {forward_lean}`TauCeti.mmdU k n`: the unbiased MMD statistic, the U-statistic of $`h`.
* {forward_lean}`TauCeti.mmdV k n`: the biased MMD statistic, the V-statistic of $`h`.

## Main results

* {forward}`Matrix.PosSemidef.mmdKernel_eq_inner`:
  $`h(z, z') = \langle \Phi x - \Phi y, \Phi x' - \Phi y' \rangle`.
* {forward}`Matrix.PosSemidef.kernelMeanEmbedding_empiricalFiniteMeasure`: the mean embedding of an
  empirical law is the average of the feature vectors.
* {forward}`Matrix.PosSemidef.mmdV_eq_norm_sq`, {forward}`Matrix.PosSemidef.mmdV_nonneg`: the biased
  statistic is $`\left\| n^{-1} \sum_i (\Phi x_i - \Phi y_i) \right\|^2`, hence nonnegative.
* {forward}`Matrix.PosSemidef.mmdV_eq_mmd_sq`: on a space with measurable singletons, the biased
  statistic is the squared MMD of the two empirical laws.
* {forward}`TauCeti.mmdU_eq_sum_offDiag`, {forward}`TauCeti.natCast_mul_mmdV`: the U-statistic as an
  average over ordered pairs of distinct indices, and the relation between the two statistics.

## References

* A. Gretton, K. M. Borgwardt, M. J. Rasch, B. Schölkopf and A. Smola, _A kernel two-sample test_,
  J. Mach. Learn. Res. 13 (2012), 723–773, Lemma 6 and equations (3)–(5).
-/

public section

noncomputable section

open MeasureTheory Finset
open scoped InnerProductSpace

namespace TauCeti

variable {X : Type*}

/-- The kernel on pairs of the MMD statistics:
$`h(z, z') = k(x, x') + k(y, y') - k(x, y') - k(x', y)` for $`z = (x, y)` and $`z' = (x', y')`. -/
def mmdKernel (k : X → X → ℝ) (z z' : X × X) : ℝ :=
  k z.1 z'.1 + k z.2 z'.2 - k z.1 z'.2 - k z'.1 z.2

/-- The defining formula of {name}`mmdKernel`. -/
theorem mmdKernel_def (k : X → X → ℝ) (z z' : X × X) :
    mmdKernel k z z' = k z.1 z'.1 + k z.2 z'.2 - k z.1 z'.2 - k z'.1 z.2 :=
  (rfl)

/-- The kernel on pairs is symmetric when the original kernel is symmetric. -/
theorem mmdKernel_comm {k : X → X → ℝ} (hk : ∀ x y, k x y = k y x) (z z' : X × X) :
    mmdKernel k z z' = mmdKernel k z' z := by
  rw [mmdKernel_def, mmdKernel_def, hk z.1 z'.1, hk z.2 z'.2]
  ring

/-- The unbiased MMD statistic of {lean}`n` pairs: the U-statistic of order $`2` of
{lean}`mmdKernel k`. It is $`0` for $`n \le 1`. -/
def mmdU (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) : ℝ :=
  uStatistic 2 n (fun w ↦ mmdKernel k (w 0) (w 1)) z

/-- The defining formula of {name}`mmdU`. -/
theorem mmdU_def (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdU k n z = uStatistic 2 n (fun w ↦ mmdKernel k (w 0) (w 1)) z :=
  (rfl)

/-- The biased MMD statistic of {lean}`n` pairs: the V-statistic $`n^{-2} \sum_{i,j} h(z_i, z_j)` of
{lean}`mmdKernel k`. It is $`0` for $`n = 0`. -/
def mmdV (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) : ℝ :=
  ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, mmdKernel k (z i) (z j)

/-- The defining formula of {name}`mmdV`. -/
theorem mmdV_def (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdV k n z = ((n : ℝ) ^ 2)⁻¹ * ∑ i, ∑ j, mmdKernel k (z i) (z j) :=
  (rfl)

/-- With fewer than two pairs there are no pairs of distinct indices, and the unbiased statistic
is $`0`. -/
@[simp]
theorem mmdU_of_le_one (k : X → X → ℝ) {n : ℕ} (hn : n ≤ 1) (z : Fin n → X × X) :
    mmdU k n z = 0 :=
  uStatistic_of_lt _ _ (by omega)

/-- The biased statistic of the empty sample is $`0`. -/
@[simp]
theorem mmdV_zero (k : X → X → ℝ) (z : Fin 0 → X × X) : mmdV k 0 z = 0 := by
  simp [mmdV_def]

/-- The unbiased statistic is the average of $`h(z_i, z_j)` over the $`n(n - 1)` ordered pairs
$`(i, j)` of distinct indices. -/
theorem mmdU_eq_sum_offDiag (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    mmdU k n z = ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, mmdKernel k (z p.1) (z p.2) :=
  uStatistic_two_eq_sum_offDiag (mmdKernel k) z

/-- *The two MMD statistics.* For every {lean}`n`,
$`n \cdot \operatorname{mmdV} = (n - 1) \cdot \operatorname{mmdU} + n^{-1} \sum_i h(z_i, z_i)`: the
V-statistic is the U-statistic plus the diagonal terms. -/
theorem natCast_mul_mmdV (k : X → X → ℝ) (n : ℕ) (z : Fin n → X × X) :
    n * mmdV k n z = (n - 1) * mmdU k n z + (n : ℝ)⁻¹ * ∑ i, mmdKernel k (z i) (z i) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mmdU_of_le_one]
  rcases (Nat.one_le_iff_ne_zero.2 hn.ne').eq_or_lt with rfl | hn1
  · simp [mmdV_def, mmdU_of_le_one]
  have hsplit : ∑ i, ∑ j, mmdKernel k (z i) (z j) =
      ∑ p ∈ (univ : Finset (Fin n)).offDiag, mmdKernel k (z p.1) (z p.2) +
        ∑ i, mmdKernel k (z i) (z i) := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag, add_comm]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn10 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hn1.ne')
  rw [mmdV_def, mmdU_eq_sum_offDiag, hsplit, Nat.cast_mul, Nat.cast_pred hn]
  field_simp

end TauCeti

namespace Matrix.PosSemidef

open TauCeti TauCeti.Probability

variable {X : Type*} {k : X → X → ℝ}

/-- For a positive-definite kernel with canonical feature map $`\Phi`, the kernel on pairs is the
inner product $`h(z, z') = \langle \Phi x - \Phi y, \Phi x' - \Phi y' \rangle`. -/
theorem mmdKernel_eq_inner (hk : Matrix.PosSemidef k) (z z' : X × X) :
    mmdKernel k z z' = ⟪hk.kolmogorovFeature z.1 - hk.kolmogorovFeature z.2,
      hk.kolmogorovFeature z'.1 - hk.kolmogorovFeature z'.2⟫_ℝ := by
  have hs := hk.isHermitian.apply z'.1 z.2
  simp only [star_trivial] at hs
  simp only [inner_sub_left, inner_sub_right, inner_kolmogorovFeature, mmdKernel_def, hs]
  ring

/-- For a positive-definite kernel with canonical feature map $`\Phi`, the biased MMD statistic is
the squared norm $`\left\| n^{-1} \sum_i (\Phi x_i - \Phi y_i) \right\|^2` of the averaged feature
differences. -/
theorem mmdV_eq_norm_sq (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    mmdV k n z =
      ‖(n : ℝ)⁻¹ • ∑ i, (hk.kolmogorovFeature (z i).1 - hk.kolmogorovFeature (z i).2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner,
    mmdV_def]
  simp only [inner_sum, ← hk.mmdKernel_eq_inner]
  rw [← mul_assoc, ← mul_inv, sq]

/-- For a positive-definite kernel the biased MMD statistic is nonnegative. -/
theorem mmdV_nonneg (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    0 ≤ mmdV k n z := by
  rw [hk.mmdV_eq_norm_sq]
  positivity

variable [MeasurableSpace X] [MeasurableSingletonClass X]

/-- The mean embedding of the empirical law of a finite family is the average of the feature
vectors of its members (the zero vector for an empty family). -/
theorem kernelMeanEmbedding_empiricalFiniteMeasure (hk : Matrix.PosSemidef k) {κ : Type*}
    [Fintype κ] (x : κ → X) :
    hk.kernelMeanEmbedding (empiricalFiniteMeasure x : Measure X) =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ • ∑ i, hk.kolmogorovFeature (x i) := by
  rw [kernelMeanEmbedding_def, integral_empiricalFiniteMeasure_of_measurableSingletonClass]

/-- *The biased MMD statistic is the squared MMD of the empirical laws.* For a
positive-definite kernel on a space with measurable singletons, {lean}`mmdV k n z` is the squared
maximum mean discrepancy of the empirical laws of the first and of the second coordinates of the
sample. -/
theorem mmdV_eq_mmd_sq (hk : Matrix.PosSemidef k) {n : ℕ} (z : Fin n → X × X) :
    mmdV k n z = hk.mmd (empiricalFiniteMeasure (fun i ↦ (z i).1))
      (empiricalFiniteMeasure (fun i ↦ (z i).2)) ^ 2 := by
  rw [mmd_def, hk.kernelMeanEmbedding_empiricalFiniteMeasure,
    hk.kernelMeanEmbedding_empiricalFiniteMeasure, ← smul_sub, ← Finset.sum_sub_distrib,
    Fintype.card_fin, hk.mmdV_eq_norm_sq]

end Matrix.PosSemidef
