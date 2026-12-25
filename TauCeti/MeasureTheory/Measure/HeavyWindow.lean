/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.MeasureTheory.Covering.PackingNumber
import TauCeti.Order.Filter.AtTopBot.Cluster
import scripts.DocRoles

set_option doc.verso true

/-!
# Heavy windows of finite measures on the line

Let $`\nu` be a finite measure on $`\mathbb{R}`, $`\delta > 0` and $`\mathcal{l} > 0`. Call a window
$`(s, s + \mathcal{l})` _heavy_ if $`\delta \le \nu (s, s + \mathcal{l})`. Windows starting at
heights more than $`\mathcal{l}` apart are disjoint, so at most $`\nu \mathbb{R} / \delta` of them
are heavy at once. This file shows that the heavy windows are therefore gathered around finitely
many heights, and that along a sequence of such measures with a common bound on their masses these
heights can be taken to drift apart.

* *One measure.* There is a finite set $`T` of starting points of heavy windows with
  $`\#T \cdot \delta \le \nu(\mathbb{R})` such that every heavy window starts within $`\mathcal{l}`
  of a point of $`T`
  ({forward}`MeasureTheory.Measure.exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le`). Its
  points are the starts of the windows centred at an $`\mathcal{l}`-net of centres of heavy windows
  whose closed balls of radius $`\mathcal{l} / 2`, each containing a heavy window, are pairwise
  disjoint ({name}`TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall`).
* *Sequences of measures.* Combining this with the clustering of finite sets of reals of bounded
  cardinality around drifting heights
  ({name}`TauCeti.exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le`), for measures $`\nu k`
  on $`\mathbb{R}` of masses at most $`E < \infty`, along a subsequence there are finitely many
  heights $`\sigma i n` drifting apart, each the start of a heavy window of $`\nu(\varphi(n))`, such
  that every heavy window of $`\nu(\varphi(n))` starts within a fixed distance $`D` of one of them
  ({forward}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le`).
* *Measures on a half-line.* If moreover every $`\nu k` vanishes on $`(-\infty, a]`, the heights can
  be taken to escape to $`\infty`, all of them above $`a`, at the price of covering only the heavy
  windows starting at least a fixed distance above $`a`
  ({forward}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero`).
  A lowest height staying bounded along a subsequence is dropped: its heavy windows start a bounded
  distance above $`a`. The mirror statement for measures vanishing on $`[a, \infty)` has heights
  escaping to $`-\infty`
  ({forward}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Ici_eq_zero`).
* *Measures on a band.* If every $`\nu k` vanishes on $`(-\infty, a]` and on $`[b k, \infty)`, the
  heights can be taken to escape from both ends of the band, $`\sigma i n - a \to \infty` and
  $`b(\varphi(n)) - \sigma i n \to \infty`, at the price of covering only the heavy windows starting
  a fixed distance inside the band (in the namespace TauCeti,
  {forward (full := TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_Ici_eq_zero)}`exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_Ici_eq_zero`).
  A highest height staying a bounded distance below $`b(\varphi(n))` along a subsequence is dropped
  as well.

For the energy distributions of a sequence of Floer cylinders of bounded energy along the $`s`-axis
({name (scope := "TauCeti.MeasureTheory.Measure.Strip")}`TauCeti.stripMeasure`), these heights are
where the levels of a breaking limit are read off: away from them, every window of length
$`\mathcal{l}` carries energy less than $`\delta`. For Floer solutions on a half-cylinder, as on an
end of a punctured surface read in an end chart, the heights on a half-line are where the levels
breaking off along the end are read, while the energy at bounded heights stays with the limit on the
surface. For Floer solutions on the long necks of a family of punctured surfaces, the heights on a
band are where the levels breaking off along the necks are read, while the energy a bounded distance
from either end of a neck stays with the limits on the pieces at its ends.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. *120* (1989),
  575–611, on the compactness of spaces of connecting trajectories up to breaking.
* D. Salamon, _Lectures on Floer homology_, in _Symplectic geometry and topology_, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on choosing the levels of a breaking sequence.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

namespace MeasureTheory.Measure

/-- *The heavy windows of a finite measure start near finitely many heights.* Let {lean}`ν` be a
measure on $`\mathbb{R}` of finite total mass, $`\delta \ne 0` and $`\mathcal{l} > 0`. There is a
finite set $`T` of starting points of windows $`(\tau, \tau + \mathcal{l})` of measure at least
{lean}`δ`, with $`\#T \cdot \delta \le \nu(\mathbb{R})`, such that every window
$`(s, s + \mathcal{l})` of measure at least {lean}`δ` starts within {lean}`ℓ` of a point of $`T`. -/
theorem exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le (ν : Measure ℝ)
    (hν : ν univ ≠ ∞) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ T : Finset ℝ, (T.card : ℝ≥0∞) * δ ≤ ν univ ∧ (∀ τ ∈ T, δ ≤ ν (Ioo τ (τ + ℓ))) ∧
      ∀ s, δ ≤ ν (Ioo s (s + ℓ)) → ∃ τ ∈ T, |s - τ| ≤ ℓ := by
  -- A finite `ℓ`-net `C` of the centres of heavy windows, whose closed balls of radius `ℓ / 2`,
  -- each containing a heavy window, are disjoint; `T` is the set of starting points.
  obtain ⟨C, hCA, hCcov, -, hCcard⟩ := TauCeti.exists_finset_isCover_pairwiseDisjoint_closedBall
    (μ := ν) (ε := ℓ.toNNReal) (A := {c | δ ≤ ν (Ioo (c - ℓ / 2) (c + ℓ / 2))})
    (fun c hc ↦ hc.trans (measure_mono (by
      rw [Real.coe_toNNReal _ hℓ.le, Real.closedBall_eq_Icc]
      exact Ioo_subset_Icc_self)))
    hδ (ne_top_of_le_ne_top hν (measure_mono (subset_univ _)))
  rw [Metric.isCover_iff_subset_iUnion_closedBall] at hCcov
  refine ⟨C.image (· - ℓ / 2), ?_, fun τ hτ ↦ ?_, fun s hs ↦ ?_⟩
  · exact (mul_le_mul_left (by exact_mod_cast Finset.card_image_le) δ).trans
      (hCcard.trans (measure_mono (subset_univ _)))
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hτ
    rw [show c - ℓ / 2 + ℓ = c + ℓ / 2 by ring]
    exact hCA hc
  · -- The centre of a heavy window lies within `ℓ` of a point of the net.
    have hsA : δ ≤ ν (Ioo (s + ℓ / 2 - ℓ / 2) (s + ℓ / 2 + ℓ / 2)) := by
      rwa [add_sub_cancel_right, add_assoc, add_halves]
    obtain ⟨c, hc, hsc⟩ := mem_iUnion₂.1 (hCcov hsA)
    rw [Metric.mem_closedBall, Real.dist_eq, Real.coe_toNNReal _ hℓ.le] at hsc
    exact ⟨c - ℓ / 2, Finset.mem_image_of_mem _ hc,
      (congrArg abs (by ring : s - (c - ℓ / 2) = s + ℓ / 2 - c)).trans_le hsc⟩

end MeasureTheory.Measure

namespace TauCeti

/-- *The heavy windows of a sequence of measures cluster around drifting heights.* Let $`\nu k` be
measures on $`\mathbb{R}` of total masses at most $`E < \infty`, and let $`\delta \ne 0` and
$`\mathcal{l} > 0`. Then there are a subsequence $`\varphi`, a number $`m` of heights $`\sigma i n`
($`i < m`) and a distance $`D`, such that the heights drift apart,
$`\sigma j n - \sigma i n \to \infty` for $`i < j < m`, each height starts a window
$`(\sigma i n, \sigma i n + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ`, and
every window $`(s, s + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ` starts within
$`D` of one of the heights. -/
theorem exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  choose T hTcard hTmem hTcov using fun k ↦
    (ν k).exists_finset_forall_le_measure_Ioo_imp_exists_abs_sub_le
      (ne_top_of_le_ne_top hE (hν k)) hδ hℓ
  -- The sets `T k` have uniformly bounded cardinality, since `#T k * δ ≤ E`.
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hδ hE
  have hcard : ∀ k, (T k).card ≤ N := fun k ↦ by
    by_contra! h
    have := (hTcard k).trans (hν k)
    exact (hN.trans_le ((mul_le_mul_left (by exact_mod_cast h.le) _).trans this)).false
  obtain ⟨φ, hφ, m, σ, D, hσ, hmem, hcov⟩ :=
    exists_strictMono_forall_mem_exists_abs_sub_le_of_card_le T hcard
  refine ⟨φ, hφ, m, σ, D + ℓ, hσ, fun i hi n ↦ hTmem _ _ (hmem i hi n), fun n s hs ↦ ?_⟩
  obtain ⟨τ, hτ, hsτ⟩ := hTcov (φ n) s hs
  obtain ⟨i, hi, hiD⟩ := hcov n τ hτ
  refine ⟨i, hi, ?_⟩
  exact (abs_sub_le s τ (σ i n)).trans (by linarith)

/-- The heights of {name}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le` for
measures vanishing on $`(-\infty, a]`, with the lowest height dropped when it stays bounded along a
subsequence: the remaining heights tend to $`\infty`, and every heavy window starting far enough
above {lean}`a` starts near one of them. -/
private theorem exists_strictMono_forall_tendsto_atTop_of_measure_Iic_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Iic a) = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, a + D ≤ s → δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le ν hE hν hδ hℓ
  -- A heavy window meets `(a, ∞)`, so every height lies above `a - ℓ`.
  have hlow : ∀ i < m, ∀ n, a - ℓ < σ i n := fun i hi n ↦ by
    by_contra! h
    refine hδ (nonpos_iff_eq_zero.1 ((hheavy i hi n).trans_eq ?_))
    exact MeasureTheory.measure_mono_null (fun s hs ↦ mem_Iic.2 (by linarith [hs.2])) (ha _)
  -- The heights above the lowest one drift away from it, so they tend to `∞`.
  have hup : ∀ j, 0 < j → j < m → Tendsto (σ j) atTop atTop := fun j hj hjm ↦
    tendsto_atTop_mono (fun n ↦ by linarith [hlow 0 (by omega) n])
      (tendsto_atTop_add_const_right atTop (a - ℓ) (hσ 0 j hj hjm))
  by_cases hb : 0 < m ∧ ∃ C, ∃ᶠ n in atTop, σ 0 n ≤ C
  · -- The lowest height stays below `C` along a subsequence `ψ`: drop it.
    obtain ⟨hm, C, hC⟩ := hb
    obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop hC
    refine ⟨φ ∘ ψ, hφ.comp hψ, m - 1, fun i n ↦ σ (i + 1) (ψ n), max D (C + D - a + 1),
      fun i j hij hj ↦ (hσ (i + 1) (j + 1) (by omega) (by omega)).comp hψ.tendsto_atTop,
      fun i hi ↦ (hup (i + 1) (by omega) (by omega)).comp hψ.tendsto_atTop,
      fun i hi n ↦ hheavy (i + 1) (by omega) (ψ n), fun n s hs hsν ↦ ?_⟩
    obtain ⟨_ | i, hi, hiD⟩ := hcov (ψ n) s hsν
    · -- A heavy window near the dropped height starts below `C + D`.
      linarith [hψC n, le_max_right D (C + D - a + 1), (abs_le.1 hiD).2]
    · exact ⟨i, by omega, hiD.trans (le_max_left _ _)⟩
  · -- Otherwise the lowest height tends to `∞` as well.
    refine ⟨φ, hφ, m, σ, D, hσ, fun i hi ↦ ?_, hheavy, fun n s _ hs ↦ hcov n s hs⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [not_and, not_exists, not_frequently, not_le] at hb
      exact tendsto_atTop.2 fun C ↦ (hb hi C).mono fun _ h ↦ h.le
    · exact hup i hi0 hi

/-- *The heavy windows of measures on a half-line cluster around heights escaping to $`\infty`.* Let
$`\nu k` be measures on $`\mathbb{R}` vanishing on $`(-\infty, a]`, of total masses at most
$`E < \infty`, and let $`\delta \ne 0` and $`\mathcal{l} > 0`. Then there are a subsequence
$`\varphi`, a number $`m` of heights $`\sigma i n` ($`i < m`) and a distance $`D`, such that the
heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j < m`, and escape to
$`\infty`, $`\sigma i n \to \infty`, all of them above {lean}`a`; each height starts a window
$`(\sigma i n, \sigma i n + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ`; and
every window $`(s, s + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ` starting at
$`s \ge a + D` starts within $`D` of one of the heights.

Heavy windows near {lean}`a` are not represented by a height: for the energy distributions of Floer
solutions on the half-cylinder $`(a, \infty) \times \mathbb{R}`, as on an end of a punctured
surface, they belong to the limit on the surface itself, and the heights are where the levels
breaking off along the end are read. -/
theorem exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Iic a) = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧ (∀ i < m, ∀ n, a < σ i n) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, a + D ≤ s → δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, htop, hheavy, hcov⟩ :=
    exists_strictMono_forall_tendsto_atTop_of_measure_Iic_eq_zero ν hE hν ha hδ hℓ
  -- Drop the first terms of the subsequence, before every height is above `a`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range m)).2
    fun i hi ↦ (htop i (Finset.mem_range.1 hi)).eventually_gt_atTop a)
  refine ⟨fun n ↦ φ (n + N), hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, m,
    fun i n ↦ σ i (n + N), D, fun i j hij hj ↦ (hσ i j hij hj).comp (tendsto_add_atTop_nat N),
    fun i hi ↦ (htop i hi).comp (tendsto_add_atTop_nat N),
    fun i hi n ↦ hN (n + N) (by omega) i (Finset.mem_range.2 hi),
    fun i hi n ↦ hheavy i hi (n + N), fun n s hs h ↦ hcov (n + N) s hs h⟩


/-- The heights of {name}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le` for
measures vanishing on $`[a, \infty)`, with the highest height dropped when it stays bounded along a
subsequence: the remaining heights tend to $`-\infty`, and every heavy window starting far enough
below {lean}`a` starts near one of them. -/
private theorem exists_strictMono_forall_tendsto_atBot_of_measure_Ici_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Ici a) = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atBot) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, s + D ≤ a → δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le ν hE hν hδ hℓ
  -- A heavy window meets `(-∞, a)`, so every height lies below `a`.
  have hhigh : ∀ i < m, ∀ n, σ i n < a := fun i hi n ↦ by
    by_contra! h
    refine hδ (nonpos_iff_eq_zero.1 ((hheavy i hi n).trans_eq ?_))
    exact MeasureTheory.measure_mono_null (fun s hs ↦ mem_Ici.2 (by linarith [hs.1])) (ha _)
  -- The heights below the highest one drift away from it, so they tend to `-∞`.
  have hdown : ∀ j, j + 1 < m → Tendsto (σ j) atTop atBot := fun j hj ↦ by
    have h : Tendsto (fun n ↦ -(σ (m - 1) n - σ j n) + a) atTop atBot :=
      tendsto_atBot_add_const_right atTop a
        (tendsto_neg_atTop_atBot.comp (hσ j (m - 1) (by omega) (by omega)))
    exact tendsto_atBot_mono (fun n ↦ by linarith [hhigh (m - 1) (by omega) n]) h
  by_cases hb : 0 < m ∧ ∃ C, ∃ᶠ n in atTop, C ≤ σ (m - 1) n
  · -- The highest height stays above `C` along a subsequence `ψ`: drop it.
    obtain ⟨hm, C, hC⟩ := hb
    obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop hC
    refine ⟨φ ∘ ψ, hφ.comp hψ, m - 1, fun i n ↦ σ i (ψ n), max D (a - C + D + 1),
      fun i j hij hj ↦ (hσ i j hij (by omega)).comp hψ.tendsto_atTop,
      fun i hi ↦ (hdown i (by omega)).comp hψ.tendsto_atTop,
      fun i hi n ↦ hheavy i (by omega) (ψ n), fun n s hs hsν ↦ ?_⟩
    obtain ⟨i, hi, hiD⟩ := hcov (ψ n) s hsν
    rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with hi' | rfl
    · exact ⟨i, hi', hiD.trans (le_max_left _ _)⟩
    · -- A heavy window near the dropped height starts above `C - D`.
      linarith [hψC n, le_max_right D (a - C + D + 1), (abs_le.1 hiD).1]
  · -- Otherwise the highest height tends to `-∞` as well.
    refine ⟨φ, hφ, m, σ, D, hσ, fun i hi ↦ ?_, hheavy, fun n s _ hs ↦ hcov n s hs⟩
    rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with hi' | rfl
    · exact hdown i (by omega)
    · simp only [not_and, not_exists, not_frequently, not_le] at hb
      exact tendsto_atBot.2 fun C ↦ (hb (by omega) C).mono fun _ h ↦ h.le

/-- *The heavy windows of measures on a half-line cluster around heights escaping to $`-\infty`.*
Let $`\nu k` be measures on $`\mathbb{R}` vanishing on $`[a, \infty)`, of total masses at most
$`E < \infty`, and let $`\delta \ne 0` and $`\mathcal{l} > 0`. Then there are a subsequence
$`\varphi`, a number $`m` of heights $`\sigma i n` ($`i < m`) and a distance $`D`, such that the
heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j < m`, and escape to
$`-\infty`, $`\sigma i n \to -\infty`, the windows $`(\sigma i n, \sigma i n + \mathcal{l})` all
lying below {lean}`a`; each of these windows has $`\nu(\varphi(n))`-measure at least {lean}`δ`; and
every window $`(s, s + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ` with
$`s + D \le a` starts within $`D` of one of the heights. This is the mirror image of
{name}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero`,
for the negative end of a half-cylinder $`(-\infty, a) \times \mathbb{R}`. -/
theorem exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Ici_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Ici a) = 0) {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atBot) ∧ (∀ i < m, ∀ n, σ i n + ℓ < a) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, s + D ≤ a → δ ≤ ν (φ n) (Ioo s (s + ℓ)) → ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, hbot, hheavy, hcov⟩ :=
    exists_strictMono_forall_tendsto_atBot_of_measure_Ici_eq_zero ν hE hν ha hδ hℓ
  -- Drop the first terms of the subsequence, before every window at a height is below `a`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range m)).2
    fun i hi ↦ (hbot i (Finset.mem_range.1 hi)).eventually_lt_atBot (a - ℓ))
  refine ⟨fun n ↦ φ (n + N), hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, m,
    fun i n ↦ σ i (n + N), D, fun i j hij hj ↦ (hσ i j hij hj).comp (tendsto_add_atTop_nat N),
    fun i hi ↦ (hbot i hi).comp (tendsto_add_atTop_nat N),
    fun i hi n ↦ by linarith [hN (n + N) (by omega) i (Finset.mem_range.2 hi)],
    fun i hi n ↦ hheavy i hi (n + N), fun n s hs h ↦ hcov (n + N) s hs h⟩

/-- The heights of
{name}`TauCeti.exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero`
for measures $`\nu k` vanishing on $`(-\infty, a]` and on $`[b k, \infty)`, with the highest height
dropped when it stays a bounded distance below $`b(\varphi(n))` along a subsequence: the remaining
heights also escape from the top of the band, $`b(\varphi(n)) - \sigma i n \to \infty`, and every
heavy window starting far enough above {lean}`a` and below $`b(\varphi(n))` starts near one of them.
-/
private theorem exists_strictMono_forall_tendsto_sub_atTop_of_measure_Iic_Ici_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Iic a) = 0) {b : ℕ → ℝ} (hb : ∀ k, ν k (Ici (b k)) = 0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧
      (∀ i < m, Tendsto (fun n ↦ b (φ n) - σ i n) atTop atTop) ∧ (∀ i < m, ∀ n, a < σ i n) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, a + D ≤ s → s + D ≤ b (φ n) → δ ≤ ν (φ n) (Ioo s (s + ℓ)) →
        ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, htop, ha', hheavy, hcov⟩ :=
    exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_eq_zero ν hE hν
      ha hδ hℓ
  -- A heavy window meets `(-∞, b (φ n))`, so every height lies below `b (φ n)`.
  have hhigh : ∀ i < m, ∀ n, σ i n < b (φ n) := fun i hi n ↦ by
    by_contra! h
    refine hδ (nonpos_iff_eq_zero.1 ((hheavy i hi n).trans_eq ?_))
    exact MeasureTheory.measure_mono_null (fun s hs ↦ mem_Ici.2 (by linarith [hs.1])) (hb _)
  -- The heights below the highest one drift away from it, so they escape from the top of the band
  -- once the highest one does, along any subsequence `ψ`.
  have hdown : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ j, j + 1 < m →
      Tendsto (fun n ↦ b (φ (ψ n)) - σ j (ψ n)) atTop atTop := fun ψ hψ j hj ↦
    tendsto_atTop_mono (fun n ↦ by
        simp only [Function.comp_apply]; linarith [hhigh (m - 1) (by omega) (ψ n)])
      ((hσ j (m - 1) (by omega) (by omega)).comp hψ.tendsto_atTop)
  by_cases hc : 0 < m ∧ ∃ C, ∃ᶠ n in atTop, b (φ n) - σ (m - 1) n ≤ C
  · -- The highest height stays within `C` of `b (φ n)` along a subsequence `ψ`: drop it.
    obtain ⟨hm, C, hC⟩ := hc
    obtain ⟨ψ, hψ, hψC⟩ := extraction_of_frequently_atTop hC
    refine ⟨φ ∘ ψ, hφ.comp hψ, m - 1, fun i n ↦ σ i (ψ n), max D (C + D + 1),
      fun i j hij hj ↦ (hσ i j hij (by omega)).comp hψ.tendsto_atTop,
      fun i hi ↦ (htop i (by omega)).comp hψ.tendsto_atTop,
      fun i hi ↦ hdown ψ hψ i (by omega), fun i hi n ↦ ha' i (by omega) (ψ n),
      fun i hi n ↦ hheavy i (by omega) (ψ n), fun n s has hsb hsν ↦ ?_⟩
    obtain ⟨i, hi, hiD⟩ := hcov (ψ n) s (by linarith [le_max_left D (C + D + 1)]) hsν
    rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with hi' | rfl
    · exact ⟨i, hi', hiD.trans (le_max_left _ _)⟩
    · -- A heavy window near the dropped height starts above `b (φ (ψ n)) - C - D`.
      have := hψC n
      simp only [Function.comp_apply] at hsb ⊢
      linarith [le_max_right D (C + D + 1), (abs_le.1 hiD).1]
  · -- Otherwise the highest height escapes from the top of the band as well.
    refine ⟨φ, hφ, m, σ, D, hσ, htop, fun i hi ↦ ?_, ha', hheavy,
      fun n s has _ hs ↦ hcov n s has hs⟩
    rcases (Nat.le_sub_one_of_lt hi).lt_or_eq with hi' | rfl
    · exact hdown id strictMono_id i (by omega)
    · simp only [not_and, not_exists, not_frequently, not_le] at hc
      exact tendsto_atTop.2 fun C ↦ (hc (by omega) C).mono fun _ h ↦ h.le

/-- *The heavy windows of measures on a band cluster around heights escaping from both ends.* Let
$`\nu k` be measures on $`\mathbb{R}` vanishing on $`(-\infty, a]` and on $`[b k, \infty)`, of total
masses at most $`E < \infty`, and let $`\delta \ne 0` and $`\mathcal{l} > 0`. Then there are a
subsequence $`\varphi`, a number $`m` of heights $`\sigma i n` ($`i < m`) and a distance $`D`, such
that the heights drift apart, $`\sigma j n - \sigma i n \to \infty` for $`i < j < m`, and escape
from both ends of the band, $`\sigma i n - a \to \infty` and
$`b(\varphi(n)) - \sigma i n \to \infty`, the windows $`(\sigma i n, \sigma i n + \mathcal{l})` all
lying in $`(a, b(\varphi(n)))`; each of these windows has $`\nu(\varphi(n))`-measure at least
{lean}`δ`; and every window $`(s, s + \mathcal{l})` of $`\nu(\varphi(n))`-measure at least {lean}`δ`
with $`a + D \le s` and $`s + D \le b(\varphi(n))` starts within $`D` of one of the heights.

Heavy windows a bounded distance from either end of the band are not represented by a height: for
the energy distributions of Floer solutions on the long necks $`(a, b k) \times \mathbb{R}` of a
family of punctured surfaces, they belong to the limits on the pieces at the two ends of the necks,
and the heights are where the levels breaking off along the necks are read. -/
theorem exists_strictMono_forall_le_measure_Ioo_imp_exists_abs_sub_le_of_measure_Iic_Ici_eq_zero
    (ν : ℕ → MeasureTheory.Measure ℝ) {E : ℝ≥0∞} (hE : E ≠ ∞) (hν : ∀ k, ν k univ ≤ E)
    {a : ℝ} (ha : ∀ k, ν k (Iic a) = 0) {b : ℕ → ℝ} (hb : ∀ k, ν k (Ici (b k)) = 0)
    {δ : ℝ≥0∞} (hδ : δ ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ m : ℕ, ∃ σ : ℕ → ℕ → ℝ, ∃ D : ℝ,
      (∀ i j, i < j → j < m → Tendsto (fun n ↦ σ j n - σ i n) atTop atTop) ∧
      (∀ i < m, Tendsto (σ i) atTop atTop) ∧
      (∀ i < m, Tendsto (fun n ↦ b (φ n) - σ i n) atTop atTop) ∧
      (∀ i < m, ∀ n, a < σ i n ∧ σ i n + ℓ < b (φ n)) ∧
      (∀ i < m, ∀ n, δ ≤ ν (φ n) (Ioo (σ i n) (σ i n + ℓ))) ∧
      ∀ n s, a + D ≤ s → s + D ≤ b (φ n) → δ ≤ ν (φ n) (Ioo s (s + ℓ)) →
        ∃ i < m, |s - σ i n| ≤ D := by
  obtain ⟨φ, hφ, m, σ, D, hσ, htop, hbot, ha', hheavy, hcov⟩ :=
    exists_strictMono_forall_tendsto_sub_atTop_of_measure_Iic_Ici_eq_zero ν hE hν ha hb hδ hℓ
  -- Drop the first terms of the subsequence, before every window at a height is below the top.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_all_finset (Finset.range m)).2
    fun i hi ↦ (hbot i (Finset.mem_range.1 hi)).eventually_gt_atTop ℓ)
  refine ⟨fun n ↦ φ (n + N), hφ.comp fun _ _ h ↦ Nat.add_lt_add_right h N, m,
    fun i n ↦ σ i (n + N), D, fun i j hij hj ↦ (hσ i j hij hj).comp (tendsto_add_atTop_nat N),
    fun i hi ↦ (htop i hi).comp (tendsto_add_atTop_nat N),
    fun i hi ↦ (hbot i hi).comp (tendsto_add_atTop_nat N),
    fun i hi n ↦ ⟨ha' i hi (n + N), by linarith [hN (n + N) (by omega) i (Finset.mem_range.2 hi)]⟩,
    fun i hi n ↦ hheavy i hi (n + N), fun n s has hsb h ↦ hcov (n + N) s has hsb h⟩

end TauCeti
