/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Data.List.LongestCommonSubsequence
public import TauCeti.Probability.Process.PathLaw.Basic
import TauCeti.Data.List.Range
import TauCeti.Probability.Ergodic.Bernoulli.Shift
import TauCeti.Probability.Ergodic.Kingman
import TauCeti.Probability.Process.PathLaw.Shift
import TauCeti.Probability.StrongLaw
import scripts.DocRoles

set_option doc.verso true

/-!
# The Chvátal–Sankoff constant of longest common subsequences

For a path $`\omega : \mathbb{N} \to \alpha \times \alpha` of letter pairs,
$`\operatorname{lcsPrefix}(\omega, n)` is the length $`L_n(\omega)` of a longest common subsequence
of the two words formed by the first and the second coordinates of
$`\omega 0, \ldots, \omega (n - 1)`. Concatenation makes $`L` superadditive along the shift, so
Kingman's subadditive ergodic theorem applied to $`-L` gives the almost sure convergence of
$`L_n / n` for a shift-ergodic law of the letter pairs, with limit the Chvátal–Sankoff constant
$`\gamma = \sup_{n \ge 1} E L_n / n`. For two independent i.i.d. words with letter law $`\nu`,
$`\gamma` lies between $`\nu(\{a\})` (for every letter $`a`) and $`1`.

## Main results

* {forward}`TauCeti.lcsPrefix`: the longest common subsequence of the first $`n` letters of the two
  words.
* {forward}`TauCeti.lcsPrefix_add_le`: superadditivity,
  $`L_m(\omega) + L_n(\operatorname{shift}^m(\omega)) \le L_{m+n}(\omega)`.
* {forward}`TauCeti.measurable_lcsPrefix`, {forward}`TauCeti.integrable_lcsPrefix`: for a countable
  alphabet with measurable singletons, each $`L_n` is measurable and integrable for a finite
  measure.
* {forward}`TauCeti.tendsto_lcsPrefix_div`: *the Chvátal–Sankoff limit*. For a countable alphabet
  and a shift-ergodic probability law of the letter pairs, $`L_n / n \to \sup_{n \ge 1} E L_n / n`
  almost surely.
* {forward}`TauCeti.lcs_constant_bounds`: for two independent i.i.d. words with letter law $`\nu`,
  the constant satisfies $`\nu(\{a\}) \le \gamma \le 1` for every letter $`a`.

## References

* V. Chvátal, D. Sankoff, _Longest common subsequences of two random sequences_, J. Appl.
  Probability 12 (1975), 306–315.
* R. Durrett, _Probability: Theory and Examples_, 5th ed., Cambridge University Press, 2019,
  Example 6.4.4, p. 297.
-/

public section

noncomputable section

open MeasureTheory Filter Topology TauCeti.Probability

namespace TauCeti

variable {α : Type*} [DecidableEq α]

/-- The length $`L_n(\omega)` of a longest common subsequence of the words {lean}`(ω 0).1`, …,
{lean}`(ω (n-1)).1` and {lean}`(ω 0).2`, …, {lean}`(ω (n-1)).2` formed by the first {lean}`n` letter
pairs of {lean}`ω`. -/
def lcsPrefix (ω : ℕ → α × α) (n : ℕ) : ℕ :=
  lcsLength ((List.range n).map fun i ↦ (ω i).1) ((List.range n).map fun i ↦ (ω i).2)

/-- Unfolding lemma for {name}`lcsPrefix`. -/
theorem lcsPrefix_def (ω : ℕ → α × α) (n : ℕ) :
    lcsPrefix ω n =
      lcsLength ((List.range n).map fun i ↦ (ω i).1) ((List.range n).map fun i ↦ (ω i).2) :=
  (rfl)

/-- The empty prefix has no nonempty common subsequence. -/
@[simp]
theorem lcsPrefix_zero (ω : ℕ → α × α) : lcsPrefix ω 0 = 0 := by
  simp [lcsPrefix_def]

/-- A longest common subsequence of two words of length {lean}`n` has length at most {lean}`n`. -/
theorem lcsPrefix_le (ω : ℕ → α × α) (n : ℕ) : lcsPrefix ω n ≤ n := by
  simpa only [lcsPrefix_def, List.length_map, List.length_range] using
    lcsLength_le_length_left ((List.range n).map fun i ↦ (ω i).1)
      ((List.range n).map fun i ↦ (ω i).2)

/-- *Superadditivity of the longest common subsequence along the shift*:
$`L_m(\omega) + L_n(\operatorname{shift}^m(\omega)) \le L_{m+n}(\omega)`. -/
theorem lcsPrefix_add_le (ω : ℕ → α × α) (m n : ℕ) :
    lcsPrefix ω m + lcsPrefix ((shift (α × α))^[m] ω) n ≤ lcsPrefix ω (m + n) := by
  -- `List.range_add` indexes the second block by `m + i`, the shift by `i + m`
  simp only [lcsPrefix_def, shift_iterate_apply, List.range_add, List.map_append, List.map_map,
    Function.comp_def, Nat.add_comm _ m]
  exact lcsLength_add_lcsLength_le _ _ _ _

/-- A letter occurring $`k` times among the first coordinates and $`l` times among the second
coordinates of the first {lean}`n` pairs gives $`\min k l \le L_n`. -/
theorem min_count_le_lcsPrefix (ω : ℕ → α × α) (n : ℕ) (a : α) :
    min (((List.range n).map fun i ↦ (ω i).1).count a)
        (((List.range n).map fun i ↦ (ω i).2).count a) ≤ lcsPrefix ω n :=
  min_count_le_lcsLength a _ _

variable [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]

/-- For a countable alphabet with measurable singletons, $`L_n` is measurable: it depends only on
the first {lean}`n` letter pairs, which range over a countable discrete space. -/
@[fun_prop]
theorem measurable_lcsPrefix (n : ℕ) : Measurable fun ω : ℕ → α × α ↦ lcsPrefix ω n := by
  have hl (g : ℕ → α) : List.ofFn (fun i : Fin n ↦ g i) = (List.range n).map g := by
    apply List.ext_getElem <;> simp
  have h : (fun ω : ℕ → α × α ↦ lcsPrefix ω n) = (fun x : Fin n → α × α ↦
      lcsLength (List.ofFn fun i ↦ (x i).1) (List.ofFn fun i ↦ (x i).2)) ∘
        prefixProj (α × α) n := by
    funext ω
    exact congrArg₂ lcsLength (hl _).symm (hl _).symm
  rw [h]
  exact Measurable.of_discrete.comp (measurable_prefixProj n)

/-- For a countable alphabet with measurable singletons and a finite measure, $`L_n` is
integrable. -/
theorem integrable_lcsPrefix (μ : Measure (ℕ → α × α)) [IsFiniteMeasure μ] (n : ℕ) :
    Integrable (fun ω ↦ (lcsPrefix ω n : ℝ)) μ :=
  .of_bound (by fun_prop : Measurable fun ω ↦ (lcsPrefix ω n : ℝ)).aestronglyMeasurable n
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_natCast, Nat.cast_le] using lcsPrefix_le ω n)

/-- For a zero or probability measure, $`E L_n \le n`. -/
private theorem integral_lcsPrefix_le (μ : Measure (ℕ → α × α)) [IsZeroOrProbabilityMeasure μ]
    (n : ℕ) : ∫ ω, (lcsPrefix ω n : ℝ) ∂μ ≤ n := by
  refine (integral_mono (integrable_lcsPrefix μ n) (integrable_const (n : ℝ))
    fun ω ↦ Nat.cast_le.mpr (lcsPrefix_le ω n)).trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left n.cast_nonneg measureReal_le_one

/-- For a zero or probability measure, $`0 \le E L_n / n \le 1`. -/
private theorem integral_lcsPrefix_div_mem (μ : Measure (ℕ → α × α))
    [IsZeroOrProbabilityMeasure μ] (n : ℕ) :
    0 ≤ (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ∧ (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ≤ 1 :=
  ⟨div_nonneg (integral_nonneg fun _ ↦ Nat.cast_nonneg _) n.cast_nonneg,
    div_le_one_of_le₀ (integral_lcsPrefix_le μ n) n.cast_nonneg⟩

/-- For a zero or probability measure, the supremum $`\sup_{n \ge 1} E L_n / n` is at most $`1`. -/
private theorem iSup_integral_lcsPrefix_div_le_one (μ : Measure (ℕ → α × α))
    [IsZeroOrProbabilityMeasure μ] :
    ⨆ (n : ℕ) (_ : 0 < n), (∫ ω, (lcsPrefix ω n : ℝ) ∂μ) / n ≤ 1 :=
  Real.iSup_le (fun n ↦ Real.iSup_le (fun _ ↦ (integral_lcsPrefix_div_mem μ n).2) zero_le_one)
    zero_le_one

/-- *The Chvátal–Sankoff limit.* For a countable alphabet with measurable singletons and a
shift-ergodic probability law {lean}`m` of the letter pairs, $`L_n / n` converges almost surely to
$`\sup_{n \ge 1} E L_n / n`. (For the zero measure the statement is vacuous.) -/
theorem tendsto_lcsPrefix_div (m : Measure (ℕ → α × α)) [IsZeroOrProbabilityMeasure m]
    (hm : Ergodic (shift (α × α)) m) :
    ∀ᵐ ω ∂m, Tendsto (fun n : ℕ ↦ (lcsPrefix ω n : ℝ) / n) atTop
      (𝓝 (⨆ (n : ℕ) (_ : 0 < n), (∫ ω, (lcsPrefix ω n : ℝ) ∂m) / n)) := by
  have hf : IsSubadditiveProcess m (shift (α × α)) (fun n ω ↦ -(lcsPrefix ω n : ℝ)) :=
    { aestronglyMeasurable := fun _ _ ↦ Measurable.aestronglyMeasurable (by fun_prop)
      ae_le := fun k n _ _ ↦ ae_of_all _ fun ω ↦ by
        have : (lcsPrefix ω k : ℝ) + lcsPrefix ((shift (α × α))^[k] ω) n ≤
            lcsPrefix ω (k + n) := by exact_mod_cast lcsPrefix_add_le ω k n
        linarith }
  filter_upwards [hf.ae_tendsto_subadditiveRate_of_ergodic hm
    fun n _ ↦ (integrable_lcsPrefix m n).neg] with ω hω
  rw [subadditiveRate_neg_eq_neg_iSup (fun n _ ↦ integral_lcsPrefix_div_mem m n)] at hω
  simpa only [neg_div, neg_neg] using (EReal.tendsto_coe.mp hω).neg

/-- *Bounds for the Chvátal–Sankoff constant.* For two independent i.i.d. words with letter law
{lean}`ν` on a countable alphabet with measurable singletons, the constant
$`\gamma = \sup_{n \ge 1} E L_n / n` satisfies $`\nu(\{a\}) \le \gamma \le 1` for every letter
{lean}`a`. -/
theorem lcs_constant_bounds (ν : Measure α) [IsProbabilityMeasure ν] (a : α) :
    (ν {a}).toReal ≤ ⨆ (n : ℕ) (_ : 0 < n),
        (∫ ω, (lcsPrefix ω n : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ ν.prod ν)) / n ∧
      ⨆ (n : ℕ) (_ : 0 < n),
        (∫ ω, (lcsPrefix ω n : ℝ) ∂(Measure.infinitePi fun _ : ℕ ↦ ν.prod ν)) / n ≤ 1 := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν.prod ν
  refine ⟨?_, iSup_integral_lcsPrefix_div_le_one μ⟩
  -- the frequency of `a` among the first or second letters tends to `ν {a}` (strong law)
  have hfreq (g : α × α → α) (hg : MeasurePreserving g (ν.prod ν) ν) :
      ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ((((List.range n).map fun i ↦ g (ω i)).count a : ℕ) : ℝ) / n)
        atTop (𝓝 (ν {a}).toReal) := by
    classical
    filter_upwards [ae_tendsto_card_filter_mem_div (ν.prod ν)
      (hg.measurable (measurableSet_singleton a))] with ω hω
    rw [hg.measureReal_preimage (measurableSet_singleton a).nullMeasurableSet] at hω
    refine hω.congr fun n ↦ ?_
    simp [List.count_map_range]
  obtain ⟨ω, hω, h1, h2⟩ := ((tendsto_lcsPrefix_div μ
    (Measure.ergodic_shift_infinitePi_const (ν.prod ν))).and
      ((hfreq Prod.fst measurePreserving_fst).and (hfreq Prod.snd measurePreserving_snd))).exists
  refine le_of_tendsto_of_tendsto' (by simpa only [min_self] using h1.min h2) hω fun n ↦ ?_
  rw [min_div_div_right n.cast_nonneg]
  gcongr
  exact_mod_cast min_count_le_lcsPrefix ω n a

end TauCeti
