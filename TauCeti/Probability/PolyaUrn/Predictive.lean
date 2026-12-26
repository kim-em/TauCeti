/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Probability.Martingale.Basic
public import TauCeti.Probability.PolyaUrn.Basic
public import TauCeti.Probability.Process.Filtration.Draw
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Process.SuccessorArray
import scripts.DocRoles

set_option doc.verso true

/-!
# Pólya urns: the predictive rule and the martingale of proportions

For a process $`X : \mathbb{N} \to \Omega \to \iota` with measurable draws,
{name (full := TauCeti.Probability.drawFiltration)}`drawFiltration` applied to $`X`, $`hX` and $`n`
is the σ-algebra $`\sigma(X 0, \ldots, X (n - 1))` of the draws strictly before time $`n`
({module}`TauCeti.Probability.Process.Filtration.Draw`). $`\operatorname{urnProportion}(a, X, c, n)`
is the proportion $`(a(c) + \#\{i < n \mid X(i) = c\}) / (\sum_j a(j) + n)` of colour $`c` in an urn
with initial weights $`a` after the draws $`X 0, \ldots, X (n - 1)`.

For a Pólya urn, given the first $`n` draws, the next draw has colour $`c` with conditional
probability $`\operatorname{urnProportion}(a, X, c, n)` (the predictive rule). Conversely, a process
under a probability measure, with positive initial weights $`a`, whose one-step predictive
probabilities, for some filtration to which the draws are adapted with one step of delay, are these
proportions is a Pólya urn. The proportion of each colour is a martingale for the filtration of past
draws.

## Main definitions

* {forward}`TauCeti.Probability.urnProportion` applied to $`a`, $`X`, $`c`, $`n`: the proportion of
  colour $`c` after $`n` draws.

## Main results

* {forward}`TauCeti.Probability.IsPolyaUrn.condExp_indicator_eq`: the predictive rule
  $`P(X(n) = c \mid X(0), \ldots, X(n - 1)) = \operatorname{urnProportion}(a, X, c, n)` almost
  surely.
* {forward}`TauCeti.Probability.isPolyaUrn_of_condExp_indicator`: recognition of a Pólya urn from
  its one-step predictive probabilities.
* {forward}`TauCeti.Probability.IsPolyaUrn.martingale_urnProportion`: the proportion of each colour
  is a martingale for $`\operatorname{drawFiltration}(X)`.

## References

* R. Pemantle, _A survey of random processes with reinforcement_, Probability Surveys 4 (2007),
  §2.1, the construction before Theorem 2.1, pp. 4–5.
* R. Durrett, _Probability: Theory and Examples_, 5th edition, Cambridge University Press,
  2019, §4.3.2, p. 226.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti.Probability

/-! ### The proportions -/

section Proportion

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

/-- The proportion of colour {lean}`c` in the urn after {lean}`n` draws:
$`(a(c) + \#\{i < n \mid X(i) = c\}) / (\sum_j a(j) + n)`. -/
def urnProportion (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (n : ℕ) (ω : Ω) : ℝ :=
  (a c + (#{i ∈ range n | X i ω = c} : ℕ)) / (∑ j, a j + (n : ℝ))

/-- The defining formula of {name}`urnProportion`. -/
theorem urnProportion_def (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (n : ℕ) (ω : Ω) :
    urnProportion a X c n ω = (a c + (#{i ∈ range n | X i ω = c} : ℕ)) / (∑ j, a j + (n : ℝ)) :=
  (rfl)

/-- Before any draw, the proportion of colour {lean}`c` is its initial share {lean}`a c / ∑ j, a j`.
-/
@[simp]
theorem urnProportion_zero (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) (ω : Ω) :
    urnProportion a X c 0 ω = a c / ∑ j, a j := by
  simp [urnProportion_def]

/-- The proportions are nonnegative for nonnegative weights. -/
theorem urnProportion_nonneg {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (X : ℕ → Ω → ι) (c : ι) (n : ℕ)
    (ω : Ω) : 0 ≤ urnProportion a X c n ω :=
  div_nonneg (add_nonneg (ha c) (Nat.cast_nonneg _))
    (add_nonneg (sum_nonneg fun j _ => ha j) n.cast_nonneg)

/-- The proportions are at most $`1` for nonnegative weights. -/
theorem urnProportion_le_one {a : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (X : ℕ → Ω → ι) (c : ι) (n : ℕ)
    (ω : Ω) : urnProportion a X c n ω ≤ 1 := by
  refine div_le_one_of_le₀ (add_le_add (single_le_sum (fun j _ => ha j) (mem_univ c)) ?_)
    (add_nonneg (sum_nonneg fun j _ => ha j) n.cast_nonneg)
  exact_mod_cast (card_filter_le _ _).trans (card_range n).le

/-- The proportions of all colours sum to $`1`, provided the total weight {lean}`∑ j, a j + n` is
nonzero. -/
theorem sum_urnProportion (a : ι → ℝ) (X : ℕ → Ω → ι) {n : ℕ} (hn : ∑ j, a j + (n : ℝ) ≠ 0)
    (ω : Ω) : ∑ c, urnProportion a X c n ω = 1 := by
  simp_rw [urnProportion_def, ← sum_div, sum_add_distrib]
  rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise fun i _ => mem_univ (X i ω), card_range,
    div_self hn]

/-- If the first {lean}`n` draws spell the word {lean}`w`, the proportion of colour {lean}`c` after
them is {lean}`(a c + #{i | w i = c}) / (∑ j, a j + n)`. -/
theorem urnProportion_eq_of_forall_eq (a : ι → ℝ) {X : ℕ → Ω → ι} (c : ι) {n : ℕ}
    {w : Fin n → ι} {ω : Ω} (hω : ∀ i : Fin n, X i ω = w i) :
    urnProportion a X c n ω = (a c + (#{i | w i = c} : ℕ)) / (∑ j, a j + (n : ℝ)) := by
  rw [urnProportion_def, card_filter, card_filter, ← Fin.sum_univ_eq_sum_range]
  simp only [hω]

/-- The proportion after $`n + 1` draws in terms of the proportion after {lean}`n` draws and the
colour of the draw {lean}`X n`, provided the total weight {lean}`∑ j, a j + n` is nonzero. -/
theorem urnProportion_succ (a : ι → ℝ) (X : ℕ → Ω → ι) (c : ι) {n : ℕ}
    (hn : ∑ j, a j + (n : ℝ) ≠ 0) (ω : Ω) :
    urnProportion a X c (n + 1) ω =
      ((∑ j, a j + n) * urnProportion a X c n ω + {ω | X n ω = c}.indicator (fun _ => 1) ω) /
        (∑ j, a j + n + 1) := by
  rw [urnProportion_def, urnProportion_def, mul_div_cancel₀ _ hn, range_add_one,
    filter_insert]
  by_cases hc : X n ω = c
  · simp [hc, Set.indicator_of_mem, add_assoc]
  · simp [hc, add_assoc]

end Proportion

section Measurable

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [mΩ : MeasurableSpace Ω]

/-- The proportions are adapted to the filtration of past draws. -/
theorem stronglyAdapted_urnProportion (a : ι → ℝ) {X : ℕ → Ω → ι} (hX : ∀ i, Measurable (X i))
    (c : ι) : StronglyAdapted (drawFiltration X hX) (urnProportion a X c) := by
  intro n
  have hcount : Measurable[drawFiltration X hX n] fun ω => #{i ∈ range n | X i ω = c} := by
    simpa only [visitCount_eq_count, Nat.count_eq_card_filter_range] using
      @measurable_visitCount_comp ι _ Ω (drawFiltration X hX n) (fun ω i => X i ω) c n
        (measurableSet_singleton c) fun i hi => measurable_drawFiltration hX hi
  rw [funext (urnProportion_def a X c n)]
  exact ((measurable_from_nat.comp hcount).const_add _).div_const _ |>.stronglyMeasurable

/-! ### The predictive rule -/

variable {μ : Measure Ω} {X : ℕ → Ω → ι} {a : ι → ℝ}

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- On the prefix event of a word {lean}`w` of length {lean}`n`, the proportion of colour {lean}`c`
integrates to {lean}`μ.real` of the event (the real-valued measure, $`0` if the event has infinite
measure) times {lean}`(a c + #{i | w i = c}) / (∑ j, a j + n)`. -/
private theorem setIntegral_urnProportion_prefix {n : ℕ} {w : Fin n → ι}
    (hE : MeasurableSet {ω | ∀ i : Fin n, X i ω = w i}) (c : ι) :
    ∫ ω in {ω | ∀ i : Fin n, X i ω = w i}, urnProportion a X c n ω ∂μ =
      μ.real {ω | ∀ i : Fin n, X i ω = w i} *
        ((a c + (#{i | w i = c} : ℕ)) / (∑ j, a j + (n : ℝ))) := by
  rw [setIntegral_congr_fun hE fun ω hω => urnProportion_eq_of_forall_eq a c hω,
    setIntegral_const, smul_eq_mul]

/-- The proportions after {lean}`n` draws are integrable for a finite measure if the first {lean}`n`
draws are almost everywhere measurable: they are then functions of those draws, bounded by
{lean}`(|a c| + n) / |∑ j, a j + n|`. -/
theorem integrable_urnProportion [IsFiniteMeasure μ] (a : ι → ℝ) (c : ι) (n : ℕ)
    (hX : ∀ i : Fin n, AEMeasurable (X i) μ) : Integrable (urnProportion a X c n) μ := by
  have hg : Measurable fun w : Fin n → ι =>
      (a c + (#{i | w i = c} : ℕ)) / (∑ j, a j + (n : ℝ)) := by
    simp_rw [card_filter]
    exact ((measurable_from_nat.comp (Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurable_pi_apply i (measurableSet_singleton c)) measurable_const
      measurable_const)).const_add _).div_const _
  have hm : AEStronglyMeasurable (urnProportion a X c n) μ :=
    (hg.comp_aemeasurable (AEMeasurable.of_eval hX)).aestronglyMeasurable.congr
      (ae_of_all _ fun ω => (urnProportion_eq_of_forall_eq a c fun _ => rfl).symm)
  refine Integrable.of_bound hm ((|a c| + n) / |∑ j, a j + n|) (ae_of_all _ fun ω => ?_)
  rw [urnProportion_def, Real.norm_eq_abs, abs_div]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
  rw [Nat.abs_cast]
  gcongr
  exact (card_filter_le _ _).trans (card_range n).le

/-- *The predictive rule of a Pólya urn.* Given the first {lean}`n` draws, the next draw has colour
{lean}`c` with conditional probability
$`\operatorname{urnProportion}(a, X, c, n) = (a(c) + \#\{i < n \mid X(i) = c\}) / (\sum_j a(j) + n)`.
-/
theorem IsPolyaUrn.condExp_indicator_eq (h : IsPolyaUrn μ X a) (c : ι) (n : ℕ) :
    μ[{ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) | drawFiltration X h.measurable n]
      =ᵐ[μ] urnProportion a X c n := by
  have := h.isProbabilityMeasure
  have hE := measurableSet_setOf_forall_fin_eq (m := mΩ) fun i : Fin n => h.measurable i
  have hint : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (h.measurable n (measurableSet_singleton c))
  -- The filtration at time `n` is generated by the prefix map; compare integrals on its fibers.
  have hpre (w : Fin n → ι) :
      (fun ω (i : Fin n) => X i ω) ⁻¹' {w} = {ω | ∀ i : Fin n, X i ω = w i} := by
    ext ω
    simp [funext_iff]
  have hgm := (stronglyAdapted_urnProportion a h.measurable c n).aestronglyMeasurable (μ := μ)
  rw [drawFiltration_eq_comap] at hgm ⊢
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
    (measurable_pi_iff.2 fun i : Fin n => h.measurable i) hint
    (integrable_urnProportion a c n fun i => (h.measurable i).aemeasurable) hgm fun w => ?_).symm
  rw [hpre, setIntegral_urnProportion_prefix (hE w),
    (h.measurable n).aemeasurable.setIntegral_indicator_prefix, h.word, h.word, polyaWordProb_snoc]

/-- *Recognition of a Pólya urn from its predictive probabilities.* Let {lean}`μ` be a probability
measure, {lean}`a` positive weights and {lean}`𝓖` a filtration such that each draw $`X(i)` is
measurable for $`\mathcal{G} (i + 1)`. If, given $`\mathcal{G} n`, the draw $`X(n)` has colour $`c`
with conditional probability $`\operatorname{urnProportion}(a, X, c, n)` for all $`n` and $`c`, then
{lean}`X` is the draw sequence of a Pólya urn with weights {lean}`a`. -/
theorem isPolyaUrn_of_condExp_indicator [IsProbabilityMeasure μ] (ha : ∀ c, 0 < a c)
    (𝓖 : Filtration ℕ mΩ) (hX : ∀ i, Measurable[𝓖 (i + 1)] (X i))
    (hpred : ∀ n c, μ[{ω | X n ω = c}.indicator (fun _ => (1 : ℝ)) | 𝓖 n]
      =ᵐ[μ] urnProportion a X c n) :
    IsPolyaUrn μ X a where
  pos := ha
  measurable i := (hX i).mono (𝓖.le _) le_rfl
  word n w := by
    induction w using Fin.snocInduction with
    | elim0 => simp
    | @snoc n w c ih =>
      have hE := measurableSet_setOf_forall_fin_eq (m := 𝓖 n)
        (fun i : Fin n => (hX i).mono (𝓖.mono (Nat.succ_le_of_lt i.isLt)) le_rfl) w
      have hint : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
        (integrable_const 1).indicator ((hX n).mono (𝓖.le _) le_rfl (measurableSet_singleton c))
      rw [← ((hX n).mono (𝓖.le _) le_rfl).aemeasurable.setIntegral_indicator_prefix,
        ← setIntegral_condExp (𝓖.le n) hint hE,
        setIntegral_congr_ae (𝓖.le n _ hE) ((hpred n c).mono fun ω hω _ => hω),
        setIntegral_urnProportion_prefix (𝓖.le n _ hE), ih, polyaWordProb_snoc]

/-- *The proportions of a Pólya urn are martingales.* For each colour {lean}`c`, the proportion
$`\operatorname{urnProportion}(a, X, c, n)` is a martingale for the filtration of past draws. -/
theorem IsPolyaUrn.martingale_urnProportion (h : IsPolyaUrn μ X a) (c : ι) :
    Martingale (urnProportion a X c) (drawFiltration X h.measurable) μ := by
  have := h.isProbabilityMeasure
  refine martingale_nat (stronglyAdapted_urnProportion a h.measurable c)
    (fun n => integrable_urnProportion a c n fun i => (h.measurable i).aemeasurable) fun n => ?_
  have hA : 0 < ∑ j, a j + (n : ℝ) :=
    add_pos_of_pos_of_nonneg (sum_pos (fun j _ => h.pos j) ⟨c, mem_univ c⟩) n.cast_nonneg
  have hg : Integrable ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const 1).indicator (h.measurable n (measurableSet_singleton c))
  have hf := integrable_urnProportion (μ := μ) a c n fun i => (h.measurable i).aemeasurable
  -- One step of the urn: the new proportion is an affine combination of the old one and the
  -- indicator of `X n = c`.
  have heq : urnProportion a X c (n + 1) =
      ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)) • urnProportion a X c n +
        (1 / (∑ j, a j + (n : ℝ) + 1)) • {ω | X n ω = c}.indicator fun _ => (1 : ℝ) := by
    ext ω
    rw [urnProportion_succ a X c hA.ne', Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]
    ring
  have h1 := condExp_of_stronglyMeasurable ((drawFiltration X h.measurable).le n)
      ((stronglyAdapted_urnProportion a h.measurable c n).const_smul
        ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
      (hf.smul ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
  filter_upwards [condExp_add (hf.smul ((∑ j, a j + (n : ℝ)) / (∑ j, a j + n + 1)))
      (hg.smul (1 / (∑ j, a j + (n : ℝ) + 1)))
      (drawFiltration X h.measurable n),
    condExp_smul (μ := μ) (1 / (∑ j, a j + (n : ℝ) + 1))
      ({ω | X n ω = c}.indicator fun _ => (1 : ℝ)) (drawFiltration X h.measurable n),
    h.condExp_indicator_eq c n] with ω hadd hsmul hpred
  rw [heq, hadd, Pi.add_apply, h1, hsmul, Pi.smul_apply, Pi.smul_apply, hpred, smul_eq_mul,
    smul_eq_mul, ← add_mul]
  field_simp

end Measurable

end TauCeti.Probability
