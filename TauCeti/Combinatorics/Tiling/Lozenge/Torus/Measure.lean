/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tiling.Lozenge.Torus.Basic
public import TauCeti.Data.Set.BoolIndicator
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Probability.UniformOn
import Mathlib.Algebra.Order.Floor.Semifield
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.UniformSampling
import scripts.DocRoles

set_option doc.verso true

/-!
# Uniform measures on torus tilings

For $`n_1, n_2 \ge 1` and an attainable height change $`(a, b)` (that is,
$`n_2 a + n_1 b \le n_1 n_2`), the torus measure $`\mu^{(a,b)}_{n_1,n_2}` is the uniform measure on
the configurations $`\omega` of type {lean}`TauCeti.TriEdge → Bool` whose edge set is an
$`n_1 \times n_2` torus tiling with height change $`(a, b)`. There are finitely many of them, and at
least one (the floor tiling), so it is a probability measure. For $`n \ge 1` and $`(s, t)` in the
closed slope triangle ($`0 \le s`, $`0 \le t`, $`s + t \le 1`),
$`\mu^{s,t}_n = \mu^{(\lfloor ns\rfloor,\lfloor nt\rfloor)}_{n,n}` is defined because
$`\lfloor ns\rfloor + \lfloor nt\rfloor \le n`.

Translating a torus tiling gives a torus tiling with the same height change
({name (full := TauCeti.isTorusTiling_vadd_iff)}`isTorusTiling_vadd_iff`,
{name (full := TauCeti.IsTorusTiling.heightChange_vadd)}`IsTorusTiling.heightChange_vadd`), so the
torus measures are invariant under all of $`\mathbb{Z}^2`. Under $`\mu^{(a,b)}_{n_1,n_2}` the edge
$`(0, 1)` (of direction $`e_1` at the origin) has probability $`a / n_1` and the edge $`(0, 2)`
probability $`b / n_2`: by invariance every edge $`((x, 0), 1)` with $`x \in [0, n_1)` has the same
probability, and every configuration in the support has exactly $`a` of these edges. These are the
two coordinates of the slope of $`\mu^{(a,b)}_{n_1,n_2}`.

## Main definitions

* {forward_lean}`TauCeti.torusConfigurations n₁ n₂ a b`: the configurations whose edge set is a
  torus tiling of the $`n_1 \times n_2` torus with height change $`(a, b)`.
* {forward_lean}`TauCeti.torusHeightMeasure n₁ n₂ a b`: the uniform measure $`\mu^{(a,b)}_{n_1,n_2}`
  on them.
* {forward_lean}`TauCeti.torusMeasure n s t`: the measure
  $`\mu^{s,t}_n = \mu^{(\lfloor ns\rfloor,\lfloor nt\rfloor)}_{n,n}`.

## Main statements

* {forward}`TauCeti.finite_torusConfigurations`,
  {forward}`TauCeti.torusConfigurations_nonempty_iff`: for $`n_1, n_2 \ge 1` there are finitely many
  such configurations, and some exist iff $`n_2 a + n_1 b \le n_1 n_2`.
* {forward}`TauCeti.isProbabilityMeasure_torusHeightMeasure`,
  {forward}`TauCeti.isProbabilityMeasure_torusMeasure`: they are probability measures.
* {forward}`TauCeti.torusHeightMeasure_real_apply`,
  {forward}`TauCeti.torusHeightMeasure_apply_singleton`: an event has the proportion of torus
  configurations in it as probability, and each torus configuration has mass the reciprocal of their
  number.
* {forward}`TauCeti.instVAddInvariantMeasureTorusHeightMeasure`,
  {forward}`TauCeti.instVAddInvariantMeasureTorusMeasure`: they are invariant under all of
  $`\mathbb{Z}^2`.
* {forward}`TauCeti.torusHeightMeasure_real_edge_fst`,
  {forward}`TauCeti.torusHeightMeasure_real_edge_snd`: the edges $`(0, 1)` and $`(0, 2)` have
  probabilities $`a / n_1` and $`b / n_2`.
* {forward}`TauCeti.torusHeightMeasure_zero_zero`, {forward}`TauCeti.torusMeasure_zero_zero`: the
  measures with height change $`(0, 0)` are the point mass $`\delta_{M_3}` at the all-type-3 tiling.

## References

* R. Kenyon, _Lectures on dimers_, IAS/Park City Math. Ser. 16 (2009), Section 5.4.
* R. Kenyon, A. Okounkov, S. Sheffield, _Dimers and amoebae_, Ann. of Math. 163 (2006),
  Section 2.2.2.
-/

public section

open MeasureTheory ProbabilityTheory Pointwise
open scoped ENNReal

namespace TauCeti

variable {n₁ n₂ a b : ℕ}

/-! ### Torus configurations -/

/-- The configurations $`\omega` of type {lean}`TauCeti.TriEdge → Bool` whose edge set is a torus
tiling of the $`n_1 \times n_2` torus with height change $`(a, b)`. -/
def torusConfigurations (n₁ n₂ a b : ℕ) : Set (TriEdge → Bool) :=
  {ω | IsTorusTiling n₁ n₂ {e | ω e = true} ∧ heightChange n₁ n₂ {e | ω e = true} = (a, b)}

@[simp] theorem mem_torusConfigurations {ω : TriEdge → Bool} :
    ω ∈ torusConfigurations n₁ n₂ a b ↔
      IsTorusTiling n₁ n₂ {e | ω e = true} ∧ heightChange n₁ n₂ {e | ω e = true} = (a, b) :=
  Iff.rfl

/-- The torus configurations are invariant under all translations. This has high simp priority
so that it fires before {name}`mem_torusConfigurations` unfolds the membership. -/
@[simp high] theorem vadd_mem_torusConfigurations_iff (w : ℤ × ℤ) {ω : TriEdge → Bool} :
    w +ᵥ ω ∈ torusConfigurations n₁ n₂ a b ↔ ω ∈ torusConfigurations n₁ n₂ a b := by
  rw [mem_torusConfigurations, mem_torusConfigurations, setOf_vadd_eq_true, isTorusTiling_vadd_iff]
  exact and_congr_right fun h => by rw [h.heightChange_vadd]

/-- *There are finitely many torus configurations* for $`n_1, n_2 \ge 1`. -/
theorem finite_torusConfigurations (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (a b : ℕ) :
    (torusConfigurations n₁ n₂ a b).Finite :=
  ((finite_setOf_isTorusTiling hn₁ hn₂).preimage setOf_eq_true_injective.injOn).subset
    fun _ hω => hω.1

/-- *Torus configurations exist exactly for the attainable height changes*:
$`n_2 a + n_1 b \le n_1 n_2`. -/
theorem torusConfigurations_nonempty_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (torusConfigurations n₁ n₂ a b).Nonempty ↔ n₂ * a + n₁ * b ≤ n₁ * n₂ := by
  classical
  rw [← exists_isTorusTiling_heightChange_eq_iff hn₁ hn₂]
  refine ⟨fun ⟨ω, hω⟩ => ⟨_, hω⟩, fun ⟨M, hM⟩ => ⟨fun e => decide (e ∈ M), ?_⟩⟩
  rw [mem_torusConfigurations, setOf_decide_mem_eq]
  exact hM

/-! ### Torus measures -/

/-- The torus measure $`\mu^{(a,b)}_{n_1,n_2}`: the uniform measure on the configurations whose edge
set is a torus tiling of the $`n_1 \times n_2` torus with height change $`(a, b)`. -/
noncomputable def torusHeightMeasure (n₁ n₂ a b : ℕ) : Measure (TriEdge → Bool) :=
  uniformOn (torusConfigurations n₁ n₂ a b)

theorem torusHeightMeasure_def (n₁ n₂ a b : ℕ) :
    torusHeightMeasure n₁ n₂ a b = uniformOn (torusConfigurations n₁ n₂ a b) :=
  (rfl)

/-- $`\mu^{(a,b)}_{n_1,n_2}` is a probability measure or zero; in particular it is finite. -/
instance instIsZeroOrProbabilityMeasureTorusHeightMeasure (n₁ n₂ a b : ℕ) :
    IsZeroOrProbabilityMeasure (torusHeightMeasure n₁ n₂ a b) := by
  rw [torusHeightMeasure_def]
  infer_instance

/-- *$`\mu^{(a,b)}_{n_1,n_2}` is a probability measure* for $`n_1, n_2 \ge 1` and
$`n_2 a + n_1 b \le n_1 n_2`. -/
theorem isProbabilityMeasure_torusHeightMeasure (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) : IsProbabilityMeasure (torusHeightMeasure n₁ n₂ a b) :=
  isProbabilityMeasure_uniformOn (finite_torusConfigurations hn₁ hn₂ a b)
    ((torusConfigurations_nonempty_iff hn₁ hn₂).2 hab)

/-- The probability of an event under $`\mu^{(a,b)}_{n_1,n_2}` is the proportion of torus
configurations in it. -/
theorem torusHeightMeasure_real_apply (t : Set (TriEdge → Bool)) :
    (torusHeightMeasure n₁ n₂ a b).real t =
      ((torusConfigurations n₁ n₂ a b ∩ t).ncard : ℝ) / (torusConfigurations n₁ n₂ a b).ncard := by
  rw [measureReal_def, torusHeightMeasure_def, Probability.uniformOn_toReal, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq]

/-- For $`n_1, n_2 \ge 1` every torus configuration has mass the reciprocal of the number of torus
configurations under $`\mu^{(a,b)}_{n_1,n_2}`. -/
theorem torusHeightMeasure_apply_singleton (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {ω : TriEdge → Bool}
    (hω : ω ∈ torusConfigurations n₁ n₂ a b) :
    torusHeightMeasure n₁ n₂ a b {ω} = ((torusConfigurations n₁ n₂ a b).ncard : ℝ≥0∞)⁻¹ := by
  classical
  have hs := finite_torusConfigurations hn₁ hn₂ a b
  rw [torusHeightMeasure_def, ← hs.coe_toFinset, Finset.uniformOn_coe_finset_apply_singleton,
    Set.ncard_coe_finset]
  simp [hω]

/-- *The torus measures are invariant under all of $`\mathbb{Z}^2`.* -/
instance instVAddInvariantMeasureTorusHeightMeasure (n₁ n₂ a b : ℕ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusHeightMeasure n₁ n₂ a b) :=
  Probability.vaddInvariantMeasure_uniformOn fun w _ => vadd_mem_torusConfigurations_iff w

/-- Translating the edge {lean}`e` to {lean}`w +ᵥ e` keeps its probability under
$`\mu^{(a,b)}_{n_1,n_2}`. -/
theorem torusHeightMeasure_real_vadd_edge (w : ℤ × ℤ) (e : TriEdge) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω (w +ᵥ e) = true} =
      (torusHeightMeasure n₁ n₂ a b).real {ω | ω e = true} := by
  rw [measureReal_def, measureReal_def, ← VAddInvariantMeasure.measure_preimage_vadd (-w)
    (measurableSet_eq_fun (measurable_pi_apply e) measurable_const)
    (μ := torusHeightMeasure n₁ n₂ a b)]
  congr 2
  ext ω
  simp

open Classical in
/-- If every torus configuration contains exactly {lean}`k` of the translates
{lean}`fun i => v i +ᵥ e`, $`i < N`, of the edge {lean}`e`, then {lean}`e` has probability $`k / N`
under $`\mu^{(a,b)}_{n_1,n_2}`. -/
private theorem torusHeightMeasure_real_eq_div (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) {N k : ℕ} (hN : 0 < N) (e : TriEdge) (v : ℕ → ℤ × ℤ)
    (hk : ∀ ω ∈ torusConfigurations n₁ n₂ a b,
      ((Finset.range N).filter fun i => ω (v i +ᵥ e) = true).card = k) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω e = true} = k / N := by
  have h := Probability.sum_uniformOn_real_eq_of_card_filter_eq
    (finite_torusConfigurations hn₁ hn₂ a b) ((torusConfigurations_nonempty_iff hn₁ hn₂).2 hab)
    (Finset.range N) (fun i => {ω | ω (v i +ᵥ e) = true}) (k := k) (by simpa using hk)
  simp only [← torusHeightMeasure_def, torusHeightMeasure_real_vadd_edge, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity), mul_comm, h]

/-- *The first slope coordinate of $`\mu^{(a,b)}_{n_1,n_2}`*: the edge $`(0, 1)` of direction $`e_1`
at the origin has probability $`a / n_1`. -/
theorem torusHeightMeasure_real_edge_fst (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 0⟩ = true} = a / n₁ :=
  torusHeightMeasure_real_eq_div hn₁ hn₂ hab hn₁ _ (fun x => ((x : ℤ), 0)) fun ω hω => by
    simpa [heightChange_def] using congrArg Prod.fst hω.2

/-- *The second slope coordinate of $`\mu^{(a,b)}_{n_1,n_2}`*: the edge $`(0, 2)` of direction
$`e_2` at the origin has probability $`b / n_2`. -/
theorem torusHeightMeasure_real_edge_snd (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hab : n₂ * a + n₁ * b ≤ n₁ * n₂) :
    (torusHeightMeasure n₁ n₂ a b).real {ω | ω ⟨0, 1⟩ = true} = b / n₂ :=
  torusHeightMeasure_real_eq_div hn₁ hn₂ hab hn₂ _ (fun y => (0, (y : ℤ))) fun ω hω => by
    simpa [heightChange_def] using congrArg Prod.snd hω.2

/-! ### The measures $`\mu^{s,t}_n` -/

/-- The torus measure $`\mu^{s,t}_n = \mu^{(\lfloor ns\rfloor,\lfloor nt\rfloor)}_{n,n}` on the
$`n \times n` torus. It is a probability measure for $`n \ge 1` and $`(s, t)` in the closed slope
triangle ({forward}`isProbabilityMeasure_torusMeasure`). -/
noncomputable def torusMeasure (n : ℕ) (s t : ℝ) : Measure (TriEdge → Bool) :=
  torusHeightMeasure n n ⌊n * s⌋₊ ⌊n * t⌋₊

theorem torusMeasure_def (n : ℕ) (s t : ℝ) :
    torusMeasure n s t = torusHeightMeasure n n ⌊n * s⌋₊ ⌊n * t⌋₊ :=
  (rfl)

/-- For $`(s, t)` in the closed slope triangle, the height change
$`(\lfloor ns\rfloor, \lfloor nt\rfloor)` is attainable on the $`n \times n` torus:
$`n \lfloor ns\rfloor + n \lfloor nt\rfloor \le n n`. -/
theorem mul_natFloor_add_mul_natFloor_le_mul_self_of_add_le_one (n : ℕ) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) : n * ⌊n * s⌋₊ + n * ⌊n * t⌋₊ ≤ n * n := by
  rw [← mul_add]
  refine Nat.mul_le_mul_left n ?_
  -- `⌊ns⌋ + ⌊nt⌋ ≤ ns + nt ≤ n`.
  have h₁ := Nat.floor_le (a := (n : ℝ) * s) (by positivity)
  have h₂ := Nat.floor_le (a := (n : ℝ) * t) (by positivity)
  have : (n : ℝ) * s + n * t ≤ n := by nlinarith [n.cast_nonneg (α := ℝ)]
  exact_mod_cast (add_le_add h₁ h₂).trans this

/-- *$`\mu^{s,t}_n` is a probability measure* for $`n \ge 1` and $`(s, t)` in the closed slope
triangle. -/
theorem isProbabilityMeasure_torusMeasure {n : ℕ} (hn : 0 < n) {s t : ℝ} (hs : 0 ≤ s)
    (ht : 0 ≤ t) (hst : s + t ≤ 1) : IsProbabilityMeasure (torusMeasure n s t) :=
  isProbabilityMeasure_torusHeightMeasure hn hn
    (mul_natFloor_add_mul_natFloor_le_mul_self_of_add_le_one n hs ht hst)

/-- *The measures $`\mu^{s,t}_n` are invariant under all of $`\mathbb{Z}^2`.* -/
instance instVAddInvariantMeasureTorusMeasure (n : ℕ) (s t : ℝ) :
    VAddInvariantMeasure (ℤ × ℤ) (TriEdge → Bool) (torusMeasure n s t) :=
  instVAddInvariantMeasureTorusHeightMeasure _ _ _ _

/-! ### Height change $`(0, 0)` -/

/-- For $`n_1, n_2 \ge 1` the only torus configuration with height change $`(0, 0)` is the
configuration of the all-type-3 tiling $`M_3`. -/
theorem torusConfigurations_zero_zero (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    torusConfigurations n₁ n₂ 0 0 = {fun e => decide (e.k = 2)} := by
  ext ω
  rw [mem_torusConfigurations, isTorusTiling_and_heightChange_eq_zero_iff hn₁ hn₂,
    Set.mem_singleton_iff]
  constructor
  · intro h
    funext e
    have := Set.ext_iff.1 h e
    simp only [Set.mem_ofPred_eq, mem_edgesOfDir] at this
    by_cases he : e.k = 2 <;> simp_all
  · rintro rfl
    ext e
    simp

/-- *$`\mu^{(0,0)}_{n_1,n_2} = \delta_{M_3}`*: for $`n_1, n_2 \ge 1` the torus measure with height
change $`(0, 0)` is the point mass at the configuration of the all-type-3 tiling. -/
theorem torusHeightMeasure_zero_zero (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    torusHeightMeasure n₁ n₂ 0 0 = Measure.dirac fun e => decide (e.k = 2) := by
  classical
  ext t ht
  rw [torusHeightMeasure_def, torusConfigurations_zero_zero hn₁ hn₂, uniformOn_singleton,
    Measure.dirac_apply' _ ht, Set.indicator_apply]
  simp

/-- *$`\mu^{0,0}_n = \delta_{M_3}`*: for $`n \ge 1` the torus measure of slope $`(0, 0)` is the
point mass at the configuration of the all-type-3 tiling. -/
theorem torusMeasure_zero_zero {n : ℕ} (hn : 0 < n) :
    torusMeasure n 0 0 = Measure.dirac fun e => decide (e.k = 2) := by
  rw [torusMeasure_def, mul_zero, Nat.floor_zero, torusHeightMeasure_zero_zero hn hn]

end TauCeti
