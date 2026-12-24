/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard
import scripts.DocRoles

set_option doc.verso true

/-!
# Return times and Kac's identity

For a map $`T : X \to X` and a set $`A \subseteq X`, the positive return time
{forward_lean}`(TauCeti.positiveReturnTime T A x : ℕ∞)` is the least $`n \ge 1` with $`T^n x \in A`,
and $`\infty` if there is none. It is Mathlib's hitting time {name}`Function.hittingAfter` of the
orbit $`n \mapsto T^n x` after time $`1`, and it is measurable for measurable $`T` and $`A`.

For a measure-preserving equivalence, {forward}`TauCeti.lintegral_positiveReturnTime_eq_measure`
computes the extended integral of the return time over $`A` as the measure of the set of points
whose backward orbit meets $`A`. Kac's lemma itself, for ergodic maps that need not be invertible,
is {name (scope := "TauCeti.Dynamics.Ergodic.InducedMap.Kac")}`TauCeti.kac_return_time_integral` in
{module -checked}`TauCeti.Dynamics.Ergodic.InducedMap.Kac`.

The proof of {forward}`TauCeti.lintegral_positiveReturnTime_eq_measure` works layer by layer:
$`\int^-_{x \in A} \operatorname{positiveReturnTime}(T, A, x)\, d\mu = \sum_k \mu(A \cap \{k < \operatorname{positiveReturnTime}(T, A)\})`,
and $`T^k` carries {forward_lean (ns := TauCeti)}`A ∩ {k < positiveReturnTime T A}` onto the set
$`\operatorname{disjointed}\big(j \mapsto ((T^{-1})^{j})^{-1}(A)\big)(k)` of points whose last visit
to $`A` in backward time happened exactly $`k` steps ago. These sets are disjoint, and their union
is $`\bigcup_j ((T^{-1})^{j})^{-1}(A)`.

## Main results

* {forward}`TauCeti.lt_positiveReturnTime_iff`:
  {forward_lean (ns := TauCeti)}`k < positiveReturnTime T A x` iff $`T^i x \notin A` for
  $`1 \le i \le k`.
* {forward}`TauCeti.measurable_hittingAfter_iterate` and
  {forward}`TauCeti.measurable_positiveReturnTime`.
* {forward}`MeasureTheory.Conservative.ae_mem_imp_positiveReturnTime_ne_top`: Poincaré recurrence
  for return times.
* {forward}`TauCeti.lintegral_positiveReturnTime_eq_tsum`: the layer-cake formula for the return
  time.
* {forward}`TauCeti.lt_positiveReturnTime_inter_eq_preimage`: for $`g \circ f = id`, the set of
  points of $`A` with return time under $`f` greater than $`k` is the preimage under $`f^k` of the
  set of last backward visits under $`g`.
* {forward}`TauCeti.lintegral_positiveReturnTime_eq_measure`: for a measure-preserving equivalence,
  $`\int^-_{x \in A} \operatorname{positiveReturnTime}(T, A, x)\, d\mu = \mu\big(\bigcup_j ((T^{-1})^{j})^{-1}(A)\big)`.

## References

* M. Hochman, _Notes on ergodic theory_, 5 July 2017, §3.3, Theorem 3.3.1 and proof, printed
  pp. 18–19.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*}

/-- The positive return time of $`x` to {lean}`A` under {lean}`T`: the least $`n \ge 1` with
$`T^n x \in A`, and $`\infty` if there is no such $`n`. This is Mathlib's hitting time of the orbit
process after time $`1` ({forward}`positiveReturnTime_eq_hittingAfter`). The type {lean}`ℕ∞` is by
definition {lean}`WithTop ℕ`, the value type of {name}`Function.hittingAfter`, and its order, $`1`,
{lean}`(⊤ : ℕ∞)` and casts from $`\mathbb{N}` are definitionally those of {lean}`WithTop ℕ`; the
lemmas below use this to state the {name}`Function.hittingAfter` API in {lean}`ℕ∞`. -/
noncomputable def positiveReturnTime (T : X → X) (A : Set X) : X → ℕ∞ :=
  fun x ↦ Function.hittingAfter (fun n ↦ T^[n] x) A 1

/-- The positive return time is Mathlib's hitting time of the orbit process after time $`1`. -/
theorem positiveReturnTime_eq_hittingAfter (T : X → X) (A : Set X) :
    positiveReturnTime T A = fun x ↦ Function.hittingAfter (fun n ↦ T^[n] x) A 1 :=
  (rfl)

/-- The return time is at most {lean}`k` exactly when the orbit visits {lean}`A` at some time in
$`[1, k]`. -/
theorem positiveReturnTime_le_iff {T : X → X} {A : Set X} {x : X} {k : ℕ} :
    positiveReturnTime T A x ≤ k ↔ ∃ i ∈ Icc 1 k, T^[i] x ∈ A := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_le_iff

/-- The return time is $`\ge 1`: time $`0` does not count as a return. -/
theorem one_le_positiveReturnTime (T : X → X) (A : Set X) (x : X) :
    1 ≤ positiveReturnTime T A x := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.start_le_hittingAfter _ A 1

/-- The return time is never $`0`. -/
@[simp]
theorem positiveReturnTime_ne_zero (T : X → X) (A : Set X) (x : X) :
    positiveReturnTime T A x ≠ 0 :=
  (zero_lt_one.trans_le (one_le_positiveReturnTime T A x)).ne'

/-- The return time exceeds {lean}`k` exactly when the orbit avoids {lean}`A` at the times
$`1, \ldots, k`. -/
theorem lt_positiveReturnTime_iff {T : X → X} {A : Set X} {x : X} {k : ℕ} :
    (k : ℕ∞) < positiveReturnTime T A x ↔ ∀ i, 0 < i → i ≤ k → T^[i] x ∉ A := by
  rw [← not_le, positiveReturnTime_le_iff]
  simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The return time is at most $`n \ge 1` when the orbit visits {lean}`A` at time {lean}`n`. -/
theorem positiveReturnTime_le_of_mem {T : X → X} {A : Set X} {x : X} {n : ℕ} (hn : 0 < n)
    (hx : T^[n] x ∈ A) : positiveReturnTime T A x ≤ n := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_le_of_mem (by omega) hx

/-- The return time is $`n \ge 1` exactly when the orbit visits {lean}`A` at time {lean}`n` and not
before. -/
theorem positiveReturnTime_eq_coe_iff {T : X → X} {A : Set X} {x : X} {n : ℕ} (hn : 0 < n) :
    positiveReturnTime T A x = n ↔ T^[n] x ∈ A ∧ ∀ i, 0 < i → i < n → T^[i] x ∉ A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [le_antisymm_iff, positiveReturnTime_le_iff, Nat.cast_succ,
    ENat.add_one_le_iff (ENat.natCast_ne_top m), lt_positiveReturnTime_iff]
  constructor
  · rintro ⟨⟨j, ⟨hj1, hjm⟩, hj⟩, h⟩
    obtain rfl | hjm := hjm.eq_or_lt
    · exact ⟨hj, fun i hi him ↦ h i hi (by omega)⟩
    · exact absurd hj (h j (by omega) (by omega))
  · rintro ⟨hA, h⟩
    exact ⟨⟨m + 1, ⟨by omega, le_rfl⟩, hA⟩, fun i hi him ↦ h i hi (by omega)⟩

/-- The return time is $`\infty` exactly when the orbit never returns to {lean}`A`. -/
theorem positiveReturnTime_eq_top_iff {T : X → X} {A : Set X} {x : X} :
    positiveReturnTime T A x = ⊤ ↔ ∀ n, 0 < n → T^[n] x ∉ A := by
  rw [positiveReturnTime_eq_hittingAfter]
  exact Function.hittingAfter_eq_top_iff.trans <| forall_congr' fun n ↦ by
    rw [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

/-- The return time is finite exactly when the orbit returns to {lean}`A`. -/
theorem positiveReturnTime_ne_top_iff {T : X → X} {A : Set X} {x : X} :
    positiveReturnTime T A x ≠ ⊤ ↔ ∃ n, 0 < n ∧ T^[n] x ∈ A := by
  simp [positiveReturnTime_eq_top_iff]

/-- At a finite return time, the orbit is in {lean}`A`. -/
theorem iterate_toNat_positiveReturnTime_mem {T : X → X} {A : Set X} {x : X}
    (h : positiveReturnTime T A x ≠ ⊤) : T^[(positiveReturnTime T A x).toNat] x ∈ A := by
  have hmem : T^[WithTop.untopA (positiveReturnTime T A x)] x ∈ A :=
    Function.hittingAfter_mem_of_ne_top (f := fun n ↦ T^[n] x) (A := A) (t₀ := 1) h
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
  simpa [← hn] using hmem

/-- For maps {lean}`f` and {lean}`g` with $`g \circ f = id`, the set of points of {lean}`A` whose
return time under {lean}`f` exceeds {lean}`k` is the preimage under $`f^k` of the set of points
whose backward orbit under {lean}`g` visits {lean}`A` for the last time {lean}`k` steps ago. -/
theorem lt_positiveReturnTime_inter_eq_preimage {f g : X → X} (hgf : Function.LeftInverse g f)
    (A : Set X) (k : ℕ) :
    {x | (k : ℕ∞) < positiveReturnTime f A x} ∩ A =
      f^[k] ⁻¹' {y | g^[k] y ∈ A ∧ ∀ j < k, g^[j] y ∉ A} := by
  have hsymm (j : ℕ) (hjk : j ≤ k) (x : X) : g^[j] (f^[k] x) = f^[k - j] x := by
    conv_lhs => rw [← Nat.add_sub_cancel' hjk, Function.iterate_add_apply]
    exact (hgf.iterate j) _
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, lt_positiveReturnTime_iff,
    hsymm k le_rfl, Nat.sub_self, Function.iterate_zero_apply]
  refine ⟨fun ⟨h, hx⟩ ↦ ⟨hx, fun j hj ↦ ?_⟩, fun ⟨hx, h⟩ ↦ ⟨fun i hi hik ↦ ?_, hx⟩⟩
  · rw [hsymm j hj.le]
    exact h _ (Nat.sub_pos_of_lt hj) (Nat.sub_le k j)
  · have := h (k - i) (Nat.sub_lt (hi.trans_le hik) hi)
    rwa [hsymm _ (Nat.sub_le k i), Nat.sub_sub_self hik] at this

variable [MeasurableSpace X]

/-- The hitting time of a measurable set by the orbit process $`k \mapsto f^k` of a measurable map,
after any time {lean}`n`, is measurable as an {lean}`ℕ∞`-valued map. It is a stopping time for the
constant filtration. -/
theorem measurable_hittingAfter_iterate {f : X → X} (hf : Measurable f) {A : Set X}
    (hA : MeasurableSet A) (n : ℕ) :
    Measurable (β := ℕ∞) (fun x ↦ Function.hittingAfter (fun k ↦ f^[k] x) A n) :=
  -- `ℕ∞` carries the discrete measurable structure and `WithTop ℕ` the Borel one; the identity
  -- from the countable type `WithTop ℕ` to `ℕ∞` is measurable.
  (measurable_of_countable (α := WithTop ℕ) (β := ℕ∞) id).comp
    (Adapted.isStoppingTime_hittingAfter (f := Filtration.const ℕ _ le_rfl)
      (u := fun k x ↦ f^[k] x) (fun i ↦ hf.iterate i) hA (n := n)).measurable'

/-- The positive return time to a measurable set under a measurable map is measurable. -/
theorem measurable_positiveReturnTime {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) : Measurable (positiveReturnTime T A) :=
  measurable_hittingAfter_iterate hT hA 1

/-- For measurable {lean}`T` and {lean}`A`, the set where the return time exceeds {lean}`k` is
measurable. -/
theorem measurableSet_lt_positiveReturnTime {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet {x | (k : ℕ∞) < positiveReturnTime T A x} :=
  measurable_positiveReturnTime hT hA (.of_discrete (s := Ioi (k : ℕ∞)))

variable {μ : Measure X}

/-- *Layer-cake formula.* For measurable {lean}`T` and {lean}`A`, the extended integral of the
return time over {lean}`A` is $`\sum_k \mu(\{k < \operatorname{positiveReturnTime}(T, A)\} \cap A)`.
-/
theorem lintegral_positiveReturnTime_eq_tsum {T : X → X} (hT : Measurable T) {A : Set X}
    (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ =
      ∑' k : ℕ, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) := by
  have hS := measurableSet_lt_positiveReturnTime hT hA
  rw [lintegral_enat_eq_tsum _ hS]
  exact tsum_congr fun k ↦ Measure.restrict_apply (hS k)

/-- *Kac's identity* for a measure-preserving measurable equivalence {lean}`T`: the extended
integral of the return time over a measurable set {lean}`A` is the measure of the set of points
whose backward orbit meets {lean}`A`. -/
theorem lintegral_positiveReturnTime_eq_measure {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ j, T.symm^[j] ⁻¹' A) := by
  -- `disjointed s k` is the set of points whose last visit to `A` in backward time was exactly
  -- `k` steps ago.
  set s : ℕ → Set X := fun j ↦ T.symm^[j] ⁻¹' A
  have hC (k : ℕ) : MeasurableSet (disjointed s k) :=
    MeasurableSet.disjointed (fun j ↦ T.symm.measurable.iterate j hA) k
  have hmeas (k : ℕ) :
      μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) = μ (disjointed s k) := by
    have hs : {y | T.symm^[k] y ∈ A ∧ ∀ j < k, T.symm^[j] y ∉ A} = disjointed s k := by
      ext y
      simp [s, disjointed_eq_inter_compl]
    rw [lt_positiveReturnTime_inter_eq_preimage T.symm_apply_apply, hs]
    exact (hT.iterate k).measure_preimage (hC k).nullMeasurableSet
  rw [lintegral_positiveReturnTime_eq_tsum T.measurable hA, tsum_congr hmeas,
    ← measure_iUnion (disjoint_disjointed s) hC, iUnion_disjointed]

end TauCeti

namespace MeasureTheory.Conservative

open TauCeti

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- *Poincaré recurrence for return times.* For a conservative map, almost every point of a
null-measurable set {lean}`A` returns to {lean}`A`. -/
theorem ae_mem_imp_positiveReturnTime_ne_top {T : X → X} (hT : Conservative T μ) {A : Set X}
    (hA : NullMeasurableSet A μ) : ∀ᵐ x ∂μ, x ∈ A → positiveReturnTime T A x ≠ ⊤ := by
  filter_upwards [hT.ae_mem_imp_frequently_image_mem hA] with x hx hxA
  obtain ⟨n, hn, hnA⟩ := (Filter.frequently_atTop.1 (hx hxA)) 1
  exact positiveReturnTime_ne_top_iff.2 ⟨n, hn, hnA⟩

end MeasureTheory.Conservative
