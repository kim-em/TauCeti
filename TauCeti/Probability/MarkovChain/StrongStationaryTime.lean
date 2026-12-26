/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.MarkovChain.Separation
import TauCeti.MeasureTheory.Measure.Restrict
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Filtered.Path
import TauCeti.Probability.Process.Stopping
import scripts.DocRoles

set_option doc.verso true

/-!
# Strong stationary times

A strong stationary time of a process $`X` for a measure $`\pi` on its states is a stopping time
$`\tau`, possibly infinite, at which the process has law $`\pi` independently of the value of
$`\tau`:

```
P(τ = t, X t ∈ B) = P(τ = t) · π B    for every finite time t and measurable set B.
```

For a Markov chain with an invariant law $`\pi`, the identity persists once $`\tau` has occurred:
$`P(\tau \le t, X t \in B) = P(\tau \le t) \cdot \pi B`. Run from a fixed state $`x`, the $`t`-step
law of the chain therefore dominates $`P(\tau \le t) \cdot \pi`, so a strong stationary time bounds
the separation distance $`s_x(t)` of the chain from $`\pi`, and with it half the total variation
distance from the $`t`-step law to $`\pi`, by the probability $`P(\tau > t)` that the time has not
yet occurred. Concrete strong stationary times, such as the time at which every coordinate of a walk
on the hypercube has been refreshed, turn this into explicit mixing bounds.

The chain is given by {name}`TauCeti.Probability.IsMarkovChain` for the filtration ℱ, the process X,
the kernel κ and the measure μ, relative to the same filtration $`\mathcal{F}` for which $`\tau` is
a stopping time. No countability, topology or measurable singletons are needed on the state space
for the identity at times $`\tau \le t`, the separation bound or the total variation bound.

## Main declarations

* {forward}`TauCeti.Probability.IsStrongStationaryTime`: the strong stationary time property.
* {forward}`TauCeti.Probability.isStrongStationaryTime_iff_measure_inter_singleton`: on a countable
  state space it suffices to test single states.
* {forward}`TauCeti.Probability.IsStrongStationaryTime.measure_setOf_le_inter_preimage`: for a
  Markov chain and an invariant $`\pi`, $`P(\tau \le t, X t \in B) = P(\tau \le t) \cdot \pi B`.
* {forward}`TauCeti.Probability.IsStrongStationaryTime.smul_le_map`: for a Markov chain and an
  invariant $`\pi`, the law of $`X(t)` dominates $`P(\tau \le t) \cdot \pi`.
* {forward}`TauCeti.Probability.IsStrongStationaryTime.sepDist_le`: for a chain started at $`x` and
  an invariant $`\pi` charging every state, $`s_x(t) \le P(\tau > t)`.
* {forward}`TauCeti.Probability.IsStrongStationaryTime.tvDist_pow_apply_div_two_le`: for a chain
  started at $`x` and an invariant probability measure $`\pi`, half the total variation distance
  from the $`t`-step law to $`\pi` is at most $`P(\tau > t)`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, _Markov Chains and Mixing Times_,
  second edition, American Mathematical Society, 2017, Chapter 6: the definition of strong
  stationary times, Remark 6.8, Proposition 6.11 and Lemma 6.12.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {π : Measure S} {τ : Ω → WithTop ℕ} {μ : Measure Ω}

/-- A _strong stationary time_ of the process {lean}`X` for the measure {lean}`π`, relative to the
filtration {lean}`ℱ` and the sample measure {lean}`μ`: a stopping time {lean}`τ` of {lean}`ℱ`,
possibly infinite, such that at every finite time $`t` the event $`\{\tau = t\}` and the state
$`X(t)` satisfy $`\mu(\tau = t, X(t) \in B) = \mu(\tau = t) \cdot \pi(B)`. For a probability measure
{lean}`π` this says that, on the event that {lean}`τ` is finite, the state of the process at time
{lean}`τ` has law {lean}`π` and is independent of {lean}`τ`. -/
structure IsStrongStationaryTime (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → S) (π : Measure S)
    (τ : Ω → WithTop ℕ) (μ : Measure Ω) : Prop where
  isStoppingTime : IsStoppingTime ℱ τ
  measure_inter_preimage : ∀ (t : ℕ) {B : Set S}, MeasurableSet B →
    μ ({ω | τ ω = t} ∩ X t ⁻¹' B) = μ {ω | τ ω = t} * π B

/-- On a countable state space with measurable singletons, a stopping time is a strong stationary
time exactly when the defining identity holds for single states,
$`\mu(\tau = t, X(t) = y) = \mu(\tau = t) \cdot \pi(\{y\})`. -/
theorem isStrongStationaryTime_iff_measure_inter_singleton [Countable S]
    [MeasurableSingletonClass S] (hX : ∀ t, Measurable (X t)) :
    IsStrongStationaryTime ℱ X π τ μ ↔ IsStoppingTime ℱ τ ∧
      ∀ (t : ℕ) (y : S), μ ({ω | τ ω = t} ∩ X t ⁻¹' {y}) = μ {ω | τ ω = t} * π {y} := by
  refine ⟨fun h ↦ ⟨h.isStoppingTime, fun t y ↦ h.measure_inter_preimage t
    (measurableSet_singleton y)⟩, fun ⟨hτ, h⟩ ↦ ⟨hτ, fun t B hB ↦ ?_⟩⟩
  have hE : MeasurableSet {ω | τ ω = t} := ℱ.le t _ (hτ.measurableSet_eq_natCast t)
  -- Both sides are measures in `B` that agree on singletons.
  have hmeas : (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π :=
    Measure.ext_of_singleton fun y ↦ by
      rw [Measure.map_apply (hX t) (measurableSet_singleton y), Measure.restrict_apply'
        hE, inter_comm, smul_apply, smul_eq_mul, h t y]
  rw [inter_comm]
  exact (map_restrict_eq_smul_iff (hX t)).mp hmeas B hB

namespace IsStrongStationaryTime

variable {κ : Kernel S S} [IsMarkovKernel κ]

/-- On the event $`\{\tau = t\}`, the restricted law of the state {lean}`X t` is
$`\mu (\tau = t) \cdot \pi`. -/
theorem map_restrict_eq_smul (h : IsStrongStationaryTime ℱ X π τ μ) {t : ℕ}
    (hX : Measurable (X t)) :
    (μ.restrict {ω | τ ω = t}).map (X t) = μ {ω | τ ω = t} • π :=
  (map_restrict_eq_smul_iff hX).mpr fun _ hB ↦ by
    rw [inter_comm]
    exact h.measure_inter_preimage t hB

/-- For a Markov chain and an invariant measure {lean}`π`, the restricted law of the state
{lean}`X t` on the event $`\{\tau \le t\}` that the strong stationary time has occurred is
$`\mu (\tau \le t) \cdot \pi`. -/
theorem map_restrict_setOf_le_eq_smul (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) :
    (μ.restrict {ω | τ ω ≤ t}).map (X t) = μ {ω | τ ω ≤ t} • π := by
  have hXm (n : ℕ) : Measurable (X n) := hX.adapted.measurable
  induction t with
  | zero =>
    simpa only [Nat.cast_zero, nonpos_iff_eq_zero] using h.map_restrict_eq_smul (hXm 0)
  | succ t ih =>
    -- Split `{τ ≤ t + 1}` into `{τ ≤ t}`, where the chain moves one step from `π`, and
    -- `{τ = t + 1}`, where the defining identity applies.
    have key (s : WithTop ℕ) : s ≤ ↑(t + 1) ↔ s ≤ t ∨ s = ↑(t + 1) := by
      cases s with
      | top => simp only [top_le_iff, WithTop.natCast_ne_top, WithTop.top_ne_natCast, or_self]
      | coe n => simp only [Nat.cast_withTop, WithTop.coe_le_coe, WithTop.coe_inj]; omega
    have hsplit : {ω | τ ω ≤ ↑(t + 1)} = {ω | τ ω ≤ t} ∪ {ω | τ ω = ↑(t + 1)} := by
      simp only [key, ofPred_or]
    have hdisj : Disjoint {ω | τ ω ≤ t} {ω | τ ω = ↑(t + 1)} :=
      disjoint_left.mpr fun ω (h₁ : τ ω ≤ t) (h₂ : τ ω = ↑(t + 1)) ↦ by
        rw [h₂, Nat.cast_le] at h₁
        omega
    have hE : MeasurableSet {ω | τ ω = ↑(t + 1)} :=
      ℱ.le _ _ (h.isStoppingTime.measurableSet_eq_natCast (t + 1))
    have hstep : (μ.restrict {ω | τ ω ≤ t}).map (X (t + 1)) = μ {ω | τ ω ≤ t} • π := by
      rw [hX.map_restrict_add t 1 (h.isStoppingTime.measurableSet_le_natCast t), ih, pow_one,
        (hπ.smul _).def]
    rw [hsplit, Measure.restrict_union hdisj hE, Measure.map_add _ _ (hXm _), hstep,
      h.map_restrict_eq_smul (hXm _), measure_union hdisj hE, add_smul]

/-- *Remark 6.8 of Levin–Peres.* For a Markov chain and an invariant measure {lean}`π`, the identity
defining a strong stationary time persists after it occurs:
$`\mu(\tau \le t, X(t) \in B) = \mu(\tau \le t) \cdot \pi(B)`. -/
theorem measure_setOf_le_inter_preimage (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (t : ℕ) {B : Set S}
    (hB : MeasurableSet B) :
    μ ({ω | τ ω ≤ t} ∩ X t ⁻¹' B) = μ {ω | τ ω ≤ t} * π B := by
  rw [inter_comm]
  exact (map_restrict_eq_smul_iff hX.adapted.measurable).mp
    (h.map_restrict_setOf_le_eq_smul hX hπ t) B hB

/-- For a Markov chain and an invariant measure {lean}`π`, the law of the state {lean}`X t`
dominates $`\mu (\tau \le t) \cdot \pi`. -/
theorem smul_le_map (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ)
    (hπ : κ.Invariant π) (t : ℕ) :
    μ {ω | τ ω ≤ t} • π ≤ μ.map (X t) := by
  rw [← h.map_restrict_setOf_le_eq_smul hX hπ t]
  exact Measure.map_mono Measure.restrict_le_self hX.adapted.measurable

variable [IsProbabilityMeasure μ] {x : S}

/-- *Proposition 6.11 of Levin–Peres.* If {lean}`X` is a Markov chain with kernel {lean}`κ` started
at {lean}`x`, {lean}`π` is an invariant probability measure and {lean}`τ` is a strong stationary
time for {lean}`π`, then half the total variation distance from the {lean}`t`-step law to {lean}`π`
is at most $`\mu (\tau > t)`. -/
theorem tvDist_pow_apply_div_two_le [IsProbabilityMeasure π]
    (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π)
    (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    tvDist ((κ ^ t) x) π / 2 ≤ μ.real {ω | ↑t < τ ω} := by
  -- The `t`-step law is the law of `X t`, which dominates `μ (τ ≤ t) • π`.
  refine tvDist_div_two_le_of_smul_le ?_
  rw [h.isStoppingTime.measureReal_setOf_lt_eq_one_sub, sub_sub_cancel, ofReal_measureReal,
    ← hX.map_eq_pow_apply h₀ t]
  exact h.smul_le_map hX hπ t

/-- For a chain started at {lean}`x`, the {lean}`t`-step law dominates $`\mu (\tau \le t) \cdot \pi`
set by set. -/
theorem one_sub_measureReal_setOf_lt_mul_le (h : IsStrongStationaryTime ℱ X π τ μ)
    (hX : IsMarkovChain ℱ X κ μ) (hπ : κ.Invariant π) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ)
    (B : Set S) :
    (1 - μ.real {ω | ↑t < τ ω}) * π.real B ≤ ((κ ^ t) x).real B := by
  rw [h.isStoppingTime.measureReal_setOf_lt_eq_one_sub, sub_sub_cancel, measureReal_def,
    measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← hX.map_eq_pow_apply h₀ t]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (h.smul_le_map hX hπ t B)

/-- *Lemma 6.12 of Levin–Peres.* If {lean}`X` is a Markov chain with kernel {lean}`κ` started at
{lean}`x`, {lean}`π` is an invariant measure charging every state and {lean}`τ` is a strong
stationary time for {lean}`π`, then the separation distance of the chain from {lean}`π` is at most
the probability that {lean}`τ` has not occurred, $`s_x(t) \le \mu (\tau > t)`. -/
theorem sepDist_le (h : IsStrongStationaryTime ℱ X π τ μ) (hX : IsMarkovChain ℱ X κ μ)
    (hπ : κ.Invariant π) (hpos : ∀ y, π {y} ≠ 0) (h₀ : ∀ᵐ ω ∂μ, X 0 ω = x) (t : ℕ) :
    κ.sepDist π x t ≤ μ.real {ω | ↑t < τ ω} := by
  have : Nonempty S := ⟨x⟩
  rcases eq_or_ne (μ {ω | τ ω ≤ t}) 0 with h0 | h0
  · -- If `τ` has almost surely not occurred, the bound is `s_x(t) ≤ 1`.
    rw [h.isStoppingTime.measureReal_setOf_lt_eq_one_sub, measureReal_def, h0,
      ENNReal.toReal_zero, sub_zero]
    exact Kernel.sepDist_le_one
  -- Otherwise, the identity at times `τ ≤ t` for the whole space shows `π univ = 1`.
  have hπ1 : π univ = 1 := by
    have h1 := h.measure_setOf_le_inter_preimage hX hπ t MeasurableSet.univ
    rw [preimage_univ, inter_univ, eq_comm] at h1
    exact (ENNReal.mul_eq_left h0 (measure_ne_top _ _)).mp h1
  have : IsProbabilityMeasure π := ⟨hπ1⟩
  exact (Kernel.sepDist_le_iff_forall_one_sub_mul_le fun y ↦
    (measureReal_ne_zero_iff).mpr (hpos y)).mpr
      fun y ↦ h.one_sub_measureReal_setOf_lt_mul_le hX hπ h₀ t {y}

end IsStrongStationaryTime

end TauCeti.Probability
