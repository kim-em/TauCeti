/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Specification.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Weak specification of a flow from long segments

Weak specification of a real flow asks, at every scale $`\varepsilon > 0`, for a gap bound $`\tau`
such that every finite list of orbit segments is $`\varepsilon`-shadowed by one orbit with gaps in
$`[0, \tau]`. This file shows that it suffices to shadow the segments of length at least a fixed
$`T_0 \ge 0`, at the cost of the gap bound $`\tau + T_0`: a segment $`(x, t)` with $`t < T_0` is the
initial part of $`(x, T_0)`, a point shadowing the longer segment shadows the shorter one, and the
unused time $`T_0 - t` joins the following gap. For example, with $`T_0 = 1` and $`\tau = 3`, the
segments $`(x_1, 0.2)`, $`(x_2, 5)` are shadowed by shadowing $`(x_1, 1)`, $`(x_2, 5)` with a gap
$`s \le 3`, which leaves the gap $`0.8 + s \le 4` after the first given segment.

## Main definitions

* {forward_lean}`Flow.HasWeakSpecificationAt g ε τ T₀`: every finite list of orbit segments
  of lengths at least $`T_0` is $`\varepsilon`-shadowed by one orbit with gaps in $`[0, \tau]`.

## Main results

* {forward}`Flow.HasWeakSpecificationAt.shorten`: shadowing the segments of length at least $`T_0`
  with gap bound $`\tau` gives, for $`T_1 \le T_0`, the shadowing of the segments of length at least
  $`T_1` with gap bound $`\tau + (T_0 - T_1)`.
* {forward}`Flow.HasWeakSpecificationAt.zero`: shadowing the segments of length at least
  $`T_0 \ge 0` with gap bound $`\tau` gives the shadowing of all segments with gap bound
  $`\tau + T_0`.
* {forward}`Flow.hasWeakSpecification_iff_hasWeakSpecificationAt`: a flow has weak specification if
  and only if, at every scale, the segments of length at least a fixed $`T_0` can be shadowed with a
  bounded gap.
-/

public section

open Set

namespace Flow

variable {X : Type*} [PseudoMetricSpace X]

/-- {lean}`g.HasWeakSpecificationAt ε τ T₀`: every finite list of flow orbit segments of lengths at
least {lean}`T₀`, endpoints included, is {lean}`ε`-shadowed by one orbit with successive real gaps
in $`[0, \tau]`. -/
def HasWeakSpecificationAt (g : Flow ℝ X) (ε τ T₀ : ℝ) : Prop :=
  ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, T₀ ≤ length i) →
    ∃ (y : X) (start : Fin k → ℝ),
      (∀ i, i.val = 0 → start i = 0) ∧
      (∀ i j, j.val = i.val + 1 →
        start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
      ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε

/-- The definition of {name}`Flow.HasWeakSpecificationAt`. -/
theorem hasWeakSpecificationAt_def {g : Flow ℝ X} {ε τ T₀ : ℝ} :
    g.HasWeakSpecificationAt ε τ T₀ ↔
      ∀ k : ℕ, ∀ (x : Fin k → X) (length : Fin k → ℝ), (∀ i, T₀ ≤ length i) →
        ∃ (y : X) (start : Fin k → ℝ),
          (∀ i, i.val = 0 → start i = 0) ∧
          (∀ i j, j.val = i.val + 1 →
            start i + length i ≤ start j ∧ start j ≤ start i + length i + τ) ∧
          ∀ i t, t ∈ Icc 0 (length i) → dist (g (start i + t) y) (g t (x i)) < ε :=
  Iff.rfl

/-- {name}`HasWeakSpecificationAt` is monotone in the scale, in the gap bound and in the minimal
length of the segments. -/
theorem HasWeakSpecificationAt.mono {g : Flow ℝ X} {ε τ T₀ ε' τ' T₀' : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hε : ε ≤ ε') (hτ : τ ≤ τ') (hT : T₀ ≤ T₀') :
    g.HasWeakSpecificationAt ε' τ' T₀' := by
  intro k x length hlength
  obtain ⟨y, start, hzero, hstep, hclose⟩ := h k x length fun i ↦ hT.trans (hlength i)
  refine ⟨y, start, hzero, fun i j hij ↦ ?_, fun i t ht ↦ (hclose i t ht).trans_le hε⟩
  obtain ⟨h₁, h₂⟩ := hstep i j hij
  exact ⟨h₁, h₂.trans (by linarith)⟩

/-- *Shorter segments from longer ones.* If every finite list of orbit segments of lengths at least
{lean}`T₀` is {lean}`ε`-shadowed with gaps in $`[0, \tau]`, then for $`T_1 \le T_0` so is every
finite list of segments of lengths at least {lean}`T₁`, with gaps in $`[0, \tau + (T_0 - T_1)]`. -/
theorem HasWeakSpecificationAt.shorten {g : Flow ℝ X} {ε τ T₀ T₁ : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hT : T₁ ≤ T₀) :
    g.HasWeakSpecificationAt ε (τ + (T₀ - T₁)) T₁ := by
  intro k x length hlength
  obtain ⟨y, start, hzero, hstep, hclose⟩ :=
    h k x (fun i ↦ max (length i) T₀) fun i ↦ le_max_right _ _
  refine ⟨y, start, hzero, fun i j hij ↦ ?_,
    fun i t ht ↦ hclose i t ⟨ht.1, ht.2.trans (le_max_left _ _)⟩⟩
  obtain ⟨h₁, h₂⟩ := hstep i j hij
  have hmax : max (length i) T₀ ≤ length i + (T₀ - T₁) :=
    max_le (by linarith) (by linarith [hlength i])
  constructor <;> linarith [le_max_left (length i) T₀]

/-- *Short segments from long ones.* If every finite list of orbit segments of lengths at least
$`T_0 \ge 0` is {lean}`ε`-shadowed with gaps in $`[0, \tau]`, then so is every finite list of
segments of nonnegative lengths, with gaps in $`[0, \tau + T_0]`. -/
theorem HasWeakSpecificationAt.zero {g : Flow ℝ X} {ε τ T₀ : ℝ}
    (h : g.HasWeakSpecificationAt ε τ T₀) (hT₀ : 0 ≤ T₀) :
    g.HasWeakSpecificationAt ε (τ + T₀) 0 := by
  simpa using h.shorten hT₀

/-- Weak specification of a flow, phrased through {name}`Flow.HasWeakSpecificationAt` with minimal
segment length $`0`. -/
theorem hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero {g : Flow ℝ X} :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ 0 :=
  -- The inner clause of `hasWeakSpecification_def` is the body of `HasWeakSpecificationAt`
  -- with `T₀ = 0`, so both sides unfold to the same proposition.
  hasWeakSpecification_def

/-- *Weak specification from long segments.* A real flow has weak specification as soon as, for a
fixed {lean}`T₀` and at every scale $`\varepsilon > 0`, the finite lists of orbit segments of
lengths at least {lean}`T₀` are {lean}`ε`-shadowed with a bounded gap. -/
theorem hasWeakSpecification_of_hasWeakSpecificationAt {g : Flow ℝ X} {T₀ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀) :
    g.HasWeakSpecification := by
  refine hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero.2 fun ε hε ↦ ?_
  obtain ⟨τ, hτ, hτε⟩ := h ε hε
  exact ⟨τ + (max T₀ 0 - 0), by linarith [le_max_right T₀ 0],
    (hτε.mono le_rfl le_rfl (le_max_left T₀ 0)).shorten (le_max_right T₀ 0)⟩

/-- Weak specification of a flow is equivalent to shadowing, at every scale with a bounded gap,
the segments of lengths at least any fixed {lean}`T₀`. -/
theorem hasWeakSpecification_iff_hasWeakSpecificationAt {g : Flow ℝ X} (T₀ : ℝ) :
    g.HasWeakSpecification ↔
      ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 ≤ τ ∧ g.HasWeakSpecificationAt ε τ T₀ := by
  refine ⟨fun h ε hε ↦ ?_, hasWeakSpecification_of_hasWeakSpecificationAt⟩
  obtain ⟨τ, hτ, hτε⟩ := hasWeakSpecification_iff_forall_hasWeakSpecificationAt_zero.1 h ε hε
  exact ⟨τ + (0 - min T₀ 0), by linarith [min_le_right T₀ 0],
    (hτε.shorten (min_le_right T₀ 0)).mono le_rfl le_rfl (min_le_left T₀ 0)⟩

end Flow
