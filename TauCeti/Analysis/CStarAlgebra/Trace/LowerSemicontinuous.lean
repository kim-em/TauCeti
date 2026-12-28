/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.MonotoneConvergence
public import TauCeti.Analysis.CStarAlgebra.Trace.Basic

set_option doc.verso true

/-!
# Lower semicontinuity, semifiniteness and density of traces

For a trace $`\tau : B \to [0, \infty]` on a C⋆-algebra $`B` ({name}`TauCeti.IsTrace`) we
consider three regularity conditions:

* $`\tau` is *lower semicontinuous* when it is {name}`LowerSemicontinuousOn` the positive cone
  $`B_+` for the norm topology;
* $`\tau` is *semifinite* ({forward}`TauCeti.IsSemifinite`) when
  $`\tau(x) = \sup\{\tau(y) : y \in B_+, y \le x, \tau(y) < \infty\}` for every $`x \in B_+`
  (Dixmier 1963, Définition 2, p. 224);
* $`\tau` is *densely defined* ({forward}`TauCeti.IsDenselyDefined`) when $`\mathfrak{m}_\tau^+`
  is dense in $`B_+`.

For a lower semicontinuous trace and an increasing sequence or net $`x_i \to x` of positive
elements converging in norm, $`\tau(x_i) \to \tau(x)`
({forward}`TauCeti.IsTrace.tendsto_comp_of_monotone`, Dixmier 1963, Remarque 2, p. 225): the
positive cone is closed, so $`x_i \le x` and $`\tau(x_i) \le \tau(x)` by monotonicity, while
lower semicontinuity at $`x` gives the reverse inequality for the supremum. For every
$`p \ge 0`, the absolute moment $`b \mapsto \tau(|b|^p)` is lower semicontinuous on all of
$`B`. The case $`p = 2` gives lower semicontinuity of $`b \mapsto \tau(b^\star b)`.

## Main definitions

* {forward}`TauCeti.IsSemifinite`: semifinite traces.
* {forward}`TauCeti.IsDenselyDefined`: densely defined traces.

## Main results

* {forward}`TauCeti.IsTrace.iSup_eq_of_monotone` and
  {forward}`TauCeti.IsTrace.tendsto_comp_of_monotone`: continuity along increasing nets of
  positive elements of a lower semicontinuous trace.
* {forward}`LowerSemicontinuousOn.comp_abs_nnrpow` gives lower semicontinuity of
  $`b \mapsto \tau(|b|^p)`.
* {forward}`TauCeti.lowerSemicontinuous_star_mul_self`: $`x \mapsto \tau(x^\star x)` is lower
  semicontinuous.
* {forward}`TauCeti.IsTrace.isSemifinite_of_lt_top` and
  {forward}`TauCeti.isDenselyDefined_of_lt_top`: traces finite on $`B_+` are semifinite and
  densely defined.

## References

* Jacques Dixmier, _Traces sur les C\*-algèbres_, Ann. Inst. Fourier (Grenoble) 13 (1963),
  219–262. Chapitre I: Définition 2, p. 224; Remarque 2, p. 225.
-/

public section

open scoped ENNReal NNReal
open Filter Topology

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞}

/-- A trace is *semifinite* if $`\tau(x) = \sup\{\tau(y) : y \in B_+,\ y \le x,\ \tau(y) < \infty\}`
for every $`x \in B_+` (Dixmier 1963, Définition 2, p. 224). -/
def IsSemifinite (τ : B → ℝ≥0∞) : Prop :=
  ∀ ⦃x : B⦄, 0 ≤ x → τ x = ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ τ y < ∞), τ y

/-- A trace is *densely defined* if its finite part $`\mathfrak{m}_{\tau}^+` is dense in $`B_+`. -/
def IsDenselyDefined (τ : B → ℝ≥0∞) : Prop :=
  {x : B | 0 ≤ x} ⊆ closure (finitePart τ)

omit [StarOrderedRing B] in
/-- Unfolds {name}`IsSemifinite`. -/
theorem isSemifinite_iff :
    IsSemifinite τ ↔ ∀ ⦃x : B⦄, 0 ≤ x → τ x = ⨆ (y : B) (_ : 0 ≤ y ∧ y ≤ x ∧ τ y < ∞), τ y :=
  Iff.rfl

omit [StarOrderedRing B] in
/-- Unfolds {name}`IsDenselyDefined`. -/
theorem isDenselyDefined_iff : IsDenselyDefined τ ↔ {x : B | 0 ≤ x} ⊆ closure (finitePart τ) :=
  Iff.rfl

omit [StarOrderedRing B] in
/-- A trace finite on $`B_+` is densely defined. -/
theorem isDenselyDefined_of_lt_top (hfin : ∀ x : B, 0 ≤ x → τ x < ∞) : IsDenselyDefined τ :=
  fun x hx ↦ subset_closure (mem_finitePart.2 ⟨hx, hfin x hx⟩)

/-- Lower semicontinuity on the cone gives lower semicontinuity of every absolute moment. -/
theorem _root_.LowerSemicontinuousOn.comp_abs_nnrpow
    (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) (p : ℝ≥0) :
    LowerSemicontinuous fun b : B ↦ τ (CFC.abs b ^ p) := by
  rw [← lowerSemicontinuousOn_univ_iff]
  exact hlsc.comp ((CFC.continuousOn_nnrpow p).comp CFC.continuous_abs.continuousOn
    fun b _ ↦ CFC.abs_nonneg b) fun _ _ ↦ CFC.nnrpow_nonneg

/-- If {lean}`τ` is lower semicontinuous on $`B_+`, then {lean}`fun x : B ↦ τ (star x * x)` is lower
semicontinuous on {lean}`B`. -/
theorem lowerSemicontinuous_star_mul_self (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    LowerSemicontinuous fun x : B ↦ τ (star x * x) := by
  simpa only [CFC.abs_nnrpow_two] using hlsc.comp_abs_nnrpow 2

namespace IsTrace

/-- A trace finite on $`B_+` is semifinite. -/
theorem isSemifinite_of_lt_top (hτ : IsTrace τ) (hfin : ∀ x : B, 0 ≤ x → τ x < ∞) :
    IsSemifinite τ :=
  fun x hx ↦ le_antisymm (le_iSup₂_of_le x ⟨hx, le_rfl, hfin x hx⟩ le_rfl)
    (iSup₂_le fun _ hy ↦ hτ.mono hy.1 hy.2.1)

/-- For a lower semicontinuous trace and an increasing net $`x_i \to x` of positive elements,
$`\tau(x) = \sup \tau(x_i)` (Dixmier 1963, Remarque 2, p. 225). -/
theorem iSup_eq_of_monotone (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {f : ι → B} (hf : Monotone f)
    (hf₀ : ∀ i, 0 ≤ f i) {x : B} (hx : Tendsto f atTop (𝓝 x)) : ⨆ i, τ (f i) = τ x := by
  have hx₀ : 0 ≤ x := ge_of_tendsto' hx hf₀
  refine le_antisymm (iSup_le fun i ↦ hτ.mono (hf₀ i) (hf.ge_of_tendsto hx i)) ?_
  refine le_of_forall_lt fun y hy ↦ ?_
  have hxw : Tendsto f atTop (𝓝[{x | 0 ≤ x}] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Eventually.of_forall hf₀⟩
  obtain ⟨i, hi⟩ := ((hxw.eventually (hlsc x hx₀ y hy)).exists)
  exact hi.trans_le (le_iSup (fun i ↦ τ (f i)) i)

/-- *Continuity along increasing nets.* For a lower semicontinuous trace and an increasing net
$`x_i \to x` of positive elements, $`\tau(x_i) \to \tau(x)` (Dixmier 1963, Remarque 2, p. 225). -/
theorem tendsto_comp_of_monotone (hτ : IsTrace τ) (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x})
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] {f : ι → B} (hf : Monotone f)
    (hf₀ : ∀ i, 0 ≤ f i) {x : B} (hx : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun i ↦ τ (f i)) atTop (𝓝 (τ x)) := by
  rw [← hτ.iSup_eq_of_monotone hlsc hf hf₀ hx]
  exact tendsto_atTop_iSup fun i j hij ↦ hτ.mono (hf₀ i) (hf hij)

end IsTrace

end TauCeti
