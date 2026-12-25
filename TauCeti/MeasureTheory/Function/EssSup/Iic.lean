/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Topology.Order.LeftRightNhds
import scripts.DocRoles

set_option doc.verso true

/-!
# A function is bounded by its essential suprema on left half-lines

For every measure $`\mu` on $`\mathbb{R}` and any $`u : \mathbb{R} \to \mathbb{R}\ge0\infty`, almost
every $`t` satisfies
{forward_lean}`u t ≤ MeasureTheory.eLpNormEssSup ((Set.Iic t).indicator (u : ℝ → ENNReal)) μ`: the
value at $`t` is at most the essential supremum of $`u` on the half-line ending at $`t`. Since
$`\operatorname{eLpNorm}(f, \infty, \mu)` is at least $`\operatorname{eLpNormEssSup}(f, \mu)` (it is
equal for almost everywhere strongly measurable $`f` and $`\infty` otherwise), the same bound holds
with {forward_lean}`MeasureTheory.eLpNorm ((Set.Iic t).indicator (u : ℝ → ENNReal)) ⊤ μ`.

More generally, the half-lines may be pulled back along any function $`\varphi` on a measure space
$`(\alpha, \nu)` with values in a linear order with a second-countable order topology: for each
fixed $`\varphi` and $`f : \alpha \to \mathbb{R}\ge0\infty`, almost every $`y` satisfies
$`f(y) \le \operatorname{essSup}(f, \operatorname{restrict}(\nu, \varphi^{-1}(\operatorname{Iic}(\varphi(y)))))`,
with no measurability assumption on $`f` or $`\varphi`. For $`\varphi = -\|\cdot\|` on a normed
space this bounds a function almost everywhere by its essential supremum outside the ball through
the point, which is how radially decreasing majorants of kernels are built.

## Main results

* {forward}`TauCeti.measure_eq_zero_of_forall_inter_preimage_Iic`: a set $`S` whose truncations
  $`S \cap \varphi^{-1}((-\infty, \varphi(t)])`, $`t \in S`, are all null is null.
* {forward}`TauCeti.ae_le_essSup_restrict_preimage_Iic`:
  $`f(y) \le \operatorname{essSup}(f, \operatorname{restrict}(\nu, \varphi^{-1}(\operatorname{Iic}(\varphi(y)))))`
  for $`\nu`-almost every $`y`.
* {forward}`TauCeti.ae_le_eLpNormEssSup_indicator_Iic`:
  {forward_lean}`u t ≤ MeasureTheory.eLpNormEssSup ((Set.Iic t).indicator (u : ℝ → ENNReal)) μ` for
  $`\mu`-almost every $`t`.
* {forward}`TauCeti.ae_le_eLpNorm_top_indicator_Iic`:
  {forward_lean}`u t ≤ MeasureTheory.eLpNorm ((Set.Iic t).indicator (u : ℝ → ENNReal)) ⊤ μ` for
  $`\mu`-almost every $`t`.

## Proof

Write
$`g(t) = \operatorname{eLpNormEssSup}(\operatorname{indicator}(\operatorname{Iic}(t), u), \mu)`. The
exceptional set is the union over rationals $`r` of $`S_r = \{t \mid g(t) < r < u(t)\}`. For
$`t \in S_r`, every $`s \in S_r` with $`s \le t` has $`u(s) > r > g(t)`, so $`S_r \cap (-\infty, t]`
is null. A set $`S` all of whose truncations $`S \cap \varphi^{-1}((-\infty, \varphi(t)])`,
$`t \in S`, are null is null: Mathlib supplies a countable subset of $`\varphi '' S` with a point at
least as large as each value in $`\varphi '' S`. Choosing preimages in $`S` gives a countable cover
by null truncations. The indicator statement follows by taking $`\varphi = id`.
-/

public section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

variable {μ : Measure ℝ}

section Preimage

variable {α β : Type*} [MeasurableSpace α] {ν : Measure α} [LinearOrder β]
  [TopologicalSpace β] [OrderTopology β] [SecondCountableTopology β]

/-- Let {lean}`φ` take values in a linear order with a second-countable order topology. A set
{lean}`S` whose truncations $`S \cap \varphi^{-1}((-\infty, \varphi(t)])`, $`t \in S`, are all null
is null. -/
theorem measure_eq_zero_of_forall_inter_preimage_Iic (φ : α → β) {S : Set α}
    (h : ∀ t ∈ S, ν (S ∩ φ ⁻¹' Iic (φ t)) = 0) : ν S = 0 := by
  obtain ⟨d, hds, hdc, hd⟩ := exists_countable_subset_mem_closure_inter_Ici (φ '' S)
  have hpre : ∀ u : d, ∃ t ∈ S, φ t = (u : β) := fun u ↦ hds u.property
  choose t ht hφ using hpre
  have : Countable d := hdc.to_subtype
  refine measure_mono_null (t := ⋃ u : d, S ∩ φ ⁻¹' Iic (φ (t u))) ?_
    (measure_iUnion_null fun u ↦ h _ (ht u))
  intro s hs
  obtain ⟨u, hud, hsu⟩ := closure_nonempty_iff.mp ⟨φ s, hd _ (mem_image_of_mem φ hs)⟩
  exact mem_iUnion.2 ⟨⟨u, hud⟩, hs, by simpa only [mem_preimage, mem_Iic, mem_Ici, hφ] using hsu⟩

/-- Let {lean}`φ` take values in a linear order with a second-countable order topology. Every
$`f : \alpha \to \mathbb{R}\ge0\infty` is almost everywhere at most its essential supremum on the
sublevel set of {lean}`φ` through the point:
$`f(y) \le \operatorname{essSup}(f, \operatorname{restrict}(\nu, \varphi^{-1}(\operatorname{Iic}(\varphi(y)))))`
for {lean}`ν`-almost every $`y`. -/
theorem ae_le_essSup_restrict_preimage_Iic (φ : α → β) (f : α → ℝ≥0∞) :
    ∀ᵐ y ∂ν, f y ≤ essSup f (ν.restrict (φ ⁻¹' Iic (φ y))) := by
  set g : α → ℝ≥0∞ := fun y ↦ essSup f (ν.restrict (φ ⁻¹' Iic (φ y)))
  set S : ℚ → Set α := fun r ↦ {y | g y < ENNReal.ofReal r ∧ ENNReal.ofReal r < f y}
  -- For `y ∈ S r`, `f ≤ g y` almost everywhere on the sublevel set through `y`, so the
  -- truncation of `S r` at `y` is null.
  have hS : ∀ r y, y ∈ S r → ν (S r ∩ φ ⁻¹' Iic (φ y)) = 0 := fun r y hy ↦
    measure_mono_null (t := {z | g y < f z} ∩ φ ⁻¹' Iic (φ y))
      (fun z hz ↦ ⟨hy.1.trans hz.1.2, hz.2⟩)
      (Measure.measure_inter_eq_zero_of_restrict
        (meas_essSup_lt (f := f) (μ := ν.restrict (φ ⁻¹' Iic (φ y)))))
  have hnull : ν (⋃ r, S r) = 0 :=
    measure_iUnion_null fun r ↦ measure_eq_zero_of_forall_inter_preimage_Iic φ (hS r)
  refine measure_mono_null (fun y hy ↦ ?_) hnull
  obtain ⟨r, -, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (not_le.1 hy)
  exact mem_iUnion.2 ⟨r, hr1, hr2⟩

end Preimage

/-- For every measure {lean}`μ` on $`\mathbb{R}`, almost every $`t` satisfies
{forward_lean}`u t ≤ MeasureTheory.eLpNormEssSup ((Set.Iic t).indicator (u : ℝ → ENNReal)) μ`. -/
theorem ae_le_eLpNormEssSup_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNormEssSup ((Iic t).indicator u) μ := by
  filter_upwards [ae_le_essSup_restrict_preimage_Iic (ν := μ) id u] with t ht
  simpa only [eLpNormEssSup_eq_essSup_eNorm, eNorm_eq_self,
    ENNReal.essSup_indicator_eq_essSup_restrict measurableSet_Iic.nullMeasurableSet,
    preimage_id, id_eq] using ht

/-- For every measure {lean}`μ` on $`\mathbb{R}`, almost every $`t` satisfies
{forward_lean}`u t ≤ MeasureTheory.eLpNorm ((Set.Iic t).indicator (u : ℝ → ENNReal)) ⊤ μ`. -/
theorem ae_le_eLpNorm_top_indicator_Iic (u : ℝ → ℝ≥0∞) :
    ∀ᵐ t ∂μ, u t ≤ eLpNorm ((Iic t).indicator u) ∞ μ :=
  (ae_le_eLpNormEssSup_indicator_Iic u).mono fun _ ht ↦ ht.trans eLpNormEssSup_le_eLpNorm_top

end TauCeti
