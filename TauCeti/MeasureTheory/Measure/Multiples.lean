/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Nat.Hom
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Map

set_option doc.verso true

/-!
# Pushing measures on $`\mathbb{N}` forward along multiples

For an element $`a` of an additive monoid $`\alpha`, $`\operatorname{multiplesHom}(\alpha, a)` sends
$`n` to $`n \cdot a`. Pushing a measure $`\nu` on $`\mathbb{N}` forward along it gives a measurable
singleton $`\{n \cdot a\}` the mass $`\nu(\{n\})` whenever $`n` is the only index of that multiple,
as for a nonzero step in $`\mathbb{Z}` or $`\mathbb{R}\ge0`. This transports masses of measures on
$`\mathbb{N}`, such as integer renewal measures, to the multiples of $`a`.
-/

public section

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] [AddMonoid α] {a : α}

/-- Pushing a measure {lean}`ν` on $`\mathbb{N}` forward along the multiples of {lean}`a` gives a
measurable singleton $`\{n \cdot a\}` the mass {lean}`ν {n}` when {lean}`n` is the only index of
that multiple. -/
theorem map_multiplesHom_apply_singleton_nsmul (ν : Measure ℕ) {n : ℕ}
    (hs : MeasurableSet ({n • a} : Set α)) (hn : ∀ m : ℕ, m • a = n • a → m = n) :
    ν.map (multiplesHom α a) {n • a} = ν {n} := by
  have hpre : multiplesHom α a ⁻¹' {n • a} = {n} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨by simp, ?_⟩
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, multiplesHom_apply] using hn
  rw [map_apply (measurable_of_countable _) hs, hpre]

end MeasureTheory.Measure
