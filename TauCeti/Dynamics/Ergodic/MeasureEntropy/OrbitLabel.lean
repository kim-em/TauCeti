/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.OrbitWindow
public import TauCeti.InformationTheory.PartitionEntropy
import scripts.DocRoles

set_option doc.verso true

/-!
# Entropy of orbit labels under right translation of the window

For a monoid action, the orbit label of $`\xi` along $`F` at $`h \cdot x` is the orbit label along
the translated window $`F \cdot h` at $`x`, read at $`g \cdot h` for $`g \in F`
({name}`TauCeti.comp_orbitLabel_image_mulRight`). Since $`g \mapsto g \cdot h` maps $`F` onto
$`F \cdot h`, this relabeling is injective. So if $`h \cdot \cdot` preserves $`\mu`, the label
$`\xi` is measurable with values in a space with measurable singletons, and the maps
$`g \cdot \cdot`, $`g \in F`, are measurable, the two orbit labels have the same entropy
({forward}`TauCeti.countablePartitionEntropy_orbitLabel_image_mulRight`).
-/

public section

open Finset MeasureTheory

namespace TauCeti

variable {M X A : Type*} [Monoid M] [MulAction M X] [DecidableEq M]

/-- *Entropy invariance under right translation.* If $`h \cdot \cdot` preserves {lean}`μ`, the orbit
labels of a measurable label along a window {lean}`F` of measurable maps $`g \cdot \cdot` and along
$`F \cdot h` have the same entropy. -/
theorem countablePartitionEntropy_orbitLabel_image_mulRight [MeasurableSpace X]
    [MeasurableSpace A] [MeasurableSingletonClass A] {μ : Measure X} (F : Finset M) {h : M}
    (hh : MeasurePreserving (h • ·) μ μ) {ξ : X → A} (hξ : Measurable ξ)
    (hsmul : ∀ g ∈ F, Measurable (g • · : X → X)) :
    countablePartitionEntropy μ (orbitLabel (F.image (· * h)) ξ) =
      countablePartitionEntropy μ (orbitLabel F ξ) := by
  have hsurj : Function.Surjective fun g : F ↦
      (⟨(g : M) * h, mem_image_of_mem _ g.property⟩ : F.image (· * h)) := fun k ↦ by
    obtain ⟨g, hg, hgk⟩ := mem_image.1 k.property
    exact ⟨⟨g, hg⟩, Subtype.ext hgk⟩
  rw [← countablePartitionEntropy_comp_of_injective _ hsurj.injective_comp_right,
    ← countablePartitionEntropy_comp_of_measurePreserving hh (measurable_orbitLabel F hξ hsmul)]
  exact congrArg _ (comp_orbitLabel_image_mulRight F h ξ)

end TauCeti
