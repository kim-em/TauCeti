/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Ambient isotopy preserves the complement of the range

The point of ambient isotopy, as opposed to the naive isotopy of
{module}`TauCeti.Topology.Homotopy.Isotopy.Basic`, is that it moves the _whole_ ambient space, not
just an embedded image. Consequently an ambient isotopy carrying a map $`f` to a map $`g` induces a
homeomorphism of their complements
$`(\operatorname{range} f)^c \simeq_t (\operatorname{range} g)^c`. This is why knot invariants are
built on ambient isotopy: the complement of a knot is the basic invariant, and it is a homeomorphism
invariant of the ambient-isotopy class precisely because of the theorem in this file. The module
docstring of {module}`TauCeti.Topology.Homotopy.Isotopy.Basic` states this fact in prose ("an
ambient isotopy induces a homeomorphism of complements"); here it is proved.

Everything is stated for arbitrary continuous maps $`f : C(X, Y)`, since the range and its
complement make sense without an embedding hypothesis; the embedded case covers knots. Both
witnessing homeomorphisms are restrictions of the ambient isotopy's final homeomorphism
{name}`TauCeti.AmbientIsotopy.finalHomeomorph` of $`\Phi`: their underlying-value maps are
{name}`TauCeti.AmbientIsotopy.finalHomeomorph` of $`\Phi` itself and their inverses are the inverse
({name}`Homeomorph.symm`) of {name}`TauCeti.AmbientIsotopy.finalHomeomorph` of $`\Phi`, as
recorded by the lemmas below:
{forward}`TauCeti.AmbientIsotopy.coe_rangeHomeomorph_apply`,
{forward}`TauCeti.AmbientIsotopy.coe_rangeHomeomorph_symm_apply`,
{forward}`TauCeti.AmbientIsotopy.coe_complementHomeomorph_apply` and
{forward}`TauCeti.AmbientIsotopy.coe_complementHomeomorph_symm_apply`.

## Main definitions

* {forward}`TauCeti.AmbientIsotopy.rangeHomeomorph`: the homeomorphism
  $`\operatorname{range}(f) \simeq_t \operatorname{range}(\operatorname{final}(\Phi) \circ f)`
  induced on ranges by an ambient isotopy $`\Phi`.
* {forward}`TauCeti.AmbientIsotopy.complementHomeomorph`: the homeomorphism
  $`(\operatorname{range} f)^c \simeq_t (\operatorname{range}(\operatorname{final}(\Phi) \circ f))^c`
  induced on complements.

## Main results

* {forward}`TauCeti.AmbientIsotopy.range_final_comp`: the final homeomorphism carries
  $`\operatorname{range}(f)` onto the range of the moved map $`\operatorname{final}(\Phi) \circ f`.
* {forward}`TauCeti.AmbientIsotopic.nonempty_rangeHomeomorph` /
  {forward}`TauCeti.AmbientIsotopic.nonempty_complementHomeomorph`: ambient isotopic maps have
  homeomorphic ranges and homeomorphic complements. The complement statement is the knot-invariance
  fact.
-/

public section

namespace TauCeti

open unitInterval ContinuousMap Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace AmbientIsotopy

variable (Φ : AmbientIsotopy Y) (f : C(X, Y))

/-- The final homeomorphism of an ambient isotopy carries $`\operatorname{range}(f)` onto the range
of the moved map {lean}`Φ.final.comp f`: the image {lean}`Φ.finalHomeomorph '' Set.range f` is
{lean}`Set.range (Φ.final.comp f)`. -/
theorem range_final_comp :
    Set.range (Φ.final.comp f) = Φ.finalHomeomorph '' Set.range f := by
  rw [ContinuousMap.coe_comp, Set.range_comp]
  exact Set.image_congr' rfl fun y => (Φ.finalHomeomorph_apply y).symm

/-- A point lies in $`\operatorname{range}(f)` exactly when its image under the final homeomorphism
lies in the range of the moved map. This is the compatibility that lets the final homeomorphism
restrict to the ranges (and, negated, to the complements). -/
theorem mem_range_iff (y : Y) :
    y ∈ Set.range f ↔ Φ.finalHomeomorph y ∈ Set.range (Φ.final.comp f) := by
  rw [range_final_comp, Φ.finalHomeomorph.injective.mem_set_image]

/-- A point misses $`\operatorname{range}(f)` exactly when its image under the final homeomorphism
misses the range of the moved map. This is the compatibility that lets the final homeomorphism
restrict to the complements. -/
theorem notMem_range_iff (y : Y) :
    y ∉ Set.range f ↔ Φ.finalHomeomorph y ∉ Set.range (Φ.final.comp f) :=
  (Φ.mem_range_iff f y).not

/-- The homeomorphism of ranges induced by an ambient isotopy: {lean}`Φ.finalHomeomorph` restricts
to a homeomorphism from $`\operatorname{range}(f)` onto the range of the moved map
{lean}`Φ.final.comp f`. -/
noncomputable def rangeHomeomorph : Set.range f ≃ₜ Set.range (Φ.final.comp f) :=
  Φ.finalHomeomorph.subtype (Φ.mem_range_iff f)

theorem coe_rangeHomeomorph_apply (y : Set.range f) :
    (Φ.rangeHomeomorph f y : Y) = Φ.finalHomeomorph y := by
  rw [rangeHomeomorph, Homeomorph.subtype_apply_coe]

theorem coe_rangeHomeomorph_symm_apply (y : Set.range (Φ.final.comp f)) :
    ((Φ.rangeHomeomorph f).symm y : Y) = Φ.finalHomeomorph.symm y := by
  rw [rangeHomeomorph, Homeomorph.subtype_symm_apply_coe]

/-- The homeomorphism of complements induced by an ambient isotopy: {lean}`Φ.finalHomeomorph`
restricts to a homeomorphism from {lean}`(Set.range f)ᶜ` onto {lean}`(Set.range (Φ.final.comp f))ᶜ`.
This is the point-set core of knot-complement invariance under ambient isotopy. -/
noncomputable def complementHomeomorph :
    ↥(Set.range f)ᶜ ≃ₜ ↥(Set.range (Φ.final.comp f))ᶜ :=
  Φ.finalHomeomorph.subtype (Φ.notMem_range_iff f)

theorem coe_complementHomeomorph_apply (y : ↥(Set.range f)ᶜ) :
    (Φ.complementHomeomorph f y : Y) = Φ.finalHomeomorph y := by
  rw [complementHomeomorph, Homeomorph.subtype_apply_coe]

theorem coe_complementHomeomorph_symm_apply (y : ↥(Set.range (Φ.final.comp f))ᶜ) :
    ((Φ.complementHomeomorph f).symm y : Y) = Φ.finalHomeomorph.symm y := by
  rw [complementHomeomorph, Homeomorph.subtype_symm_apply_coe]

end AmbientIsotopy

namespace AmbientIsotopic

variable {f g : C(X, Y)}

/-- *Ambient isotopy preserves ranges up to homeomorphism.* If {lean}`f` and {lean}`g` are ambient
isotopic, their ranges (the embedded images, for embeddings) are homeomorphic. -/
theorem nonempty_rangeHomeomorph (hfg : AmbientIsotopic f g) :
    Nonempty (Set.range f ≃ₜ Set.range g) := by
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.mp hfg
  subst g
  exact ⟨Φ.rangeHomeomorph f⟩

/-- *Ambient isotopy preserves complements up to homeomorphism.* If {lean}`f` and {lean}`g` are
ambient isotopic, the complements {lean}`(Set.range f)ᶜ` and {lean}`(Set.range g)ᶜ` are
homeomorphic. For knots (embeddings $`S^1 \hookrightarrow M`) this is the invariance of the knot
complement, the reason knot invariants are built on ambient isotopy rather than on the naive isotopy
relation. -/
theorem nonempty_complementHomeomorph (hfg : AmbientIsotopic f g) :
    Nonempty (↥(Set.range f)ᶜ ≃ₜ ↥(Set.range g)ᶜ) := by
  obtain ⟨Φ, hΦ⟩ := ambientIsotopic_def.mp hfg
  subst g
  exact ⟨Φ.complementHomeomorph f⟩

end AmbientIsotopic

end TauCeti
