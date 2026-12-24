/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import TauCeti.Topology.Algebra.Group.Conjugacy
import scripts.DocRoles

set_option doc.verso true

/-!
# Partitions subordinate to a subgroup

Let a topological group $`G` act on a measurable space $`X` carrying a measure $`\mu`, and let $`V`
be a subgroup of $`G`, with the subspace topology. A measurable partition of $`X` is given by a
label $`a : X \to Y` into a standard Borel space $`Y`; the atom of $`x` is
{forward_lean}`a ⁻¹' {a x}`. The space $`Y` may be uncountable, so the partition may have
uncountably many atoms.

The partition is _subordinate to $`V`_ ({forward}`TauCeti.SubordinatePartition`) if for almost every
$`x` the atom of $`x` is contained in $`K \cdot x` for some compact $`K \subseteq V` and contains
$`U \cdot x` for some open identity neighbourhood $`U` of $`V` ({forward}`TauCeti.IsSubordinateAt`).
In particular almost every atom lies in a single $`V`-orbit. The compact set lives in $`V`; no
compact preimage in $`V` is asked for the atom, which matters when the orbit map has a noncompact
stabilizer.

## Main results

* {forward}`TauCeti.SubordinatePartition.ae_atom_subset_orbit`: almost every atom lies in one
  $`V`-orbit.
* {forward}`TauCeti.SubordinatePartition.relabel`: relabeling by a measurable equivalence of
  standard Borel spaces.
* {forward}`TauCeti.SubordinatePartition.ofAbsolutelyContinuous`: passage to an absolutely
  continuous measure.
* {forward}`TauCeti.SubordinatePartition.translate`: transport by an element $`g` of the normalizer
  of $`V`; the translated partition $`x \mapsto a (g^{-1} \cdot x)` is subordinate to $`V` for the
  pushforward of $`\mu` under $`g \cdot \cdot`.

## References

* G. A. Margulis and G. M. Tomanov, Invariant measures for actions of unipotent groups over local
  fields on homogeneous spaces, Invent. Math. 116 (1994), 347–392, §9.3, pp. 381–383,
  doi:10.1007/BF01231565.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace TauCeti

variable {G X Y Y' : Type*} [Group G] [TopologicalSpace G] [MulAction G X]

/-- The label {lean}`a` is _subordinate to the subgroup {lean}`V` at {lean}`x`_: the atom
{lean}`a ⁻¹' {a x}` of {lean}`x` is contained in $`K \cdot x` for some compact $`K \subseteq V` and
contains $`U \cdot x` for some open identity neighbourhood $`U` of {lean}`V`, {lean}`V` carrying the
subspace topology. -/
def IsSubordinateAt (V : Subgroup G) (a : X → Y) (x : X) : Prop :=
  (∃ K : Set V, IsCompact K ∧ a ⁻¹' {a x} ⊆ (fun v : V ↦ (v : G) • x) '' K) ∧
    ∃ U : Set V, IsOpen U ∧ (1 : V) ∈ U ∧ (fun v : V ↦ (v : G) • x) '' U ⊆ a ⁻¹' {a x}

theorem isSubordinateAt_iff {V : Subgroup G} {a : X → Y} {x : X} :
    IsSubordinateAt V a x ↔
      (∃ K : Set V, IsCompact K ∧ a ⁻¹' {a x} ⊆ (fun v : V ↦ (v : G) • x) '' K) ∧
        ∃ U : Set V, IsOpen U ∧ (1 : V) ∈ U ∧ (fun v : V ↦ (v : G) • x) '' U ⊆ a ⁻¹' {a x} :=
  Iff.rfl

/-- At a point where a label is subordinate to {lean}`V`, the atom lies in the {lean}`V`-orbit. -/
theorem IsSubordinateAt.atom_subset_orbit {V : Subgroup G} {a : X → Y} {x : X}
    (h : IsSubordinateAt V a x) : a ⁻¹' {a x} ⊆ MulAction.orbit V x := by
  obtain ⟨⟨K, -, hK⟩, -⟩ := h
  intro y hy
  obtain ⟨v, -, rfl⟩ := hK hy
  exact ⟨v, rfl⟩

/-- Subordination at {lean}`x` depends only on the atoms: it is unchanged by an injective
relabeling. -/
theorem IsSubordinateAt.comp_injective {V : Subgroup G} {a : X → Y} {x : X}
    (h : IsSubordinateAt V a x) {e : Y → Y'} (he : Function.Injective e) :
    IsSubordinateAt V (e ∘ a) x := by
  have hatom : (e ∘ a) ⁻¹' {(e ∘ a) x} = a ⁻¹' {a x} := by
    ext y
    simp [he.eq_iff]
  unfold IsSubordinateAt
  rw [hatom]
  exact h

variable [MeasurableSpace Y] [StandardBorelSpace Y] {mX : MeasurableSpace X}

variable (G) in
/-- A measurable partition of {lean}`X`, given by a label into a standard Borel space {lean}`Y`,
*subordinate to the subgroup {lean}`V`* for the measure {lean}`μ`: for {lean}`μ`-almost every $`x`,
the atom of $`x` is contained in $`K \cdot x` for a compact $`K \subseteq V` and contains
$`U \cdot x` for an open identity neighbourhood $`U` of {lean}`V`. -/
@[ext]
structure SubordinatePartition (μ : Measure X) (V : Subgroup G) (Y : Type*) [MeasurableSpace Y]
    [StandardBorelSpace Y] where
  /-- The label of the partition; its atoms are the fibres. -/
  label : X → Y
  measurable_label : Measurable label
  ae_isSubordinateAt : ∀ᵐ x ∂μ, IsSubordinateAt V label x

namespace SubordinatePartition

variable {μ ν : Measure X} {V : Subgroup G}

/-- Almost every atom of a subordinate partition lies in a single {lean}`V`-orbit. -/
theorem ae_atom_subset_orbit (η : SubordinatePartition G μ V Y) :
    ∀ᵐ x ∂μ, η.label ⁻¹' {η.label x} ⊆ MulAction.orbit V x :=
  η.ae_isSubordinateAt.mono fun _ hx ↦ hx.atom_subset_orbit

/-- Relabeling a subordinate partition by a measurable equivalence of standard Borel spaces gives a
subordinate partition with the same atoms. -/
def relabel (η : SubordinatePartition G μ V Y) [MeasurableSpace Y'] [StandardBorelSpace Y']
    (e : Y ≃ᵐ Y') : SubordinatePartition G μ V Y' where
  label := e ∘ η.label
  measurable_label := e.measurable.comp η.measurable_label
  ae_isSubordinateAt := η.ae_isSubordinateAt.mono fun _ hx ↦ hx.comp_injective e.injective

@[simp]
theorem relabel_label (η : SubordinatePartition G μ V Y) [MeasurableSpace Y']
    [StandardBorelSpace Y'] (e : Y ≃ᵐ Y') (x : X) : (η.relabel e).label x = e (η.label x) :=
  (rfl)

/-- A partition subordinate to {lean}`V` for {lean}`μ` is subordinate to {lean}`V` for every measure
absolutely continuous with respect to {lean}`μ`. -/
def ofAbsolutelyContinuous (η : SubordinatePartition G μ V Y) (h : ν ≪ μ) :
    SubordinatePartition G ν V Y where
  label := η.label
  measurable_label := η.measurable_label
  ae_isSubordinateAt := h.ae_le η.ae_isSubordinateAt

@[simp]
theorem ofAbsolutelyContinuous_label (η : SubordinatePartition G μ V Y) (h : ν ≪ μ) :
    (η.ofAbsolutelyContinuous h).label = η.label :=
  (rfl)

omit [MeasurableSpace Y] [StandardBorelSpace Y] in
/-- The translate of a label subordinate to {lean}`V` at $`g^{-1} \cdot x` by an element {lean}`g`
of the normalizer of {lean}`V` is subordinate to {lean}`V` at {lean}`x`. -/
theorem _root_.TauCeti.IsSubordinateAt.translate [SeparatelyContinuousMul G] {a : X → Y} {g : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) {x : X} (h : IsSubordinateAt V a (g⁻¹ • x)) :
    IsSubordinateAt V (fun y ↦ a (g⁻¹ • y)) x := by
  set c := V.normalizerConj ⟨g, hg⟩
  have himage (S : Set V) : (fun v : V ↦ (v : G) • x) '' (c '' S) =
      (g • ·) '' ((fun v : V ↦ (v : G) • g⁻¹ • x) '' S) := by
    rw [image_image, image_image]
    refine image_congr fun v _ ↦ ?_
    simp [c, mul_smul]
  obtain ⟨⟨K, hK, hKa⟩, U, hU, hU1, hUa⟩ := h
  refine ⟨⟨c '' K, hK.image (map_continuous c), fun y hy ↦ ?_⟩,
    c '' U, c.toHomeomorph.isOpenMap U hU, ⟨1, hU1, by ext; simp [c]⟩, ?_⟩
  · rw [himage]
    exact ⟨g⁻¹ • y, hKa hy, by simp⟩
  · rw [himage]
    rintro _ ⟨z, hz, rfl⟩
    simpa using hUa hz

variable [MeasurableConstSMul G X]

/-- *Transport by the normalizer.* For {lean}`g` in the normalizer of {lean}`V`, the translate
{lean}`fun x => η.label (g⁻¹ • x)` of a partition subordinate to {lean}`V` for {lean}`μ` is
subordinate to {lean}`V` for the pushforward of {lean}`μ` under $`g \cdot \cdot`. -/
def translate [SeparatelyContinuousMul G] (η : SubordinatePartition G μ V Y) {g : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) : SubordinatePartition G (μ.map (g • ·)) V Y where
  label x := η.label (g⁻¹ • x)
  measurable_label := η.measurable_label.comp (measurable_const_smul g⁻¹)
  ae_isSubordinateAt := by
    rw [(measurableEmbedding_const_smul g).ae_map_iff]
    exact η.ae_isSubordinateAt.mono fun x hx ↦ IsSubordinateAt.translate hg (by simpa using hx)

@[simp]
theorem translate_label [SeparatelyContinuousMul G] (η : SubordinatePartition G μ V Y) {g : G}
    (hg : g ∈ Subgroup.normalizer (V : Set G)) (x : X) :
    (η.translate hg).label x = η.label (g⁻¹ • x) :=
  (rfl)

end SubordinatePartition

end TauCeti
