/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Haar.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushing a restricted invariant measure forward along a homomorphism

Let $`\mu` be a measure on a group $`Z`, $`\pi : Z \to G` a measurable multiplicative map to a type
with a multiplication and $`O \subseteq Z`. If $`\mu` is left invariant and every $`h : G` has a
preimage $`g` under $`\pi` whose left translation preserves $`O`, then the pushforward
$`\nu = \pi_*(\mu|_O)` is left invariant; similarly on the right. Now let $`G` be a group and
$`\pi : Z \to G`, a monoid homomorphism, a measurable homomorphism. Suppose $`\mu` is invariant
under left and right translations and every $`h : G` has a preimage whose left and right
translations preserve $`O` ({forward}`MonoidHom.HasStableLifts` π O); for instance $`O` is a
subgroup with $`\pi '' O = G`, the lifts being taken in $`O`
({forward}`MonoidHom.HasStableLifts.of_subgroup`). If moreover $`\nu` is s-finite, as it is when
$`\mu|_O` is, then for every s-finite left invariant measure $`\eta` on $`G` and every measurable
$`K \subseteq G`, $`\eta(K) \cdot \nu = \mu(\pi^{-1}(K) \cap O) \cdot \eta`, and also
$`\eta(K) \cdot \nu = \mu(\pi^{-1}(K) \cap O) \cdot \eta^{-1}`; when $`0 < \eta K < \infty`, this
determines $`\nu` from the single value $`\mu(\pi^{-1}(K) \cap O)`. No regularity or uniqueness of
Haar measures is used: these are the comparisons
{name}`MeasureTheory.Measure.measure_smul_eq_smul_inv` and
{name}`MeasureTheory.Measure.measure_smul_eq_smul` of a left and right invariant measure with
$`\eta`, which rest on the computation {name}`MeasureTheory.measure_mul_lintegral_eq` of Halmos,
applied to $`\nu`.

The model case is a ring homomorphism $`\pi : \mathbb{A}_f \to F` from the finite adeles to a finite
product of local fields reading the components at a set of places, with $`O` the vectors integral at
the other places: it carries the Haar measure of the finite adelic vectors, restricted to $`O`, to a
Haar measure on the vectors over the product of local fields.

## Main definitions

* {forward}`MonoidHom.HasStableLifts` π O: every element of $`G` has a preimage under $`\pi` whose
  left and right translations preserve $`O`.

## Main results

* {forward}`MonoidHom.HasStableLifts.of_subgroup`: if $`\pi` maps a subgroup $`H` onto $`G`, then
  $`\pi` has lifts stabilising $`H`.
* {forward}`MeasureTheory.Measure.isMulLeftInvariant_map_restrict`,
  {forward}`MeasureTheory.Measure.isMulRightInvariant_map_restrict`: $`\pi_*(\mu|_O)` is left
  (right) invariant.
* {forward}`MeasureTheory.Measure.measure_smul_map_restrict_eq_smul_inv`:
  $`\eta(K) \cdot \pi_*(\mu|_O) = \mu(\pi^{-1}(K) \cap O) \cdot \eta^{-1}`.
* {forward}`MeasureTheory.Measure.measure_smul_map_restrict_eq_smul`:
  $`\eta(K) \cdot \pi_*(\mu|_O) = \mu(\pi^{-1}(K) \cap O) \cdot \eta`.

## Attribution

{forward}`MonoidHom.HasStableLifts` and the translation and comparison results are adapted from the
source's [`New.HasStableLifts`][HaarModulus-99],
[`New.map_restrict_apply_preimage_mul_mul`][HaarModulus-109],
[`New.isMulLeftInvariant_map_restrict`][HaarModulus-126] and
[`New.measure_smul_map_restrict_eq_smul_inv`][HaarModulus-140] in
[src/Lib/General/Measure/HaarModulus.lean][HaarModulus] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The lemmas about {forward}`MonoidHom.HasStableLifts`, the
right invariance and the comparison with $`\eta` itself are new here.

[HaarModulus]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean
[HaarModulus-99]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean#L99
[HaarModulus-109]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean#L109
[HaarModulus-126]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean#L126
[HaarModulus-140]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/General/Measure/HaarModulus.lean#L140
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
-/

public section

open MeasureTheory Measure Set

open scoped Pointwise

variable {Z G : Type*}

namespace MonoidHom

variable [MulOne Z] [MulOne G]

/-- Every $`h : G` has a preimage $`g` under {lean}`π` whose left and right translations preserve
the set {lean}`O`: $`g \cdot x \in O \leftrightarrow x \in O` and
$`x \cdot g \in O \leftrightarrow x \in O`. -/
@[to_additive AddMonoidHom.HasAddStableLifts /-- Every $`h : G` has a preimage $`g` under {lean}`π`
whose left and right translations preserve the set {lean}`O`: $`g + x \in O \leftrightarrow x \in O`
and $`x + g \in O \leftrightarrow x \in O`. -/]
def HasStableLifts (π : Z →* G) (O : Set Z) : Prop :=
  ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O

/-- The defining property of {name}`MonoidHom.HasStableLifts`. -/
@[to_additive AddMonoidHom.hasAddStableLifts_iff
/-- The defining property of `AddMonoidHom.HasAddStableLifts`. -/]
theorem hasStableLifts_iff {π : Z →* G} {O : Set Z} : π.HasStableLifts O ↔
    ∀ h : G, ∃ g : Z, π g = h ∧ (∀ x : Z, g * x ∈ O ↔ x ∈ O) ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O :=
  Iff.rfl

namespace HasStableLifts

variable {π : Z →* G} {O : Set Z}

/-- If {lean}`π` has lifts stabilising {lean}`O`, every $`h : G` has a preimage under {lean}`π`
whose left translation preserves {lean}`O`. -/
@[to_additive /-- If {lean}`π` has lifts stabilising {lean}`O`, every $`h : G` has a preimage under
{lean}`π` whose left translation preserves {lean}`O`. -/]
theorem exists_left (hπ : π.HasStableLifts O) (h : G) :
    ∃ g : Z, π g = h ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O :=
  (hπ h).imp fun _ hg ↦ ⟨hg.1, hg.2.1⟩

/-- If {lean}`π` has lifts stabilising {lean}`O`, every $`h : G` has a preimage under {lean}`π`
whose right translation preserves {lean}`O`. -/
@[to_additive /-- If {lean}`π` has lifts stabilising {lean}`O`, every $`h : G` has a preimage under
{lean}`π` whose right translation preserves {lean}`O`. -/]
theorem exists_right (hπ : π.HasStableLifts O) (h : G) :
    ∃ g : Z, π g = h ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O :=
  (hπ h).imp fun _ hg ↦ ⟨hg.1, hg.2.2⟩

end HasStableLifts

end MonoidHom

variable [Group Z]

/-- If every $`h : G` has a preimage under {lean}`π` in the subgroup {lean}`H`, then {lean}`π` has
lifts stabilising {lean}`H`: translation by an element of {lean}`H` preserves {lean}`H`. -/
@[to_additive /-- If every $`h : G` has a preimage under {lean}`π` in the additive subgroup
{lean}`H`, then {lean}`π` has lifts stabilising {lean}`H`: translation by an element of {lean}`H`
preserves {lean}`H`. -/]
theorem MonoidHom.HasStableLifts.of_subgroup [MulOne G] {π : Z →* G} (H : Subgroup Z)
    (hH : ∀ h : G, ∃ g ∈ H, π g = h) : π.HasStableLifts H :=
  fun h ↦ (hH h).imp fun _ hg ↦
    ⟨hg.2, fun _ ↦ H.mul_mem_cancel_left hg.1, fun _ ↦ H.mul_mem_cancel_right hg.1⟩

namespace MeasureTheory.Measure

section Translation

variable [Mul G] [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure Z) {F : Type*} [FunLike F Z G] [MulHomClass F Z G] {π : F} {O : Set Z}

/-- Let {lean}`μ` be a left invariant measure on {lean}`Z`, $`\pi : Z \to G` measurable and
multiplicative and $`a : G` with a preimage whose left translation preserves {lean}`O`. Then the
pushforward of {lean}`μ.restrict O` assigns to the preimage of a measurable set {lean}`S` under left
translation by {lean}`a` the measure {lean}`μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let {lean}`μ` be a left invariant measure on {lean}`Z`, $`\pi : Z \to G`
measurable and additive and $`a : G` with a preimage whose left translation preserves {lean}`O`.
Then the pushforward of {lean}`μ.restrict O` assigns to the preimage of a measurable set {lean}`S`
under left translation by {lean}`a` the measure {lean}`μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_left [μ.IsMulLeftInvariant] (hπ : Measurable π) {a : G}
    (h_lift : ∃ g : Z, π g = a ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ a * x) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `a`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg⟩ := h_lift
  have h_set : π ⁻¹' ((fun x : G ↦ π g * x) ⁻¹' S) ∩ O =
      (fun z : Z ↦ g * z) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_const_mul _ hS), restrict_apply (hπ (measurable_const_mul _ hS)),
    h_set, measure_preimage_mul]

/-- Let {lean}`μ` be a right invariant measure on {lean}`Z`, $`\pi : Z \to G` measurable and
multiplicative and $`b : G` with a preimage whose right translation preserves {lean}`O`. Then the
pushforward of {lean}`μ.restrict O` assigns to the preimage of a measurable set {lean}`S` under
right translation by {lean}`b` the measure {lean}`μ (π ⁻¹' S ∩ O)`. -/
@[to_additive /-- Let {lean}`μ` be a right invariant measure on {lean}`Z`, $`\pi : Z \to G`
measurable and additive and $`b : G` with a preimage whose right translation preserves {lean}`O`.
Then the pushforward of {lean}`μ.restrict O` assigns to the preimage of a measurable set {lean}`S`
under right translation by {lean}`b` the measure {lean}`μ (π ⁻¹' S ∩ O)`. -/]
theorem map_restrict_preimage_mul_right [μ.IsMulRightInvariant] (hπ : Measurable π) {b : G}
    (h_lift : ∃ g : Z, π g = b ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O) {S : Set G}
    (hS : MeasurableSet S) :
    (μ.restrict O).map π ((fun x : G ↦ x * b) ⁻¹' S) = μ (π ⁻¹' S ∩ O) := by
  -- Translate by a lift `g` of `b`, which preserves `O` and `μ`.
  obtain ⟨g, rfl, hg⟩ := h_lift
  have h_set : π ⁻¹' ((fun x : G ↦ x * π g) ⁻¹' S) ∩ O =
      (fun z : Z ↦ z * g) ⁻¹' (π ⁻¹' S ∩ O) := by
    ext z
    simp [hg]
  rw [map_apply hπ (measurable_mul_const _ hS), restrict_apply (hπ (measurable_mul_const _ hS)),
    h_set, measure_preimage_mul_right]

/-- Let {lean}`μ` be a left invariant measure on {lean}`Z` and $`\pi : Z \to G` measurable and
multiplicative, such that every $`a : G` has a preimage whose left translation preserves {lean}`O`.
Then the pushforward of {lean}`μ.restrict O` is left invariant. -/
@[to_additive /-- Let {lean}`μ` be a left invariant measure on {lean}`Z` and $`\pi : Z \to G`
measurable and additive, such that every $`a : G` has a preimage whose left translation preserves
{lean}`O`. Then the pushforward of {lean}`μ.restrict O` is left invariant. -/]
theorem isMulLeftInvariant_map_restrict [μ.IsMulLeftInvariant] (hπ : Measurable π)
    (h_lift : ∀ a : G, ∃ g : Z, π g = a ∧ ∀ x : Z, g * x ∈ O ↔ x ∈ O) :
    ((μ.restrict O).map π).IsMulLeftInvariant := by
  refine (forall_measure_preimage_mul_iff _).1 fun a S hS ↦ ?_
  rw [map_restrict_preimage_mul_left μ hπ (h_lift a) hS, map_apply hπ hS, restrict_apply (hπ hS)]

/-- Let {lean}`μ` be a right invariant measure on {lean}`Z` and $`\pi : Z \to G` measurable and
multiplicative, such that every $`b : G` has a preimage whose right translation preserves {lean}`O`.
Then the pushforward of {lean}`μ.restrict O` is right invariant. -/
@[to_additive /-- Let {lean}`μ` be a right invariant measure on {lean}`Z` and $`\pi : Z \to G`
measurable and additive, such that every $`b : G` has a preimage whose right translation preserves
{lean}`O`. Then the pushforward of {lean}`μ.restrict O` is right invariant. -/]
theorem isMulRightInvariant_map_restrict [μ.IsMulRightInvariant] (hπ : Measurable π)
    (h_lift : ∀ b : G, ∃ g : Z, π g = b ∧ ∀ x : Z, x * g ∈ O ↔ x ∈ O) :
    ((μ.restrict O).map π).IsMulRightInvariant := by
  refine (forall_measure_preimage_mul_right_iff _).1 fun b S hS ↦ ?_
  rw [map_restrict_preimage_mul_right μ hπ (h_lift b) hS, map_apply hπ hS, restrict_apply (hπ hS)]

end Translation

section Comparison

variable [Group G] [MeasurableSpace Z] [MeasurableMul Z] [MeasurableSpace G] [MeasurableMul₂ G]
  [MeasurableInv G] (μ : Measure Z) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
  {O : Set Z} (η : Measure G) [SFinite η] [η.IsMulLeftInvariant] {π : Z →* G}
  [SFinite ((μ.restrict O).map π)]

/-- Let {lean}`μ` be a bi-invariant measure on {lean}`Z`, {lean}`η` an s-finite left invariant
measure on {lean}`G`, {lean}`π : Z →* G` measurable with {lean}`MonoidHom.HasStableLifts π O` and
s-finite pushforward of {lean}`μ.restrict O`, and {lean}`K` measurable in {lean}`G`. Then
{lean}`η K` times the pushforward of {lean}`μ.restrict O` equals {lean}`μ (π ⁻¹' K ∩ O)` times
{lean}`η.inv`, the image of {lean}`η` under inversion. -/
@[to_additive measure_smul_map_restrict_eq_smul_neg /-- Let {lean}`μ` be a bi-invariant measure on
{lean}`Z`, {lean}`η` an s-finite left invariant measure on {lean}`G`, {lean}`π : Z →+ G` measurable
with {lean}`AddMonoidHom.HasAddStableLifts π O` and s-finite pushforward of {lean}`μ.restrict O`,
and {lean}`K` measurable in {lean}`G`. Then {lean}`η K` times the pushforward of
{lean}`μ.restrict O` equals {lean}`μ (π ⁻¹' K ∩ O)` times {lean}`η.neg`, the image of {lean}`η`
under negation. -/]
theorem measure_smul_map_restrict_eq_smul_inv (hπ : Measurable π) (h_lift : π.HasStableLifts O)
    {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η.inv := by
  -- The pushforward is left and right invariant, and gives `K` the mass `μ (π ⁻¹' K ∩ O)`.
  have := isMulLeftInvariant_map_restrict μ hπ h_lift.exists_left
  have := isMulRightInvariant_map_restrict μ hπ h_lift.exists_right
  rw [measure_smul_eq_smul_inv η _ K, map_apply hπ hK, restrict_apply (hπ hK)]

/-- Let {lean}`μ` be a bi-invariant measure on {lean}`Z`, {lean}`η` an s-finite left invariant
measure on {lean}`G`, {lean}`π : Z →* G` measurable with {lean}`MonoidHom.HasStableLifts π O` and
s-finite pushforward of {lean}`μ.restrict O`, and {lean}`K` measurable in {lean}`G`. Then
{lean}`η K` times the pushforward of {lean}`μ.restrict O` equals {lean}`μ (π ⁻¹' K ∩ O)` times
{lean}`η`. -/
@[to_additive addMeasure_smul_map_restrict_eq_smul /-- Let {lean}`μ` be a bi-invariant measure on
{lean}`Z`, {lean}`η` an s-finite left invariant measure on {lean}`G`, {lean}`π : Z →+ G` measurable
with {lean}`AddMonoidHom.HasAddStableLifts π O` and s-finite pushforward of {lean}`μ.restrict O`,
and {lean}`K` measurable in {lean}`G`. Then {lean}`η K` times the pushforward of
{lean}`μ.restrict O` equals {lean}`μ (π ⁻¹' K ∩ O)` times {lean}`η`. -/]
theorem measure_smul_map_restrict_eq_smul (hπ : Measurable π)
    (h_lift : π.HasStableLifts O) {K : Set G} (hK : MeasurableSet K) :
    η K • (μ.restrict O).map π = μ (π ⁻¹' K ∩ O) • η := by
  -- The pushforward is left and right invariant, and gives `K` the mass `μ (π ⁻¹' K ∩ O)`.
  have := isMulLeftInvariant_map_restrict μ hπ h_lift.exists_left
  have := isMulRightInvariant_map_restrict μ hπ h_lift.exists_right
  rw [measure_smul_eq_smul η _ K, map_apply hπ hK, restrict_apply (hπ hK)]

end Comparison

end MeasureTheory.Measure
