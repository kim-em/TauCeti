/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.InformationTheory.PartitionEntropy.RestrictLabel
import TauCeti.InformationTheory.PartitionEntropy.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting itineraries along dynamical covers

This is the counting step of Goodwyn's inequality $`h_\mu(T) \le h_{\mathrm{top}}(T)`. Let
$`\zeta : X \to \iota \oplus \operatorname{Unit}` be a label whose {name}`Sum.inl` values are
_separated by an entourage $`U`_: two points $`U`-close to a common point never carry different
{name}`Sum.inl` values. This is the case for the restriction
$`\operatorname{restrictLabel}(a, \bigcup_i F(i))` of a label $`a` to closed sets
$`F(i) \subseteq a^{-1}(\{i\})` when the images $`U`-image of $`F(i)` are pairwise disjoint
({forward}`TauCeti.isInlSeparated_restrictLabel_iUnion`), and on a compact uniform space such an
entourage exists for finitely many pairwise disjoint closed sets
({name (scope := "TauCeti.Topology.UniformSpace.Compact")}`TauCeti.exists_mem_uniformity_disjoint_image`
in {module -checked}`TauCeti.Topology.UniformSpace.Compact`).

Then the itineraries of length $`n` of the points in one dynamical ball for $`U` are determined by
which of their entries are {name}`Sum.inl`, so there are at most $`2^n` of them, and a dynamical
cover $`s` gives at most $`\operatorname{card} s \cdot 2^n` itineraries in all. By the support
bound, the entropy of the itinerary is at most
$`\log(\operatorname{card} s \cdot 2^n) = n \log 2 + \log(\operatorname{card} s)`
({forward}`TauCeti.countablePartitionEntropy_iteratedPartitionLabel_le_ofReal_log_card_mul_two_pow`).

## Main definitions

* {forward_lean}`TauCeti.IsInlSeparated ζ U`: points $`U`-close to a common point carry equal
  {name}`Sum.inl` values.

## Main results

* {forward}`TauCeti.isInlSeparated_iff`, {forward}`TauCeti.IsInlSeparated.mono`: the defining
  property and monotonicity in the entourage.
* {forward}`TauCeti.IsInlSeparated.iteratedPartitionLabel_eq`: in a dynamical ball, an itinerary is
  determined by the positions of its {name}`Sum.inl` entries.
* {forward}`TauCeti.countablePartitionEntropy_iteratedPartitionLabel_le_ofReal_log_card_mul_two_pow`:
  for a dynamical cover $`s` of $`X`,
  $`H(\operatorname{join}_n \zeta) \le \log(\operatorname{card} s \cdot 2^n)`.
* {forward}`TauCeti.isInlSeparated_restrictLabel_iUnion`: restrictions to sets with disjoint
  $`U`-images are separated.

## References

* O. Sarig, _Lecture Notes on Ergodic Theory_, 2023, §4.6.3, pp. 122–123.
-/

public section

open Function MeasureTheory Set Dynamics
open scoped ENNReal Uniformity

namespace TauCeti

variable {X ι : Type*}

/-- A label {lean}`ζ : X → ι ⊕ Unit` is {name}`Sum.inl`-separated by {lean}`U` if any two points
{lean}`U`-close to a common point that both carry {name}`Sum.inl` values carry the same one. -/
def IsInlSeparated (ζ : X → ι ⊕ Unit) (U : SetRel X X) : Prop :=
  ∀ ⦃y z z' : X⦄, (z, y) ∈ U → (z', y) ∈ U → ∀ ⦃i j : ι⦄, ζ z = .inl i → ζ z' = .inl j → i = j

/-- Characterization of {name}`IsInlSeparated` by its defining property. -/
theorem isInlSeparated_iff {ζ : X → ι ⊕ Unit} {U : SetRel X X} :
    IsInlSeparated ζ U ↔ ∀ ⦃y z z' : X⦄, (z, y) ∈ U → (z', y) ∈ U →
      ∀ ⦃i j : ι⦄, ζ z = .inl i → ζ z' = .inl j → i = j :=
  Iff.rfl

/-- A label separated by an entourage is separated by every smaller relation. -/
theorem IsInlSeparated.mono {ζ : X → ι ⊕ Unit} {U V : SetRel X X} (h : IsInlSeparated ζ U)
    (hVU : V ⊆ U) : IsInlSeparated ζ V :=
  fun _ _ _ hz hz' _ _ hi hj ↦ h (hVU hz) (hVU hz') hi hj

/-- In a dynamical ball for an entourage separating the {name}`Sum.inl` values of {lean}`ζ`, the
itinerary of {lean}`ζ` is determined by the positions of its {name}`Sum.inl` entries. -/
theorem IsInlSeparated.iteratedPartitionLabel_eq {ζ : X → ι ⊕ Unit} {U : SetRel X X}
    (h : IsInlSeparated ζ U) {T : X → X} {n : ℕ} {y z z' : X}
    (hz : (z, y) ∈ dynEntourage T U n) (hz' : (z', y) ∈ dynEntourage T U n)
    (hl : ∀ k, (iteratedPartitionLabel T ζ n z k).isLeft =
      (iteratedPartitionLabel T ζ n z' k).isLeft) :
    iteratedPartitionLabel T ζ n z = iteratedPartitionLabel T ζ n z' := by
  rw [mem_dynEntourage] at hz hz'
  funext k
  have hk := hl k
  simp only [iteratedPartitionLabel_apply] at hk ⊢
  rcases hw : ζ (T^[k] z) with i | ⟨⟩ <;> rcases hw' : ζ (T^[k] z') with j | ⟨⟩ <;>
    rewrite [hw, hw'] at hk
  · rw [h (hz k k.isLt) (hz' k k.isLt) hw hw']
  · simp at hk
  · simp at hk
  · rfl

/-- The itineraries of length {lean}`n` of the points of {lean}`X` take at most
$`\operatorname{card} s \cdot 2^n` values for a dynamical cover {lean}`s` by an entourage separating
the {name}`Sum.inl` values of {lean}`ζ`. -/
theorem IsInlSeparated.exists_finset_iteratedPartitionLabel {ζ : X → ι ⊕ Unit} {U : SetRel X X}
    (h : IsInlSeparated ζ U) {T : X → X} {n : ℕ} {s : Finset X} (hs : IsDynCoverOf T univ U n s) :
    ∃ S : Finset (Fin n → ι ⊕ Unit), S.card ≤ s.card * 2 ^ n ∧
      ∀ z, iteratedPartitionLabel T ζ n z ∈ S := by
  classical
  -- A point of the cover and a pattern of `Sum.inl` positions determine the itinerary.
  let G : X × (Fin n → Bool) → Fin n → ι ⊕ Unit := fun p ↦
    if hp : ∃ z, (z, p.1) ∈ dynEntourage T U n ∧
        (fun k ↦ (iteratedPartitionLabel T ζ n z k).isLeft) = p.2 then
      iteratedPartitionLabel T ζ n hp.choose
    else fun _ ↦ .inr ()
  refine ⟨(s ×ˢ (Finset.univ : Finset (Fin n → Bool))).image G, ?_, fun z ↦ ?_⟩
  · refine Finset.card_image_le.trans ?_
    simp [Finset.card_univ, Fintype.card_bool]
  · obtain ⟨y, hy, hzy⟩ := hs (mem_univ z)
    have hp : ∃ z', (z', y) ∈ dynEntourage T U n ∧
        (fun k ↦ (iteratedPartitionLabel T ζ n z' k).isLeft) =
          fun k ↦ (iteratedPartitionLabel T ζ n z k).isLeft := ⟨z, hzy, rfl⟩
    refine Finset.mem_image.2 ⟨(y, fun k ↦ (iteratedPartitionLabel T ζ n z k).isLeft),
      Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩, ?_⟩
    simp only [G, dite_eq_left_of_eq_true (eq_true hp)]
    exact h.iteratedPartitionLabel_eq hp.choose_spec.1 hzy (congrFun hp.choose_spec.2)

/-- *Counting step of Goodwyn's inequality.* Under a probability measure (or the zero measure), if
{lean}`U` separates the {name}`Sum.inl` values of a measurable label {lean}`ζ` and {lean}`s` is a
dynamical cover of {lean}`X` by {lean}`U` at time {lean}`n`, then
$`H(\operatorname{join}_n \zeta) \le \log(\operatorname{card} s \cdot 2^n)`. -/
theorem countablePartitionEntropy_iteratedPartitionLabel_le_ofReal_log_card_mul_two_pow
    [MeasurableSpace X] {μ : Measure X} [IsZeroOrProbabilityMeasure μ] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : X → X} (hT : Measurable T) {ζ : X → ι ⊕ Unit}
    (hζ : Measurable ζ) {U : SetRel X X} (h : IsInlSeparated ζ U) {n : ℕ} {s : Finset X}
    (hs : IsDynCoverOf T univ U n s) :
    countablePartitionEntropy μ (iteratedPartitionLabel T ζ n) ≤
      ENNReal.ofReal (Real.log (s.card * 2 ^ n)) := by
  obtain ⟨S, hS, hmem⟩ := h.exists_finset_iteratedPartitionLabel hs
  refine (countablePartitionEntropy_le_ofReal_log_card
    (measurable_iteratedPartitionLabel hT hζ n) S hmem).trans ?_
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  refine ENNReal.ofReal_le_ofReal (Real.log_le_log (by exact_mod_cast hne.card_pos) ?_)
  exact_mod_cast hS

/-- The restriction of a label {lean}`a` to the union of sets {lean}`F i ⊆ a ⁻¹' {i}` is
{name}`Sum.inl`-separated by every entourage {lean}`U` whose images of the {lean}`F i` are pairwise
disjoint. -/
theorem isInlSeparated_restrictLabel_iUnion {a : X → ι} {F : ι → Set X}
    (hF : ∀ i, F i ⊆ a ⁻¹' {i}) {U : SetRel X X}
    (hU : Pairwise (Disjoint on fun i ↦ U.image (F i))) :
    IsInlSeparated (restrictLabel a (⋃ i, F i)) U := by
  -- A point of the union with `Sum.inl` value `i` lies in `F i`.
  have hmem {z : X} {i : ι} (hz : restrictLabel a (⋃ i, F i) z = .inl i) : z ∈ F i := by
    rw [← mem_singleton_iff, ← mem_preimage, preimage_restrictLabel_inl] at hz
    obtain ⟨hzU, hai⟩ := hz
    obtain ⟨k, hk⟩ := mem_iUnion.1 hzU
    rwa [← mem_singleton_iff.1 hai, mem_singleton_iff.1 (hF k hk)]
  refine isInlSeparated_iff.2 fun y z z' hz hz' i j hzi hzj ↦ by_contra fun hij ↦ ?_
  exact disjoint_left.1 (hU hij) (SetRel.mem_image.2 ⟨z, hmem hzi, hz⟩)
    (SetRel.mem_image.2 ⟨z', hmem hzj, hz'⟩)

end TauCeti
