/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Cardinal.Partition.Basic
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Cardinal.Pigeonhole
import scripts.DocRoles

set_option doc.verso true

/-!
# Pigeonhole principles as partition relations

The infinite pigeonhole principle says that a map from a set of infinite cardinality $`\kappa` to a
set of cardinality less than the cofinality of $`\kappa` has a fibre of cardinality $`\kappa`. In
the language of the partition calculus this is the relation $`\kappa \to (\kappa)^1_{\mu}` for
$`\mu < cf \kappa`; for regular $`\kappa` the condition is $`\mu < \kappa`. Its successor-cardinal
instance $`\kappa^+ \to (\kappa^+)^1_{\kappa}` is the exponent-one case of the Erdős–Rado theorem
$`\beth_n(\kappa)^+ \to (\kappa^+)^{n+1}_{\kappa}` and the base of its induction.

A second form concerns unboundedness rather than size: a map from a linear order to a type of
cardinality less than the cofinality of the order takes some value on a cofinal set. For the
countable ordinals and a countable type, this is the form used to make countably many choices
coherently along $`\omega_1`.

## Main results

* {forward}`Cardinal.partitionRel_one_of_lt_cof`: $`\kappa \to (\kappa)^1_{\mu}` for infinite
  $`\kappa` and $`\mu < cf \kappa`.
* {forward}`Cardinal.partitionRel_one_of_isRegular`: $`\kappa \to (\kappa)^1_{\mu}` for regular
  $`\kappa` and $`\mu < \kappa`.
* {forward}`Cardinal.partitionRel_succ_one`: $`\kappa^+ \to (\kappa^+)^1_{\kappa}` for infinite
  $`\kappa`.
* {forward}`TauCeti.infinite_pigeonhole_set_lift`: a map from a set of cardinality at least
  $`\theta` to a type, in any universe, of cardinality less than $`cf \theta` has a fibre meeting
  the set in at least $`\theta` points.
* {forward}`TauCeti.exists_subset_le_mk_forall_apply_eq`: the same for finitely many coordinates of
  a family of functions at once.
* {forward}`TauCeti.exists_isCofinal_fiber`: a map from a linear order to a type of cardinality less
  than its cofinality has a cofinal fibre.
* {forward}`TauCeti.exists_isCofinal_fiber_Iio_omega_one`: a map from the ordinals below $`\omega_1`
  (as {name}`Set.Iio`) to a countable type has a cofinal fibre.

## References

* D. Marker, _Lectures on Infinitary Model Theory_, Lecture Notes in Logic 46 (2016): the proof of
  Theorem 5.5 (case $`n = 0`) and the proof of Theorem 5.2.
-/

public section

universe u v w

open Cardinal Ordinal Set

namespace Cardinal

/-- *The pigeonhole principle for an infinite cardinal.* If {lean}`κ` is infinite and
$`\mu < cf \kappa`, then $`\kappa \to (\kappa)^1_{\mu}`: every map from a set of cardinality
{lean}`κ` to a set of cardinality at most {lean}`μ` has a fibre of cardinality {lean}`κ`. -/
theorem partitionRel_one_of_lt_cof {κ μ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hμ : μ < κ.ord.cof) :
    PartitionRel κ κ 1 μ := by
  rw [partitionRel_one_iff]
  intro X D hX hD f
  obtain ⟨d, hd⟩ := infinite_pigeonhole_card f κ hX.ge hκ (hD.trans_lt hμ)
  exact ⟨f ⁻¹' {d}, hd, fun x hx y hy ↦ hx.trans hy.symm⟩

/-- *The pigeonhole principle for a regular cardinal.* If {lean}`κ` is regular and $`\mu < \kappa`,
then $`\kappa \to (\kappa)^1_{\mu}`: every map from a set of cardinality {lean}`κ` to a set of
cardinality at most {lean}`μ` has a fibre of cardinality {lean}`κ`. -/
theorem partitionRel_one_of_isRegular {κ μ : Cardinal.{u}} (hκ : κ.IsRegular) (hμ : μ < κ) :
    PartitionRel κ κ 1 μ :=
  partitionRel_one_of_lt_cof hκ.aleph0_le (by rwa [hκ.cof_ord])

/-- *The pigeonhole principle for a successor cardinal*, $`\kappa^+ \to (\kappa^+)^1_{\kappa}` for
infinite {lean}`κ`: every map from a set of cardinality $`\kappa^+` to a set of cardinality at most
{lean}`κ` has a fibre of cardinality $`\kappa^+`. -/
theorem partitionRel_succ_one {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    PartitionRel (Order.succ κ) (Order.succ κ) 1 κ :=
  partitionRel_one_of_isRegular (isRegular_succ hκ) (Order.lt_succ κ)

end Cardinal

namespace TauCeti

/-- *The pigeonhole principle inside a set, for a codomain in any universe.* If {lean}`θ` is
infinite, {lean}`s` has cardinality at least {lean}`θ`, and the codomain of {lean}`f` has
cardinality less than the cofinality of {lean}`θ`, then some fibre of {lean}`f` meets {lean}`s` in a
set of cardinality at least {lean}`θ`. -/
theorem infinite_pigeonhole_set_lift {β : Type u} {α : Type v} (f : β → α) {s : Set β}
    (θ : Cardinal.{u}) (hθ : θ ≤ #s) (h₁ : ℵ₀ ≤ θ) (h₂ : lift.{u} #α < lift.{v} θ.ord.cof) :
    ∃ a, θ ≤ #(s ∩ f ⁻¹' {a} : Set β) := by
  -- Colour `s` by the fibres of `f`, a colour type in the universe of `β`.
  set f' : s → α := f ∘ (↑)
  have hQ : #(Quotient (Setoid.ker f')) < θ.ord.cof :=
    lift_lt.1 <| (lift_mk_le_lift_mk_of_injective (Setoid.kerLift_injective f')).trans_lt h₂
  obtain ⟨q, hq⟩ := infinite_pigeonhole_card (Quotient.mk (Setoid.ker f')) θ hθ h₁ hQ
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  refine ⟨f x, hq.trans ?_⟩
  rw [← mk_image_eq Subtype.val_injective]
  refine mk_le_mk_of_subset ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y.property, Quotient.exact hy⟩

/-- *The pigeonhole principle for finitely many coordinates.* If {lean}`θ` is infinite, {lean}`s`
has cardinality at least {lean}`θ`, and {lean}`r` is a finite set of coordinates at each of which
the values of the functions $`g(x)` range over a type of cardinality less than the cofinality of
{lean}`θ`, then the functions $`g(x)` agree on {lean}`r` for all $`x` in some subset of {lean}`s` of
cardinality at least {lean}`θ`. -/
theorem exists_subset_le_mk_forall_apply_eq {β : Type u} {α : Type v} {γ : α → Type w}
    (g : β → ∀ a, γ a) {r : Set α} (hr : r.Finite) {s : Set β} (θ : Cardinal.{u}) (hθ : θ ≤ #s)
    (h₁ : ℵ₀ ≤ θ) (h₂ : ∀ a ∈ r, lift.{u} #(γ a) < lift.{w} θ.ord.cof) :
    ∃ t ⊆ s, θ ≤ #t ∧ ∀ x ∈ t, ∀ y ∈ t, ∀ a ∈ r, g x a = g y a := by
  induction r, hr using Set.Finite.induction_on with
  | empty => exact ⟨s, Subset.rfl, hθ, by simp⟩
  | @insert a r _ _ ih =>
    -- Make the coordinates in `r` constant, then the coordinate `a`.
    obtain ⟨t, hts, ht, htg⟩ := ih fun b hb ↦ h₂ b (mem_insert_of_mem a hb)
    obtain ⟨c, hc⟩ := infinite_pigeonhole_set_lift (fun x ↦ g x a) θ ht h₁ (h₂ a (mem_insert a r))
    refine ⟨_, inter_subset_left.trans hts, hc, fun x hx y hy b hb ↦ ?_⟩
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff] at hx hy
    obtain rfl | hb := mem_insert_iff.1 hb
    · exact hx.2.trans hy.2.symm
    · exact htg x hx.1 y hy.1 b hb

/-- *The pigeonhole principle for cofinal sets.* A map from a linear order to a type of
cardinality less than the cofinality of the order takes some value on a cofinal set. -/
theorem exists_isCofinal_fiber {α : Type u} [LinearOrder α] {D : Type v} (f : α → D)
    (h : lift.{u} #D < lift.{v} (Order.cof α)) : ∃ d, IsCofinal (f ⁻¹' {d}) := by
  have hunion : IsCofinal (⋃₀ range fun d ↦ f ⁻¹' {d}) := by
    simp [← preimage_iUnion, iUnion_of_singleton]
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := isCofinal_of_isCofinal_sUnion hunion
    (lift_lt.1 (mk_range_le_lift.trans_lt h))
  exact ⟨d, hd⟩

/-- *The $`\omega_1`-pigeonhole principle.* A map from the countable ordinals to a countable type
takes some value on a cofinal set of countable ordinals: there is $`d` such that every
$`\beta < \omega_1` lies below some $`\alpha < \omega_1` with $`f \alpha = d`. -/
theorem exists_isCofinal_fiber_Iio_omega_one {D : Type v} [Countable D]
    (f : Iio (ω₁ : Ordinal.{u}) → D) : ∃ d, IsCofinal (f ⁻¹' {d}) :=
  exists_isCofinal_fiber f <| by simp

end TauCeti
