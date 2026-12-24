/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.NoncrossingPartition.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pulling back noncrossing partitions along monotone maps

Let $`f : \alpha \to \beta` be a map between linear orders that is monotone on a finite set $`s` of
positions. Its fibres cut $`s` into consecutive intervals, and they form the partition $`\sigma_f`
of $`s` into the fibres of $`f`. Pulling back a partition of the image $`f '' s` along $`f`
({name}`Finpartition.comap`) preserves and reflects noncrossingness, so it is an order embedding
$`\operatorname{NC}(f '' s) \hookrightarrow \operatorname{NC}(s)`, and its image is the upper
interval $`[\sigma_f, 1_s]` of $`\operatorname{NC}(s)`. When $`f` is strictly monotone on $`s`, the
fibres are singletons and the embedding is an order isomorphism: a noncrossing partition only
depends on the relative order of its positions.

For {forward_lean}`s = (Finset.univ : Finset (Fin n))` and a monotone surjection
{forward_lean}`(f : Fin n → Fin m)`, the partition $`\sigma_f` is the interval partition grouping
the positions $`1, \ldots, n` into $`m` consecutive blocks, and the embedding is the lift
$`\operatorname{NC}(m) \hookrightarrow \operatorname{NC}(n)` of noncrossing partitions of the
blocks. This is the combinatorial input of the formula for free cumulants whose arguments are
products of consecutive letters.

## Main definitions

* {forward}`TauCeti.NoncrossingPartition.comap` applied to hf — the order embedding
  $`\operatorname{NC}(f '' s) \hookrightarrow \operatorname{NC}(s)` given by pulling back along a
  map $`f` that is monotone on $`s`.
* {forward}`TauCeti.NoncrossingPartition.comapOrderIso` applied to hf — the order isomorphism
  $`\operatorname{NC}(f '' s) \simeq_o \operatorname{NC}(s)` given by pulling back along a map $`f`
  that is strictly monotone on $`s`.

## Main results

* {forward}`Finpartition.isNoncrossing_comap_iff` — the pullback of a partition of $`f '' s` along a
  map that is monotone on $`s` is noncrossing exactly when the partition is.
* {forward}`TauCeti.NoncrossingPartition.exists_comap_eq_iff` — a noncrossing partition of $`s` is a
  pullback exactly when it is coarser than the partition $`\sigma_f` of $`s` into the fibres of
  $`f`.
* {forward}`TauCeti.NoncrossingPartition.comap_bot_eq_bot_iff` — the fibre partition $`\sigma_f` is
  discrete exactly when $`f` is injective on $`s`.
* {forward}`TauCeti.NoncrossingPartition.eq_top_or_part_union_eq_of_sup_comap_bot_eq_top` — if only
  $`i` and $`j` can have the same image under $`f`, and $`\pi \sqcup \sigma_f = 1`, then either
  $`\pi = 1` or the parts of $`\pi` through $`i` and $`j` cover $`s`.

## References

* A. Nica, R. Speicher, _Lectures on the Combinatorics of Free Probability_, Lecture 9 and
  Notation 11.9.
-/

public section

open Finset

namespace Finpartition

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β}
  {P : Finpartition (s.image f)}

/-- The pullback of a partition of $`f '' s` along a map {lean}`f` that is monotone on {lean}`s` is
noncrossing exactly when the partition is. -/
theorem isNoncrossing_comap_iff (hf : MonotoneOn f s) :
    (P.comap f).IsNoncrossing ↔ P.IsNoncrossing := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- Points `y₁ < y₂ < y₃ < y₄` of `f '' s` have preimages `x₁ < x₂ < x₃ < x₄` in `s`.
    rw [isNoncrossing_iff]
    intro C hC D hD _ hy₁ _ hy₂ _ hy₃ _ hy₄ h₁₂ h₂₃ h₃₄
    obtain ⟨x₁, hx₁, rfl⟩ := mem_image.1 (P.le hC hy₁)
    obtain ⟨x₂, hx₂, rfl⟩ := mem_image.1 (P.le hD hy₂)
    obtain ⟨x₃, hx₃, rfl⟩ := mem_image.1 (P.le hC hy₃)
    obtain ⟨x₄, hx₄, rfl⟩ := mem_image.1 (P.le hD hy₄)
    rw [isNoncrossing_iff, parts_comap] at h
    have := h _ (mem_image_of_mem _ hC) _ (mem_image_of_mem _ hD) x₁ (mem_filter.2 ⟨hx₁, hy₁⟩) x₂
      (mem_filter.2 ⟨hx₂, hy₂⟩) x₃ (mem_filter.2 ⟨hx₃, hy₃⟩) x₄ (mem_filter.2 ⟨hx₄, hy₄⟩)
      (hf.reflect_lt hx₁ hx₂ h₁₂) (hf.reflect_lt hx₂ hx₃ h₂₃) (hf.reflect_lt hx₃ hx₄ h₃₄)
    have hx₁D : x₁ ∈ {x ∈ s | f x ∈ D} := this ▸ mem_filter.2 ⟨hx₁, hy₁⟩
    exact P.eq_of_mem_parts hC hD hy₁ (mem_filter.1 hx₁D).2
  · -- Points `x₁ < x₂ < x₃ < x₄` of `s` have images `f x₁ ≤ f x₂ ≤ f x₃ ≤ f x₄`; two equal
    -- consecutive images already lie in both parts.
    rw [isNoncrossing_iff, parts_comap]
    intro X hX Y hY x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ h₁₂ h₂₃ h₃₄
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hX
    obtain ⟨D, hD, rfl⟩ := mem_image.1 hY
    rw [mem_filter] at hx₁ hx₂ hx₃ hx₄
    suffices C = D by rw [this]
    rcases (hf hx₁.1 hx₂.1 h₁₂.le).lt_or_eq with h₁₂' | h₁₂'
    · rcases (hf hx₂.1 hx₃.1 h₂₃.le).lt_or_eq with h₂₃' | h₂₃'
      · rcases (hf hx₃.1 hx₄.1 h₃₄.le).lt_or_eq with h₃₄' | h₃₄'
        · exact isNoncrossing_iff.1 h C hC D hD _ hx₁.2 _ hx₂.2 _ hx₃.2 _ hx₄.2 h₁₂' h₂₃' h₃₄'
        · exact P.eq_of_mem_parts hC hD hx₃.2 (h₃₄' ▸ hx₄.2)
      · exact P.eq_of_mem_parts hC hD (h₂₃' ▸ hx₃.2) hx₂.2
    · exact P.eq_of_mem_parts hC hD (h₁₂' ▸ hx₁.2) hx₂.2

/-- The pullback of a noncrossing partition of $`f '' s` along a map {lean}`f` that is monotone on
{lean}`s` is noncrossing. -/
theorem IsNoncrossing.comap (hf : MonotoneOn f s) (hP : P.IsNoncrossing) :
    (P.comap f).IsNoncrossing :=
  (isNoncrossing_comap_iff hf).2 hP

end Finpartition

namespace TauCeti.NoncrossingPartition

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {s : Finset α} {f : α → β}

/-- Pulling back along a map {lean}`f` that is monotone on {lean}`s` embeds the noncrossing
partitions of the image $`f '' s` into the noncrossing partitions of {lean}`s`, as the partitions
coarser than the partition of {lean}`s` into the fibres of {lean}`f`
({forward}`TauCeti.NoncrossingPartition.exists_comap_eq_iff`). -/
def comap (hf : MonotoneOn f s) : NoncrossingPartition (s.image f) ↪o NoncrossingPartition s :=
  OrderEmbedding.ofMapLEIff (fun ρ => ⟨ρ.val.comap f, ρ.property.comap hf⟩) fun _ _ =>
    Finpartition.comap_le_comap_iff

@[simp, norm_cast]
theorem coe_comap (hf : MonotoneOn f s) (ρ : NoncrossingPartition (s.image f)) :
    (comap hf ρ : Finpartition s) = (ρ : Finpartition (s.image f)).comap f :=
  (rfl)

@[simp]
theorem comap_top (hf : MonotoneOn f s) : comap hf ⊤ = ⊤ := by
  apply Subtype.ext
  simp only [coe_comap, coe_top, Finpartition.comap_top]

/-- Pullback along a monotone map preserves the discrete noncrossing partition exactly when
the map is injective on the support. -/
@[simp]
theorem comap_bot_eq_bot_iff (hf : MonotoneOn f s) :
    comap hf ⊥ = ⊥ ↔ Set.InjOn f s := by
  simp only [Subtype.ext_iff, coe_comap, coe_bot, Finpartition.comap_bot_eq_bot_iff]

/-- A noncrossing partition of {lean}`s` is the pullback of a noncrossing partition of $`f '' s`
along a map {lean}`f` that is monotone on {lean}`s` exactly when it is coarser than the partition of
{lean}`s` into the fibres of {lean}`f`. -/
theorem exists_comap_eq_iff {hf : MonotoneOn f s} {π : NoncrossingPartition s} :
    (∃ ρ, comap hf ρ = π) ↔ comap hf ⊥ ≤ π := by
  refine ⟨fun ⟨ρ, hρ⟩ => hρ ▸ (comap hf).monotone bot_le, fun h => ?_⟩
  have h' : (comap hf ⊥ : Finpartition s) ≤ π := Subtype.coe_le_coe.2 h
  rw [coe_comap, coe_bot] at h'
  obtain ⟨P, hP⟩ := Finpartition.exists_comap_eq_iff.2 h'
  exact ⟨⟨P, (Finpartition.isNoncrossing_comap_iff hf).1 (hP ▸ π.property)⟩, Subtype.ext hP⟩

/-- Pulling back along a map {lean}`f` that is strictly monotone on {lean}`s` identifies the
noncrossing partitions of the image $`f '' s` with those of {lean}`s`: the partition of {lean}`s`
into the fibres of {lean}`f` is the finest one, so every noncrossing partition of {lean}`s` is a
pullback. -/
noncomputable def comapOrderIso (hf : StrictMonoOn f s) :
    NoncrossingPartition (s.image f) ≃o NoncrossingPartition s :=
  OrderIso.ofSurjective (comap hf.monotoneOn) fun _ => exists_comap_eq_iff.2 <|
    ((comap_bot_eq_bot_iff hf.monotoneOn).2 hf.injOn).trans_le bot_le

@[simp]
theorem comapOrderIso_apply (hf : StrictMonoOn f s) (ρ : NoncrossingPartition (s.image f)) :
    comapOrderIso hf ρ = comap hf.monotoneOn ρ :=
  (rfl)

/-- Pulling back the preimage of {lean}`π` under {lean}`comapOrderIso hf` recovers {lean}`π`. -/
@[simp]
theorem comap_comapOrderIso_symm_apply (hf : StrictMonoOn f s) (π : NoncrossingPartition s) :
    comap hf.monotoneOn ((comapOrderIso hf).symm π) = π :=
  (comapOrderIso hf).apply_symm_apply π

/-- Suppose a monotone map on {lean}`s` can identify distinct positions only in the pair
{lean}`({i, j} : Set α)`. If the join of {lean}`π` with the fibre partition is top, then either
{lean}`π` is top or its parts through {lean}`i` and {lean}`j` cover {lean}`s`. In the latter case
with $`\pi \ne \top`, monotonicity forces {lean}`i` and {lean}`j` to be adjacent positions of
{lean}`s`. -/
theorem eq_top_or_part_union_eq_of_sup_comap_bot_eq_top (hf : MonotoneOn f s) {i j : α}
    (hfeq : ∀ {u v}, u ∈ s → v ∈ s → f u = f v → u ≠ v → (u = i ∨ u = j) ∧ (v = i ∨ v = j))
    {π : NoncrossingPartition s} (hπ : π ⊔ comap hf ⊥ = ⊤) :
    π = ⊤ ∨ π.val.part i ∪ π.val.part j = s := by
  by_cases hinj : Set.InjOn f s
  · rw [(comap_bot_eq_bot_iff hf).2 hinj, sup_bot_eq] at hπ
    exact Or.inl hπ
  right
  -- A nontrivial fibre consists of two adjacent positions, in either order.
  obtain ⟨a, ha, b, hb, hab, he⟩ : ∃ a ∈ s, ∃ b ∈ s, a < b ∧ f a = f b := by
    by_contra! h
    apply hinj
    intro a ha b hb he
    exact le_antisymm (le_of_not_gt fun hba => h b hb a ha hba he.symm)
      (le_of_not_gt fun hab => h a ha b hb hab he)
  have hor : (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
    have := hfeq ha hb he hab.ne
    grind
  have hadj (z : α) (hz : z ∈ s) : z ≤ a ∨ b ≤ z := by
    by_contra! h
    have haz : f a = f z := (hf ha hz h.1.le).antisymm ((hf hz hb h.2.le).trans_eq he.symm)
    have := hfeq ha hz haz h.1.ne
    grind
  have hpair : ({a, b} : Finset α) ⊆ s := insert_subset ha (singleton_subset_iff.2 hb)
  have hσ : comap hf ⊥ ≤ (⟨Finpartition.pairPartition s a b hpair,
      Finpartition.isNoncrossing_pairPartition hpair⟩ : NoncrossingPartition s) := by
    refine Finpartition.le_iff_forall_part_subset.2 fun x w hw => ?_
    have hx := (Finpartition.part_nonempty _).1 ⟨w, hw⟩
    rw [coe_comap, coe_bot, Finpartition.part_comap_bot hx] at hw
    obtain ⟨hws, hwx⟩ := mem_filter.1 hw
    rcases eq_or_ne w x with rfl | hne
    · exact Finpartition.mem_part_self _ |>.2 hws
    have := hfeq hws hx hwx hne
    have hxp : x ∈ ({a, b} : Finset α) := by grind
    rw [Finpartition.part_pairPartition_of_mem hxp]
    grind
  have htop := top_le_iff.1 (hπ ▸ sup_le_sup_left hσ π)
  have hu := (sup_pairPartition_eq_top_iff hpair hab.le hadj π).1 htop
  rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hu
  · exact (union_comm _ _).trans hu

end TauCeti.NoncrossingPartition
