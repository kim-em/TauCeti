/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting subsets by intersection size

{forward}`Finset.card_filter_powersetCard_card_inter` counts the subsets of a fixed size meeting a
marked set in exactly a prescribed number of points. Splitting a subset into its marked and
unmarked parts gives the product of binomial coefficients used in sampling without replacement.

For {forward_lean (ns := Finset)}`S ∈ powersetCard a U`,
{forward}`Finset.card_sdiff_of_mem_powersetCard` computes the size of the complement
$`U \setminus S` when {forward_lean (ns := Finset)}`#U = a + b`. A subset $`S` of $`U` meets the
complement in $`U` of any other set $`T` with at most as many elements
({forward}`Finset.inter_sdiff_nonempty_of_card_le`); in particular
{forward}`Finset.inter_sdiff_nonempty_of_mem_powersetCard` says that
{forward_lean (ns := Finset)}`S ∈ powersetCard a U` meets the complement in $`U` of any other
{forward_lean (ns := Finset)}`T ∈ powersetCard a U`.
-/

public section

namespace Finset

variable {α : Type*} [DecidableEq α]

/-- The number of {lean}`n`-element subsets of {lean}`s` having exactly {lean}`k` elements in
{lean}`t` is the product of the numbers of choices for the marked and unmarked parts, provided
$`k \le n`. The marked set need not be contained in the population. -/
theorem card_filter_powersetCard_card_inter (s t : Finset α) {n k : ℕ} (hkn : k ≤ n) :
    #((s.powersetCard n).filter fun u ↦ #(u ∩ t) = k) =
      (#(s ∩ t)).choose k * (#(s \ t)).choose (n - k) := by
  have hcard : #((s.powersetCard n).filter fun u ↦ #(u ∩ t) = k) =
      #((s ∩ t).powersetCard k ×ˢ (s \ t).powersetCard (n - k)) := by
    refine card_nbij' (fun u ↦ (u ∩ t, u \ t)) (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨⟨hus, hun⟩, hut⟩ := (mem_filter.mp hu).imp_left mem_powersetCard.mp
      apply mem_product.mpr
      simp only [mem_powersetCard]
      refine ⟨⟨inter_subset_inter hus Subset.rfl, hut⟩, ⟨sdiff_subset_sdiff_left t hus, ?_⟩⟩
      have := card_sdiff_add_card_inter u t
      omega
    · rintro ⟨a, b⟩ hp
      obtain ⟨⟨has, hak⟩, ⟨hbs, hbn⟩⟩ :=
        (mem_product.mp hp).imp mem_powersetCard.mp mem_powersetCard.mp
      have hat : a ⊆ t := has.trans inter_subset_right
      have hbt : Disjoint b t := disjoint_of_subset_left hbs sdiff_disjoint
      have hab : Disjoint a b := hbt.symm.mono_left hat
      have hinter : (a ∪ b) ∩ t = a := by
        ext x
        simp only [mem_inter, mem_union]
        grind [disjoint_left.mp hbt]
      apply mem_filter.mpr
      simp only [mem_powersetCard, hinter]
      refine ⟨⟨union_subset (has.trans inter_subset_left) (hbs.trans sdiff_subset), ?_⟩, hak⟩
      rw [card_union_of_disjoint hab, hak, hbn, Nat.add_sub_of_le hkn]
    · intro u _
      simpa only [union_comm] using sdiff_union_inter u t
    · rintro ⟨a, b⟩ hp
      obtain ⟨⟨has, _⟩, ⟨hbs, _⟩⟩ :=
        (mem_product.mp hp).imp mem_powersetCard.mp mem_powersetCard.mp
      have hat : a ⊆ t := has.trans inter_subset_right
      have hbt : Disjoint b t := disjoint_of_subset_left hbs sdiff_disjoint
      apply Prod.ext <;> ext x <;> simp only [mem_inter, mem_union, mem_sdiff] <;>
        grind [disjoint_left.mp hbt]
  simpa only [card_product, card_powersetCard] using hcard

/-- The complement in a set {lean}`U` of $`a + b` elements of an {lean}`a`-element subset has
{lean}`b` elements. -/
theorem card_sdiff_of_mem_powersetCard {U S : Finset α} {a b : ℕ} (hU : #U = a + b)
    (hS : S ∈ powersetCard a U) : #(U \ S) = b := by
  rw [mem_powersetCard] at hS
  rw [card_sdiff_of_subset hS.1, hS.2, hU, Nat.add_sub_cancel_left]

/-- A subset {lean}`S` of {lean}`U` is not contained in a different set {lean}`T` with at most as
many elements, so {lean}`S` meets the complement of {lean}`T` in {lean}`U`. -/
theorem inter_sdiff_nonempty_of_card_le {U S T : Finset α} (hSU : S ⊆ U) (hTS : #T ≤ #S)
    (hST : S ≠ T) : (S ∩ (U \ T)).Nonempty := by
  obtain ⟨x, hxS, hxT⟩ := not_subset.mp fun h ↦ hST (eq_of_subset_of_card_le h hTS)
  exact ⟨x, mem_inter.mpr ⟨hxS, mem_sdiff.mpr ⟨hSU hxS, hxT⟩⟩⟩

/-- Two distinct subsets of {lean}`U` with the same number of elements are not contained in one
another, so the first meets the complement of the second in {lean}`U`. -/
theorem inter_sdiff_nonempty_of_mem_powersetCard {U S T : Finset α} {a : ℕ}
    (hS : S ∈ powersetCard a U) (hT : T ∈ powersetCard a U) (hST : S ≠ T) :
    (S ∩ (U \ T)).Nonempty := by
  rw [mem_powersetCard] at hS hT
  exact inter_sdiff_nonempty_of_card_le hS.1 (hT.2.trans hS.2.symm).le hST

end Finset
