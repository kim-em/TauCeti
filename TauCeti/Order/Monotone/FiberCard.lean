/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Monotone.Monovary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import scripts.DocRoles

set_option doc.verso true

/-!
# Monotone maps with prescribed fiber cardinalities

On a finite linear order $`\iota`, a monotone (or antitone) map $`f : \iota \to \alpha` into any
partial order $`\alpha` with decidable equality is uniquely determined by the cardinalities
$`\#\{i \mid f(i) = a\}` of its fibers ({forward}`Monotone.eq_of_card_filter_eq`,
{forward}`Antitone.eq_of_card_filter_eq`).

Conversely, for finite linear orders $`\iota` and $`\kappa`, every family of natural numbers
$`m : \kappa \to \mathbb{N}` summing to {name}`Fintype.card` of $`\iota` arises as the fiber
cardinalities $`\#\{i : \iota \mid b(i) = a\}` of a unique monotone map $`b : \iota \to \kappa`
({forward}`TauCeti.existsUnique_monotone_card_fiber`) and a unique antitone map
({forward}`TauCeti.existsUnique_antitone_card_fiber`).

Transporting the linear order along an injective map $`e : \iota \to \beta` into a linear order
$`\beta` yields the {name}`Monovary` and {name}`Antivary` counterparts
({forward}`Function.Injective.existsUnique_monovary_card_fiber`,
{forward}`Function.Injective.existsUnique_antivary_card_fiber`).

## Main results

* {forward}`Monotone.eq_of_card_filter_eq` and {forward}`Antitone.eq_of_card_filter_eq`: two
  monotone (resp. antitone) maps on a finite linear order with the same fiber cardinalities are
  equal.
* {forward}`TauCeti.existsUnique_monotone_card_fiber` and
  {forward}`TauCeti.existsUnique_antitone_card_fiber`: existence and uniqueness of a monotone (resp.
  antitone) map $`\iota \to \kappa` with prescribed fiber cardinalities summing to
  {name}`Fintype.card` of $`\iota`.
* {forward}`Function.Injective.existsUnique_monovary_card_fiber` and
  {forward}`Function.Injective.existsUnique_antivary_card_fiber`: existence and uniqueness of maps
  $`b : \iota \to \kappa` monovarying or antivarying with an injective $`e : \iota \to \beta` and
  having prescribed fiber cardinalities.
* {forward}`Fintype.exists_monovary_card_fiber`: existence of a map $`b : n \to \iota` monovarying
  with an arbitrary (not necessarily injective) score map $`e : n \to \alpha` and having prescribed
  fiber cardinalities.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, commit [72fead1][grhlean-72fead1],
Apache 2.0, Copyright 2026 Anthropic, PBC),
[grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean][SortedExponents] (the source's lemma
[New.exists\_monovary\_card\_fiber][SortedExponents-651]), generalized from equivalences
$`e : n \simeq \operatorname{Fin}(N)` and {forward_lean}`Fin r` to arbitrary finite linear orders
$`\iota`, $`\kappa` and injective maps $`e : \iota \to \beta`,
and strengthened from existence to existence and uniqueness.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[SortedExponents]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean
[SortedExponents-651]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/LocalGL/Iwahori/SortedExponents.lean#L651
-/

public section

open Finset

section Uniqueness

variable {ι α : Type*} [LinearOrder ι] [Fintype ι] [PartialOrder α] [DecidableEq α] {f g : ι → α}

/-- Two monotone maps on a finite linear order in which every value occurs equally often are
equal. -/
theorem Monotone.eq_of_card_filter_eq (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g := by
  let e : Fin (Fintype.card ι) ≃o ι := Fintype.orderIsoFinOfCardEq ι rfl
  have hcomp : f ∘ e = g ∘ e := by
    refine List.ofFn_injective ((List.perm_iff_count.2 fun a ↦ ?_).eq_of_sortedLE
      (hf.comp e.monotone).sortedLE_ofFn (hg.comp e.monotone).sortedLE_ofFn)
    have hre (u : ι → α) : #{k | (u ∘ e) k = a} = #{i | u i = a} := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := (u · = a)) e.toEquiv)
    rw [List.count_ofFn, List.count_ofFn, hre f, hre g, h]
  funext i
  simpa using congrFun hcomp (e.symm i)

/-- Two antitone maps on a finite linear order in which every value occurs equally often are
equal. -/
theorem Antitone.eq_of_card_filter_eq (hf : Antitone f) (hg : Antitone g)
    (h : ∀ a, #{i | f i = a} = #{i | g i = a}) : f = g := by
  have hcomp : OrderDual.toDual ∘ f = OrderDual.toDual ∘ g :=
    Monotone.eq_of_card_filter_eq (monotone_toDual_comp_iff.2 hf) (monotone_toDual_comp_iff.2 hg)
      fun a ↦ by
        simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using
          h (OrderDual.ofDual a)
  funext i
  exact OrderDual.toDual.injective (congrFun hcomp i)

end Uniqueness

namespace TauCeti

/-- For finite linear orders {lean}`ι` and {lean}`κ` and prescribed fiber sizes
$`m : \kappa \to \mathbb{N}` summing to {lean}`Fintype.card ι`, there is a unique monotone map
$`b : \iota \to \kappa` with $`\#\{i : \iota \mid b(i) = a\} = m(a)` for every $`a : \kappa`. -/
theorem existsUnique_monotone_card_fiber {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] {m : κ → ℕ} (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Monotone b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let e : ι ≃o Fin (Fintype.card ι) := (Fintype.orderIsoFinOfCardEq ι rfl).symm
  let u : Fin (Fintype.card ι) ≃ Σ a : κ, Fin (m a) :=
    Fintype.equivOfCardEq (by simp [hm])
  let τ : Equiv.Perm (Fin (Fintype.card ι)) := Tuple.sort (Sigma.fst ∘ u)
  let b : ι → κ := Sigma.fst ∘ u ∘ τ ∘ e
  have hb : Monotone b := (Tuple.monotone_sort (Sigma.fst ∘ u)).comp e.monotone
  have hcard_b (a : κ) : #{i : ι | b i = a} = m a := by
    have hfiber : {i : ι // b i = a} ≃ Fin (m a) :=
      (Equiv.subtypeEquivOfSubtype (e.toEquiv.trans (τ.trans u))).trans (.sigmaSubtype a)
    rw [← Fintype.card_subtype]
    simpa using Fintype.card_congr hfiber
  refine ⟨b, ⟨hb, hcard_b⟩, ?_⟩
  rintro b' ⟨hb', hcard'⟩
  exact hb'.eq_of_card_filter_eq hb fun a ↦ (hcard' a).trans (hcard_b a).symm

/-- Antitone dual of {name}`TauCeti.existsUnique_monotone_card_fiber`. -/
theorem existsUnique_antitone_card_fiber {ι κ : Type*} [LinearOrder ι] [Fintype ι]
    [LinearOrder κ] [Fintype κ] {m : κ → ℕ} (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antitone b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  have hm' : ∑ a : κᵒᵈ, m (OrderDual.ofDual a) = Fintype.card ι :=
    (Fintype.sum_equiv OrderDual.ofDual _ _ fun _ ↦ rfl).trans hm
  obtain ⟨b, ⟨hb, hcard⟩, huniq⟩ :=
    existsUnique_monotone_card_fiber (ι := ι) (κ := κᵒᵈ) (m := m ∘ OrderDual.ofDual) hm'
  refine ⟨OrderDual.ofDual ∘ b, ⟨fun _ _ hij ↦ OrderDual.ofDual_le_ofDual.2 (hb hij), fun a ↦ ?_⟩,
    ?_⟩
  · simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using hcard (OrderDual.toDual a)
  · rintro b' ⟨hb', hcard'⟩
    have h : OrderDual.toDual ∘ b' = b := huniq (OrderDual.toDual ∘ b')
      ⟨monotone_toDual_comp_iff.2 hb', fun a ↦ by
        simpa [Function.comp_apply, ← Equiv.eq_symm_apply] using
          hcard' (OrderDual.ofDual a)⟩
    exact congrArg (OrderDual.ofDual ∘ ·) h

end TauCeti

namespace Function.Injective

/-- Given a finite type {lean}`ι`, an injective map $`e : \iota \to \beta` into a linear order
{lean}`β`, a finite linear order {lean}`κ`, and fiber sizes $`m : \kappa \to \mathbb{N}` summing to
{lean}`Fintype.card ι`, there is a unique map $`b : \iota \to \kappa` monovarying with {lean}`e`
({name}`Monovary` $`e` $`b`) such that $`\#\{i : \iota \mid b(i) = a\} = m(a)` for every
$`a : \kappa`. -/
theorem existsUnique_monovary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Monovary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let : LinearOrder ι := LinearOrder.lift' e he
  -- Under `LinearOrder.lift' e he`, `i < j` is definitionally `e i < e j`, so `Monovary e b`
  -- coincides with `∀ ⦃i j⦄, i < j → b i ≤ b j` (`Monotone b` via `monovary_comm`).
  have hiff (b : ι → κ) : Monovary e b ↔ Monotone b :=
    monovary_comm.trans monotone_iff_forall_lt.symm
  simpa only [hiff] using TauCeti.existsUnique_monotone_card_fiber (ι := ι) (κ := κ) hm

/-- Antivary dual of {name}`Function.Injective.existsUnique_monovary_card_fiber`. -/
theorem existsUnique_antivary_card_fiber {ι β κ : Type*} [Fintype ι] [LinearOrder β]
    [LinearOrder κ] [Fintype κ] {e : ι → β} (he : Function.Injective e) {m : κ → ℕ}
    (hm : ∑ a : κ, m a = Fintype.card ι) :
    ∃! b : ι → κ, Antivary e b ∧ ∀ a : κ, #{i : ι | b i = a} = m a := by
  let : LinearOrder ι := LinearOrder.lift' e he
  -- Under `LinearOrder.lift' e he`, `i < j` is definitionally `e i < e j`, so `Antivary e b`
  -- coincides with `∀ ⦃i j⦄, i < j → b j ≤ b i` (`Antitone b` via `antivary_comm`).
  have hiff (b : ι → κ) : Antivary e b ↔ Antitone b :=
    antivary_comm.trans antitone_iff_forall_lt.symm
  simpa only [hiff] using TauCeti.existsUnique_antitone_card_fiber (ι := ι) (κ := κ) hm

end Function.Injective

namespace Fintype

/-- For any function $`e : n \to \alpha` from a finite type into a linear order {lean}`α`, and
prescribed fiber sizes $`m : \iota \to \mathbb{N}` summing to {lean}`Fintype.card n`, there exists a
map $`b : n \to \iota` with {name}`Monovary` $`e` $`b` whose fiber over each $`a : \iota` has
cardinality $`\#\{i : n \mid b(i) = a\} = m(a)`. -/
theorem exists_monovary_card_fiber {n α ι : Type*} [Fintype n] [LinearOrder α]
    [Fintype ι] [LinearOrder ι] (e : n → α) {m : ι → ℕ}
    (hm : ∑ a : ι, m a = Fintype.card n) :
    ∃ b : n → ι, Monovary e b ∧ ∀ a : ι, #{i : n | b i = a} = m a := by
  let f : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let g : Fin (Fintype.card n) ≃ n := (Tuple.sort (e ∘ f)).trans f
  have hg : Monotone (e ∘ g) := Tuple.monotone_sort (e ∘ f)
  obtain ⟨b₀, hb₀, hcard⟩ :=
    (TauCeti.existsUnique_monotone_card_fiber (ι := Fin (Fintype.card n))
      (by simpa using hm)).exists
  refine ⟨b₀ ∘ g.symm, ?_, fun a ↦ ?_⟩
  · simpa [Function.comp_def] using (hg.monovary hb₀).comp_right g.symm
  · exact (Fintype.card_subtype _).symm.trans
      ((Fintype.card_congr (Equiv.subtypeEquiv g.symm fun _ ↦ Iff.rfl)).trans
        ((Fintype.card_subtype _).trans (hcard a)))

end Fintype
