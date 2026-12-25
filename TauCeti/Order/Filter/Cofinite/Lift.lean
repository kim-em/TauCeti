/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Nat.Find

set_option doc.verso true

/-!
# Lifting cofinite bounds along a map

A countable family with values in the range of a map can be lifted along that map while
satisfying every member of a countable decreasing family of bounds eventually. The bounds may
depend on the family index. This supplies a common diagonal choice for lifting convergent
families and coefficients of weighted restricted series.

{name (scope := "TauCeti.Topology.LiftTendstoCofinite")}`TauCeti.exists_lift_tendsto_cofinite_nhds`
is the case of bounds constant in the family index, taken from an antitone neighbourhood basis.

## Implementation notes

Choose an injection $`r : \iota \to \mathbb{N}`, which tends to infinity along the cofinite filter.
For each $`\alpha`, choose a lift in the bound indexed by
$`\operatorname{Nat.findGreatest}(m \mapsto g \alpha \in \varphi '' V m \alpha,\ r \alpha)`
whenever that image contains $`g \alpha`, and
otherwise use an arbitrary preimage. The cap $`r \alpha` makes the search finite even when the
admissible indices are unbounded; {name (full := Nat.findGreatest)}`findGreatest` also handles the
empty case. For each fixed $`j`, eventually $`j \le r \alpha` and
$`g \alpha \in \varphi '' V j \alpha`, so the chosen index is at least $`j`. Antitonicity then puts
the chosen lift in $`V j \alpha`.
-/

public section

open Filter Set

namespace TauCeti

variable {ι M N : Type*} [Countable ι]

/-- A countable family with values in the range of {lean}`φ` lifts along {lean}`φ` while eventually
satisfying every decreasing bound, if its images eventually lie in the images of those bounds.
Bounds may vary with the family index. -/
theorem exists_lift_eventually_mem_cofinite (φ : M → N) (V : ℕ → ι → Set M)
    (hV : ∀ α, Antitone (fun n ↦ V n α)) (g : ι → N) (hrange : ∀ α, g α ∈ range φ)
    (hg : ∀ n, ∀ᶠ α in cofinite, g α ∈ φ '' V n α) :
    ∃ f : ι → M, (∀ α, φ (f α) = g α) ∧ ∀ n, ∀ᶠ α in cofinite, f α ∈ V n α := by
  classical
  obtain ⟨r, hr⟩ := exists_injective_nat ι
  have hr' : Tendsto r cofinite atTop := Nat.cofinite_eq_atTop ▸ hr.tendsto_cofinite
  let n (α : ι) := Nat.findGreatest (fun m ↦ g α ∈ φ '' V m α) (r α)
  have hpick (α : ι) : ∃ x, φ x = g α ∧ (g α ∈ φ '' V (n α) α → x ∈ V (n α) α) := by
    by_cases h : g α ∈ φ '' V (n α) α
    · exact h.imp fun x hx ↦ ⟨hx.2, fun _ ↦ hx.1⟩
    · exact (hrange α).imp fun x hx ↦ ⟨hx, fun hc ↦ (h hc).elim⟩
  choose f hf using hpick
  refine ⟨f, fun α ↦ (hf α).1, fun j ↦ ?_⟩
  filter_upwards [hg j, hr'.eventually_ge_atTop j] with α hα hj
  exact hV α (Nat.le_findGreatest hj hα) <|
    (hf α).2 (Nat.findGreatest_spec (P := fun m ↦ g α ∈ φ '' V m α) hj hα)

end TauCeti
