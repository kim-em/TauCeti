/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Northcott

import Mathlib.Data.Set.Finite.Lattice
import scripts.DocRoles

set_option doc.verso true

/-!
# Sums and projections of Northcott functions on products

A function $`f : \alpha \to \beta` is Northcott (Mathlib's {name}`Northcott`) when each sublevel set
$`\{a \mid f(a) \le b\}` is finite. If $`f : \alpha \to \beta` and $`g : \gamma \to \beta` are
Northcott functions into a linearly ordered additive group, then so is $`(a, c) \mapsto f a + g c`
on $`\alpha \times \gamma` ({forward}`Northcott.prod_add`). This is the counting fact behind the
spectrum of a sum $`A \otimes 1 + 1 \otimes B` of two operators with discrete spectra: if each
factor has only finitely many eigenvalues below every bound, then only finitely many pairs of
eigenvalues have sum below every bound.

When $`\beta` is finite, the first projection {name}`Prod.fst` from $`\alpha \times \beta` to
$`\alpha` (for $`\alpha` locally finite at the bottom, in particular $`\alpha = \mathbb{N}`) and any
composition $`p \mapsto f(p_1)` with a Northcott function $`f` are also Northcott
({forward}`Northcott.fst`, {forward}`Northcott.comp_fst`). For Northcott functions $`f` and $`g`
into any join-semilattice, $`(a, c) \mapsto f a \sqcup g c` is Northcott
({forward}`Northcott.prod_sup`), and for a Northcott function $`h` on $`\alpha \times \gamma` with
$`\gamma` nonempty, so is the row minimum $`a \mapsto \inf_{c} h(a, c)`
({forward}`Northcott.iInf_prodMk`).
-/

public section

namespace Northcott

variable {α β γ : Type*}

/-- If {lean}`f` is Northcott and {lean}`β` is finite, then {lean}`fun p : α × β ↦ f p.1` is
Northcott on $`\alpha \times \beta`. -/
theorem comp_fst [Finite β] [LE γ] (f : α → γ) [Northcott f] :
    Northcott fun p : α × β ↦ f p.1 where
  finite_le b := ((finite_le (h := f) b).prod Set.finite_univ).subset fun _ hp ↦
    ⟨hp, Set.mem_univ _⟩

/-- On a product $`\alpha \times \beta` with {lean}`α` locally finite at the bottom and {lean}`β`
finite, the first projection {name}`Prod.fst` is Northcott. In particular,
{lean}`Prod.fst : ℕ × β → ℕ` is Northcott. -/
instance fst [Preorder α] [LocallyFiniteOrderBot α] [Finite β] :
    Northcott (Prod.fst : α × β → α) where
  finite_le b := ((Set.finite_Iic b).prod Set.finite_univ).subset fun _ hp ↦
    ⟨hp, Set.mem_univ _⟩

/-- If {lean}`f` and {lean}`g` are Northcott functions into a linearly ordered additive group, then
so is $`(a, c) \mapsto f a + g c`: for every $`b` only finitely many pairs satisfy
$`f a + g c \le b`. -/
theorem prod_add [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] (f : α → β)
    (g : γ → β) [Northcott f] [Northcott g] : Northcott fun p : α × γ ↦ f p.1 + g p.2 where
  finite_le b := by
    rcases isEmpty_or_nonempty α with hα | ⟨⟨a₀⟩⟩
    · exact Set.finite_empty.subset fun p _ ↦ isEmptyElim p.1
    rcases isEmpty_or_nonempty γ with hγ | ⟨⟨c₀⟩⟩
    · exact Set.finite_empty.subset fun p _ ↦ isEmptyElim p.2
    -- Each factor is bounded below by its minimum, which bounds the other factor above.
    obtain ⟨a₁, -, ha₁⟩ := exists_min_image f Set.univ ⟨a₀, trivial⟩
    obtain ⟨c₁, -, hc₁⟩ := exists_min_image g Set.univ ⟨c₀, trivial⟩
    refine ((finite_le (h := f) (b - g c₁)).prod (finite_le (h := g) (b - f a₁))).subset ?_
    rintro ⟨a, c⟩ (h : f a + g c ≤ b)
    have ha := ha₁ a trivial
    have hc := hc₁ c trivial
    exact ⟨le_sub_iff_add_le.2 ((add_le_add_right hc (f a)).trans h),
      le_sub_iff_add_le'.2 ((add_le_add_left ha (g c)).trans h)⟩

/-- If {lean}`f` and {lean}`g` are Northcott, then so is $`(a, c) \mapsto f a \sqcup g c`: its
sublevel set at $`b` is the product of the sublevel sets of {lean}`f` and {lean}`g` at $`b`. Over a
canonically ordered codomain such as $`\mathbb{N}`, where $`f a \sqcup g c \le f a + g c`, this also
gives the Northcott property of $`(a, c) \mapsto f a + g c` through
{name (scope := "TauCeti.Order.Northcott.Comparison")}`Northcott.of_le_add`. -/
theorem prod_sup [SemilatticeSup β] (f : α → β) (g : γ → β) [Northcott f] [Northcott g] :
    Northcott fun p : α × γ ↦ f p.1 ⊔ g p.2 where
  finite_le b := ((finite_le (h := f) b).prod (finite_le (h := g) b)).subset fun _ hp ↦
    sup_le_iff.1 hp

/-- If {lean}`h` is Northcott on $`\alpha \times \gamma` and {lean}`γ` is nonempty, then the row
minimum {lean}`fun a ↦ ⨅ c, h (a, c)` is Northcott. Each row has a least value, so a row whose
minimum is at most $`b` meets the finite sublevel set $`\{p \mid h(p) \le b\}`. Nonemptiness of
{lean}`γ` is needed: for empty {lean}`γ` every {lean}`h` is Northcott, while the row minimum is the
constant {lean}`(sInf ∅ : β)`, which is not Northcott on an infinite {lean}`α`. -/
theorem iInf_prodMk [ConditionallyCompleteLinearOrder β] [Nonempty γ] (h : α × γ → β)
    [Northcott h] : Northcott fun a ↦ ⨅ c, h (a, c) where
  finite_le b := by
    refine ((finite_le (h := h) b).image Prod.fst).subset fun a (ha : ⨅ c, h (a, c) ≤ b) ↦ ?_
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_min_image h (Set.range (Prod.mk a)) (Set.range_nonempty _)
    exact ⟨(a, c), (le_ciInf fun c' ↦ hc _ ⟨c', rfl⟩).trans ha, rfl⟩

end Northcott
