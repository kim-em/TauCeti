/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
import TauCeti.Data.Finset.Image
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite products in a lattice

In a {name}`SemilatticeInf` with {name}`OrderTop`, Mathlib identifies the finite product of a family
with the infimum of its members
({name}`CategoryTheory.Limits.CompleteLattice.finite_product_eq_finset_inf`), provided the index
type lies in the same universe as the lattice. This file gives the universe-polymorphic form
{forward (full := CategoryTheory.Limits.CompleteLattice.finite_product_eq_finset_univ_inf)}`finite_product_eq_finset_univ_inf`,
where the finite index type $`J` may live in any universe (as for products indexed by
{forward_lean}`Fin (n + 1)` in Čech complexes).

As consequences:
* {forward (full := CategoryTheory.Limits.CompleteLattice.finite_product_of_forall_finset_inf)}`finite_product_of_forall_finset_inf`:
  a property of the nonempty finite infima of a family $`f` holds for the nonempty finite products
  of its members $`f(a(j))`.
* {forward (full := CategoryTheory.Limits.CompleteLattice.ofDual_finite_product)}`ofDual_finite_product`:
  in $`\alpha^{od}` for a {name}`SemilatticeSup` with {name}`OrderBot`, a finite product corresponds
  to {name}`Finset.sup` over {name}`Finset.univ`.
* {forward (full := CategoryTheory.Limits.CompleteLattice.ofDual_finite_product_toDual_singleton)}`ofDual_finite_product_toDual_singleton`
  and
  {forward (full := CategoryTheory.Limits.CompleteLattice.ofDual_finite_product_toDual_singleton_eq_univ_iff)}`ofDual_finite_product_toDual_singleton_eq_univ_iff`:
  in {forward_lean}`(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of singletons
  {name}`OrderDual.toDual` of $`\{a(j)\}` corresponds to the {name}`Finset.image` of
  {name}`Finset.univ` under $`a`, which equals {name}`Finset.univ` if and only if $`a` is
  surjective.
-/

public section

universe u v w

namespace CategoryTheory.Limits.CompleteLattice

section SemilatticeInf

variable {α : Type u} [SemilatticeInf α] [OrderTop α]

/-- The finite product of a family $`f : J \to \alpha` in a {name}`SemilatticeInf` with
{name}`OrderTop` is the infimum of its values. Unlike {name}`finite_product_eq_finset_inf`, the
index type {lean}`J` may live in any universe, as for the products
$`U(a(0)) \times \cdots \times U(a(n))` indexed by {forward_lean}`Fin (n + 1)` in Čech complexes. -/
theorem finite_product_eq_finset_univ_inf {J : Type v} [Fintype J] (f : J → α) :
    ∏ᶜ f = Finset.univ.inf f :=
  le_antisymm
    (Finset.le_inf fun j _ ↦ leOfHom (Pi.π f j))
    (leOfHom (Pi.lift fun j ↦ homOfLE (Finset.inf_le (Finset.mem_univ j))))

/-- A property of the nonempty finite infima of a family {lean}`f` holds for the nonempty finite
products of its members $`f(a(j))`, such as the products $`f(a(0)) \times \cdots \times f(a(n))` in
the terms of Čech complexes: such a product is the infimum of {lean}`f` over the image of {lean}`a`.
-/
theorem finite_product_of_forall_finset_inf {ι : Type v} {p : α → Prop} (f : ι → α)
    (h : ∀ s : Finset ι, s.Nonempty → p (s.inf f)) {J : Type w} [Finite J] [Nonempty J]
    (a : J → ι) : p (∏ᶜ fun j ↦ f (a j)) := by
  classical
  have := Fintype.ofFinite J
  rw [finite_product_eq_finset_univ_inf]
  exact Finset.inf_image Finset.univ a f ▸ h _ (Finset.univ_nonempty.image a)

end SemilatticeInf

section OrderDual

/-- In $`\alpha^{od}` for a {name}`SemilatticeSup` with {name}`OrderBot`, the finite product of a
family $`f : J \to \alpha^{od}` corresponds to the supremum of $`\operatorname{ofDual}(f(j))`. -/
theorem ofDual_finite_product {α : Type u} [SemilatticeSup α] [OrderBot α] {J : Type v}
    [Fintype J] (f : J → αᵒᵈ) :
    OrderDual.ofDual (∏ᶜ f) = Finset.univ.sup fun j ↦ OrderDual.ofDual (f j) := by
  rw [finite_product_eq_finset_univ_inf, Finset.ofDual_inf, Function.comp_def]

/-- In {lean}`(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of the singletons
{name}`OrderDual.toDual` of $`\{a(j)\}` is the image of {lean}`a`. -/
theorem ofDual_finite_product_toDual_singleton {ι : Type u} [DecidableEq ι] {J : Type v}
    [Fintype J] (a : J → ι) :
    OrderDual.ofDual (∏ᶜ fun j ↦ (OrderDual.toDual ({a j} : Finset ι))) =
      Finset.univ.image a := by
  simp [ofDual_finite_product]

open scoped Classical in
/-- In {lean}`(Finset ι)ᵒᵈ` (ordered by reverse inclusion), the finite product of the singletons
{name}`OrderDual.toDual` of $`\{a(j)\}` equals {name}`Finset.univ` if and only if {lean}`a` is
surjective. -/
theorem ofDual_finite_product_toDual_singleton_eq_univ_iff {ι : Type u} [Fintype ι] {J : Type v}
    [Finite J] (a : J → ι) :
    OrderDual.ofDual (∏ᶜ fun j ↦ (OrderDual.toDual ({a j} : Finset ι))) = Finset.univ ↔
      Function.Surjective a := by
  have := Fintype.ofFinite J
  rw [ofDual_finite_product_toDual_singleton, Finset.image_univ_eq_univ_iff]

end OrderDual

end CategoryTheory.Limits.CompleteLattice
