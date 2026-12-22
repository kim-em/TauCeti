/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Presentation.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite presentations with an independent lower bound

A finite set of generators and relations for a module $`M` only bounds $`M` from above: the
presented module $`P`, the quotient {name}`Module.Relations.Quotient` of the relations, surjects
onto $`M` as soon as the generators span, so $`|M| \le |P|`, but the relations might not generate
every relation that holds in $`M`. In computations of finite groups, such as the tame kernel $`K_2`
of a ring of integers, the missing lower bound comes from an independent surjection of $`M` onto a
finite group $`B` of the same order as $`P`, for instance given by symbols. The two surjections
$`P \twoheadrightarrow M \twoheadrightarrow B` then force both maps to be bijective, so the
generators and relations present $`M`.

{forward}`TauCeti.MatchedFinitePresentation` for $`A`, $`M`, $`B` records these data for a module
$`M` over a ring $`A`: finitely many generators and relations over $`A`, a solution of the relations
in $`M` whose values span $`M`, a surjective additive map from $`M` to $`B`, and the equality
$`|B| = |P|` with $`P` finite. For an abelian group, take $`A = \mathbb{Z}`. A presentation with a
complete description of the kernel, together with finiteness, gives such data with $`M` itself as
the lower bound ({forward}`TauCeti.MatchedFinitePresentation.ofIsPresentation`).

## Main definitions

* {forward}`TauCeti.MatchedFinitePresentation` for $`A`, $`M`, $`B`: matched finite presentation
  data for $`M`, with the independent lower bound $`M \twoheadrightarrow B`.
* {forward}`TauCeti.MatchedFinitePresentation.toPresentation`: the presentation of $`M` given by its
  generators and relations.
* {forward}`TauCeti.MatchedFinitePresentation.linearEquiv`: the isomorphism $`P \simeq M`.
* {forward}`TauCeti.MatchedFinitePresentation.ofIsPresentation`: the matched data of a presentation
  of a finite module by finitely many generators and relations.

## Main results

* {forward}`TauCeti.MatchedFinitePresentation.fromQuotient_surjective`: the presented module
  surjects onto $`M`.
* {forward}`TauCeti.MatchedFinitePresentation.card_eq`: $`M` has as many elements as the presented
  module.
* {forward}`TauCeti.MatchedFinitePresentation.isPresentation`: the generators and relations present
  $`M`.
* {forward}`TauCeti.MatchedFinitePresentation.lowerMap_bijective`: the lower bound map is bijective.
* {forward}`TauCeti.MatchedFinitePresentation.subsingleton_of_isEmpty`: without generators, $`M` is
  zero.

## References

* C. A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), III.5.2.2 and III.6.2.1.
-/

public section

universe w₀ w₁ u v v'

namespace TauCeti

open Module

variable (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module A M]
  (B : Type v') [AddCommGroup B]

/-- *Matched finite presentation data* for an {lean}`A`-module {lean}`M`, with an independent lower
bound through {lean}`B`: finitely many generators and relations over {lean}`A`, a solution of the
relations in {lean}`M` whose values span {lean}`M`, a surjective additive map {lean}`M →+ B`, and a
finite presented module {name}`Module.Relations.Quotient` of the relations with as many elements as
{lean}`B`. -/
structure MatchedFinitePresentation extends Relations.{w₀, w₁} A, toRelations.Solution M where
  /-- There are finitely many generators. -/
  [finite_G : Finite G]
  /-- There are finitely many relations. -/
  [finite_R : Finite R]
  /-- The values of the generators span {lean}`M`. -/
  span_var_eq_top : Submodule.span A (Set.range var) = ⊤
  /-- The independent lower bound: an additive map of {lean}`M` onto {lean}`B`. -/
  lowerMap : M →+ B
  /-- The lower bound map is surjective. -/
  lowerMap_surjective : Function.Surjective lowerMap
  /-- The presented module is finite. -/
  [finite_quotient : Finite toRelations.Quotient]
  /-- The matching orders: {lean}`B` has as many elements as the presented module. -/
  card_lower_eq : Nat.card B = Nat.card toRelations.Quotient

namespace MatchedFinitePresentation

attribute [instance] finite_G finite_R finite_quotient

variable {A M B} (P : MatchedFinitePresentation.{w₀, w₁} A M B)

/-- The spanning solution gives a surjection from the presented module onto {lean}`M`. -/
theorem fromQuotient_surjective : Function.Surjective P.fromQuotient :=
  P.surjective_fromQuotient_iff_surjective_π.2 (P.surjective_π_iff_span_eq_top.2 P.span_var_eq_top)

include P in
/-- A module with matched finite presentation data is finite. -/
protected theorem finite : Finite M :=
  Finite.of_surjective _ P.fromQuotient_surjective

/-- *Matched orders.* {lean}`M` has as many elements as the module presented by its generators and
relations. -/
theorem card_eq : Nat.card M = Nat.card P.Quotient := by
  have := P.finite
  refine (Nat.card_le_card_of_surjective _ P.fromQuotient_surjective).antisymm ?_
  rw [← P.card_lower_eq]
  exact Nat.card_le_card_of_surjective _ P.lowerMap_surjective

/-- *Soundness.* The generators and relations present {lean}`M`. -/
theorem isPresentation : P.IsPresentation :=
  ⟨P.fromQuotient_surjective.bijective_of_nat_card_le P.card_eq.ge⟩

/-- The module presented by the generators and relations is isomorphic to {lean}`M`. -/
noncomputable def linearEquiv : P.Quotient ≃ₗ[A] M :=
  P.isPresentation.linearEquiv

/-- The isomorphism {lean}`P.linearEquiv` is the map induced by the solution. -/
@[simp]
theorem linearEquiv_apply (x : P.Quotient) : P.linearEquiv x = P.fromQuotient x :=
  (rfl)

/-- The inverse of {lean}`P.linearEquiv` sends the value of a generator to the class of that
generator. -/
@[simp]
theorem linearEquiv_symm_var (g : P.G) :
    P.linearEquiv.symm (P.var g) = P.toQuotient (Finsupp.single g 1) :=
  P.isPresentation.linearEquiv_symm_var g

-- `toPresentation` and `ofIsPresentation` are exposed so that the generators, relations and
-- solution of the structures they build are those of their input for every importer: for
-- instance `P.toPresentation.G` is `P.G`, so `P.toPresentation.var g` makes sense for `g : P.G`.
/-- The presentation of {lean}`M` by the generators and relations. -/
@[expose, simps! toRelations toSolution]
noncomputable def toPresentation : Presentation.{w₀, w₁} A M :=
  .ofIsPresentation P.isPresentation

/-- The lower bound map $`M \to B` is bijective as well. -/
theorem lowerMap_bijective : Function.Bijective P.lowerMap :=
  have := P.finite
  P.lowerMap_surjective.bijective_of_nat_card_le (P.card_eq.trans P.card_lower_eq.symm).le

/-- Matched data without generators force {lean}`M` to be zero: the empty family spans only $`0`. -/
theorem subsingleton_of_isEmpty [IsEmpty P.G] : Subsingleton M := by
  have h := P.span_var_eq_top
  rw [Set.range_eq_empty, Submodule.span_empty] at h
  exact (Submodule.subsingleton_iff A).1 (subsingleton_of_bot_eq_top h)

/-- A presentation of a finite module {lean}`M` by finitely many generators and relations gives
matched data, with {lean}`M` itself as the independent lower bound. -/
@[expose, simps toRelations toSolution lowerMap]
noncomputable def ofIsPresentation {relations : Relations.{w₀, w₁} A} [Finite relations.G]
    [Finite relations.R] {solution : relations.Solution M} (h : solution.IsPresentation)
    [Finite M] : MatchedFinitePresentation.{w₀, w₁} A M M where
  toRelations := relations
  toSolution := solution
  span_var_eq_top := solution.surjective_π_iff_span_eq_top.1 h.surjective_π
  lowerMap := AddMonoidHom.id M
  lowerMap_surjective := Function.surjective_id
  finite_quotient := Finite.of_equiv _ h.linearEquiv.symm.toEquiv
  card_lower_eq := Nat.card_congr h.linearEquiv.toEquiv.symm

/-- The matched data of a presentation give back the same presentation. -/
@[simp]
theorem toPresentation_ofIsPresentation {relations : Relations.{w₀, w₁} A} [Finite relations.G]
    [Finite relations.R] {solution : relations.Solution M} (h : solution.IsPresentation)
    [Finite M] : (ofIsPresentation h).toPresentation = .ofIsPresentation h :=
  rfl

end MatchedFinitePresentation

end TauCeti
