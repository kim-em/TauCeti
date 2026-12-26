/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PGroupInvariants
public import TauCeti.RepresentationTheory.OfModule
public import TauCeti.RepresentationTheory.Induction.Restriction
public import TauCeti.RepresentationTheory.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Simple modules descend through a normal $`p`-subgroup

Let $`k` be a field of characteristic $`p`, let $`E` be a group and let $`Q` be a finite normal
$`p`-subgroup of $`E`. A finite normal $`p`-subgroup acts trivially on every simple $`k[E]`-module
({name}`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`), so every simple $`k[E]`-module
descends to a simple module over the quotient group algebra $`k[E / Q]`, on the same carrier:
the descended representation is {name}`Representation.ofQuotient` of the representation read off the
module, and inflating it back along the quotient map recovers the original module. The module
form of the trivial-action input, {name}`IsPGroup.isTrivial_ofModule'_comp_subtype`, lives in
{module}`TauCeti.RepresentationTheory.PGroupInvariants`, beside the other module form of that
theorem.

## Main results

The simplicity criterion used below,
{name}`Representation.isSimpleModule_asModule_ofQuotient_ofModule'_iff`, lives in
{module}`TauCeti.RepresentationTheory.Induction.Restriction`, beside the other quotient-descent
results {name}`Representation.isIrreducible_ofQuotient_iff` and {name}`Rep.simple_ofQuotient_iff`.
* {forward}`IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'`: a simple
  $`k[E]`-module descends to a simple $`k[E / Q]`-module on the same carrier, linearly
  equivalent over $`k[E]` to the inflation of the descent.

## References

* P. Webb, _A Course in Finite Group Representation Theory_, Cambridge University Press (2016),
  §9.3.
* J.-P. Serre, _Linear Representations of Finite Groups_, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §14.
-/

public section

open scoped MonoidAlgebra

universe u v w

section Descent

variable {k : Type u} [Field k] {E : Type v} [Group E] {p : ℕ} [Fact p.Prime] [CharP k p]
  {Q : Subgroup E}

/-- *A simple module descends through a normal {lean}`p`-subgroup.* Let {lean}`Q` be a finite normal
{lean}`p`-subgroup of {lean}`E` and let {lean}`S` be a simple $`k[E]`-module over a field {lean}`k`
of characteristic {lean}`p`. Then {lean}`S`, on the same carrier, carries a representation of the
quotient group $`E / Q` which is simple as a $`k[E / Q]`-module, and {lean}`S` is linearly
equivalent over $`k[E]` to the inflation of that representation along the quotient map. No
finiteness hypothesis on {lean}`E` or on {lean}`S` is needed: only {lean}`Q` is finite, as in the
trivial-action input. -/
theorem IsPGroup.exists_isSimpleModule_asModule_and_nonempty_linearEquiv_comp_mk'
    (hQ : IsPGroup p Q) [Q.Normal] [Finite Q] (S : Type w) [AddCommGroup S] [Module k S]
    [Module k[E] S] [IsScalarTower k k[E] S] [IsSimpleModule k[E] S] :
    ∃ σ : Representation k (E ⧸ Q) S, IsSimpleModule k[E ⧸ Q] σ.asModule ∧
      Nonempty (S ≃ₗ[k[E]] Representation.asModule (σ.comp (QuotientGroup.mk' Q))) := by
  have := IsPGroup.isTrivial_ofModule'_comp_subtype (k := k) (G := E) (p := p) (Q := Q)
    hQ S
  refine ⟨(Representation.ofModule' (k := k) (G := E) S).ofQuotient Q,
    (Representation.isSimpleModule_asModule_ofQuotient_ofModule'_iff (k := k) (G := E)
      (Q := Q) S).mpr inferInstance, ⟨?_⟩⟩
  rw [Representation.ofQuotient_comp_mk']
  exact (TauCeti.Representation.ofModule'AsModuleEquiv S).symm

end Descent
