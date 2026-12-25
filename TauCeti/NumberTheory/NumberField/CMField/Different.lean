/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.NumberTheory.NumberField.CMField.Trace
import TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension
import TauCeti.RingTheory.DedekindDomain.Different.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Relative different and discriminant of CM extensions

Specializes the quadratic-extension relative different and discriminant results from
{module}`TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension` to a CM field $`E` over
its maximal real subfield $`E^+ = \operatorname{maximalRealSubfield}(E)` with complex conjugation
$`\operatorname{ringOfIntegersComplexConj}(E)`.

## Main results

* {forward}`NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal`: for every
  $`y : \mathcal{O} E`,
  $`y - \operatorname{ringOfIntegersComplexConj}(E, y) \in \operatorname{differentIdeal}(\mathcal{O}(E^+), \mathcal{O}(E))`.
* {forward}`NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj` and
  {forward}`NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one`:
  unit and trace-one criteria for
  $`\operatorname{differentIdeal}(\mathcal{O}(E^+), \mathcal{O}(E)) = \top`.
* {forward}`NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff`:
  $`\beta + \operatorname{conj}(\beta) = 1` holds in $`\mathcal{O} E` exactly when it holds in $`E`.
* {forward}`NumberField.IsCMField.exists_add_ringOfIntegersComplexConj_eq_one_of_differentIdeal_eq_top`:
  conversely, if $`\operatorname{differentIdeal}(\mathcal{O}(E^+), \mathcal{O}(E)) = \top`, some
  $`\beta : \mathcal{O} E` has $`\beta + \operatorname{ringOfIntegersComplexConj}(E, \beta) = 1`.
* {forward}`NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top`:
  if $`\operatorname{differentIdeal}(\mathcal{O}(E^+), \mathcal{O}(E)) = \top`, then
  $`|\operatorname{discr}(E)| = \operatorname{discr}(E^+)^2`.

## Provenance

Adapted from the source's different-ideal lemma for elements with $`\beta + \beta^* = 1` and the
source's lemma comparing the discriminant with that of the maximal real subfield in
[grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean](https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
(lines 135–193,
https://github.com/lsernau/grh-lean/blob/main/grh/src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean)
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC), factored through the general quadratic extension results in
{module}`TauCeti.NumberTheory.NumberField.Discriminant.QuadraticExtension`.
-/

public section

open scoped NumberField

open Algebra

section CMField

variable {E : Type*} [Field E] [NumberField E] [NumberField.IsCMField E]

/-- For every algebraic integer {lean}`y : 𝓞 E` of a CM field {lean}`E`, the difference
$`y - \operatorname{ringOfIntegersComplexConj}(E, y)` lies in the relative different of {lean}`E`
over its maximal real subfield. -/
theorem NumberField.RingOfIntegers.sub_ringOfIntegersComplexConj_mem_differentIdeal (y : 𝓞 E) :
    y - NumberField.IsCMField.ringOfIntegersComplexConj E y ∈
      differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) :=
  y.sub_mapAlgEquiv_mem_differentIdeal (NumberField.IsCMField.complexConj E)

/-- If $`y - \operatorname{ringOfIntegersComplexConj}(E, y)` is a unit in {lean}`𝓞 E`, then
{lean}`E` has trivial relative different over its maximal real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_isUnit_sub_ringOfIntegersComplexConj
    {y : 𝓞 E} (hy : IsUnit (y - NumberField.IsCMField.ringOfIntegersComplexConj E y)) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  TauCeti.NumberField.differentIdeal_eq_top_of_isUnit_sub_mapAlgEquiv hy

/-- If {lean}`𝓞 E` contains a unit {lean}`i` with
$`\operatorname{ringOfIntegersComplexConj}(E, i) = -i` and an element {lean}`β` with
$`\beta + \operatorname{ringOfIntegersComplexConj}(E, \beta) = 1`, then {lean}`E` has trivial
relative different over its maximal real subfield. -/
theorem NumberField.IsCMField.differentIdeal_eq_top_of_add_ringOfIntegersComplexConj_eq_one
    {i β : 𝓞 E} (hi : IsUnit i)
    (hi_conj : NumberField.IsCMField.ringOfIntegersComplexConj E i = -i)
    (hβ : β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1) :
    differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤ :=
  TauCeti.NumberField.differentIdeal_eq_top_of_add_mapAlgEquiv_eq_one hi hi_conj hβ

/-- The relation $`\beta + \operatorname{conj}(\beta) = 1` for an algebraic integer {lean}`β` of a
CM field {lean}`E` holds in {lean}`𝓞 E` exactly when it holds in {lean}`E`. -/
theorem NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff (β : 𝓞 E) :
    β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1 ↔
      (β : E) + NumberField.IsCMField.complexConj E β = 1 := by
  simp [NumberField.RingOfIntegers.ext_iff]

/-- *Trivial relative different, trace one.* If a CM field {lean}`E` has trivial relative different
over its maximal real subfield, then some $`\beta : \mathcal{O} E` has
$`\beta + \operatorname{ringOfIntegersComplexConj}(E, \beta) = 1`, as the relative trace
$`\mathcal{O} E \to \mathcal{O} E^+`, which is $`\beta \mapsto \beta + \operatorname{conj}(\beta)`,
is then surjective. -/
theorem NumberField.IsCMField.exists_add_ringOfIntegersComplexConj_eq_one_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤) :
    ∃ β : 𝓞 E, β + NumberField.IsCMField.ringOfIntegersComplexConj E β = 1 := by
  -- an integer `β` of relative trace `1`, which is `β + conj β`
  obtain ⟨β, hβ⟩ :=
    TauCeti.intTrace_surjective_of_differentIdeal_eq_top
      (𝓞 (NumberField.maximalRealSubfield E)) hd 1
  refine ⟨β, (NumberField.IsCMField.add_ringOfIntegersComplexConj_eq_one_iff β).mpr ?_⟩
  -- the integral trace of `β` is its field trace `Tr_{E/E⁺}(β) = β + conj β`
  have h := Algebra.algebraMap_intTrace (A := 𝓞 (NumberField.maximalRealSubfield E))
    (K := NumberField.maximalRealSubfield E) (L := E) β
  rw [hβ, map_one] at h
  rw [← NumberField.IsCMField.coe_trace_maximalRealSubfield_eq_add_complexConj, ← h,
    OneMemClass.coe_one]

/-- If a CM field {lean}`E` has trivial relative different over its maximal real subfield, then the
absolute value of the discriminant of {lean}`E` equals the square of the discriminant of its maximal
real subfield. -/
theorem NumberField.IsCMField.abs_discr_eq_discr_maximalRealSubfield_sq_of_differentIdeal_eq_top
    (hd : differentIdeal (𝓞 (NumberField.maximalRealSubfield E)) (𝓞 E) = ⊤) :
    |NumberField.discr E| = NumberField.discr (NumberField.maximalRealSubfield E) ^ 2 :=
  TauCeti.NumberField.abs_discr_eq_discr_sq_of_differentIdeal_eq_top hd

end CMField
