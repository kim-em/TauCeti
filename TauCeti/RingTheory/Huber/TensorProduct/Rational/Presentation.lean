/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Presentation
public import TauCeti.RingTheory.Huber.TensorProduct.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Presentations of rational intersections on completed tensor products

Let $`A \to B` and $`A \to C` be adic homomorphisms of Huber rings and
$`D = B \widehat{\otimes}_A C` their separated completed tensor ring, with coprojections
$`\operatorname{inl} : B \to D` and $`\operatorname{inr} : C \to D`. Given rational-subset
presentations $`(T, s)` on $`B` and $`(T', s')` on $`C` whose numerator finsets generate open
ideals, the intersection of the preimages of $`R(T/s)` and $`R(T'/s')` on $`\operatorname{Spa}` is
presented by the numerator finset

```
T'' = ({inl(s)} ∪ inl(T)) · ({inr(s')} ∪ inr(T'))
```

and the denominator $`\operatorname{inl}(s) \cdot \operatorname{inr}(s')`. This lightweight module
verifies {name (full := TauCeti.Huber.PairOfDefinition.HasDenominatorPower)}`HasDenominatorPower`
for $`(T'', \operatorname{inl}(s) \cdot \operatorname{inr}(s'))` and packages the resulting
presentation {forward (full := TauCeti.Huber.CompletedTensor.interPresentation)}`interPresentation`,
without importing the completed-localisation tensor equivalence of
{module -checked}`TauCeti.RingTheory.Huber.TensorProduct.Rational.Basic`.

## Main definitions

* {forward}`TauCeti.Huber.CompletedTensor.interPresentation`: canonical presentation of the
  intersection denominator $`\operatorname{inl}(s) \cdot \operatorname{inr}(s')` on
  $`B \widehat{\otimes}_A C`.

## Main results

* {forward}`TauCeti.Huber.CompletedTensor.hasDenominatorPower_inl_mul_inr`: if $`T \cdot B` and
  $`T' \cdot C` are open, the localisation of $`D` at $`T''` and
  $`\operatorname{inl}(s) \cdot \operatorname{inr}(s')` is defined.
* {forward}`TauCeti.Huber.CompletedTensor.interPresentation_num` and
  {forward (full := TauCeti.Huber.CompletedTensor.interPresentation_den)}`interPresentation_den`:
  numerator and denominator of
  {forward (full := TauCeti.Huber.CompletedTensor.interPresentation)}`interPresentation`.

## References

* R. Huber, _A generalization of formal schemes and rigid analytic varieties_, Math. Z. 217 (1994),
  §1, Lemma 1.5(ii).
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §7.5, Lemma 7.46(3).
-/

public section

namespace TauCeti.Huber.CompletedTensor

open PairOfDefinition

open scoped Pointwise

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
  [Algebra A C] [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C]
  [IsAdicHom (algebraMap A B)] [IsAdicHom (algebraMap A C)] [DecidableEq (CompletedTensor A B C)]

/-- If $`T \cdot B` and $`T' \cdot C` are open, the standing hypothesis of the localisation of
$`B \widehat{\otimes}_A C` at the numerators
$`\operatorname{insert}(\operatorname{inl}(s), \operatorname{inl}(T)) \cdot \operatorname{insert}(\operatorname{inr}(s'), \operatorname{inr}(T'))`
and the denominator $`\operatorname{inl}(s) \cdot \operatorname{inr}(s')` holds, for every pair of
definition. These are the numerators presenting the intersection of the preimages of $`R(T/s)` and
$`R(T'/s')`
({name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic")}`TauCeti.ValuationSpectrum.rationalSubset_inter`).
-/
theorem hasDenominatorPower_inl_mul_inr (Q : PairOfDefinition (CompletedTensor A B C))
    {T : Finset B} {s : B} {T' : Finset C} {s' : C}
    (hT : IsOpen (Ideal.span (T : Set B) : Set B)) (hT' : IsOpen (Ideal.span (T' : Set C) : Set C))
    (S'' : Type*) [CommRing S''] [Algebra (CompletedTensor A B C) S'']
    [IsLocalization.Away (inl A B C s * inr A B C s') S''] :
    HasDenominatorPower Q
      (insert (inl A B C s) (T.image (inl A B C)) *
        insert (inr A B C s') (T'.image (inr A B C)) : Finset _)
      (inl A B C s * inr A B C s') S'' := by
  refine hasDenominatorPower_mul Q (inl A B C '' T) (inr A B C '' T') _ _ _
    (Localization.Away (inl A B C s))
    (Localization.Away (inr A B C s')) S'' ?_ ?_
    (hasDenominatorPower_of_isOpen_span Q _ _ _
      (by rw [← Ideal.map_span]; exact (isAdicHom_inl A B C).isOpen_map hT))
    (hasDenominatorPower_of_isOpen_span Q _ _ _
      (by rw [← Ideal.map_span]; exact (isAdicHom_inr A B C).isOpen_map hT'))
  · rintro _ ⟨t, ht, rfl⟩
    exact Finset.mul_mem_mul (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht))
      (Finset.mem_insert_self _ _)
  · rintro _ ⟨t', ht', rfl⟩
    rw [Finset.mem_coe, mul_comm (inr A B C t')]
    exact Finset.mul_mem_mul (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht'))

/-- *The canonical presentation at denominator
$`\operatorname{inl}(s) \cdot \operatorname{inr}(s')`* with respect to a pair of definition
{lean}`PD` on $`B \widehat{\otimes}_A C`, when $`T \cdot B` and $`T' \cdot C` are open ideals. Its
body is exposed so downstream localisation types reduce definitionally. -/
@[expose, reducible] noncomputable def interPresentation
    (PD : PairOfDefinition (CompletedTensor A B C)) {T : Finset B} (s : B) {T' : Finset C} (s' : C)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B))
    (hT' : IsOpen (Ideal.span (T' : Set C) : Set C)) : PD.Presentation where
  num := insert (inl A B C s) (T.image (inl A B C)) *
    insert (inr A B C s') (T'.image (inr A B C))
  den := inl A B C s * inr A B C s'
  hasDenominatorPower := hasDenominatorPower_inl_mul_inr PD hT hT' _

/-- Numerator finset of {name}`interPresentation`. -/
@[simp] theorem interPresentation_num
    (PD : PairOfDefinition (CompletedTensor A B C)) {T : Finset B} (s : B) {T' : Finset C} (s' : C)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B))
    (hT' : IsOpen (Ideal.span (T' : Set C) : Set C)) :
    (interPresentation PD s s' hT hT').num =
      insert (inl A B C s) (T.image (inl A B C)) *
        insert (inr A B C s') (T'.image (inr A B C)) := (rfl)

/-- Denominator of {name}`interPresentation`. -/
@[simp] theorem interPresentation_den
    (PD : PairOfDefinition (CompletedTensor A B C)) {T : Finset B} (s : B) {T' : Finset C} (s' : C)
    (hT : IsOpen (Ideal.span (T : Set B) : Set B))
    (hT' : IsOpen (Ideal.span (T' : Set C) : Set C)) :
    (interPresentation PD s s' hT hT').den = inl A B C s * inr A B C s' := (rfl)

end TauCeti.Huber.CompletedTensor
