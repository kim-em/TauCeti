/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Basic

import TauCeti.RingTheory.Huber.WeightedEval.Quotient
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.Complete
import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PairOfDefinition
import TauCeti.RingTheory.Ideal.Operations
import scripts.DocRoles

set_option doc.verso true

/-!
# A rational localisation as a quotient of $`A\langle X_1, \ldots, X_k\rangle`

Wedhorn's Example 6.38 presents the coordinate ring of a rational subset as a quotient of a
restricted power series ring. For a presentation $`(T, s)` whose numerators other than $`s` are
listed by $`t : \operatorname{Fin}(k) \to A`, this file constructs the identification

```
A⟨X₁, …, Xₖ⟩ ⧸ (t₁ - s X₁, …, tₖ - s Xₖ)  ≃  A⟨T/s⟩,      Xᵢ ↦ tᵢ/s,
```

as an isomorphism of topological rings compatible with the structure maps from $`A`. It asks $`A`
to be a complete Huber ring, the relation ideal to be closed, every $`t_i` to lie in $`T`, every
element of $`T` to be $`s` or some $`t_i`, and $`T` together with $`s` to generate the unit ideal.

The denominator need not be listed even when it is a numerator: $`(\{f, 1\}, 1)` with $`t = (f)`,
$`(\{1\}, f)` with $`t = (1)`, and $`(\{f^2, f, 1\}, f)` with $`t = (f^2, 1)` all satisfy the
hypotheses.

## Main definitions

* {forward}`TauCeti.Huber.rationalRelationIdeal`: the ideal $`(t_1 - s X_1, \ldots, t_k - s X_k)` of
  $`A\langle X_1, \ldots, X_k\rangle`.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv`: the identification of the
  quotient with $`A\langle T/s\rangle`.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom`: the identification precomposed with
  the quotient map, presenting $`A\langle T/s\rangle` directly as a quotient of
  $`A\langle X_1, \ldots, X_k\rangle`.

## Main results

* {forward}`TauCeti.Huber.rationalRelationIdeal_quotientMk_weightedC_mul_weightedX`: in the quotient
  the classes of $`s` and $`X_i` multiply to the class of $`t_i`.
* {forward}`TauCeti.Huber.isUnit_rationalRelationIdeal_quotientMk_weightedC`: the class of $`s` is a
  unit when $`s` and the $`t_i` generate the unit ideal.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_quotientMk_weightedC`,
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_quotientMk_weightedX`,
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_symm_toCompletionLoc` and
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_symm_coe_divBy`: the
  identification and its inverse on constants and on the variables.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientRingEquiv_algebraMap`: the identification
  is compatible with the structure maps from $`A`.
* {forward}`TauCeti.Huber.PairOfDefinition.continuous_rationalQuotientRingEquiv` and its
  {name}`symm` form: the identification is one of topological rings.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom_surjective`,
  {forward}`TauCeti.Huber.PairOfDefinition.continuous_rationalQuotientHom`,
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedC`,
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedX` and
  {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom_weightedC_mul_weightedX`: the
  presentation map is a continuous surjection, and its values on constants and on the relations.
* {forward}`TauCeti.Huber.PairOfDefinition.rationalQuotientHom_eq_zero_iff_mem`: the kernel of the
  presentation map is the relation ideal, as an iff usable in both directions. Together with the
  bullet above these characterise a map out of $`A\langle T/s\rangle` without mentioning the
  quotient.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Example 6.38.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces), commit
[37bbdaeb9][AINTLIB-37bbdae], Apache-2.0), [projects/AdicSpaces/Adic
spaces/Example638.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9/projects/AdicSpaces/Adic%20spaces/Example638.lean),
proves the two one-variable cases as the source's plus-case lemma,
$`B\langle X\rangle / (b - X) \simeq_{+*} \operatorname{presheafValue}(\operatorname{trivialPlusDatum}(P, b))`,
and the source's minus-case lemma,
$`B\langle X\rangle / (1 - b X) \simeq_{+*} \operatorname{presheafValue}(\operatorname{trivialMinusDatum}(P, b))`,
over its own Tate algebra and presheaf value. This file states the identification for $`k` variables
and an arbitrary presentation, against this repository's
{name}`TauCeti.Huber.weightedRestrictedSubring` and
{name}`TauCeti.Huber.PairOfDefinition.toCompletionLoc`; no AINTLIB code is copied.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

namespace TauCeti.Huber

open TauCeti.Localization

section RelationIdeal

variable {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] {k : ℕ}

/-- *The relation ideal $`(t_1 - s X_1, \ldots, t_k - s X_k)`* of
$`A\langle X_1, \ldots, X_k\rangle`, the ring of restricted power series in {lean}`k` variables (the
weighted restricted series with weight {lean}`({1} : Set A)`). In the quotient the class of
{lean}`s` times the class of $`X_i` is the class of $`t_i`
({forward}`rationalRelationIdeal_quotientMk_weightedC_mul_weightedX`).
{forward}`PairOfDefinition.rationalQuotientRingEquiv` identifies the quotient with
$`A\langle T/s\rangle`.

Compare
{name (scope := "TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Presentation")}`TauCeti.Huber.PairOfDefinition.laurentRelationIdeal`,
the ideal $`(t/s - X)` of $`A\langle T/s\rangle\langle X\rangle`: its quotient adjoins one more
fraction to $`A\langle T/s\rangle`, whereas the quotient by this ideal builds $`A\langle T/s\rangle`
from {lean}`A`. -/
noncomputable def rationalRelationIdeal (t : Fin k → A) (s : A) : Ideal (weightedRestrictedSubring
    (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight) :=
  Ideal.span (Set.range fun i ↦ weightedC _ isWeightFamily_one_weight (t i) -
    weightedC _ isWeightFamily_one_weight s * weightedX _ isWeightFamily_one_weight i)

/-- {lean}`rationalRelationIdeal t s` is the span of the $`t_i - s X_i`. The definition's body is
not exposed across module boundaries, so rewrite with this lemma to reach the generators; for
computing in the quotient, {forward}`rationalRelationIdeal_quotientMk_weightedC_mul_weightedX` is
usually more direct. -/
theorem rationalRelationIdeal_def (t : Fin k → A) (s : A) : rationalRelationIdeal t s = Ideal.span
    (Set.range fun i ↦ weightedC _ isWeightFamily_one_weight (t i) -
      weightedC _ isWeightFamily_one_weight s * weightedX _ isWeightFamily_one_weight i) := (rfl)

/-- *The relations the ideal imposes*: in $`A\langle X_1, \ldots, X_k\rangle / (t_i - s X_i)` the
class of the constant {lean}`s` times the class of the variable $`X_i` is the class of the constant
$`t_i`. {tactic}`simp` rewrites this product only with the class of {lean}`s` on the left; for the
other order, rewrite with {name}`mul_comm` first. When the class of {lean}`s` is a unit
({forward}`isUnit_rationalRelationIdeal_quotientMk_weightedC`), this identifies the class of $`X_i`
with the class of $`t_i` times the inverse of the class of {lean}`s`. -/
@[simp]
theorem rationalRelationIdeal_quotientMk_weightedC_mul_weightedX (t : Fin k → A) (s : A)
    (i : Fin k) :
    Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight s) *
        Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedX _ isWeightFamily_one_weight i) =
      Ideal.Quotient.mk (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight (t i)) :=
  -- `tᵢ - s Xᵢ` is a generator of the ideal
  Eq.symm <| Ideal.Quotient.eq.2 <| Ideal.subset_span ⟨i, rfl⟩

/-- *{lean}`s` becomes a unit in $`A\langle X_1, \ldots, X_k\rangle / (t_i - s X_i)`* when {lean}`s`
and the numerators $`t_i` generate the unit ideal of {lean}`A`. -/
theorem isUnit_rationalRelationIdeal_quotientMk_weightedC {t : Fin k → A} {s : A}
    (hspan : Ideal.span (insert s (Set.range t)) = ⊤) : IsUnit (Ideal.Quotient.mk
      (rationalRelationIdeal t s) (weightedC _ isWeightFamily_one_weight s)) := by
  -- the pullback of `([s])` to `A` contains `s` and each `tᵢ`, as `[tᵢ] = [s] [Xᵢ]`, so it is `⊤`
  rw [← Ideal.span_singleton_eq_top, ← Ideal.comap_eq_top_iff (f := (Ideal.Quotient.mk _).comp
    (weightedC _ isWeightFamily_one_weight)), ← top_le_iff, ← hspan, Ideal.span_le,
    Set.insert_subset_iff, Set.range_subset_iff]
  exact ⟨Ideal.mem_span_singleton_self _, fun i ↦ Ideal.mem_span_singleton.2 <| Dvd.intro _ <|
    rationalRelationIdeal_quotientMk_weightedC_mul_weightedX t s i⟩

-- In the quotient, `u/s` for `u = s` or `u = tᵢ` is `1` or the class of a variable, so it is
-- power-bounded.
private theorem isPowerBounded_quotientMk_weightedC_mul_unit_inv {t : Fin k → A} {s : A}
    (hunit : IsUnit ((Ideal.Quotient.mk (rationalRelationIdeal t s)).comp
      (weightedC _ isWeightFamily_one_weight) s)) {u : A} (hu : u = s ∨ u ∈ Set.range t) :
    IsPowerBounded ((Ideal.Quotient.mk (rationalRelationIdeal t s)).comp
      (weightedC _ isWeightFamily_one_weight) u * ↑hunit.unit⁻¹) := by
  rcases hu with rfl | ⟨i, rfl⟩
  · simp
  -- `tᵢ/s` is the class of `Xᵢ`
  · convert (isPowerBounded_weightedX_one_weight i).quotientMk (rationalRelationIdeal t s) using 1
    exact (Units.mul_inv_eq_iff_eq_mul _).2 <|
      (rationalRelationIdeal_quotientMk_weightedC_mul_weightedX t s i).symm.trans (mul_comm _ _)

end RelationIdeal

namespace PairOfDefinition

section ToCompletion

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) {k : ℕ} (t : Fin k → A)
  (ht : ∀ i, t i ∈ T)

include ht

-- The map out of the quotient: constants go through the structure map, and `Xᵢ` goes to `tᵢ/s`.
private theorem existsUnique_continuous_ringHom_rationalQuotient_toCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! ψ : (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
        rationalRelationIdeal t s) →+* UniformSpace.Completion S, Continuous ψ ∧
      (∀ a, ψ (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
        toCompletionLoc P T s S hden a) ∧
      ∀ i, ψ (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
        ((divBy (t i) s : S) : UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  -- each `Xᵢ` goes to the fraction `tᵢ/s`, which is power-bounded because `tᵢ ∈ T`
  refine existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring
    isWeightFamily_one_weight (continuous_toCompletionLoc P T s S hden).continuousAt
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded _ _).2 fun i ↦
      isPowerBounded_completion_coe_of_isPowerBounded
        (isPowerBounded_divBy_locUniformSpace P T s S hden (ht i))) ?_
  -- the evaluation kills each `tᵢ - s Xᵢ`, so the relation ideal lies in its kernel
  simp [rationalRelationIdeal_def, Ideal.span_le, Set.range_subset_iff, -coe_weightedEvalHom,
    weightedEvalHom_weightedC, weightedEvalHom_weightedX, ← UniformSpace.Completion.coe_mul]

-- The map `A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ) → A⟨T/s⟩` out of the quotient.
private noncomputable def rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      rationalRelationIdeal t s) →+* UniformSpace.Completion S :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t ht).choose

private theorem continuous_rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientToCompletion P T s S hden t ht) :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t ht).choose_spec.1.1

private theorem rationalQuotientToCompletion_quotientMk_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientToCompletion P T s S hden t ht
        (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
      toCompletionLoc P T s S hden a :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t
    ht).choose_spec.1.2.1 a

private theorem rationalQuotientToCompletion_quotientMk_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientToCompletion P T s S hden t ht
        (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  (existsUnique_continuous_ringHom_rationalQuotient_toCompletion P T s S hden t
    ht).choose_spec.1.2.2 i

end ToCompletion

section Identification

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsHuberRing A] [CompleteSpace A] (P : PairOfDefinition A) (T : Set A) (s : A) (S : Type*)
  [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  {k : ℕ} (t : Fin k → A) (ht : ∀ i, t i ∈ T) (hsplit : ∀ u ∈ T, u = s ∨ u ∈ Set.range t)
  (hspan : Ideal.span (insert s T) = ⊤)
  (hcl : IsClosed (rationalRelationIdeal t s : Set (weightedRestrictedSubring
    (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight)))

include hsplit hspan hcl

-- The map into the quotient, from the universal property of `A⟨T/s⟩`: in the quotient `s` is a
-- unit and each `u/s` for `u ∈ T` is power-bounded.
private theorem existsUnique_continuous_ringHom_completion_rationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∃! g : UniformSpace.Completion S →+* (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
        isWeightFamily_one_weight ⧸ rationalRelationIdeal t s), Continuous g ∧
      g.comp (toCompletionLoc P T s S hden) = (Ideal.Quotient.mk (rationalRelationIdeal t s)).comp
        (weightedC _ isWeightFamily_one_weight) := by
  -- the quotient is complete, and separated because the ideal is closed, as the universal
  -- property asks of its target
  let _ : UniformSpace (_ ⧸ rationalRelationIdeal t s) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (_ ⧸ rationalRelationIdeal t s) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (_ ⧸ rationalRelationIdeal t s) := QuotientAddGroup.completeSpace_right _ _
  -- `T` is finite, as it lies in `{s} ∪ range t`
  have hT : T.Finite := ((Set.finite_range t).insert s).subset fun u hu ↦ hsplit u hu
  exact existsUnique_continuous_ringHom_completion_locTopology_of_isBounded_submonoidClosure P T
    s S hden
    (continuous_quot_mk.comp (continuous_weightedC isWeightFamily_one_weight)).continuousAt
    (isUnit_rationalRelationIdeal_quotientMk_weightedC <| Ideal.span_insert_eq_top_of_subset
      (fun u hu ↦ Set.mem_insert_iff.mpr (hsplit u hu)) hspan)
    (isBounded_submonoidClosure (hT.image _) fun _ ⟨u, hu, h⟩ ↦
      h ▸ isPowerBounded_quotientMk_weightedC_mul_unit_inv _ (hsplit u hu))

-- The map `A⟨T/s⟩ → A⟨X₁, …, Xₖ⟩ ⧸ (tᵢ - s Xᵢ)` into the quotient.
private noncomputable def completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    UniformSpace.Completion S →+* (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A))
      isWeightFamily_one_weight ⧸ rationalRelationIdeal t s) :=
  (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t hsplit hspan
    hcl).choose

private theorem continuous_completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (completionToRationalQuotient P T s S hden t hsplit hspan hcl) :=
  (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t hsplit hspan
    hcl).choose_spec.1.1

private theorem completionToRationalQuotient_toCompletionLoc (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    completionToRationalQuotient P T s S hden t hsplit hspan hcl (toCompletionLoc P T s S hden a) =
      Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a) :=
  DFunLike.congr_fun (existsUnique_continuous_ringHom_completion_rationalQuotient P T s S hden t
    hsplit hspan hcl).choose_spec.1.2 a

include ht

-- Into the quotient and back out again is the identity of `A⟨T/s⟩`.
private theorem rationalQuotientToCompletion_comp_completionToRationalQuotient :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientToCompletion P T s S hden t ht).comp
      (completionToRationalQuotient P T s S hden t hsplit hspan hcl) = RingHom.id _ := by
  -- a continuous map out of `A⟨T/s⟩` is determined on `A`
  refine eq_id_of_comp_toCompletionLoc_eq_self P T s S hden _
    ((continuous_rationalQuotientToCompletion P T s S hden t ht).comp
      (continuous_completionToRationalQuotient P T s S hden t hsplit hspan hcl)) <|
    RingHom.ext fun a ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, completionToRationalQuotient_toCompletionLoc,
    rationalQuotientToCompletion_quotientMk_weightedC]

-- Out of the quotient and back in again is the identity of the quotient.
private theorem completionToRationalQuotient_comp_rationalQuotientToCompletion :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionToRationalQuotient P T s S hden t hsplit hspan hcl).comp
      (rationalQuotientToCompletion P T s S hden t ht) = RingHom.id _ := by
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have hC := completionToRationalQuotient_toCompletionLoc P T s S hden t hsplit hspan hcl
  -- a continuous map out of the quotient is determined on constants and on the variables; on `Xᵢ`
  -- it is the image of `tᵢ/s`, and it and the class of `Xᵢ` solve `[s] x = [tᵢ]` with `[s]` a unit
  refine Ideal.Quotient.ringHom_ext <| weightedRestrictedSubring_ringHom_ext_of_continuous
    isWeightFamily_one_weight (((continuous_completionToRationalQuotient P T s S hden t hsplit
      hspan hcl).comp (continuous_rationalQuotientToCompletion P T s S hden t ht)).comp
      continuous_quot_mk) continuous_quot_mk (fun a ↦ ?_) fun i ↦ ?_
  · rw [RingHom.comp_apply, RingHom.comp_apply, rationalQuotientToCompletion_quotientMk_weightedC,
      hC, RingHom.id_comp]
  · refine (isUnit_rationalRelationIdeal_quotientMk_weightedC
      (Ideal.span_insert_eq_top_of_subset
        (fun u hu ↦ Set.mem_insert_iff.mpr (hsplit u hu)) hspan)).mul_left_cancel ?_
    rw [RingHom.id_comp, rationalRelationIdeal_quotientMk_weightedC_mul_weightedX, ← hC, ← hC]
    simp [rationalQuotientToCompletion_quotientMk_weightedX, ← map_mul,
      ← UniformSpace.Completion.coe_mul]

/-- *Wedhorn's Example 6.38*: over a complete Huber ring {lean}`A`, for a presentation $`(T, s)` and
a listing {lean}`t : Fin k → A` of numerators, the ring isomorphism

```
A⟨X₁, …, Xₖ⟩ ⧸ (t₁ - s X₁, …, tₖ - s Xₖ)  ≃  A⟨T/s⟩
```

that is the structure map from {lean}`A` on constants and sends $`X_i` to $`t_i/s`. The hypotheses:
every $`t_i` lies in {lean}`T` ({lean}`ht`), every element of {lean}`T` is {lean}`s` or some $`t_i`
({lean}`hsplit`), {lean}`T` and {lean}`s` generate the unit ideal ({lean}`hspan`), and the relation
ideal is closed ({lean}`hcl`). For instance, {lean}`hcl` holds when {lean}`A` is a separated
strongly noetherian Tate ring, by
{name (scope := "TauCeti.RingTheory.Huber.ClosedSubmodule")}`TauCeti.Huber.isClosed_of_isNoetherian`.
-/
noncomputable def rationalQuotientRingEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight ⧸
      rationalRelationIdeal t s) ≃+* UniformSpace.Completion S :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  -- the two maps are mutually inverse, so they assemble into the identification
  RingEquiv.ofRingHom (rationalQuotientToCompletion P T s S hden t ht)
    (completionToRationalQuotient P T s S hden t hsplit hspan hcl)
    (rationalQuotientToCompletion_comp_completionToRationalQuotient P T s S hden t ht hsplit hspan
      hcl)
    (completionToRationalQuotient_comp_rationalQuotientToCompletion P T s S hden t ht hsplit hspan
      hcl)

/-- *On constants the identification is the structure map* $`A \to A\langle T/s\rangle`. The values
on the variables are given by {forward}`rationalQuotientRingEquiv_quotientMk_weightedX`, and
{forward}`rationalQuotientRingEquiv_symm_toCompletionLoc` is the same fact read through the inverse.
-/
@[simp]
theorem rationalQuotientRingEquiv_quotientMk_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl
        (Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a)) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientToCompletion_quotientMk_weightedC P T s S hden t ht a

/-- *The identification is compatible with the structure maps from {lean}`A`*: it sends the image of
{lean}`a` under $`\operatorname{algebraMap}(A, A\langle X_1, \ldots, X_k\rangle / (t_i - s X_i))` to
the image of {lean}`a` in $`A\langle T/s\rangle`. This is
{name}`rationalQuotientRingEquiv_quotientMk_weightedC` stated through the {lean}`A`-algebra
structure of the quotient, which is the form that composes with {name}`algebraMap`, for instance
under {name}`RingHom.ext`. -/
@[simp]
theorem rationalQuotientRingEquiv_algebraMap (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl (algebraMap A _ a) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientRingEquiv_quotientMk_weightedC P T s S hden t ht hsplit hspan hcl a

/-- *The identification sends $`X_i` to $`t_i/s`*: the class of the variable goes to the image in
$`A\langle T/s\rangle` of the fraction $`\operatorname{divBy}(t(i), s)`. The inverse form is
{forward}`rationalQuotientRingEquiv_symm_coe_divBy`. -/
@[simp]
theorem rationalQuotientRingEquiv_quotientMk_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl
        (Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i)) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  rationalQuotientToCompletion_quotientMk_weightedX P T s S hden t ht i

/-- *The inverse identification on {lean}`A`*: it sends the image of {lean}`a` in
$`A\langle T/s\rangle` to the class of the constant {lean}`a`. Use it with {tactic}`rw`:
{tactic}`simp` first rewrites {name}`toCompletionLoc` by {name}`toCompletionLoc_apply`, so the
left-hand side is not in simp normal form. -/
theorem rationalQuotientRingEquiv_symm_toCompletionLoc (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm
        (toCompletionLoc P T s S hden a) =
      Ideal.Quotient.mk _ (weightedC _ isWeightFamily_one_weight a) :=
  completionToRationalQuotient_toCompletionLoc P T s S hden t hsplit hspan hcl a

/-- *The inverse identification sends $`t_i/s` to $`X_i`*: the image in $`A\langle T/s\rangle` of
the fraction $`\operatorname{divBy}(t(i), s)` goes to the class of the variable. {tactic}`simp` and
{tactic}`rw` find it only while the numerator is still of the form {lean}`t i`; for a concrete
listing such as {forward_lean}`![f, g]`, whose entries {tactic}`simp` evaluates first,
{tactic}`simp [RingEquiv.symm_apply_eq]` reaches the class of the variable through
{name}`rationalQuotientRingEquiv_quotientMk_weightedX` instead. -/
@[simp]
theorem rationalQuotientRingEquiv_symm_coe_divBy (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm
        ((divBy (t i) s : S) : UniformSpace.Completion S) =
      Ideal.Quotient.mk _ (weightedX _ isWeightFamily_one_weight i) := by
  simp [RingEquiv.symm_apply_eq]

/-- The identification
$`A\langle X_1, \ldots, X_k\rangle / (t_i - s X_i) \simeq_{+*} A\langle T/s\rangle` is continuous.
With {forward}`continuous_rationalQuotientRingEquiv_symm` this makes it an isomorphism of
topological rings. -/
theorem continuous_rationalQuotientRingEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl) :=
  continuous_rationalQuotientToCompletion P T s S hden t ht

/-- The inverse of the identification
$`A\langle X_1, \ldots, X_k\rangle / (t_i - s X_i) \simeq_{+*} A\langle T/s\rangle` is continuous.
With {name}`continuous_rationalQuotientRingEquiv` this makes it an isomorphism of topological rings.
-/
theorem continuous_rationalQuotientRingEquiv_symm :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).symm :=
  continuous_completionToRationalQuotient P T s S hden t hsplit hspan hcl

/-- *The presentation map $`A\langle X_1, \ldots, X_k\rangle \to A\langle T/s\rangle`*: the quotient
map by the relation ideal $`(t_i - s X_i)` followed by {name}`rationalQuotientRingEquiv`. It
exhibits the completed rational localisation as a quotient of a restricted power-series ring in one
stroke, which is what a caller wanting generators and relations for $`A\langle T/s\rangle` needs: it
is surjective ({forward}`rationalQuotientHom_surjective`) and continuous
({forward}`continuous_rationalQuotientHom`), sends a constant to its image under the structure map
({forward}`rationalQuotientHom_weightedC`), takes the relations to zero
({forward}`rationalQuotientHom_weightedC_mul_weightedX`), and has the relation ideal for its kernel
({forward}`rationalQuotientHom_eq_zero_iff_mem`). Its hypotheses are those of
{name}`rationalQuotientRingEquiv`. -/
noncomputable def rationalQuotientHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight →+*
      UniformSpace.Completion S :=
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  (rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).toRingHom.comp
    (Ideal.Quotient.mk _)

/-- *The presentation map is surjective*: every element of $`A\langle T/s\rangle` is the image of a
restricted power series. This is what lets a statement about $`A\langle T/s\rangle` be checked on
restricted power series, as the Laurent-cover chase does. -/
theorem rationalQuotientHom_surjective :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Function.Surjective (rationalQuotientHom P T s S hden t ht hsplit hspan hcl) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [rationalQuotientHom]
  dsimp only
  rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe]
  exact (RingEquiv.surjective _).comp Ideal.Quotient.mk_surjective

/-- *The presentation map is continuous.* With {name}`rationalQuotientHom_surjective` this is what
makes it usable as a presentation of the topological ring $`A\langle T/s\rangle`: a continuous map
out of $`A\langle T/s\rangle` may be tested after composing with it, by
{name}`TauCeti.Huber.weightedRestrictedSubring_ringHom_ext_of_continuous`. -/
theorem continuous_rationalQuotientHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Continuous (rationalQuotientHom P T s S hden t ht hsplit hspan hcl) :=
  (continuous_rationalQuotientRingEquiv P T s S hden t ht hsplit hspan hcl).comp continuous_quot_mk

/-- *The presentation map on constants* is the structure map $`A \to A\langle T/s\rangle`. -/
@[simp]
theorem rationalQuotientHom_weightedC (a : A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedC _ isWeightFamily_one_weight a) =
      toCompletionLoc P T s S hden a :=
  rationalQuotientRingEquiv_quotientMk_weightedC P T s S hden t ht hsplit hspan hcl a

/-- *The presentation map sends $`X_i` to $`t_i/s`.* -/
@[simp]
theorem rationalQuotientHom_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedX _ isWeightFamily_one_weight i) =
      ((divBy (t i) s : S) : UniformSpace.Completion S) :=
  rationalQuotientRingEquiv_quotientMk_weightedX P T s S hden t ht hsplit hspan hcl i

/-- *The presentation map takes the relations to zero*: the images of the constant {lean}`s` and of
the variable $`X_i` multiply to the image of the constant $`t_i`. This is the relation
$`t_i - s X_i` read in $`A\langle T/s\rangle`, and it is stated this way rather than as
$`X_i \mapsto t_i/s` so that it can be used without naming the fraction; where {lean}`s` is
invertible in $`A\langle T/s\rangle` it determines the image of $`X_i`. Unlike the neighbouring
normal-form rules this one is not {attr}`@[simp]`, and cannot be: {tactic}`simp` rewrites the left
factor by {name}`rationalQuotientHom_weightedC` and then by {name}`toCompletionLoc_apply`, so this
left-hand side is not in simp normal form. Use it with {tactic}`rw`, or state the goal with the left
factor already rewritten. -/
theorem rationalQuotientHom_weightedC_mul_weightedX (i : Fin k) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl
          (weightedC _ isWeightFamily_one_weight s) *
        rationalQuotientHom P T s S hden t ht hsplit hspan hcl
          (weightedX _ isWeightFamily_one_weight i) =
      rationalQuotientHom P T s S hden t ht hsplit hspan hcl
        (weightedC _ isWeightFamily_one_weight (t i)) := by
  rw [rationalQuotientHom, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← map_mul,
    rationalRelationIdeal_quotientMk_weightedC_mul_weightedX]

/-- *The kernel of the presentation map is the relation ideal*: a restricted power series is taken
to zero exactly when it lies in $`(t_1 - s X_1, \ldots, t_k - s X_k)`. Read left to right this turns
a vanishing statement in $`A\langle T/s\rangle` back into a membership in
$`A\langle X_1, \ldots, X_k\rangle`; read right to left it is {name}`rationalRelationIdeal`'s
defining property carried through the quotient map, so a caller can also use it to show that a value
of the presentation map vanishes. Together with {name}`rationalQuotientHom_surjective`,
{name}`rationalQuotientHom_weightedC` and {name}`rationalQuotientHom_weightedC_mul_weightedX` it
presents $`A\langle T/s\rangle` by generators and relations without mentioning the quotient. -/
@[simp]
theorem rationalQuotientHom_eq_zero_iff_mem
    {u : weightedRestrictedSubring (fun _ : Fin k ↦ ({1} : Set A)) isWeightFamily_one_weight} :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    rationalQuotientHom P T s S hden t ht hsplit hspan hcl u = 0 ↔
      u ∈ rationalRelationIdeal t s := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [rationalQuotientHom]
  dsimp only
  rw [RingEquiv.toRingHom_eq_coe, RingHom.comp_apply, RingHom.coe_coe,
    map_eq_zero_iff _ (RingEquiv.injective _), Ideal.Quotient.eq_zero_iff_mem]

end Identification

end PairOfDefinition

end TauCeti.Huber

end
