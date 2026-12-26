/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Completion
public import TauCeti.RingTheory.Huber.Pair
import TauCeti.Algebra.Ring.Subgroup
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import scripts.DocRoles

set_option doc.verso true

/-!
# The plus ring $`A_U^+` of a rational localisation

For a rational subset $`U = R(T/s)` of $`\operatorname{Spa}(A, A^+)`, Wedhorn (§8.1) completes the
affinoid ring $`(A_s, C)`, where $`C` is the integral closure of $`A^+[T/s]` in $`A_s` — a ring of
integral elements of the localised topology. The plus ring of $`A_U = A\langle T/s\rangle` is
therefore $`A_U^+`, the closure in $`A\langle T/s\rangle` of the image of $`C`. This file defines it
and proves that it is a ring of integral elements of $`A_U`, so that $`(A_U, A_U^+)` is a Huber
pair.

## The layers

```
Algebra.adjoin A⁺ {t/s}     A⁺[t₁/s, …, tₙ/s]  (Mathlib's, unwrapped)  ⊆ Aₛ
integralClosure A⁺[T/s] Aₛ  C, a ring of integral elements of Aₛ        ⊆ Aₛ
completedPlusSubring        the closure of the image of C               ⊆ A⟨T/s⟩
```

## Why not the integral closure of the image

An alternative definition of $`A_U^+` is the integral closure in $`A_U` of the image of $`A^+[T/s]`.
That subring need not be open, so $`(A_U, A_U^+)` would not be a Huber pair: for $`A = \mathbb{Q}`
with the $`p`-adic topology, $`A^+ = \mathbb{Z}_p`, $`T = \{1\}` and $`s = 1`, the completion is
$`\mathbb{Q}_p`, and the integral closure of $`\mathbb{Z}_p` in $`\mathbb{Q}_p` consists of elements
algebraic over $`\mathbb{Q}`, a countable set, whereas every nonempty open subset of $`\mathbb{Q}_p`
is uncountable. The closure of the image of $`C` is open because $`C` is, and it is integrally
closed by Huber's Lemma 2.4.3(iv)
({name}`UniformSpace.Completion.isIntegrallyClosedIn_topologicalClosure_map_coeRingHom`), the half
of Wedhorn's Lemma 7.47(4) that this file needs.

## Main definitions

* {forward}`TauCeti.Huber.PairOfDefinition.completedPlusSubring`: *$`A_U^+`*.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_completedPlusSubring`: when
  $`A^+` consists of power-bounded elements and contains the image of the ideal of definition,
  $`A_U^+` is a ring of integral elements of $`A\langle T/s\rangle`. Its three conditions are also
  available one at a time, each under the hypothesis it uses:
  {forward (full := TauCeti.Huber.PairOfDefinition.isOpen_completedPlusSubring)}`isOpen_completedPlusSubring`
  and
  {forward (full := TauCeti.Huber.PairOfDefinition.isIntegrallyClosedIn_completedPlusSubring)}`isIntegrallyClosedIn_completedPlusSubring`
  under the ideal-of-definition hypothesis alone, and
  {forward (full := TauCeti.Huber.PairOfDefinition.completedPlusSubring_le_powerBoundedSubring)}`completedPlusSubring_le_powerBoundedSubring`
  under power-boundedness alone, the last also elementwise as
  {forward (full := TauCeti.Huber.PairOfDefinition.isPowerBounded_of_mem_completedPlusSubring)}`isPowerBounded_of_mem_completedPlusSubring`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocalization_ringOfDefinition_le_completedPlusSubring`:
  $`A_U^+` contains the ring of definition of $`A\langle T/s\rangle` when $`A^+` contains that of
  $`A`.
* {forward}`TauCeti.Huber.PairOfDefinition.coeRingHom_mem_completedPlusSubring`: the completion map
  carries $`C` into $`A_U^+`, making it a morphism of pairs
  $`(A(T/s), C) \to (A\langle T/s\rangle, A_U^+)`.
* {forward}`TauCeti.Huber.PairOfDefinition.toCompletionLoc_mem_completedPlusSubring` and
  {forward}`TauCeti.Huber.PairOfDefinition.divBy_mem_completedPlusSubring`: the image of $`A^+` and
  each fraction $`t/s` lie in $`A_U^+`.
* {forward}`TauCeti.Huber.PairOfDefinition.completedPlusSubring_le_comap`: a continuous homomorphism
  out of $`A\langle T/s\rangle` sending $`A^+` and each $`t/s` ($`t \in T`) into a closed integrally
  closed subring carries $`A_U^+` into it.
* {forward}`TauCeti.Huber.PairOfDefinition.isPowerBounded_of_mem_adjoin_plus`: when every element of
  $`A^+` is power-bounded in $`A`, so is every element of $`A^+[T/s]` in $`A_s`.
* {forward}`TauCeti.Huber.PairOfDefinition.locSubring_mul_idealOfDefinition_mem_adjoin_plus`: the
  absorption itself — inside $`A_s`, an element of $`D = A_0[T/s]` times an element of the ideal
  of definition $`I` lies in $`A^+[T/s]`.
* {forward}`TauCeti.Huber.PairOfDefinition.locIdealImage_one_le_adjoin_plus`: inside $`A_s`,
  $`A^+[T/s]` absorbs the first basic neighbourhood of zero, which makes it open.
* {forward}`TauCeti.Huber.PairOfDefinition.isOpen_adjoin_plus_toSubring`: that openness itself, at
  {name}`TauCeti.Huber.PairOfDefinition.locTopology`.
* {forward}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus`:
  under the same hypotheses, $`C` is a ring of integral elements of $`A_s`.
* {forward}`TauCeti.Huber.PairOfDefinition.isOpen_integralClosure_adjoin_plus`: openness of $`C` on
  its own, at the topology of {name}`TauCeti.Huber.PairOfDefinition.locUniformSpace`.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0, branch
[dev/adic-spaces](https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces) at
[37bbdaeb9][AINTLIB-37bbdae]) carries a version of this construction in [projects/AdicSpaces/Adic
spaces/Presheaf.lean](https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9/projects/AdicSpaces/Adic%20spaces/Presheaf.lean)
as RationalLocData.locPlusSubring, completedPlusSubringBase and
{forward (full := TauCeti.Huber.PairOfDefinition.completedPlusSubring)}`completedPlusSubring`; its
completedPlusSubringBase is the closure of the image of $`(A^+[T/s])^{\mathrm{int}}`, the object
defined here.

The absorption results are adapted from the same AINTLIB file:
{forward (full := TauCeti.Huber.PairOfDefinition.locSubring_mul_idealOfDefinition_mem_adjoin_plus)}`locSubring_mul_idealOfDefinition_mem_adjoin_plus`
and
{forward (full := TauCeti.Huber.PairOfDefinition.locIdealImage_one_le_adjoin_plus)}`locIdealImage_one_le_adjoin_plus`
follow AINTLIB's lemma that its first basic neighbourhood of zero lies in locPlusSubring and the
neighbourhood step of AINTLIB's proof that completedPlusSubringBase is open.
{forward (full := TauCeti.Huber.PairOfDefinition.isPowerBounded_of_mem_adjoin_plus)}`isPowerBounded_of_mem_adjoin_plus`
and the power-boundedness half of
{forward (full := TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_integralClosure_adjoin_plus)}`isRingOfIntegralElements_integralClosure_adjoin_plus`
follow AINTLIB's lemma that locPlusSubring consists of power-bounded elements and
its lemma that the integral closure of locPlusSubring consists of power-bounded elements.
Integral closedness of $`A_U^+`
comes instead from this repository's Huber 2.4.3(iv). No proof text was copied.

## References

* {cite "wedhorn_adic"}[Wedhorn, _Adic Spaces_], §8.1, §8.2, 8.16, 7.19, 7.20 and 7.47(4).

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
-/

public section

open Pointwise Topology TauCeti.Localization

namespace TauCeti.Huber

namespace PairOfDefinition

section Topological

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- *$`A_U^+`*, Wedhorn's plus ring of $`A\langle T/s\rangle`: the closure in $`A\langle T/s\rangle`
of the image of $`C`, the integral closure of $`A^+[T/s]` in $`A_s`. It needs no hypothesis on
{lean}`Aplus`; under the hypotheses of {forward}`isRingOfIntegralElements_completedPlusSubring` it
is a ring of integral elements of $`A\langle T/s\rangle`.

Under the same hypotheses $`C` is a ring of integral elements of $`A_s`
({forward}`isRingOfIntegralElements_integralClosure_adjoin_plus`), and $`A_U^+` is its completed
counterpart. It is not the integral closure in $`A\langle T/s\rangle` of the image of $`A^+[T/s]`, a
subring that need not be open. The body is not exposed: {forward}`coe_completedPlusSubring`
describes it as a set, and {forward}`toCompletionLoc_mem_completedPlusSubring` and
{forward}`divBy_mem_completedPlusSubring` show that it contains the image of $`A^+` and each $`t/s`.
-/
noncomputable def completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    Subring (UniformSpace.Completion S) :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  ((integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
    S).toSubring.map UniformSpace.Completion.coeRingHom).topologicalClosure

/-- *As a set, $`A_U^+` is the closure in $`A\langle T/s\rangle` of the image of $`C`*, the integral
closure of $`A^+[T/s]` in $`A_s`. The body of {name}`completedPlusSubring` is not exposed, so this
is how a consumer unfolds it; {name}`UniformSpace.Completion.coe_topologicalClosure_map_coeRingHom`
is the same equation for the closure of the image of an arbitrary subring. Here $`A_s` carries
{name}`locUniformSpace`, so a fact about $`A_s` stated at {name}`locTopology`, such as the openness
of $`C`, must first be moved across {name}`locUniformSpace_toTopologicalSpace`. -/
theorem coe_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completedPlusSubring P Aplus T s S hden : Set (UniformSpace.Completion S)) =
      closure (((↑) : S → UniformSpace.Completion S) ''
        (integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
          S : Set S)) := (rfl)

/-- *Membership in $`A_U^+`*: an element of $`A\langle T/s\rangle` lies in $`A_U^+` exactly when it
lies in the closure of the image of $`C`, the integral closure of $`A^+[T/s]` in $`A_s`. This is the
membership form of {name}`coe_completedPlusSubring`. -/
@[simp]
theorem mem_completedPlusSubring_iff (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ x : UniformSpace.Completion S, x ∈ completedPlusSubring P Aplus T s S hden ↔
      x ∈ closure (((↑) : S → UniformSpace.Completion S) ''
        (integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
          S : Set S)) := by
  intro x
  rw [← SetLike.mem_coe, coe_completedPlusSubring]

/-- *$`A_U^+` is the smallest closed subring containing the image of $`C`*, the integral closure of
$`A^+[T/s]` in $`A_s`: a closed subring of $`A\langle T/s\rangle` contains $`A_U^+` exactly when it
contains the image of every element of $`C`. -/
theorem completedPlusSubring_le_iff (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {R : Subring (UniformSpace.Completion S)}, IsClosed (R : Set (UniformSpace.Completion S)) →
      (completedPlusSubring P Aplus T s S hden ≤ R ↔
        ∀ x ∈ integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
          S, (x : UniformSpace.Completion S) ∈ R) := by
  intro R hR
  rw [← SetLike.coe_subset_coe, coe_completedPlusSubring, hR.closure_subset_iff,
    Set.image_subset_iff]
  rfl

/-- *Rings of integral elements of targets bound the image of $`A_U^+`.* A continuous ring
homomorphism out of $`A\langle T/s\rangle` which carries $`A^+` and each distinguished fraction
$`t/s` ($`t \in T`) into a closed subring $`R^+` integrally closed in {lean}`R` carries
{name}`completedPlusSubring` into $`R^+`. -/
theorem completedPlusSubring_le_comap (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {R : Type*} [CommRing R] [TopologicalSpace R]
    {Rplus : Subring R} (hclosed : IsClosed (Rplus : Set R)) [IsIntegrallyClosedIn Rplus R] :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ {φ : UniformSpace.Completion S →+* R}, Continuous φ →
      (∀ a ∈ Aplus, φ (toCompletionLoc P T s S hden a) ∈ Rplus) →
      (∀ t ∈ T, φ ((divBy t s : S) : UniformSpace.Completion S) ∈ Rplus) →
      completedPlusSubring P Aplus T s S hden ≤ Rplus.comap φ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  intro φ hφ hA hT
  refine (completedPlusSubring_le_iff P Aplus T s S hden (hclosed.preimage hφ)).mpr ?_
  let g := φ.comp UniformSpace.Completion.coeRingHom
  have hle : (Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring ≤
      Rplus.comap g := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro w (⟨⟨a, ha⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap]
      have hga : g (algebraMap Aplus S ⟨a, ha⟩) = φ (toCompletionLoc P T s S hden a) := by
        dsimp only [g]
        rw [RingHom.comp_apply, UniformSpace.Completion.coe_coeRingHom,
          IsScalarTower.algebraMap_apply Aplus A S, Algebra.algebraMap_ofSubsemiring_apply,
          toCompletionLoc_apply]
      rw [hga]
      exact hA a ha
    · exact hT t ht
  exact fun x hx ↦ (Subring.integralClosure_subring_le_iff
    (S := Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
    (T := Rplus.comap g)).mpr hle hx

/-- *$`A_U^+` is closed* in $`A\langle T/s\rangle`, with no hypothesis on {lean}`Aplus`. -/
theorem isClosed_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsClosed (completedPlusSubring P Aplus T s S hden : Set (UniformSpace.Completion S)) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  rw [coe_completedPlusSubring]
  exact isClosed_closure

/-- *The image of $`C` lies in $`A_U^+`.* The completion map $`A(T/s) \to A\langle T/s\rangle`
carries the integral closure $`C` of $`A^+[T/s]` in $`A(T/s)` into the plus ring of the completed
localization, which is by definition the closure of that image. Together with
{name}`UniformSpace.Completion.continuous_coeRingHom` this makes the completion map a morphism of
pairs $`(A(T/s), C) \to (A\langle T/s\rangle, A_U^+)`, the second factor of the structure map
$`\rho : A \to A\langle T/s\rangle`; the first factor is covered by
{forward}`algebraMap_mem_integralClosure_adjoin_plus`. -/
theorem coeRingHom_mem_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {x : S}
    (hx : x ∈ (integralClosure ↥(Algebra.adjoin Aplus
      (Set.range fun t : T ↦ (divBy (t : A) s : S))) S).toSubring) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    UniformSpace.Completion.coeRingHom x ∈ completedPlusSubring P Aplus T s S hden := by
  -- `A_U⁺` is the closure of the image of `C`, so the image itself is inside it
  rw [mem_completedPlusSubring_iff]
  exact subset_closure ⟨x, hx, rfl⟩

/-- *The structure map $`A \to A\langle T/s\rangle` carries $`A^+` into $`A_U^+`*, with no
hypothesis on {lean}`Aplus`. Together with {name}`continuous_toCompletionLoc`, this makes the
structure map a morphism of pairs $`(A, A^+) \to (A\langle T/s\rangle, A_U^+)`. The companion
{forward}`divBy_mem_completedPlusSubring` puts each fraction $`t/s` in $`A_U^+` as well. -/
theorem toCompletionLoc_mem_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {a : A} (ha : a ∈ Aplus) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    toCompletionLoc P T s S hden a ∈ completedPlusSubring P Aplus T s S hden := by
  -- `a` already lies in `A⁺[T/s] ⊆ C`, and the image of `C` lies in its closure
  rw [mem_completedPlusSubring_iff, toCompletionLoc_apply]
  exact subset_closure ⟨_, Subalgebra.algebraMap_mem _ (algebraMap Aplus _ ⟨a, ha⟩), rfl⟩

/-- *Each fraction $`t/s` with $`t \in T` lies in $`A_U^+`*, with no hypothesis on {lean}`Aplus`.
Here $`t/s` is $`\operatorname{divBy}(t, s)` in $`A_s`, carried into $`A\langle T/s\rangle` by the
completion map. The companion {name}`toCompletionLoc_mem_completedPlusSubring` puts the image of
$`A^+` in $`A_U^+`; together they give the plus-ring conditions of the universal property of the
rational localisation. A goal phrased as the image of {lean}`t` times the inverse of the image of
{lean}`s` is first rewritten into this form by
{name (scope := "TauCeti.RingTheory.Huber.LocalizationTopology.Restriction")}`TauCeti.Huber.PairOfDefinition.toCompletionLoc_mul_unit_inv_eq_divBy`.
-/
theorem divBy_mem_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {t : A} (ht : t ∈ T) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ((divBy t s : S) : UniformSpace.Completion S) ∈ completedPlusSubring P Aplus T s S hden := by
  -- `t/s` already lies in `A⁺[T/s] ⊆ C`, and the image of `C` lies in its closure
  rw [mem_completedPlusSubring_iff]
  exact subset_closure ⟨_, algebraMap_mem _ ⟨_, Algebra.subset_adjoin ⟨⟨t, ht⟩, rfl⟩⟩, rfl⟩

/-- *$`A_U^+` contains the ring of definition of $`A\langle T/s\rangle`* when $`A^+` contains the
ring of definition $`A_0` of {lean}`A`. The ring of definition of $`A\langle T/s\rangle` is the
closure of the image of $`A_0[T/s]`, and $`A_0[T/s] \subseteq A^+[T/s]`. This is the hypothesis
under which $`(A\langle T/s\rangle, A_U^+)` and its pair of definition
{lean}`completionLocalization P T s S hden` carry the rational localisations and the structure
presheaf of $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+)`. -/
theorem completionLocalization_ringOfDefinition_le_completedPlusSubring (P : PairOfDefinition A)
    (Aplus : Subring A) (hP : P.ringOfDefinition ≤ Aplus) (T : Finset A) (s : A) (S : Type*)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionLocalization P T s S hden).ringOfDefinition ≤
      completedPlusSubring P Aplus T s S hden := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have hle : locSubring P T s S ≤ (completedPlusSubring P Aplus T s S hden).comap
      UniformSpace.Completion.coeRingHom := by
    refine (locSubring_le_iff P T s S).mpr
      ⟨fun a ha ↦ ?_, fun t ht ↦ divBy_mem_completedPlusSubring P Aplus T s S hden ht⟩
    rw [Subring.mem_comap, UniformSpace.Completion.coe_coeRingHom,
      ← toCompletionLoc_apply P T s S hden]
    exact toCompletionLoc_mem_completedPlusSubring P Aplus T s S hden (hP ha)
  intro x hx
  rw [completionLocalization_ringOfDefinition, ← SetLike.mem_coe, coe_completionRingOfDefinition,
    localizationUniform_ringOfDefinition] at hx
  refine closure_minimal ?_ (isClosed_completedPlusSubring P Aplus T s S hden) hx
  rintro _ ⟨y, hy, rfl⟩
  exact hle hy

/-- *When every element of $`A^+` is power-bounded, so is every element of $`A^+[T/s]`*, inside
$`A_s` and before any completion. This is the pre-completion half of the power-boundedness of
$`A_U^+` in {forward}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_completedPlusSubring`.
-/
theorem isPowerBounded_of_mem_adjoin_plus (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) {x : S}
    (hx : x ∈ Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))) :
    letI := locTopology P T s S hden
    IsPowerBounded x := by
  let _ := locTopology P T s S hden
  have _ := nonarchimedeanRing_locTopology P T s S hden
  -- `(Aₛ)°` is a subring, so it is enough that the two families generating `A⁺[T/s]` are
  -- power-bounded: the image of `A⁺` because power-boundedness transfers along `A → Aₛ`, and
  -- each `t/s` because it lies in the bounded ring of definition `D`.
  have hle : (Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring
      ≤ powerBoundedSubring S := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro w (⟨⟨a, ha⟩, rfl⟩ | ⟨⟨t, ht⟩, rfl⟩)
    · exact mem_powerBoundedSubring.mpr
        (isPowerBounded_algebraMap_of_isPowerBounded P T s S hden (hAplus ha))
    · exact mem_powerBoundedSubring.mpr (isPowerBounded_divBy P T s S hden ht)
  exact mem_powerBoundedSubring.mp (hle hx)

omit [IsTopologicalRing A] in
/-- *$`A^+[T/s]` absorbs the ideal of definition*, inside $`A_s` and before any completion: for
{lean}`c` in the ring of definition $`D = A_0[T/s]` of the localised topology and {lean}`i` in the
ideal of definition $`I`, the product $`c \cdot i` already lies in the subring $`A^+[T/s]` whose
integral closure $`C` underlies $`A_U^+`. This is the absorption itself;
{forward}`locIdealImage_one_le_adjoin_plus` packages it as a statement about the first basic
neighbourhood of zero. The strategy is Wedhorn's, in the proofs of Proposition 7.19 and Lemma 7.20.

Two facts carry it. The image of $`I` lies in {lean}`Aplus`, which is the hypothesis {lean}`hIplus`;
and $`I` is an ideal _of $`A_0`_, so a coefficient contributed by $`A_0` can be pushed onto the
numerator instead. Only the containment is needed, not power-boundedness or a nonarchimedean
topology: for a ring of integral elements $`A^+` it is discharged by
{name}`TauCeti.Huber.IsRingOfIntegralElements.mem_of_isTopologicallyNilpotent` applied to
{name}`TauCeti.Huber.PairOfDefinition.isTopologicallyNilpotent_of_mem_idealOfDefinition`. -/
theorem locSubring_mul_idealOfDefinition_mem_adjoin_plus
    (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    {c : S} (hc : c ∈ locSubring P T s S) {i : P.ringOfDefinition}
    (hi : i ∈ P.idealOfDefinition) :
    c * algebraMap A S (i : A) ∈
      Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)) := by
  -- Running over `D` with the predicate `c · I ⊆ A⁺[T/s]` breaks at the multiplicative step:
  -- `A₀ ⊄ A⁺` leaves `c` itself outside `A⁺[T/s]`. So run instead over the transporter of
  -- `W = {z | z · I ⊆ A⁺[T/s]}` into itself — unlike `W`, that is a subring, so `locSubring_le_iff`
  -- decides it on the generators of `D`. Multiplying by `1` recovers `W`.
  have hdiv : ∀ t ∈ T,
      (divBy t s : S) ∈ Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)) :=
    fun t ht ↦ Algebra.subset_adjoin ⟨⟨t, ht⟩, rfl⟩
  have hplus : ∀ a ∈ Aplus,
      algebraMap A S a ∈ Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)) :=
    fun a ha ↦ Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : Aplus)
  set E := Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))
  -- The ideal of definition lands in `A⁺` by hypothesis, hence in `A⁺[T/s]`.
  have hI : ∀ j ∈ P.idealOfDefinition, algebraMap A S (j : A) ∈ E := fun j hj ↦
    hplus _ (hIplus j hj)
  -- `W`: the elements of `Aₛ` carrying the image of `I` into `A⁺[T/s]`. It is an additive
  -- subgroup, but not a subring.
  let W : AddSubgroup S :=
    { carrier := {z | ∀ j ∈ P.idealOfDefinition, z * algebraMap A S (j : A) ∈ E}
      add_mem' := fun hx hy j hj ↦ by rw [add_mul]; exact add_mem (hx j hj) (hy j hj)
      zero_mem' := fun j _ ↦ by rw [zero_mul]; exact zero_mem E
      neg_mem' := fun hx j hj ↦ by rw [neg_mul]; exact neg_mem (hx j hj) }
  -- The transporter of `W` into itself is a subring, so `D ≤ W.multiplierRing S` is decided by the
  -- generators of `D`.
  have hDR : locSubring P T s S ≤ W.multiplierRing S := by
    refine (locSubring_le_iff P T s S).mpr ⟨fun a ha ↦ AddSubgroup.mem_multiplierRing.mpr
      fun z hz j hj ↦ ?_, fun t ht ↦ AddSubgroup.mem_multiplierRing.mpr fun z hz j hj ↦ ?_⟩
    · -- a coefficient from `A₀` moves onto the numerator, where `I` absorbs it
      have h := hz (⟨a, ha⟩ * j) (Ideal.mul_mem_left _ _ hj)
      rw [MulMemClass.coe_mul, map_mul] at h
      rw [smul_eq_mul, mul_comm (algebraMap A S a) z, mul_assoc]
      exact h
    · -- a fraction is already in `A⁺[T/s]`
      rw [smul_eq_mul, mul_assoc]
      exact mul_mem (hdiv t ht) (hz j hj)
  -- `1 ∈ W` by `hI`, and multiplying by it turns `c ∈ W.multiplierRing S` back into `c ∈ W`
  have h := AddSubgroup.mem_multiplierRing.mp (hDR hc) 1
    (fun j hj ↦ by rw [one_mul]; exact hI j hj) i hi
  rwa [smul_eq_mul, mul_one] at h

omit [IsTopologicalRing A] in
/-- *$`A^+[T/s]` absorbs the first basic neighbourhood of zero*, inside $`A_s` and before any
completion: the image in $`A_s` of $`J = I \cdot D`, for $`D = A_0[T/s]` the ring of definition of
the localised topology, lies in the subring $`A^+[T/s]`.

This is the openness step for $`A_U^+`. Once $`A_s` carries the localised topology — which needs
{name}`TauCeti.Huber.PairOfDefinition.HasDenominatorPower` — the sets
$`\operatorname{locIdealImage}(P, T, s, S, n)` are a neighbourhood basis of zero, so absorbing the
first of them is what makes $`A^+[T/s]` an open subgroup of $`A_s`. Its integral closure $`C`, and
then the closure of the image of $`C` in $`A\langle T/s\rangle`, inherit the openness.

Only the packaging is here. $`J` is spanned over $`D` by the image of $`I`, so a span induction
reduces the containment to the absorption itself,
{name}`TauCeti.Huber.PairOfDefinition.locSubring_mul_idealOfDefinition_mem_adjoin_plus`. -/
theorem locIdealImage_one_le_adjoin_plus (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S] :
    locIdealImage P T s S 1 ≤
      (Algebra.adjoin Aplus
        (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring.toAddSubgroup := by
  set E := Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))
  -- The span induction carries a `D`-coefficient `c` along, so that the `smul` step can move a
  -- fresh coefficient into it; every generator is absorbed by the previous theorem.
  have hJ : ∀ d ∈ locIdeal P T s S ^ 1, ∀ c : locSubring P T s S,
      ((c * d : locSubring P T s S) : S) ∈ E := by
    intro d hd
    rw [locIdeal_pow_eq_span, pow_one] at hd
    induction hd using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      intro c
      rw [MulMemClass.coe_mul, toLocSubring_apply]
      exact locSubring_mul_idealOfDefinition_mem_adjoin_plus P Aplus hIplus T s S c.property hi
    | zero =>
      intro c
      rw [mul_zero, ZeroMemClass.coe_zero]
      exact zero_mem E
    | add y z _ _ hy hz =>
      intro c
      rw [mul_add, AddMemClass.coe_add]
      exact add_mem (hy c) (hz c)
    | smul r y _ hy =>
      intro c
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (c * r)
  intro x hx
  obtain ⟨d, hd, rfl⟩ := (mem_locIdealImage_iff P T s S 1).mp hx
  exact Subring.mem_toAddSubgroup.mpr (Subalgebra.mem_toSubring.mpr (one_mul d ▸ hJ d hd 1))

/-- *$`A^+[T/s]` is open in $`A_s`* at the localised topology, as soon as $`A^+` contains the image
of the ideal of definition. This is the openness that $`C`, and then $`A_U^+`, inherit.

The statement is at {name}`locTopology`; a consumer working at the topology of
{name}`locUniformSpace`, the one $`A\langle T/s\rangle` completes, moves it across
{name}`locUniformSpace_toTopologicalSpace`. -/
theorem isOpen_adjoin_plus_toSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locTopology P T s S hden
    IsOpen ((Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring :
      Set S) := by
  let _ := locTopology P T s S hden
  have _ := isTopologicalRing_locTopology P T s S hden
  rw [← Subring.coe_toAddSubgroup]
  -- `A⁺[T/s]` absorbs the first basic neighbourhood of zero, and an additive subgroup containing
  -- an open one is open
  exact AddSubgroup.isOpen_mono (locIdealImage_one_le_adjoin_plus P Aplus hIplus T s S)
    (isOpen_locIdealImage P T s S hden 1)

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- *$`A^+` maps into $`C`*, the integral closure of $`A^+[T/s]` in $`A_s`: an element of $`A^+`
lands in the adjoined subring already, hence in its integral closure. No topology is involved. -/
lemma algebraMap_mem_integralClosure_adjoin_plus (Aplus : Subring A) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S] (a : A) (ha : a ∈ Aplus) :
    algebraMap A S a ∈ (integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦
      (divBy (t : A) s : S))) S).toSubring :=
  Subalgebra.algebraMap_mem _ (⟨_, Subalgebra.algebraMap_mem _ (⟨a, ha⟩ : Aplus)⟩ :
    ↥(Algebra.adjoin Aplus _))

/-- *When $`A^+` consists of power-bounded elements and contains the image of the ideal of
definition, the integral closure of $`A^+[T/s]` in $`A_s` is a ring of integral elements* of the
localised topology: it is open, integrally closed in $`A_s`, and contained in $`(A_s)^\circ`. Those
are the three conditions a Huber pair asks of its plus ring.

The integral closure is taken here in $`A_s`, not in $`A\langle T/s\rangle`;
{forward}`isRingOfIntegralElements_completedPlusSubring` carries the three conditions to the closure
of its image in $`A\langle T/s\rangle`, which is $`A_U^+`. -/
theorem isRingOfIntegralElements_integralClosure_adjoin_plus (P : PairOfDefinition A)
    (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locTopology P T s S hden
    letI := nonarchimedeanRing_locTopology P T s S hden
    IsRingOfIntegralElements
      (integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
        S).toSubring := by
  let _ := locTopology P T s S hden
  have _ := nonarchimedeanRing_locTopology P T s S hden
  set E := Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))
  -- Power-boundedness is decided by `A⁺[T/s]` alone.
  have hpb : E.toSubring ≤ powerBoundedSubring S := fun _ hx ↦
    mem_powerBoundedSubring.mpr (isPowerBounded_of_mem_adjoin_plus P Aplus hAplus T s S hden hx)
  -- `(R := E.toSubring)` is a performance guard, not a typing one: without it the declaration
  -- still elaborates, but tactic execution goes from 0.5s to 1.9s while the unifier searches for
  -- the subring whose integral closure is the goal's.
  exact Pair.isRingOfIntegralElements_integralClosure (R := E.toSubring)
    (isOpen_adjoin_plus_toSubring P Aplus hIplus T s S hden) hpb

/-- *$`C` is open in $`A_s`*, the integral closure of $`A^+[T/s]` in the localisation, as soon as
$`A^+` contains the image of the ideal of definition.

This supplies the openness of $`C` under {lean}`hIplus` alone, which is the form the completion
statements {forward}`isOpen_completedPlusSubring` and
{forward}`isIntegrallyClosedIn_completedPlusSubring` consume;
{name}`isRingOfIntegralElements_integralClosure_adjoin_plus` gives the same openness alongside its
other two conditions, under the power-boundedness hypothesis on {lean}`Aplus` as well. The
conclusion is at the topology of {name}`locUniformSpace`, the one $`A\langle T/s\rangle` completes.
-/
theorem isOpen_integralClosure_adjoin_plus (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    IsOpen ((integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
      S).toSubring : Set S) := by
  let _ := locTopology P T s S hden
  have _ := isTopologicalRing_locTopology P T s S hden
  -- the integral closure of an open subring is open; `C` comes out open at `locTopology`, hence
  -- is moved across `locUniformSpace_toTopologicalSpace`
  exact locUniformSpace_toTopologicalSpace P T s S hden ▸ isOpen_integralClosure_toSubring
    (R := (Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S))).toSubring)
    (isOpen_adjoin_plus_toSubring P Aplus hIplus T s S hden)

-- `C` lies in `(Aₛ)°` for the uniformity's topology: `A⁺[T/s]` does, and `(Aₛ)°` is integrally
-- closed; the fact about `A⁺[T/s]` is stated at `locTopology`, hence moved across
-- `locUniformSpace_toTopologicalSpace`.
private theorem integralClosure_adjoin_plus_le_powerBoundedSubring (P : PairOfDefinition A)
    (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A)
    (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_locUniformSpace P T s S hden
    (integralClosure ↥(Algebra.adjoin Aplus (Set.range fun t : T ↦ (divBy (t : A) s : S)))
      S).toSubring ≤ powerBoundedSubring S := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  exact Subring.integralClosure_subring_le_iff.mpr fun z hz ↦ mem_powerBoundedSubring.mpr <|
    locUniformSpace_toTopologicalSpace P T s S hden ▸
      isPowerBounded_of_mem_adjoin_plus P Aplus hAplus T s S hden hz

/-- *$`A_U^+` lies in $`(A\langle T/s\rangle)^\circ`* as soon as every element of $`A^+` is
power-bounded. This is the power-boundedness condition of
{forward}`isRingOfIntegralElements_completedPlusSubring`, and unlike that theorem it needs no
hypothesis on the ideal of definition: enlarging a plus ring of $`A\langle T/s\rangle` from $`A_U^+`
to $`(A\langle T/s\rangle)^\circ` along it only shrinks the adic spectrum. -/
theorem completedPlusSubring_le_powerBoundedSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    completedPlusSubring P Aplus T s S hden ≤ powerBoundedSubring (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_locUniformSpace P T s S hden
  exact topologicalClosure_map_coeRingHom_le_powerBoundedSubring
    (integralClosure_adjoin_plus_le_powerBoundedSubring P Aplus hAplus T s S hden)

/-- *Every element of $`A_U^+` is power-bounded in $`A\langle T/s\rangle`* as soon as every element
of $`A^+` is power-bounded in {lean}`A`. This is {name}`completedPlusSubring_le_powerBoundedSubring`
read elementwise, which is the shape $`\forall a,\ a \in A^+ \to \operatorname{IsPowerBounded}(a)`
of the power-boundedness hypothesis on a plus ring. -/
theorem isPowerBounded_of_mem_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ ⦃b⦄, b ∈ completedPlusSubring P Aplus T s S hden → IsPowerBounded b := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  exact fun _ hb ↦ mem_powerBoundedSubring.mp
    (completedPlusSubring_le_powerBoundedSubring P Aplus hAplus T s S hden hb)

/-- *$`A_U^+` is open in $`A\langle T/s\rangle`* as soon as $`A^+` contains the image of the ideal
of definition. This is the openness condition of
{forward}`isRingOfIntegralElements_completedPlusSubring`, available here under {lean}`hIplus` alone:
openness makes no reference to $`(A\langle T/s\rangle)^\circ`, so no power-boundedness hypothesis
enters. -/
theorem isOpen_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsOpen (completedPlusSubring P Aplus T s S hden : Set (UniformSpace.Completion S)) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  -- the closure of the image of an open subring is open
  exact UniformSpace.Completion.isOpen_topologicalClosure_map_coeRingHom
    (isOpen_integralClosure_adjoin_plus P Aplus hIplus T s S hden)

/-- *$`A_U^+` is integrally closed in $`A\langle T/s\rangle`* as soon as $`A^+` contains the image
of the ideal of definition — Huber's Lemma 2.4.3(iv) for $`A_U^+`.

This is the integral-closedness condition of
{forward}`isRingOfIntegralElements_completedPlusSubring`, available here under {lean}`hIplus` alone,
with no power-boundedness hypothesis. -/
theorem isIntegrallyClosedIn_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus) (T : Finset A)
    (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    IsIntegrallyClosedIn (completedPlusSubring P Aplus T s S hden)
      (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  -- Huber's Lemma 2.4.3(iv) asks only that `C` be open, and integrally closed in `Aₛ` — which
  -- holds of any integral closure
  exact UniformSpace.Completion.isIntegrallyClosedIn_topologicalClosure_map_coeRingHom
    (isOpen_integralClosure_adjoin_plus P Aplus hIplus T s S hden)

/-- *$`(A\langle T/s\rangle, A_U^+)` is a Huber pair*: when $`A^+` consists of power-bounded
elements and contains the image of the ideal of definition, $`A_U^+` is a ring of integral elements
of $`A\langle T/s\rangle`.

The three conditions are {name}`isOpen_completedPlusSubring`,
{name}`isIntegrallyClosedIn_completedPlusSubring` and
{name}`completedPlusSubring_le_powerBoundedSubring`, each of which is available separately under the
hypothesis it actually uses: the first two under {lean}`hIplus` alone, the third under
{lean}`hAplus` alone. Every ring of integral elements $`A^+` of {lean}`A` satisfies both hypotheses:
{lean}`hAplus` is {name}`TauCeti.Huber.IsRingOfIntegralElements.le_powerBoundedSubring`, and
{lean}`hIplus` follows from
{name}`TauCeti.Huber.IsRingOfIntegralElements.mem_of_isTopologicallyNilpotent` applied to
{name}`TauCeti.Huber.PairOfDefinition.isTopologicallyNilpotent_of_mem_idealOfDefinition`. -/
theorem isRingOfIntegralElements_completedPlusSubring (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    IsRingOfIntegralElements (completedPlusSubring P Aplus T s S hden) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  exact ⟨isOpen_completedPlusSubring P Aplus hIplus T s S hden,
    isIntegrallyClosedIn_completedPlusSubring P Aplus hIplus T s S hden,
    completedPlusSubring_le_powerBoundedSubring P Aplus hAplus T s S hden⟩

end Topological

end PairOfDefinition

end TauCeti.Huber
