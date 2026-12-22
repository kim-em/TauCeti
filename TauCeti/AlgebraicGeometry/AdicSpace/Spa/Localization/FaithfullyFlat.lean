/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.Basic
public import TauCeti.RingTheory.Huber.LocalizationTopology.Pi
public import TauCeti.RingTheory.Huber.Pair
public import TauCeti.RingTheory.Huber.StronglyNoetherian

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.Proper
import TauCeti.RingTheory.Huber.LocalizationTopology.Laurent.Flat
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import scripts.DocRoles

set_option doc.verso true

/-!
# Faithful flatness of a rational cover

*Wedhorn's Corollary 8.32*: let $`A` be a complete Hausdorff strongly noetherian Tate ring and let
the rational subsets $`R(T_i/s_i)` of a finite family cover $`\operatorname{Spa}(A, A^+)`. Then the
map $`A \to \prod_i A\langle T_i/s_i\rangle` into the product of the rational localisations is
faithfully flat, and in particular injective.

Each factor is flat by {name}`TauCeti.Huber.PairOfDefinition.flat_toCompletionLoc`. For
faithfulness, a maximal ideal of $`A` is the support of a point of $`\operatorname{Spa}(A, A^+)`
({name}`TauCeti.ValuationSpectrum.exists_mem_spa_supp_eq_of_isMaximal`). That point lies in some
$`R(T_i/s_i)`, and its support stays proper in $`A\langle T_i/s_i\rangle` by
{name}`TauCeti.ValuationSpectrum.map_supp_toCompletionLoc_ne_top`. These are the two hypotheses of
{name}`RingHom.FaithfullyFlat.pi_of_exists_map_ne_top`, the faithful-flatness criterion for a finite
product of flat ring homomorphisms.

## Main results

* {forward}`TauCeti.ValuationSpectrum.faithfullyFlat_pi_toCompletionLoc`: the map into the product
  over a finite rational cover is faithfully flat.
* {forward}`TauCeti.ValuationSpectrum.pi_toCompletionLoc_injective`: that map is injective.
* {forward}`TauCeti.ValuationSpectrum.faithfullyFlat_rationalLocalizationPiHom_of_span_eq_top` and
  {forward}`TauCeti.ValuationSpectrum.rationalLocalizationPiHom_injective_of_span_eq_top`: the same
  for the standard rational cover $`(R(T/t))_{t \in T}` of a set $`T` generating the unit ideal.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Corollary 8.32.

## Provenance

AINTLIB ([github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0), branch
[dev/adic-spaces][AINTLIB-branch] at commit
[37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c][AINTLIB-37bbdae], was consulted. Its file
[projects/AdicSpaces/Adic spaces/Cor832.lean][AINTLIB-Cor832] proves the maximal-ideal criterion
for a finite product of flat algebras
([faithfullyFlat\_pi\_of\_maximal\_ne\_top][AINTLIB-Cor832-154]) and states the corollary with chart
flatness and prime lifting as hypotheses. [AuditCleanWrappers.lean][AINTLIB-AuditClean]
([cor\_8\_32\_clean\_proof][AINTLIB-AuditClean-80]) discharges these for its presheaf values by
lifting primes to points of $`\operatorname{Spa}`, through lemmas that are still sorried there. The
argument here has the same shape, but its inputs are Tau Ceti's own flatness and support lemmas,
and no code is ported.

[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-37bbdae]: https://github.com/CBirkbeck/AINTLIB/tree/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c
[AINTLIB-branch]: https://github.com/CBirkbeck/AINTLIB/tree/dev/adic-spaces
[AINTLIB-Cor832]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/Cor832.lean
[AINTLIB-Cor832-154]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/Cor832.lean#L154
[AINTLIB-AuditClean]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/AuditCleanWrappers.lean
[AINTLIB-AuditClean-80]: https://github.com/CBirkbeck/AINTLIB/blob/37bbdaeb9ad9e3bc9f0d660feadc2779e455a91c/projects/AdicSpaces/Adic%20spaces/AuditCleanWrappers.lean#L80
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] [IsTateRing A] [IsStronglyNoetherian A]

/-- *Wedhorn's Corollary 8.32, faithful flatness.* If the rational subsets $`R(T_i/s_i)` of a finite
family cover $`\operatorname{Spa}(A, A^+)`, then the map $`A \to \prod_i A\langle T_i/s_i\rangle`
into the product of the rational localisations is faithfully flat. Here {lean}`A` is a complete
Hausdorff strongly noetherian Tate ring, and $`A^+` is a ring of integral elements containing the
chosen ring of definition. For the standard rational cover of a set generating the unit ideal, where
no $`A^+` has to be chosen, see {forward}`faithfullyFlat_rationalLocalizationPiHom_of_span_eq_top`.
-/
theorem faithfullyFlat_pi_toCompletionLoc (P : PairOfDefinition A) (Aplus : Subring A)
    (hplus : IsRingOfIntegralElements Aplus) (hP : P.ringOfDefinition ≤ Aplus) {ι : Type*}
    [Finite ι] (T : ι → Finset A) (s : ι → A) (S : ι → Type*) [∀ i, CommRing (S i)]
    [∀ i, Algebra A (S i)] [∀ i, IsLocalization.Away (s i) (S i)]
    (hden : ∀ i, HasDenominatorPower P (T i) (s i) (S i))
    (hcov : spa Aplus ⊆ ⋃ i, rationalSubset Aplus (T i) (s i)) :
    letI : ∀ i, UniformSpace (S i) := fun i ↦ locUniformSpace P (T i) (s i) (S i) (hden i)
    letI : ∀ i, IsUniformAddGroup (S i) := fun i ↦
      isUniformAddGroup_locUniformSpace P (T i) (s i) (S i) (hden i)
    letI : ∀ i, IsTopologicalRing (S i) := fun i ↦
      isTopologicalRing_locUniformSpace P (T i) (s i) (S i) (hden i)
    (RingHom.pi fun i ↦ toCompletionLoc P (T i) (s i) (S i) (hden i)).FaithfullyFlat := by
  -- the uniformities are explicit in the goal; the completions need these instances to be rings
  have _ (i : ι) := isUniformAddGroup_locUniformSpace P (T i) (s i) (S i) (hden i)
  have _ (i : ι) := isTopologicalRing_locUniformSpace P (T i) (s i) (S i) (hden i)
  -- every factor is flat, so it remains to keep each maximal ideal proper in some factor
  refine RingHom.FaithfullyFlat.pi_of_exists_map_ne_top
    (fun i ↦ flat_toCompletionLoc P (T i) (s i) (S i) (hden i)) fun m hm ↦ ?_
  -- `m` is the support of a point of `Spa(A, A⁺)`, which lies in some `R(Tᵢ/sᵢ)`
  obtain ⟨v, hv, rfl⟩ := exists_mem_spa_supp_eq_of_isMaximal Aplus hplus m
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hv)
  exact ⟨i, map_supp_toCompletionLoc_ne_top P Aplus hP (T i) (s i) (S i) (hden i) hi⟩

/-- *Wedhorn's Corollary 8.32, injectivity.* If the rational subsets $`R(T_i/s_i)` of a finite
family cover $`\operatorname{Spa}(A, A^+)`, then the map $`A \to \prod_i A\langle T_i/s_i\rangle` is
injective. It is even faithfully flat ({name}`faithfullyFlat_pi_toCompletionLoc`); for the standard
rational cover of a set generating the unit ideal, see
{forward}`rationalLocalizationPiHom_injective_of_span_eq_top`. -/
theorem pi_toCompletionLoc_injective (P : PairOfDefinition A) (Aplus : Subring A)
    (hplus : IsRingOfIntegralElements Aplus) (hP : P.ringOfDefinition ≤ Aplus) {ι : Type*}
    [Finite ι] (T : ι → Finset A) (s : ι → A) (S : ι → Type*) [∀ i, CommRing (S i)]
    [∀ i, Algebra A (S i)] [∀ i, IsLocalization.Away (s i) (S i)]
    (hden : ∀ i, HasDenominatorPower P (T i) (s i) (S i))
    (hcov : spa Aplus ⊆ ⋃ i, rationalSubset Aplus (T i) (s i)) :
    letI : ∀ i, UniformSpace (S i) := fun i ↦ locUniformSpace P (T i) (s i) (S i) (hden i)
    letI : ∀ i, IsUniformAddGroup (S i) := fun i ↦
      isUniformAddGroup_locUniformSpace P (T i) (s i) (S i) (hden i)
    letI : ∀ i, IsTopologicalRing (S i) := fun i ↦
      isTopologicalRing_locUniformSpace P (T i) (s i) (S i) (hden i)
    Function.Injective (RingHom.pi fun i ↦ toCompletionLoc P (T i) (s i) (S i) (hden i)) := by
  -- the uniformities are explicit in the goal; the completions need these instances to be rings
  have _ (i : ι) := isUniformAddGroup_locUniformSpace P (T i) (s i) (S i) (hden i)
  have _ (i : ι) := isTopologicalRing_locUniformSpace P (T i) (s i) (S i) (hden i)
  exact (faithfullyFlat_pi_toCompletionLoc P Aplus hplus hP T s S hden hcov).injective

/-- *Corollary 8.32 for a standard rational cover.* When {lean}`T` generates the unit ideal, the
structure map $`A \to \prod_{t \in T} A\langle T/t\rangle` into the family of rational localisations
is faithfully flat. This is {name}`faithfullyFlat_pi_toCompletionLoc` for the family
$`(R(T/t))_{t \in T}`; the unit-ideal condition on {lean}`T` takes the place of its ring of integral
elements $`A^+` and covering hypothesis. -/
theorem faithfullyFlat_rationalLocalizationPiHom_of_span_eq_top (P : PairOfDefinition A)
    {T : Finset A} (hT : Ideal.span (T : Set A) = ⊤) (S : ∀ _ : T, Type*) [∀ t : T, CommRing (S t)]
    [∀ t : T, Algebra A (S t)] [∀ t : T, IsLocalization.Away (t : A) (S t)]
    (hden : ∀ t : T, HasDenominatorPower P T (t : A) (S t)) :
    letI : ∀ t : T, UniformSpace (S t) := fun t ↦ locUniformSpace P T (t : A) (S t) (hden t)
    letI : ∀ t : T, IsUniformAddGroup (S t) := fun t ↦
      isUniformAddGroup_locUniformSpace P T (t : A) (S t) (hden t)
    letI : ∀ t : T, IsTopologicalRing (S t) := fun t ↦
      isTopologicalRing_locUniformSpace P T (t : A) (S t) (hden t)
    (rationalLocalizationPiHom P T S hden).FaithfullyFlat := by
  -- take the Huber pair `(A, A°)`: its ring of integral elements contains the ring of definition,
  -- and its rational subsets `R(T/t)` cover `Spa(A, A°)` because `T` generates the unit ideal
  convert faithfullyFlat_pi_toCompletionLoc P _ (Pair.powerBounded A).isRingOfIntegralElements
    (Pair.powerBounded_plus (A := A) ▸ P.le_powerBoundedSubring) (fun _ ↦ T) (↑) S hden
    ((spa_eq_biUnion_rationalSubset_of_span_eq_top _ hT).trans iSup_subtype').le using 1
  exact RingHom.ext fun a ↦ funext (rationalLocalizationPiHom_apply P T S hden a)

/-- *Corollary 8.32 for a standard rational cover, injectivity.* When {lean}`T` generates the unit
ideal, the structure map $`A \to \prod_{t \in T} A\langle T/t\rangle` is injective. It is even
faithfully flat ({name}`faithfullyFlat_rationalLocalizationPiHom_of_span_eq_top`); for an arbitrary
finite rational cover of $`\operatorname{Spa}(A, A^+)`, see {name}`pi_toCompletionLoc_injective`. -/
theorem rationalLocalizationPiHom_injective_of_span_eq_top (P : PairOfDefinition A) {T : Finset A}
    (hT : Ideal.span (T : Set A) = ⊤) (S : ∀ _ : T, Type*) [∀ t : T, CommRing (S t)]
    [∀ t : T, Algebra A (S t)] [∀ t : T, IsLocalization.Away (t : A) (S t)]
    (hden : ∀ t : T, HasDenominatorPower P T (t : A) (S t)) :
    letI : ∀ t : T, UniformSpace (S t) := fun t ↦ locUniformSpace P T (t : A) (S t) (hden t)
    letI : ∀ t : T, IsUniformAddGroup (S t) := fun t ↦
      isUniformAddGroup_locUniformSpace P T (t : A) (S t) (hden t)
    letI : ∀ t : T, IsTopologicalRing (S t) := fun t ↦
      isTopologicalRing_locUniformSpace P T (t : A) (S t) (hden t)
    Function.Injective (rationalLocalizationPiHom P T S hden) := by
  -- the uniformities are explicit in the goal; the completions need these instances to be rings
  have _ (t : T) := isUniformAddGroup_locUniformSpace P T t (S t) (hden t)
  have _ (t : T) := isTopologicalRing_locUniformSpace P T t (S t) (hden t)
  exact (faithfullyFlat_rationalLocalizationPiHom_of_span_eq_top P hT S hden).injective

end TauCeti.ValuationSpectrum

end
