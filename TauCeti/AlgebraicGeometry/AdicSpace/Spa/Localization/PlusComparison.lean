/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.HuberPair
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.PresentationIndependence
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph
import TauCeti.RingTheory.Subring.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison map of a containment of rational subsets is a map of Huber pairs

For a containment $`R(T'/s') \subseteq R(T/s)` of rational subsets of $`\operatorname{Spa}(A, A^+)`,
{name}`TauCeti.ValuationSpectrum.ringHomOfRationalSubsetSubset` is the unique continuous ring
homomorphism $`\sigma : A\langle T/s\rangle \to A\langle T'/s'\rangle` compatible with the structure
maps from $`A`. This file makes it a map of _Huber pairs_: $`\sigma` carries $`A_U^+` into
$`A_{U'}^+`, so it induces a map of adic spectra

```
Spa (A⟨T'/s'⟩, A_U'⁺) → Spa (A⟨T/s⟩, A_U⁺)
```

in the other direction, and under the identifications of Wedhorn's Proposition 8.2(2) that map is
the inclusion $`R(T'/s') \subseteq R(T/s)`.

Downstream, this is the stability of the plus structure under restriction to a smaller rational
subset. The plus rings $`A_U^+` are built one rational subset at a time, and the results here relate
two of them along a containment: $`\sigma` carries $`A_U^+` into $`A_{U'}^+`. That is the form taken
by the condition "power-bounded, with all values $`\le 1`" on sections of the structure presheaf,
whose restriction maps along $`R(T'/s') \subseteq R(T/s)` land in the plus ring of the smaller
subset, so that the sub-presheaf $`\mathcal{O}_X^+` they cut out is a presheaf of rings; and it is
the upgrade of $`\sigma` from a map of rings to a map of Huber pairs that makes
$`\operatorname{comap}(\sigma)` a map of adic spectra.

## Main definitions

All names below are in the {name}`TauCeti.ValuationSpectrum` namespace.

* {forward (full := TauCeti.ValuationSpectrum.pairHomOfRationalSubsetSubset)}`pairHomOfRationalSubsetSubset`:
  the comparison map as a morphism of Huber pairs
  $`(A\langle T/s\rangle, A_U^+) \to (A\langle T'/s'\rangle, A_{U'}^+)`. The map of adic spectra is
  {name}`TauCeti.Huber.Pair.Hom.spaComap` of this morphism; that generic construction and its API
  are used directly, with no specialised wrapper.

## Main results

* {forward (full := TauCeti.ValuationSpectrum.comap_ringHomOfRationalSubsetSubset_mem_spa)}`comap_ringHomOfRationalSubsetSubset_mem_spa`:
  pullback along the comparison map takes points of
  $`\operatorname{Spa}(A\langle T'/s'\rangle, A_{U'}^+)` to points of
  $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+)`.
* {forward (full := TauCeti.ValuationSpectrum.ringHomOfRationalSubsetSubset_mem_completedPlusSubring)}`ringHomOfRationalSubsetSubset_mem_completedPlusSubring`:
  the comparison map carries $`A_U^+` into $`A_{U'}^+`, so it is a map of Huber pairs.
* {forward (full := TauCeti.ValuationSpectrum.map_completedPlusSubring_presentationRingEquivOfEq)}`map_completedPlusSubring_presentationRingEquivOfEq`:
  {name (full := TauCeti.ValuationSpectrum.presentationRingEquivOfEq)}`presentationRingEquivOfEq`
  carries $`A_U^+` onto $`A_{U'}^+` for two presentations of the same rational subset.
* {forward (full := TauCeti.ValuationSpectrum.pairHomOfRationalSubsetSubset_toRingHom)}`pairHomOfRationalSubsetSubset_toRingHom`:
  the underlying ring homomorphism of the morphism of Huber pairs is the comparison map.
* {forward (full := TauCeti.ValuationSpectrum.pairHomOfRationalSubsetSubset_self)}`pairHomOfRationalSubsetSubset_self`,
  {forward (full := TauCeti.ValuationSpectrum.pairHomOfRationalSubsetSubset_comp)}`pairHomOfRationalSubsetSubset_comp`:
  the morphisms of Huber pairs are functorial in the containment — the morphism of a rational
  subset with itself is the identity, and the morphism of a composite containment is the composite
  of the two morphisms.
* {forward (full := TauCeti.ValuationSpectrum.spaCompletedLocalizationHomeomorph_spaComap_pairHomOfRationalSubsetSubset)}`spaCompletedLocalizationHomeomorph_spaComap_pairHomOfRationalSubsetSubset`:
  across the homeomorphisms $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+) \simeq_t R(T/s)`, the
  induced map of adic spectra is the inclusion $`R(T'/s') \subseteq R(T/s)`.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Propositions 8.2 and 7.52.
-/

public section

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition UniformSpace

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]

/-- *Pullback along the comparison map lands in the adic spectrum of $`A\langle T/s\rangle`.* For a
containment $`R(T'/s') \subseteq R(T/s)` of rational subsets, every point of
$`\operatorname{Spa}(A\langle T'/s'\rangle, A_{U'}^+)` pulls back along the comparison map
$`\sigma : A\langle T/s\rangle \to A\langle T'/s'\rangle` to a point of
$`\operatorname{Spa}(A\langle T/s\rangle, A_U^+)`. -/
theorem comap_ringHomOfRationalSubsetSubset_mem_spa (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ w ∈ spa (completedPlusSubring P Aplus T' s' S' hden'),
      comap (ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub) w ∈
        spa (completedPlusSubring P Aplus T s S hden) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  intro w hw
  have hσ := ringHomOfRationalSubsetSubset_comp_toCompletionLoc P Aplus hAplus T s S hden T' s' S'
    hden' hsub
  refine comap_mem_spa_completedPlusSubring P Aplus T s S hden _
    (continuous_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub)
    ((mem_spa_iff _ _).mp hw).1 ?_
  rw [hσ]
  exact hsub (by simpa using spaComapLoc_mem_rationalSubset P Aplus T' s' S' hden' ⟨w, hw⟩)

/-- *The comparison map is a map of Huber pairs* (Wedhorn's Proposition 8.2(1)): for a containment
$`R(T'/s') \subseteq R(T/s)` of rational subsets, the comparison map
$`\sigma : A\langle T/s\rangle \to A\langle T'/s'\rangle` carries $`A_U^+` into $`A_{U'}^+`.
Together with {name}`continuous_ringHomOfRationalSubsetSubset` this makes $`\sigma` a morphism of
complete Huber pairs $`(A\langle T/s\rangle, A_U^+) \to (A\langle T'/s'\rangle, A_{U'}^+)`. -/
theorem ringHomOfRationalSubsetSubset_mem_completedPlusSubring (P : PairOfDefinition A)
    (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ f ∈ completedPlusSubring P Aplus T s S hden,
      ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub f ∈
        completedPlusSubring P Aplus T' s' S' hden' := by
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P T' s' S' hden'
  have hB := isRingOfIntegralElements_completedPlusSubring P Aplus hIplus hAplus T' s' S' hden'
  refine fun f hf ↦ hB.mem_of_forall_vle_one fun w hw ↦ ?_
  simpa only [comap_vle, map_one] using
    ((mem_spa_iff _ _).mp (comap_ringHomOfRationalSubsetSubset_mem_spa P Aplus hAplus
      T s S hden T' s' S' hden' hsub w hw)).2 f hf

/-- *Presentation independence preserves {name}`completedPlusSubring`.* For two presentations of the
same rational subset of $`\operatorname{Spa}(A, A^+)`, {name}`presentationRingEquivOfEq` maps the
completed plus subring of the first onto that of the second. -/
theorem map_completedPlusSubring_presentationRingEquivOfEq (P : PairOfDefinition A)
    (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (heq : rationalSubset Aplus T s = rationalSubset Aplus T' s') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    (completedPlusSubring P Aplus T s S hden).map
        (presentationRingEquivOfEq P Aplus hAplus T s S hden T' s' S' hden' heq).toRingHom =
      completedPlusSubring P Aplus T' s' S' hden' := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  let e := presentationRingEquivOfEq P Aplus hAplus T s S hden T' s' S' hden' heq
  have he_fwd : (e : Completion S →+* Completion S') =
      ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' heq.ge :=
    eq_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' heq.ge _
      (continuous_presentationRingEquivOfEq P Aplus hAplus T s S hden T' s' S' hden' heq)
      (presentationRingEquivOfEq_coe_comp_toCompletionLoc P Aplus hAplus T s S hden T' s' S' hden'
        heq)
  have he_inv : (e.symm : Completion S' →+* Completion S) =
      ringHomOfRationalSubsetSubset P Aplus hAplus T' s' S' hden' T s S hden heq.le :=
    eq_ringHomOfRationalSubsetSubset P Aplus hAplus T' s' S' hden' T s S hden heq.le _
      (continuous_presentationRingEquivOfEq_symm P Aplus hAplus T s S hden T' s' S' hden' heq)
      (presentationRingEquivOfEq_symm_coe_comp_toCompletionLoc P Aplus hAplus T s S hden T' s' S'
        hden' heq)
  refine Subring.map_equiv_eq_of_le_comap e (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rw [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, he_fwd]
    exact ringHomOfRationalSubsetSubset_mem_completedPlusSubring P Aplus hIplus hAplus
      T s S hden T' s' S' hden' heq.ge x hx
  · rw [Subring.mem_comap, RingEquiv.toRingHom_eq_coe, he_inv]
    exact ringHomOfRationalSubsetSubset_mem_completedPlusSubring P Aplus hIplus hAplus
      T' s' S' hden' T s S hden heq.le y hy

/-- *The comparison map as a morphism of Huber pairs* (Wedhorn's Proposition 8.2(1)): the comparison
map $`\sigma : A\langle T/s\rangle \to A\langle T'/s'\rangle` of a containment
$`R(T'/s') \subseteq R(T/s)`, bundled with its continuity and with
{name}`ringHomOfRationalSubsetSubset_mem_completedPlusSubring` as a morphism
$`(A\langle T/s\rangle, A_U^+) \to (A\langle T'/s'\rangle, A_{U'}^+)` of Huber pairs.

The two Huber pairs are the plus rings {name}`completedPlusSubring` together with
{name}`TauCeti.Huber.PairOfDefinition.isRingOfIntegralElements_completedPlusSubring`; that is what
{lean}`hIplus` pays for, since it is the hypothesis making $`A_U^+` open.
{forward}`pairHomOfRationalSubsetSubset_toRingHom` recovers $`\sigma`, and
{name}`TauCeti.Huber.Pair.Hom.spaComap` of this morphism is the induced map
$`\operatorname{Spa}(A\langle T'/s'\rangle, A_{U'}^+) \to \operatorname{Spa}(A\langle T/s\rangle, A_U^+)`,
with the generic {name}`spaComap` API — its value, continuity and functoriality lemmas — applying to
it unchanged. -/
noncomputable def pairHomOfRationalSubsetSubset (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    letI := isHuberRing_completion_locTopology P T' s' S' hden'
    Huber.Pair.Hom
      ⟨completedPlusSubring P Aplus T s S hden,
        isRingOfIntegralElements_completedPlusSubring P Aplus hIplus hAplus T s S hden⟩
      ⟨completedPlusSubring P Aplus T' s' S' hden',
        isRingOfIntegralElements_completedPlusSubring P Aplus hIplus hAplus T' s' S' hden'⟩ :=
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  letI := isHuberRing_completion_locTopology P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
  letI := isHuberRing_completion_locTopology P T' s' S' hden'
  { toRingHom := ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub
    continuous_toRingHom :=
      continuous_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub
    map_mem_plus := ringHomOfRationalSubsetSubset_mem_completedPlusSubring P Aplus hIplus hAplus
      T s S hden T' s' S' hden' hsub }

/-- The underlying ring homomorphism of {name}`pairHomOfRationalSubsetSubset` is the comparison map.
-/
@[simp]
theorem pairHomOfRationalSubsetSubset_toRingHom (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    letI := isHuberRing_completion_locTopology P T' s' S' hden'
    (pairHomOfRationalSubsetSubset P Aplus hIplus hAplus T s S hden T' s' S' hden' hsub).toRingHom =
      ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub := (rfl)

/-- *The morphism of a rational subset with itself is the identity* (Wedhorn's Proposition
8.2(1)): for the containment $`R(T/s) \subseteq R(T/s)`, the morphism of Huber pairs
{name}`pairHomOfRationalSubsetSubset` is {name}`TauCeti.Huber.Pair.Hom.id`. -/
@[simp]
theorem pairHomOfRationalSubsetSubset_self (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    pairHomOfRationalSubsetSubset P Aplus hIplus hAplus T s S hden T s S hden subset_rfl =
      Huber.Pair.Hom.id _ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  refine Huber.Pair.Hom.ext ?_
  simp only [pairHomOfRationalSubsetSubset_toRingHom, Huber.Pair.Hom.toRingHom_id]
  -- the identity is continuous and fixes the structure map, so uniqueness identifies it with the
  -- comparison map of `R(T/s) ⊆ R(T/s)`
  exact (eq_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T s S hden subset_rfl
    (RingHom.id _) continuous_id (RingHom.id_comp _)).symm

/-- *The composite morphism is the morphism of the composite containment* (Wedhorn's Proposition
8.2(1)): for containments $`R(T''/s'') \subseteq R(T'/s') \subseteq R(T/s)` of rational subsets,
{name}`TauCeti.Huber.Pair.Hom.comp` of the morphisms of the two containments is
{name}`pairHomOfRationalSubsetSubset` of the composite containment. Together with
{name}`pairHomOfRationalSubsetSubset_self` this makes the comparison morphisms a functorial system
of restriction maps on rational subsets.

The composite is the left-hand side, matching {name}`Set.inclusion_comp_inclusion`: that orientation
collapses a composite to a single morphism, and it is the only one {tactic}`simp` can use, since the
intermediate presentation {lean}`S'` is visible on this side but occurs on the other only inside the
containment proof {lean}`hsub'.trans hsub`. -/
@[simp]
theorem pairHomOfRationalSubsetSubset_comp (P : PairOfDefinition A) (Aplus : Subring A)
    (hIplus : ∀ j : P.ringOfDefinition, j ∈ P.idealOfDefinition → (j : A) ∈ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') (T'' : Finset A) (s'' : A) (S'' : Type*)
    [CommRing S''] [Algebra A S''] [IsLocalization.Away s'' S'']
    (hden'' : HasDenominatorPower P T'' s'' S'')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s)
    (hsub' : rationalSubset Aplus T'' s'' ⊆ rationalSubset Aplus T' s') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    letI := isHuberRing_completion_locTopology P T' s' S' hden'
    letI := locUniformSpace P T'' s'' S'' hden''
    letI := isUniformAddGroup_locUniformSpace P T'' s'' S'' hden''
    letI := isTopologicalRing_locUniformSpace P T'' s'' S'' hden''
    letI := isHuberRing_completion_locTopology P T'' s'' S'' hden''
    (pairHomOfRationalSubsetSubset P Aplus hIplus hAplus T' s' S' hden' T'' s'' S'' hden''
          hsub').comp
        (pairHomOfRationalSubsetSubset P Aplus hIplus hAplus T s S hden T' s' S' hden' hsub) =
      pairHomOfRationalSubsetSubset P Aplus hIplus hAplus T s S hden T'' s'' S'' hden''
        (hsub'.trans hsub) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  let _ := locUniformSpace P T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P T' s' S' hden'
  let _ := locUniformSpace P T'' s'' S'' hden''
  have _ := isUniformAddGroup_locUniformSpace P T'' s'' S'' hden''
  have _ := isTopologicalRing_locUniformSpace P T'' s'' S'' hden''
  have _ := isHuberRing_completion_locTopology P T'' s'' S'' hden''
  refine Huber.Pair.Hom.ext ?_
  simp only [pairHomOfRationalSubsetSubset_toRingHom, Huber.Pair.Hom.toRingHom_comp]
  -- the composite is continuous, so uniqueness identifies it with the comparison map of
  -- `R(T''/s'') ⊆ R(T/s)` once it is compatible with the structure map
  refine (eq_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T'' s'' S'' hden''
    (hsub'.trans hsub)
    ((ringHomOfRationalSubsetSubset P Aplus hAplus T' s' S' hden' T'' s'' S'' hden'' hsub').comp
      (ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub))
    ((continuous_ringHomOfRationalSubsetSubset P Aplus hAplus T' s' S' hden' T'' s'' S'' hden''
      hsub').comp
      (continuous_ringHomOfRationalSubsetSubset P Aplus hAplus T s S hden T' s' S' hden' hsub))
    ?_)
  -- reassociate, then the structure-map compatibility of each of the two comparison maps
  rw [RingHom.comp_assoc, ringHomOfRationalSubsetSubset_comp_toCompletionLoc,
    ringHomOfRationalSubsetSubset_comp_toCompletionLoc]

/-- *The induced map of adic spectra is the inclusion of rational subsets.* Across the
homeomorphisms $`\operatorname{Spa}(A\langle T/s\rangle, A_U^+) \simeq_t R(T/s)` of Wedhorn's
Proposition 8.2(2), the map {name}`TauCeti.Huber.Pair.Hom.spaComap` of
{name}`pairHomOfRationalSubsetSubset` is the inclusion $`R(T'/s') \subseteq R(T/s)`. -/
theorem spaCompletedLocalizationHomeomorph_spaComap_pairHomOfRationalSubsetSubset
    (P : PairOfDefinition A)
    (Aplus : Subring A) (hP : P.ringOfDefinition ≤ Aplus)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (T : Finset A) (s : A) (S : Type*) [CommRing S]
    [Algebra A S] [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S) (T' : Finset A)
    (s' : A) (S' : Type*) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (hsub : rationalSubset Aplus T' s' ⊆ rationalSubset Aplus T s) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    letI := isHuberRing_completion_locTopology P T' s' S' hden'
    ∀ w : spa (completedPlusSubring P Aplus T' s' S' hden'),
      spaCompletedLocalizationHomeomorph P Aplus hP T s S hden
          ((pairHomOfRationalSubsetSubset P Aplus (fun j _ ↦ hP j.property) hAplus T s S hden
            T' s' S' hden' hsub).spaComap w) =
        Set.inclusion (Set.preimage_mono (f := Subtype.val) hsub)
          (spaCompletedLocalizationHomeomorph P Aplus hP T' s' S' hden' w) := by
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P T' s' S' hden'
  refine fun w ↦ Subtype.ext (Subtype.ext ?_)
  simp only [spaCompletedLocalizationHomeomorph_apply, spaLocToRationalSubset_val,
    spaComapLoc_val, Huber.Pair.Hom.spaComap_val, pairHomOfRationalSubsetSubset_toRingHom]
  rw [← Function.comp_apply (f := comap (toCompletionLoc P T s S hden)), ← comap_comp,
    ringHomOfRationalSubsetSubset_comp_toCompletionLoc]

end TauCeti.ValuationSpectrum
