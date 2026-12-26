/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Pair
public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
import scripts.DocRoles

set_option doc.verso true

/-!
# Base change of rational localisations along a ring homomorphism

Let $`f : A \to B` be a continuous homomorphism of topological rings with pairs of definition $`P`
and $`P'`, let $`(T, s)` present a rational localisation $`A\langle T/s\rangle` of $`A`, and let
$`(T', f(s))` present one of $`B` whose numerators contain $`f(T)`. The universal property of
$`A\langle T/s\rangle` (Wedhorn, Proposition and Definition 5.51) extends $`f` uniquely to a
continuous ring homomorphism

```
A⟨T/s⟩ → B⟨T'/f(s)⟩
```

compatible with the structure maps
({forward (full := TauCeti.Huber.PairOfDefinition.completionLocMap)}`completionLocMap`). On the
image of $`A[1/s]` it is the map of localisations $`A[1/s] \to B[1/f(s)]`, so it carries $`A^+[T/s]`
into $`B^+[T'/f(s)]` whenever $`f` carries $`A^+` into $`B^+`. Passing to integral closures and
closures, it carries the plus ring $`A_U^+` into $`B_V^+`, which makes it a morphism of rational
localisation pairs
({forward (full := TauCeti.Huber.PairOfDefinition.completionLocPairMap)}`completionLocPairMap`).

The target is localised at any $`s'` together with a proof of $`f(s) = s'`, rather than at the term
$`f(s)` itself. The identity and composition laws then hold as stated, without needing
$`\operatorname{id}(s)` or $`(g \circ f)(s)` to reduce definitionally to $`s` or $`g(f(s))`.

For $`T'` with underlying set $`f(T)`, the rational subset $`R(T'/f(s))` of
$`\operatorname{Spa}(B, B^+)` is the preimage of $`R(T/s) \subseteq \operatorname{Spa}(A, A^+)`
(Wedhorn, Lemma 7.46(3)), so this is the map between the coordinate rings of a rational open and of
its preimage. Over a Huber base it preserves topological finite type:
{name (scope := "TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType")}`TauCeti.Huber.PairOfDefinition.isTopologicallyFiniteType_completionLocPairMap`
in {module -checked}`TauCeti.RingTheory.Huber.LocalizationTopology.FiniteType`.

For the concrete localisations {name}`Localization.Away` $`s` of presentations,
the universal property here also underlies
{name (scope := "TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.BaseChange")}`TauCeti.Huber.PairOfDefinition.Presentation.mapHom`,
the same map as a morphism of complete separated topological rings, used for the structure presheaf.
Here the localisations $`S` and $`S'` are arbitrary, as for
{name}`TauCeti.Huber.PairOfDefinition.rationalLocalizationPair`, and the map carries the plus rings.

Along the completion map {forward_lean}`A → Â` the base change is an isomorphism of topological
rings $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` when the numerators $`T'` of
{forward_lean}`Â` are exactly the images of those of $`A`: the universal property of
$`\hat{A}\langle T'/s\rangle` extends the structure map $`A \to A\langle T/s\rangle`, continued
across {forward_lean}`Â`, to a continuous inverse. So a rational localisation of $`A` depends only
on the completion of $`A`.

## Main definitions

* {forward}`TauCeti.Huber.PairOfDefinition.completionLocMap`: the base change
  a ring homomorphism $`A\langle T/s\rangle \to B\langle T'/f(s)\rangle`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocPairMap`: the base change as a morphism of
  rational localisation pairs $`(A\langle T/s\rangle, A_U^+) \to (B\langle T'/f(s)\rangle, B_V^+)`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocCompletionEquiv`: the isomorphism
  $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` given by the base change along the
  completion map, continuous in both directions.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_comp_toCompletionLoc_eq`:
  the universal property of $`A\langle T/s\rangle` applied to
  $`A \to B \to B\langle T'/f(s)\rangle`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocMap_comp_toCompletionLoc` and
  {forward}`TauCeti.Huber.PairOfDefinition.eq_completionLocMap`: the base change is compatible with
  the structure maps, and continuity and this compatibility determine it.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocMap_coe`: on the image of $`A[1/s]` it is
  the map of localisations.
* {forward}`TauCeti.Huber.PairOfDefinition.isOpen_map_completionLocMap`: if $`f` carries open ideals
  to ideals generating open ideals, so does the base change, so that preimages of rational subsets
  under the induced map of adic spectra are rational.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocPairMap_comp_toCompletionLocHom`: the
  morphism of pairs is compatible with the structure morphisms.
* {forward (full := TauCeti.Huber.PairOfDefinition.existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom)}`existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom`
  (in {name}`TauCeti.Huber.PairOfDefinition`): the extension $`\hat{A} \to A\langle T/s\rangle` of
  the structure map extends uniquely and continuously to
  $`\hat{A}\langle T'/s\rangle \to A\langle T/s\rangle` when the numerators of {forward_lean}`Â`
  come from those of $`A`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocMap_id`,
  {forward}`TauCeti.Huber.PairOfDefinition.completionLocMap_comp_completionLocMap` and their
  analogues
  {forward (full := TauCeti.Huber.PairOfDefinition.completionLocPairMap_id)}`completionLocPairMap_id`,
  {forward (full := TauCeti.Huber.PairOfDefinition.completionLocPairMap_comp_completionLocPairMap)}`completionLocPairMap_comp_completionLocPairMap`
  for morphisms of pairs: the base change is functorial.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), Proposition and Definition
  5.51, Lemma 7.46 and §8.1.
-/

public section

open UniformSpace TauCeti.Localization

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

/-! ### The base change of completed rational localisations -/

section RingHom

variable (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  (P' : PairOfDefinition B) (f : A →+* B) (hf : ContinuousAt f 0) (T' : Finset B) (s' : B)
  (S' : Type*) [CommRing S'] [Algebra B S'] [IsLocalization.Away s' S']
  (hden' : HasDenominatorPower P' T' s' S') (hs : f s = s') (hT : ∀ t ∈ T, f t ∈ T')

include hf hs hT in
/-- *The universal property of $`A\langle T/s\rangle` applied to
$`A \to B \to B\langle T'/f(s)\rangle`*: exactly one continuous ring homomorphism
$`A\langle T/s\rangle \to B\langle T'/f(s)\rangle` carries the structure map of {lean}`A` to that of
{lean}`B` after {lean}`f`. Beyond continuity of {lean}`f` at $`0`, only $`f(T) \subseteq T'` is
assumed: $`f(s)` is a unit of $`B\langle T'/f(s)\rangle`, and each $`f(t)/f(s)`, for $`t \in T`, is
power-bounded there because $`f(t)` is a numerator. -/
theorem existsUnique_continuous_ringHom_comp_toCompletionLoc_eq :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∃! g : Completion S →+* Completion S', Continuous g ∧
      g.comp (toCompletionLoc P T s S hden) = (toCompletionLoc P' T' s' S' hden').comp f := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P' T' s' S' hden'
  have hs₁ : s' = f s * 1 := by rw [mul_one, hs]
  have hu := isUnit_toCompletionLoc_of_dvd P' T' s' S' hden' ⟨1, hs₁⟩
  exact existsUnique_continuous_ringHom_completion_locTopology P T s S hden
    (φ := (toCompletionLoc P' T' s' S' hden').comp f)
    ((continuous_toCompletionLoc P' T' s' S' hden').comp
      (continuous_of_continuousAt_zero f hf)).continuousAt hu
    fun t ht ↦ isPowerBounded_toCompletionLoc_mul_unit_inv P' T' s' S' hden' hs₁ hu
      ((mul_one (f t)).symm ▸ hT t ht)

include hf hs hT in
/-- *The base change $`A\langle T/s\rangle \to B\langle T'/f(s)\rangle` of {lean}`f`*: the unique
continuous ring homomorphism carrying the structure map of {lean}`A` to that of {lean}`B` after
{lean}`f`.

Its two defining properties are {forward}`continuous_completionLocMap` and
{forward}`completionLocMap_comp_toCompletionLoc`, and {forward}`eq_completionLocMap` says they
determine it. -/
noncomputable def completionLocMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Completion S →+* Completion S' :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq P T s S hden P' f hf T' s' S' hden'
    hs hT).choose

/-- The base change is continuous. -/
theorem continuous_completionLocMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Continuous (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT) :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq P T s S hden P' f hf T' s' S' hden'
    hs hT).choose_spec.1.1

/-- *The base change is compatible with the structure maps*: $`A \to A\langle T/s\rangle` followed
by it is $`A \to B \to B\langle T'/f(s)\rangle`. -/
@[simp]
theorem completionLocMap_comp_toCompletionLoc :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT).comp
        (toCompletionLoc P T s S hden) =
      (toCompletionLoc P' T' s' S' hden').comp f :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq P T s S hden P' f hf T' s' S' hden'
    hs hT).choose_spec.1.2

/-- *The two properties determine the base change*: a continuous ring homomorphism
$`A\langle T/s\rangle \to B\langle T'/f(s)\rangle` carrying the structure map of {lean}`A` to that
of {lean}`B` after {lean}`f` is {name}`completionLocMap`. -/
theorem eq_completionLocMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∀ g : Completion S →+* Completion S', Continuous g →
      g.comp (toCompletionLoc P T s S hden) = (toCompletionLoc P' T' s' S' hden').comp f →
      g = completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  exact fun g hgc hge ↦
    (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq P T s S hden P' f hf T' s' S' hden'
      hs hT).choose_spec.2 g ⟨hgc, hge⟩

/-- *On the image of $`A[1/s]`, the base change is the map of localisations*
$`A[1/s] \to B[1/f(s)]` induced by {lean}`f`, which sends $`a/s` to $`f(a)/f(s)`
({name}`RingHom.awayMap_divBy`). -/
@[simp]
theorem completionLocMap_coe (x : S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT (x : Completion S) =
      (IsLocalization.map (M := .powers s) (T := .powers s') S' f
          (Submonoid.powers_le.mpr (by rw [Submonoid.mem_comap, hs]; exact Submonoid.mem_powers s'))
          x : Completion S') := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have h :
      (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT).comp Completion.coeRingHom =
      Completion.coeRingHom.comp
        (IsLocalization.map (M := .powers s) (T := .powers s') S' f (Submonoid.powers_le.mpr
          (by rw [Submonoid.mem_comap, hs]; exact Submonoid.mem_powers s'))) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers s) (RingHom.ext fun a ↦ ?_)
    -- both sides send `a` to the image of `f(a)` in `B⟨T'/f(s)⟩`
    simpa only [RingHom.coe_comp, Completion.coe_coeRingHom, Function.comp_apply,
      IsLocalization.map_eq, toCompletionLoc_apply] using
      RingHom.congr_fun
        (completionLocMap_comp_toCompletionLoc P T s S hden P' f hf T' s' S' hden' hs hT) a
  exact RingHom.congr_fun h x

/-- *The base change carries open ideals to ideals generating open ideals* as soon as {lean}`f`
does. An open ideal {lean}`J` of $`A\langle T/s\rangle` contains the image of the open ideal
$`J \cap A` of {lean}`A`, so the ideal generated by its image in $`B\langle T'/f(s)\rangle` contains
the image of $`f(J \cap A) \cdot B`, which is open
({name}`TauCeti.Huber.PairOfDefinition.isOpen_map_toCompletionLoc`). Under this condition preimages
of rational subsets under the induced map of adic spectra are rational. -/
theorem isOpen_map_completionLocMap
    (hopen : ∀ ⦃J : Ideal A⦄, IsOpen (J : Set A) → IsOpen (J.map f : Set B)) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∀ ⦃J : Ideal (Completion S)⦄, IsOpen (J : Set (Completion S)) →
      IsOpen (J.map (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT) :
        Set (Completion S')) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  intro J hJ
  have hJ₀ : IsOpen (J.comap (toCompletionLoc P T s S hden) : Set A) :=
    hJ.preimage (continuous_toCompletionLoc P T s S hden)
  have hle : ((J.comap (toCompletionLoc P T s S hden)).map f).map
      (toCompletionLoc P' T' s' S' hden') ≤
        J.map (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT) := by
    rw [Ideal.map_map, ← completionLocMap_comp_toCompletionLoc P T s S hden P' f hf T' s' S' hden'
      hs hT, ← Ideal.map_map]
    exact Ideal.map_mono Ideal.map_comap_le
  exact AddSubgroup.isOpen_mono
    (H₁ := (((J.comap (toCompletionLoc P T s S hden)).map f).map
      (toCompletionLoc P' T' s' S' hden')).toAddSubgroup) (H₂ := (J.map _).toAddSubgroup) hle
    (isOpen_map_toCompletionLoc P' T' s' S' hden' (hopen hJ₀))

/-! ### The plus rings -/

variable {Aplus : Subring A} {Bplus : Subring B}

/-- The base change carries the plus ring $`A_U^+` of $`A\langle T/s\rangle` built from $`A^+` into
the plus ring $`B_V^+` of $`B\langle T'/f(s)\rangle` built from $`B^+`, as soon as {lean}`f` carries
$`A^+` into $`B^+`. The preimage of $`B_V^+` is a closed subring, so it suffices that it contain the
image of the integral closure of $`A^+[T/s]`. -/
private theorem completionLocMap_mem_completedPlusSubring (hplus : ∀ a ∈ Aplus, f a ∈ Bplus) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∀ x ∈ completedPlusSubring P Aplus T s S hden,
      completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT x ∈
        completedPlusSubring P' Bplus T' s' S' hden' := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have hclosed : IsClosed ((completedPlusSubring P' Bplus T' s' S' hden').comap
      (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT) : Set (Completion S)) :=
    (isClosed_completedPlusSubring P' Bplus T' s' S' hden').preimage
      (continuous_completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT)
  intro x hx
  refine (completedPlusSubring_le_iff P Aplus T s S hden hclosed).mpr (fun c hc ↦ ?_) hx
  rw [Subring.mem_comap, completionLocMap_coe]
  subst hs
  exact coeRingHom_mem_completedPlusSubring P' Bplus T' _ S' hden'
    (map_integralClosure_adjoin_divBy_le (T : Set A) s f (T' : Set B) hT hplus ⟨c, hc, rfl⟩)

end RingHom

/-! ### Functoriality of the base change -/

section Functoriality

variable (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)

/-- *The base change of the identity is the identity.* -/
@[simp]
theorem completionLocMap_id :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    completionLocMap P T s S hden P (RingHom.id A) continuous_id.continuousAt T s S hden rfl
      (fun _ ht ↦ ht) = RingHom.id _ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  exact (eq_completionLocMap P T s S hden P (RingHom.id A) continuous_id.continuousAt T s S hden
    rfl (fun _ ht ↦ ht) _ continuous_id (by rw [RingHom.id_comp, RingHom.comp_id])).symm

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
  (P' : PairOfDefinition B) (f : A →+* B) (hf : ContinuousAt f 0) (T' : Finset B) (s' : B)
  (S' : Type*) [CommRing S'] [Algebra B S'] [IsLocalization.Away s' S']
  (hden' : HasDenominatorPower P' T' s' S') (hs : f s = s') (hT : ∀ t ∈ T, f t ∈ T')
  (P'' : PairOfDefinition C) (g : B →+* C) (hg : ContinuousAt g 0) (T'' : Finset C) (s'' : C)
  (S'' : Type*) [CommRing S''] [Algebra C S''] [IsLocalization.Away s'' S'']
  (hden'' : HasDenominatorPower P'' T'' s'' S'') (hs' : g s' = s'') (hT' : ∀ t ∈ T', g t ∈ T'')

/-- *The base change of a composite is the composite of the base changes.* -/
@[simp]
theorem completionLocMap_comp_completionLocMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    letI := locUniformSpace P'' T'' s'' S'' hden''
    letI := isUniformAddGroup_locUniformSpace P'' T'' s'' S'' hden''
    letI := isTopologicalRing_locUniformSpace P'' T'' s'' S'' hden''
    (completionLocMap P' T' s' S' hden' P'' g hg T'' s'' S'' hden'' hs' hT').comp
        (completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT) =
      completionLocMap P T s S hden P'' (g.comp f) (hg.comp_of_eq hf (map_zero f)) T'' s'' S''
        hden'' (by rw [RingHom.comp_apply, hs, hs']) fun t ht ↦ hT' _ (hT t ht) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  let _ := locUniformSpace P'' T'' s'' S'' hden''
  have _ := isUniformAddGroup_locUniformSpace P'' T'' s'' S'' hden''
  have _ := isTopologicalRing_locUniformSpace P'' T'' s'' S'' hden''
  refine eq_completionLocMap P T s S hden P'' (g.comp f) (hg.comp_of_eq hf (map_zero f)) T'' s''
    S'' hden'' _ (fun t ht ↦ hT' _ (hT t ht)) _
    ((continuous_completionLocMap P' T' s' S' hden' P'' g hg T'' s'' S'' hden'' hs' hT').comp
      (continuous_completionLocMap P T s S hden P' f hf T' s' S' hden' hs hT)) ?_
  rw [RingHom.comp_assoc, completionLocMap_comp_toCompletionLoc, ← RingHom.comp_assoc,
    completionLocMap_comp_toCompletionLoc, RingHom.comp_assoc]

end Functoriality

/-! ### The base change as a morphism of Huber pairs -/

section Pair

variable [IsHuberRing A] [IsHuberRing B]
  (P : PairOfDefinition A) (U : Pair A) (hP : P.ringOfDefinition ≤ U.plus)
  (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
  (hden : HasDenominatorPower P T s S)
  (P' : PairOfDefinition B) (U' : Pair B) (hP' : P'.ringOfDefinition ≤ U'.plus)
  (f : Pair.Hom U U') (T' : Finset B) (s' : B) (S' : Type*) [CommRing S'] [Algebra B S']
  [IsLocalization.Away s' S'] (hden' : HasDenominatorPower P' T' s' S')
  (hs : f.toRingHom s = s') (hT : ∀ t ∈ T, f.toRingHom t ∈ T')

/-- *The base change as a morphism of Huber pairs*
$`(A\langle T/s\rangle, A_U^+) \to (B\langle T'/f(s)\rangle, B_V^+)`, between the rational
localisation pairs of $`(A, A^+)` and of $`(B, B^+)`, for a morphism of Huber pairs
$`f : (A, A^+) \to (B, B^+)`. Its underlying ring homomorphism is {name}`completionLocMap`. -/
noncomputable def completionLocPairMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    letI := isHuberRing_completion_locTopology P' T' s' S' hden'
    Pair.Hom (rationalLocalizationPair P U hP T s S hden)
      (rationalLocalizationPair P' U' hP' T' s' S' hden') :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  letI := isHuberRing_completion_locTopology P T s S hden
  letI := locUniformSpace P' T' s' S' hden'
  letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  letI := isHuberRing_completion_locTopology P' T' s' S' hden'
  { toRingHom := completionLocMap P T s S hden P' f.toRingHom f.continuous_toRingHom.continuousAt
      T' s' S' hden' hs hT
    continuous_toRingHom := continuous_completionLocMap P T s S hden P' f.toRingHom
      f.continuous_toRingHom.continuousAt T' s' S' hden' hs hT
    map_mem_plus := by
      rw [rationalLocalizationPair_plus, rationalLocalizationPair_plus]
      exact completionLocMap_mem_completedPlusSubring P T s S hden P' f.toRingHom
        f.continuous_toRingHom.continuousAt T' s' S' hden' hs hT f.map_mem_plus }

/-- The underlying ring homomorphism of {name}`completionLocPairMap` is {name}`completionLocMap`. -/
@[simp]
theorem toRingHom_completionLocPairMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    letI := isHuberRing_completion_locTopology P' T' s' S' hden'
    (completionLocPairMap P U hP T s S hden P' U' hP' f T' s' S' hden' hs hT).toRingHom =
      completionLocMap P T s S hden P' f.toRingHom f.continuous_toRingHom.continuousAt
        T' s' S' hden' hs hT :=
  (rfl)

/-- *{name}`completionLocPairMap` is compatible with the structure morphisms*: the structure
morphism $`(A, A^+) \to (A\langle T/s\rangle, A_U^+)` followed by it is {lean}`f` followed by the
structure morphism $`(B, B^+) \to (B\langle T'/f(s)\rangle, B_V^+)`. -/
@[simp]
theorem completionLocPairMap_comp_toCompletionLocHom :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    letI := isHuberRing_completion_locTopology P' T' s' S' hden'
    (completionLocPairMap P U hP T s S hden P' U' hP' f T' s' S' hden' hs hT).comp
        (toCompletionLocHom P U hP T s S hden) =
      (toCompletionLocHom P' U' hP' T' s' S' hden').comp f := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P' T' s' S' hden'
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp, toRingHom_completionLocPairMap,
    toRingHom_toCompletionLocHom, toRingHom_toCompletionLocHom]
  exact completionLocMap_comp_toCompletionLoc P T s S hden P' f.toRingHom
    f.continuous_toRingHom.continuousAt T' s' S' hden' hs hT

/-- *The base change of the identity morphism of Huber pairs is the identity.* -/
@[simp]
theorem completionLocPairMap_id :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    completionLocPairMap P U hP T s S hden P U hP (Pair.Hom.id U) T s S hden
      (by rw [Pair.Hom.toRingHom_id, RingHom.id_apply])
      (fun t ht ↦ by rwa [Pair.Hom.toRingHom_id, RingHom.id_apply]) = Pair.Hom.id _ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  apply Pair.Hom.ext
  rw [toRingHom_completionLocPairMap]
  exact (eq_completionLocMap P T s S hden P (Pair.Hom.id U).toRingHom
    (Pair.Hom.id U).continuous_toRingHom.continuousAt T s S hden _ _ _
    (Pair.Hom.id _).continuous_toRingHom
    (by simp only [Pair.Hom.toRingHom_id, RingHom.id_comp, RingHom.comp_id])).symm

variable {C : Type*} [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  (P'' : PairOfDefinition C) (U'' : Pair C) (hP'' : P''.ringOfDefinition ≤ U''.plus)
  (g : Pair.Hom U' U'') (T'' : Finset C) (s'' : C) (S'' : Type*) [CommRing S''] [Algebra C S'']
  [IsLocalization.Away s'' S''] (hden'' : HasDenominatorPower P'' T'' s'' S'')
  (hs' : g.toRingHom s' = s'') (hT' : ∀ t ∈ T', g.toRingHom t ∈ T'')

/-- *The base change of a composite morphism of Huber pairs is the composite of the base
changes.* -/
@[simp]
theorem completionLocPairMap_comp_completionLocPairMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := isHuberRing_completion_locTopology P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    letI := isHuberRing_completion_locTopology P' T' s' S' hden'
    letI := locUniformSpace P'' T'' s'' S'' hden''
    letI := isUniformAddGroup_locUniformSpace P'' T'' s'' S'' hden''
    letI := isTopologicalRing_locUniformSpace P'' T'' s'' S'' hden''
    letI := isHuberRing_completion_locTopology P'' T'' s'' S'' hden''
    (completionLocPairMap P' U' hP' T' s' S' hden' P'' U'' hP'' g T'' s'' S'' hden'' hs'
        hT').comp (completionLocPairMap P U hP T s S hden P' U' hP' f T' s' S' hden' hs hT) =
      completionLocPairMap P U hP T s S hden P'' U'' hP'' (g.comp f) T'' s'' S'' hden''
        (by rw [Pair.Hom.toRingHom_comp, RingHom.comp_apply, hs, hs'])
        fun t ht ↦ by rw [Pair.Hom.toRingHom_comp]; exact hT' _ (hT t ht) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  have _ := isHuberRing_completion_locTopology P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P' T' s' S' hden'
  let _ := locUniformSpace P'' T'' s'' S'' hden''
  have _ := isUniformAddGroup_locUniformSpace P'' T'' s'' S'' hden''
  have _ := isTopologicalRing_locUniformSpace P'' T'' s'' S'' hden''
  have _ := isHuberRing_completion_locTopology P'' T'' s'' S'' hden''
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, toRingHom_completionLocPairMap, toRingHom_completionLocPairMap,
    toRingHom_completionLocPairMap]
  refine eq_completionLocMap P T s S hden P'' (g.comp f).toRingHom
    (g.comp f).continuous_toRingHom.continuousAt T'' s'' S'' hden'' _ _ _
    ((continuous_completionLocMap P' T' s' S' hden' P'' g.toRingHom
      g.continuous_toRingHom.continuousAt T'' s'' S'' hden'' hs' hT').comp
      (continuous_completionLocMap P T s S hden P' f.toRingHom
        f.continuous_toRingHom.continuousAt T' s' S' hden' hs hT)) ?_
  rw [RingHom.comp_assoc, completionLocMap_comp_toCompletionLoc, ← RingHom.comp_assoc,
    completionLocMap_comp_toCompletionLoc, RingHom.comp_assoc, Pair.Hom.toRingHom_comp]

end Pair

end TauCeti.Huber.PairOfDefinition

/-! ### Rational localisations of the completion -/

namespace TauCeti.Huber.PairOfDefinition

open UniformSpace

section Completion

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type*) [CommRing S] [Algebra A S]
  [IsLocalization.Away s S] (hden : HasDenominatorPower P T s S)
  (P' : PairOfDefinition (Completion A)) (T' : Finset (Completion A)) (s' : Completion A)
  (S' : Type*) [CommRing S'] [Algebra (Completion A) S'] [IsLocalization.Away s' S']
  (hden' : HasDenominatorPower P' T' s' S') (hs : (s : Completion A) = s')

include hs in
/-- *Descent of $`\hat{A}\langle T'/s\rangle` to $`A\langle T/s\rangle`.* Let {forward_lean}`Â` be
the completion of {lean}`A`, and let the numerators {lean}`T'` of a rational localisation of
{forward_lean}`Â` be images of numerators in {lean}`T`. The extension
$`\hat{A} \to A\langle T/s\rangle` of the structure map of $`A\langle T/s\rangle` extends in exactly
one continuous way along the structure map $`\hat{A} \to \hat{A}\langle T'/s\rangle`. The pairs of
definition {lean}`P` of {lean}`A` and {lean}`P'` of {forward_lean}`Â` are arbitrary. -/
theorem existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom
    (hT' : ∀ t ∈ T', ∃ t₀ ∈ T, (t₀ : Completion A) = t) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∃! g : Completion S' →+* Completion S, Continuous g ∧
      g.comp (toCompletionLoc P' T' s' S' hden') =
        Completion.extensionHom _ (continuous_toCompletionLoc P T s S hden) := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have _ := isHuberRing_completion_locTopology P T s S hden
  -- By the universal property of `Â⟨T'/s⟩`, it suffices that the image of `s` is a unit of
  -- `A⟨T/s⟩` and that the image of each `t/s`, for `t ∈ T`, is power-bounded there.
  have hc := continuous_toCompletionLoc P T s S hden
  have hu := isUnit_toCompletionLoc_of_dvd P T s S hden (dvd_refl s)
  have hs' : IsUnit (Completion.extensionHom _ hc s') := by
    rwa [← hs, Completion.extensionHom_coe]
  have hunit : hs'.unit = hu.unit :=
    Units.ext (by rw [IsUnit.unit_spec, IsUnit.unit_spec, ← hs, Completion.extensionHom_coe])
  refine existsUnique_continuous_ringHom_completion_locTopology P' T' s' S' hden'
    Completion.continuous_extension.continuousAt hs' fun t ht ↦ ?_
  obtain ⟨t₀, ht₀, rfl⟩ := hT' t ht
  rw [hunit, Completion.extensionHom_coe]
  exact isPowerBounded_toCompletionLoc_mul_unit_inv P T s S hden (mul_one s).symm hu
    ((mul_one t₀).symm ▸ ht₀)

/-- The descent map $`\hat{A}\langle T'/s\rangle \to A\langle T/s\rangle` of
{name}`existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom`. -/
private noncomputable def completionLocDescent
    (hT' : ∀ t ∈ T', ∃ t₀ ∈ T, (t₀ : Completion A) = t) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Completion S' →+* Completion S :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom P T s S hden P' T' s' S'
    hden' hs hT').choose

variable (hT : ∀ t ∈ T, (t : Completion A) ∈ T')
  (hT' : ∀ t ∈ T', ∃ t₀ ∈ T, (t₀ : Completion A) = t)

/-- The descent map is a left inverse of the base change along the completion map. -/
private theorem completionLocDescent_comp_completionLocMap :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    (completionLocDescent P T s S hden P' T' s' S' hden' hs hT').comp
      (completionLocMap P T s S hden P' Completion.coeRingHom
        Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT) = RingHom.id _ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have hspec := (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom P T s S hden
    P' T' s' S' hden' hs hT').choose_spec.1
  -- the composite is a continuous endomorphism of `A⟨T/s⟩` fixing its structure map
  refine eq_id_of_comp_toCompletionLoc_eq_self P T s S hden _
    (hspec.1.comp (continuous_completionLocMap ..)) (RingHom.ext fun a ↦ ?_)
  have h₁ := RingHom.congr_fun (completionLocMap_comp_toCompletionLoc P T s S hden P'
    Completion.coeRingHom Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT) a
  have h₂ := RingHom.congr_fun hspec.2 (a : Completion A)
  simp only [RingHom.coe_comp, Function.comp_apply] at h₁ h₂ ⊢
  rw [h₁]
  exact h₂.trans (Completion.extensionHom_coe _ _ a)

/-- The descent map is a right inverse of the base change along the completion map. -/
private theorem completionLocMap_comp_completionLocDescent :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    (completionLocMap P T s S hden P' Completion.coeRingHom
        Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT).comp
      (completionLocDescent P T s S hden P' T' s' S' hden' hs hT') = RingHom.id _ := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  have hspec := (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom P T s S hden
    P' T' s' S' hden' hs hT').choose_spec.1
  have hf := continuous_completionLocMap P T s S hden P' Completion.coeRingHom
    Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT
  -- the composite is a continuous endomorphism of `Â⟨T'/s⟩` fixing its structure map, which is
  -- checked on the dense image of `A` in `Â`
  refine eq_id_of_comp_toCompletionLoc_eq_self P' T' s' S' hden' _ (hf.comp hspec.1)
    (RingHom.coe_inj (Completion.ext ((hf.comp hspec.1).comp
      (continuous_toCompletionLoc P' T' s' S' hden')) (continuous_toCompletionLoc P' T' s' S' hden')
      fun a ↦ ?_))
  have h₁ := RingHom.congr_fun (completionLocMap_comp_toCompletionLoc P T s S hden P'
    Completion.coeRingHom Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT) a
  have h₂ := RingHom.congr_fun hspec.2 (a : Completion A)
  simp only [RingHom.coe_comp, Function.comp_apply] at h₁ h₂ ⊢
  exact (congrArg _ (h₂.trans (Completion.extensionHom_coe _ _ a))).trans h₁

/-- *The completion identifies rational localisations:
$`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle`.* Let {lean}`A` be a topological ring
with its uniform structure and {forward_lean}`Â` its completion. If the numerators {lean}`T'` of a
rational localisation of {forward_lean}`Â` are exactly the images of the numerators {lean}`T` of
{lean}`A`, the base change $`A\langle T/s\rangle \to \hat{A}\langle T'/s\rangle` of the completion
map ({name}`completionLocMap`) is a ring isomorphism. It is a homeomorphism
({forward}`continuous_completionLocCompletionEquiv`,
{forward}`continuous_completionLocCompletionEquiv_symm`), and its inverse extends the structure map
of $`A\langle T/s\rangle` across {forward_lean}`Â`
({forward}`completionLocCompletionEquiv_symm_comp_toCompletionLoc`). The pairs of definition
{lean}`P` of {lean}`A` and {lean}`P'` of {forward_lean}`Â` are arbitrary. -/
noncomputable def completionLocCompletionEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Completion S ≃+* Completion S' :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  letI := locUniformSpace P' T' s' S' hden'
  letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  RingEquiv.ofRingHom (completionLocMap P T s S hden P' Completion.coeRingHom
      Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT)
    (completionLocDescent P T s S hden P' T' s' S' hden' hs hT')
    (completionLocMap_comp_completionLocDescent P T s S hden P' T' s' S' hden' hs hT hT')
    (completionLocDescent_comp_completionLocMap P T s S hden P' T' s' S' hden' hs hT hT')

/-- The isomorphism $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` is the base change
of the completion map. -/
@[simp]
theorem completionLocCompletionEquiv_apply :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ∀ x, completionLocCompletionEquiv P T s S hden P' T' s' S' hden' hs hT hT' x =
      completionLocMap P T s S hden P' Completion.coeRingHom
        Completion.continuous_coeRingHom.continuousAt T' s' S' hden' hs hT x :=
  fun _ ↦ (rfl)

/-- The isomorphism $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` is continuous. -/
theorem continuous_completionLocCompletionEquiv :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Continuous (completionLocCompletionEquiv P T s S hden P' T' s' S' hden' hs hT hT') :=
  continuous_completionLocMap ..

/-- The inverse of the isomorphism $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` is
continuous. -/
theorem continuous_completionLocCompletionEquiv_symm :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    Continuous (completionLocCompletionEquiv P T s S hden P' T' s' S' hden' hs hT hT').symm :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom P T s S hden P' T' s' S'
    hden' hs hT').choose_spec.1.1

/-- The inverse of the isomorphism $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle`
carries the structure map of $`\hat{A}\langle T'/s\rangle` to the extension across {forward_lean}`Â`
of the structure map of $`A\langle T/s\rangle`. -/
@[simp]
theorem completionLocCompletionEquiv_symm_comp_toCompletionLoc :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    ((completionLocCompletionEquiv P T s S hden P' T' s' S' hden' hs hT hT').symm :
        Completion S' →+* Completion S).comp (toCompletionLoc P' T' s' S' hden') =
      Completion.extensionHom _ (continuous_toCompletionLoc P T s S hden) :=
  (existsUnique_continuous_ringHom_comp_toCompletionLoc_eq_extensionHom P T s S hden P' T' s' S'
    hden' hs hT').choose_spec.1.2

/-- *The inverse of $`A\langle T/s\rangle \simeq_{+*} \hat{A}\langle T'/s\rangle` on the image of
{forward_lean}`Â`*: it sends the image of $`a \in \hat{A}` to the extension across {forward_lean}`Â`
of the structure map of $`A\langle T/s\rangle`, evaluated at {lean}`a`. This is the pointwise form
of {name}`completionLocCompletionEquiv_symm_comp_toCompletionLoc`, stated through {name}`algebraMap`
since {tactic}`simp` rewrites {name}`toCompletionLoc` that way ({name}`toCompletionLoc_apply`). -/
@[simp]
theorem completionLocCompletionEquiv_symm_algebraMap (a : Completion A) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P' T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P' T' s' S' hden'
    (completionLocCompletionEquiv P T s S hden P' T' s' S' hden' hs hT hT').symm
        (algebraMap (Completion A) S' a : Completion S') =
      Completion.extensionHom _ (continuous_toCompletionLoc P T s S hden) a := by
  let _ := locUniformSpace P T s S hden
  have _ := isUniformAddGroup_locUniformSpace P T s S hden
  have _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P' T' s' S' hden'
  have _ := isUniformAddGroup_locUniformSpace P' T' s' S' hden'
  have _ := isTopologicalRing_locUniformSpace P' T' s' S' hden'
  rw [← toCompletionLoc_apply P' T' s' S' hden']
  exact RingHom.congr_fun
    (completionLocCompletionEquiv_symm_comp_toCompletionLoc P T s S hden P' T' s' S' hden' hs hT
      hT') a

end Completion

end TauCeti.Huber.PairOfDefinition
