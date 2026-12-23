/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import TauCeti.CategoryTheory.Comma.Over.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# The Néron mapping property

Let $`j : \eta \longrightarrow S` be a morphism of schemes. In the arithmetic application $`S` is a
Dedekind scheme, for instance the spectrum of a discrete valuation ring, and $`j` is the inclusion
of its generic point. An object $`X` of $`\operatorname{Over}(S)` has the _Néron mapping property_
relative to $`j` when, for every $`S`-scheme $`Y` with smooth structure morphism, base change along
$`j` induces a bijection
$`\operatorname{Hom}_S(Y, X) \to \operatorname{Hom}_\eta(Y \times_S \eta, X \times_S \eta)`.

This is the universal property defining Néron models. The test objects are _all_ smooth
$`S`-schemes: testing only sections $`S \longrightarrow X`, or only étale $`S`-schemes, gives
strictly weaker conditions (the latter is the condition defining weak Néron models). We therefore
state the property once for an arbitrary class $`P` of test morphisms
({forward_lean (ns := TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty)}`MappingProperty P j X`),
and obtain the Néron and weak Néron mapping properties as its instances at
{lean}`@AlgebraicGeometry.Smooth` and {lean}`@AlgebraicGeometry.Etale`. Base change along $`j` is
Mathlib's functor {name}`CategoryTheory.Over.pullback`, applied to $`j`, of type
$`\operatorname{Over}(S) \to \operatorname{Over}(\eta)`.

## Main definitions

* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.MappingProperty P j X`: every $`S`-scheme $`Y`
  whose structure morphism satisfies $`P` has bijective restriction map
  $`\operatorname{Hom}(Y, X) \to \operatorname{Hom}(\operatorname{Over.pullback}(j)(Y), \operatorname{Over.pullback}(j)(X))`.
* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty j X`: the property for smooth
  test objects.
* {forward_lean}`TauCeti.AlgebraicGeometry.Neron.WeakNeronMappingProperty j X`: the property for
  étale test objects.

## Main results

* {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.existsUnique)}`MappingProperty.existsUnique`,
  {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.hom_ext)}`MappingProperty.hom_ext`:
  each generic morphism from a test object extends uniquely, and two morphisms from a test object
  agreeing generically are equal.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.mappingProperty_iff_existsUnique)}`mappingProperty_iff_existsUnique`:
  the property is unique extension of generic morphisms.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.mappingProperty_iff_bijective_counit_comp)}`mappingProperty_iff_bijective_counit_comp`:
  the property is bijectivity of precomposition with the projection
  $`Y \times_S \eta \longrightarrow Y`, viewed in $`\operatorname{Over}(S)`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.of_le)}`MappingProperty.of_le`:
  the property for a class of test morphisms implies it for every smaller class; in particular
  {forward (full := TauCeti.AlgebraicGeometry.Neron.NeronMappingProperty.weakNeronMappingProperty)}`NeronMappingProperty.weakNeronMappingProperty`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.of_iso)}`MappingProperty.of_iso`:
  the property is invariant under isomorphism in $`\operatorname{Over}(S)`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.of_isTerminal)}`MappingProperty.of_isTerminal`:
  the base $`S` itself, the Néron model of the trivial group, has the property for every $`j`.
* {forward (full := TauCeti.AlgebraicGeometry.Neron.MappingProperty.of_isIso)}`MappingProperty.of_isIso`:
  when $`j` is an isomorphism every object has the property, so the predicate carries arithmetic
  content only for a genuine generic inclusion $`j`.

## Implementation notes

The class of test morphisms is a predicate $`P` of type
{lean}`∀ ⦃X Y : AlgebraicGeometry.Scheme⦄, (X ⟶ Y) → Prop`, the unfolding of
{lean}`CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme`, so a
{lean}`CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme` can be passed for it. Classes such
as {lean}`@AlgebraicGeometry.Smooth` and {lean}`@AlgebraicGeometry.Etale` have this unfolded type,
and since {name}`CategoryTheory.MorphismProperty` is a semireducible definition, {tactic}`simp` and
{tactic}`rw` could not instantiate a parameter of type
{lean}`CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme` with them, so general lemmas would
not apply to Néron models.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, _Néron Models_, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Definition 1, and §3.5, Definition 1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe u

variable {η S : Scheme.{u}}

/-- An object {lean}`X` of {lean}`Over S` has the _mapping property_ relative to
$`j : \eta \longrightarrow S` for the class {lean}`P` of test morphisms when, for every
{lean}`S`-scheme $`Y` whose structure morphism satisfies {lean}`P`, base change along {lean}`j` is a
bijection from the {lean}`S`-morphisms $`Y \longrightarrow X` to the {lean}`η`-morphisms between the
base changes of $`Y` and {lean}`X`. For {lean}`P = @Smooth` this is the Néron mapping property of
Bosch–Lütkebohmert–Raynaud, _Néron Models_, §1.2, Definition 1. -/
structure MappingProperty (P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop) (j : η ⟶ S)
    (X : Over S) : Prop where
  /-- Base change along {lean}`j` is bijective on morphisms from every test object. -/
  bijective (Y : Over S) (hY : P Y.hom) :
    Function.Bijective ((Over.pullback j).map : (Y ⟶ X) → _)

/-- The _Néron mapping property_ relative to $`j : \eta \longrightarrow S`: base change along
{lean}`j` is bijective on {lean}`S`-morphisms from every {lean}`S`-scheme with smooth structure
morphism (Bosch–Lütkebohmert–Raynaud, _Néron Models_, §1.2, Definition 1). -/
abbrev NeronMappingProperty (j : η ⟶ S) (X : Over S) : Prop :=
  MappingProperty @Smooth j X

/-- The _weak Néron mapping property_ relative to $`j : \eta \longrightarrow S`: base change along
{lean}`j` is bijective on {lean}`S`-morphisms from every {lean}`S`-scheme with étale structure
morphism. -/
abbrev WeakNeronMappingProperty (j : η ⟶ S) (X : Over S) : Prop :=
  MappingProperty @Etale j X

namespace MappingProperty

variable {P Q : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop} {j : η ⟶ S} {X : Over S}

/-- Base change along {lean}`j` is injective on morphisms from a test object. -/
theorem injective (h : MappingProperty P j X) (Y : Over S) (hY : P Y.hom) :
    Function.Injective ((Over.pullback j).map : (Y ⟶ X) → _) :=
  (h.bijective Y hY).1

/-- Base change along {lean}`j` is surjective on morphisms from a test object. -/
theorem surjective (h : MappingProperty P j X) (Y : Over S) (hY : P Y.hom) :
    Function.Surjective ((Over.pullback j).map : (Y ⟶ X) → _) :=
  (h.bijective Y hY).2

/-- Every morphism from the base change of a test object {lean}`Y` to the base change of {lean}`X`
extends uniquely to an {lean}`S`-morphism $`Y \longrightarrow X`. -/
theorem existsUnique (h : MappingProperty P j X) (Y : Over S) (hY : P Y.hom)
    (f : (Over.pullback j).obj Y ⟶ (Over.pullback j).obj X) :
    ∃! g : Y ⟶ X, (Over.pullback j).map g = f :=
  (h.bijective Y hY).existsUnique f

/-- Two {lean}`S`-morphisms from a test object into an object with the mapping property are equal as
soon as their base changes along {lean}`j` are. -/
theorem hom_ext (h : MappingProperty P j X) {Y : Over S} (hY : P Y.hom) {f g : Y ⟶ X}
    (hfg : (Over.pullback j).map f = (Over.pullback j).map g) : f = g :=
  h.injective Y hY hfg

/-- If {lean}`X` is itself a test object with the mapping property, the identity is the only
endomorphism whose base change along {lean}`j` is the identity. -/
theorem eq_id_of_map_eq_id (h : MappingProperty P j X) (hX : P X.hom) {f : X ⟶ X}
    (hf : (Over.pullback j).map f = 𝟙 _) : f = 𝟙 X :=
  h.hom_ext hX (by simp [hf])

/-- A single test object whose restriction map is not injective refutes the mapping property. -/
theorem not_of_not_injective (Y : Over S) (hY : P Y.hom)
    (hY' : ¬ Function.Injective ((Over.pullback j).map : (Y ⟶ X) → _)) :
    ¬ MappingProperty P j X :=
  fun h ↦ hY' (h.injective Y hY)

/-- A single test object whose restriction map is not surjective refutes the mapping property. -/
theorem not_of_not_surjective (Y : Over S) (hY : P Y.hom)
    (hY' : ¬ Function.Surjective ((Over.pullback j).map : (Y ⟶ X) → _)) :
    ¬ MappingProperty P j X :=
  fun h ↦ hY' (h.surjective Y hY)

/-- The mapping property for a class {lean}`Q` of test morphisms implies the mapping property for
every smaller class {lean}`P`. -/
theorem of_le (h : MappingProperty Q j X)
    (hPQ : ∀ ⦃X Y : Scheme.{u}⦄ (f : X ⟶ Y), P f → Q f) : MappingProperty P j X :=
  ⟨fun Y hY ↦ h.bijective Y (hPQ _ hY)⟩

/-- The mapping property is invariant under isomorphism in {lean}`Over S`. -/
theorem of_iso (h : MappingProperty P j X) {X' : Over S} (e : X ≅ X') :
    MappingProperty P j X' where
  bijective Y hY := by
    refine ⟨fun f g hfg ↦ (cancel_mono e.inv).1 (h.hom_ext hY ?_), fun f ↦ ?_⟩
    · simp only [Functor.map_comp, hfg]
    · obtain ⟨g, hg⟩ := h.surjective Y hY (f ≫ (Over.pullback j).map e.inv)
      refine ⟨g ≫ e.hom, ?_⟩
      rw [Functor.map_comp, hg, Category.assoc, ← Functor.map_comp]
      simp

/-- Isomorphic objects of {lean}`Over S` have the mapping property simultaneously. -/
theorem iff_of_iso {X' : Over S} (e : X ≅ X') :
    MappingProperty P j X ↔ MappingProperty P j X' :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- A terminal object of {lean}`Over S`, such as {lean}`S` itself, has the mapping property relative
to every {lean}`j`: it is the Néron model of the trivial group over {lean}`η`. -/
theorem of_isTerminal (hX : IsTerminal X) : MappingProperty P j X where
  bijective Y _ := by
    have hX' : IsTerminal ((Over.pullback j).obj X) := hX.isTerminalObj _ _
    exact ⟨fun f g _ ↦ hX.hom_ext f g, fun f ↦ ⟨hX.from Y, hX'.hom_ext _ _⟩⟩

/-- When {lean}`j` is an isomorphism, every object of {lean}`Over S` has the mapping property: base
change along {lean}`j` is then an equivalence of categories. Thus the predicate has arithmetic
content only for a genuine generic inclusion {lean}`j`. -/
theorem of_isIso [IsIso j] (X : Over S) : MappingProperty P j X where
  bijective Y _ := by
    have : (Over.map j).IsEquivalence := (Over.mapIso (asIso j)).isEquivalence_functor
    have := (Over.mapPullbackAdj j).isEquivalence_right_of_isEquivalence_left
    exact ⟨(Over.pullback j).map_injective, (Over.pullback j).map_surjective⟩

end MappingProperty

/-- The mapping property says exactly that every generic morphism from a test object extends
uniquely. -/
theorem mappingProperty_iff_existsUnique {P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop}
    {j : η ⟶ S} {X : Over S} :
    MappingProperty P j X ↔ ∀ (Y : Over S), P Y.hom →
      ∀ f : (Over.pullback j).obj Y ⟶ (Over.pullback j).obj X,
        ∃! g : Y ⟶ X, (Over.pullback j).map g = f :=
  ⟨fun h Y hY f ↦ h.existsUnique Y hY f,
    fun h ↦ ⟨fun Y hY ↦ Function.bijective_iff_existsUnique _ |>.2 (h Y hY)⟩⟩

/-- The mapping property through the adjunction {lean}`Over.map j ⊣ Over.pullback j`: {lean}`X` has
the property exactly when, for every test object $`Y`, precomposition with the counit
$`\operatorname{Over.map}(j)(\operatorname{Over.pullback}(j)(Y)) \longrightarrow Y`, the projection
$`Y \times_S \eta \longrightarrow Y` regarded as an {lean}`S`-morphism, is a bijection onto the
{lean}`S`-morphisms $`Y \times_S \eta \longrightarrow X`. -/
theorem mappingProperty_iff_bijective_counit_comp {P : ∀ ⦃X Y : Scheme.{u}⦄, (X ⟶ Y) → Prop}
    {j : η ⟶ S} {X : Over S} :
    MappingProperty P j X ↔ ∀ (Y : Over S), P Y.hom →
      Function.Bijective fun f : Y ⟶ X ↦ (Over.mapPullbackAdj j).counit.app Y ≫ f :=
  ⟨fun h Y hY ↦ (Over.bijective_pullback_map_iff_bijective_counit_comp j Y X).1 (h.bijective Y hY),
    fun h ↦ ⟨fun Y hY ↦ (Over.bijective_pullback_map_iff_bijective_counit_comp j Y X).2 (h Y hY)⟩⟩

/-- The Néron mapping property implies the weak Néron mapping property: étale test objects are
smooth. -/
theorem NeronMappingProperty.weakNeronMappingProperty {j : η ⟶ S} {X : Over S}
    (h : NeronMappingProperty j X) : WeakNeronMappingProperty j X :=
  h.of_le fun _ _ _ (_ : Etale _) ↦ inferInstance

end TauCeti.AlgebraicGeometry.Neron
