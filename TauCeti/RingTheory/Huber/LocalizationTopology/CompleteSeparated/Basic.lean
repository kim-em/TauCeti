/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Presentation
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# $`A\langle T/s\rangle` is a complete separated topological ring

The adic structure presheaf assigns $`A\langle T/s\rangle` to the rational subset $`R(T/s)`, and its
values are required to be _complete separated_ topological rings (_Adic Spaces_, arXiv:1910.05934v1,
§8.1–§8.2). This module supplies the categorical packaging that assignment needs: it exhibits
$`A\langle T/s\rangle` as an object of
{forward_lean (ns := TauCeti.Huber.PairOfDefinition)}`CompleteSeparatedTopCommRingCat`, lifts
continuous comparison maps to morphisms, and packages mutually compatible comparisons as
isomorphisms.

The objects here are _presentationwise_: they depend on the data $`(T, s, S, \mathrm{hden})`
presenting the localisation, not only on the subset $`R(T/s)`. The isomorphism constructed here is
conditional on compatible comparison maps in both directions. Restriction maps of refinements are
made morphisms of
{forward_lean (ns := TauCeti.Huber.PairOfDefinition)}`CompleteSeparatedTopCommRingCat` in
{module -checked}`TauCeti.RingTheory.Huber.LocalizationTopology.CompleteSeparated.Restriction`, and
a presheaf is assembled from them in
{module -checked}`TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Basic`.

Nothing here is deep — $`A\langle T/s\rangle` is a separated completion, so it is complete and
Hausdorff for its own uniformity, and
{name (full := TauCeti.CompleteSeparatedTopCommRingCat.of)}`CompleteSeparatedTopCommRingCat.of`
bundles exactly that. What the module supplies is the _bookkeeping_:
{name (full := TauCeti.Huber.PairOfDefinition.locTopology)}`locTopology` is not an instance, so the
uniform structures on $`A_s` are not in scope by inference, and a consumer would otherwise repeat
the three-declaration preamble
{name (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace`,
{name (full := TauCeti.Huber.PairOfDefinition.isUniformAddGroup_locUniformSpace)}`isUniformAddGroup_locUniformSpace`,
{name (full := TauCeti.Huber.PairOfDefinition.isTopologicalRing_locUniformSpace)}`isTopologicalRing_locUniformSpace`
at every use. The definition below carries it once.

## Main definitions

* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObj` : $`A\langle T/s\rangle` as an object
  of {forward_lean (ns := TauCeti.Huber.PairOfDefinition)}`CompleteSeparatedTopCommRingCat`,
  presentationwise in $`(T, s, S, \mathrm{hden})`.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObjHom` : a continuous comparison map as a
  morphism between presentationwise objects.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObjIso` : compatible comparisons in both
  directions as an isomorphism of complete separated topological rings.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObj_obj` : the underlying
  {name}`TopCommRingCat` of that object is {name}`UniformSpace.Completion` of $`S` with the topology
  {name (full := TauCeti.Huber.PairOfDefinition.locUniformSpace)}`locUniformSpace` induces.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObj_congr_pairOfDefinition` : the object
  does not depend on the pair of definition.
* {forward}`TauCeti.Huber.PairOfDefinition.completionLocObjHom_eq_id` and
  {forward}`TauCeti.Huber.PairOfDefinition.completionLocObjHom_eq_comp` : identity and composition
  for comparison morphisms compatible with the structure maps from $`A`.

## Provenance

The packaging here is this repository's own, built on the localisation topology of
{module}`TauCeti.RingTheory.Huber.LocalizationTopology.Basic`, which is the AINTLIB port — see that
module's Provenance section for the source file and commit. AINTLIB's own structure-presheaf files
supplied nothing here: it carries the codomain fact inside its presheaf construction rather than as
a separate object, so there was nothing at this granularity to port.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.1–§8.2, where the
  structure presheaf of an adic space is built with complete separated topological rings as its
  codomain.
* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_], Proposition and Definition 5.51, §5.6, for
  $`A\langle T/s\rangle` itself, which
  {module}`TauCeti.RingTheory.Huber.LocalizationTopology.Completion` constructs.
-/

namespace TauCeti.Huber

open CategoryTheory TauCeti.TopCommRingCat

public section

universe u v

variable {A : Type v} [CommRing A] [TopologicalSpace A]

namespace PairOfDefinition

/-! ### $`A\langle T/s\rangle` as an object of {name}`CompleteSeparatedTopCommRingCat` -/

/-- *$`A\langle T/s\rangle` as an object of {name}`CompleteSeparatedTopCommRingCat`*: the separated
completion of $`A_s` under {name}`locTopology`, which is complete and Hausdorff for its own
uniformity.

This is the object the adic structure presheaf is intended to take on the rational subset $`R(T/s)`;
it is presentationwise, depending on $`(T, s, S, \mathrm{hden})` and not yet known to depend only on
$`R(T/s)`, and the restriction maps are later work.

{forward}`completionLocObj_obj` identifies the underlying object; the body is not exported, so that
is how a consumer computes with it. -/
noncomputable def completionLocObj [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A)
    (s : A) (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) : CompleteSeparatedTopCommRingCat :=
  letI := locUniformSpace P T s S hden
  letI := isUniformAddGroup_locUniformSpace P T s S hden
  letI := isTopologicalRing_locUniformSpace P T s S hden
  CompleteSeparatedTopCommRingCat.of (UniformSpace.Completion S)

/-- The underlying topological ring of {name}`completionLocObj` is $`A\langle T/s\rangle` itself:
the completion of $`A_s` for the uniformity {name}`locUniformSpace`. -/
@[simp]
theorem completionLocObj_obj [IsTopologicalRing A] (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    (completionLocObj P T s S hden).obj = TopCommRingCat.of (UniformSpace.Completion S) := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  exact CompleteSeparatedTopCommRingCat.of_obj _

/-- *$`A\langle T/s\rangle` does not depend on the pair of definition.* Two pairs of definition for
which $`(T, s)` satisfies the standing hypothesis {name}`HasDenominatorPower` give the same object
of {name}`CompleteSeparatedTopCommRingCat`. When {lean}`T` spans an open ideal,
{name}`hasDenominatorPower_of_isOpen_span` supplies that hypothesis for every pair of definition.

The corresponding equalities on $`A_s` are {name}`locTopology_congr_pairOfDefinition` (topologies)
and {name}`locUniformSpace_congr_pairOfDefinition` (uniformities). Compare
{forward}`completionLocObjIso`, which instead changes the presentation $`(T, s)` and gives an
isomorphism from compatible comparison maps. -/
theorem completionLocObj_congr_pairOfDefinition [IsTopologicalRing A] (P P' : PairOfDefinition A)
    (T : Finset A) (s : A) (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) (hden' : HasDenominatorPower P' T s S) :
    completionLocObj P T s S hden = completionLocObj P' T s S hden' := by
  have hu := locUniformSpace_congr_pairOfDefinition P P' T s S hden hden'
  -- both underlying objects are `TopCommRingCat.of (UniformSpace.Completion S)`, which involves
  -- the pair only through the uniformity and proofs about it, so `congr!` reduces the goal to `hu`
  ext1
  rw [completionLocObj_obj, completionLocObj_obj]
  congr!

/-! ### Comparison morphisms between presentationwise objects -/

/-- A continuous ring homomorphism between two completed localisations, as a morphism between
their presentationwise objects in {name}`CompleteSeparatedTopCommRingCat`.

No compatibility with the structure maps from {lean}`A` is required merely to form the morphism.
That compatibility is used by {forward}`completionLocObjHom_eq_id`,
{forward}`completionLocObjHom_eq_comp`, and {forward}`completionLocObjIso`. -/
noncomputable def completionLocObjHom [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    (g : UniformSpace.Completion S →+* UniformSpace.Completion S') → Continuous g →
      (completionLocObj P T s S hden ⟶ completionLocObj P T' s' S' hden') := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P T' s' S' hden'
  let _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  let _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  intro g hg
  exact InducedCategory.homMk
    (eqToHom (completionLocObj_obj P T s S hden) ≫
      (⟨g, hg⟩ : TopCommRingCat.of (UniformSpace.Completion S) ⟶
        TopCommRingCat.of (UniformSpace.Completion S')) ≫
      eqToHom (completionLocObj_obj P T' s' S' hden').symm)

/-- The underlying morphism of {name}`completionLocObjHom` is the given ring homomorphism,
transported across {name}`completionLocObj_obj` at its source and target. -/
@[simp]
theorem completionLocObjHom_hom [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S') (hg : Continuous g),
      (completionLocObjHom P T s S hden T' s' S' hden' g hg).hom =
        eqToHom (completionLocObj_obj P T s S hden) ≫
          (⟨g, hg⟩ : TopCommRingCat.of (UniformSpace.Completion S) ⟶
            TopCommRingCat.of (UniformSpace.Completion S')) ≫
          eqToHom (completionLocObj_obj P T' s' S' hden').symm := by
  intro g hg
  rfl

/-- A comparison endomorphism compatible with the structure map from {lean}`A` is the identity
morphism of the presentationwise complete separated object. -/
@[simp]
theorem completionLocObjHom_eq_id [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S) :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S) (hg : Continuous g),
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T s S hden →
      completionLocObjHom P T s S hden T s S hden g hg =
        𝟙 (completionLocObj P T s S hden) := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  intro g hg hgc
  have hg_id : g = RingHom.id (UniformSpace.Completion S) :=
    eq_id_of_comp_toCompletionLoc_eq_self P T s S hden g hg hgc
  apply InducedCategory.hom_ext
  rw [completionLocObjHom_hom]
  have hG : (⟨g, hg⟩ : TopCommRingCat.of (UniformSpace.Completion S) ⟶
      TopCommRingCat.of (UniformSpace.Completion S)) =
      𝟙 (TopCommRingCat.of (UniformSpace.Completion S)) := by
    apply Subtype.ext
    exact hg_id
  rw [hG]
  simp

/-- Comparison morphisms compatible with the structure maps from {lean}`A` compose categorically.
This is the cocycle law for presentationwise objects in {name}`CompleteSeparatedTopCommRingCat`. -/
theorem completionLocObjHom_eq_comp [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S')
    (T'' : Finset A) (s'' : A)
    (S'' : Type u) [CommRing S''] [Algebra A S''] [IsLocalization.Away s'' S'']
    (hden'' : HasDenominatorPower P T'' s'' S'') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    letI := locUniformSpace P T'' s'' S'' hden''
    letI := isUniformAddGroup_locUniformSpace P T'' s'' S'' hden''
    letI := isTopologicalRing_locUniformSpace P T'' s'' S'' hden''
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S'')
      (k : UniformSpace.Completion S →+* UniformSpace.Completion S'')
      (hg : Continuous g) (hh : Continuous h) (hk : Continuous k),
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden' →
      h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T'' s'' S'' hden'' →
      k.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T'' s'' S'' hden'' →
      completionLocObjHom P T s S hden T'' s'' S'' hden'' k hk =
        completionLocObjHom P T s S hden T' s' S' hden' g hg ≫
          completionLocObjHom P T' s' S' hden' T'' s'' S'' hden'' h hh := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P T' s' S' hden'
  let _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  let _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  let _ := locUniformSpace P T'' s'' S'' hden''
  let _ := isUniformAddGroup_locUniformSpace P T'' s'' S'' hden''
  let _ := isTopologicalRing_locUniformSpace P T'' s'' S'' hden''
  intro g h k hg hh hk hgc hhc hkc
  have hk_comp : k = h.comp g :=
    eq_comp_of_comp_toCompletionLoc_eq_three P T s S hden T' s' S' hden'
      T'' s'' S'' hden'' g h k hg hh hk hgc hhc hkc
  apply InducedCategory.hom_ext
  rw [completionLocObjHom_hom, ObjectProperty.FullSubcategory.comp_hom,
    completionLocObjHom_hom, completionLocObjHom_hom]
  let G : TopCommRingCat.of (UniformSpace.Completion S) ⟶
      TopCommRingCat.of (UniformSpace.Completion S') := ⟨g, hg⟩
  let H : TopCommRingCat.of (UniformSpace.Completion S') ⟶
      TopCommRingCat.of (UniformSpace.Completion S'') := ⟨h, hh⟩
  let K : TopCommRingCat.of (UniformSpace.Completion S) ⟶
      TopCommRingCat.of (UniformSpace.Completion S'') := ⟨k, hk⟩
  have hK : K = G ≫ H := by
    apply Subtype.ext
    exact hk_comp
  -- The public object equation is the only way to expose the transports surrounding `G`, `H`,
  -- and `K`; `completionLocObj` itself is deliberately not exposed.
  change eqToHom _ ≫ K ≫ eqToHom _ =
    (eqToHom _ ≫ G ≫ eqToHom _) ≫ eqToHom _ ≫ H ≫ eqToHom _
  rw [hK]
  simp [Category.assoc]

/-! ### Isomorphisms between presentationwise objects -/

/-- Compatible comparison maps in both directions give an isomorphism between the associated
objects of {name}`CompleteSeparatedTopCommRingCat`.

This is the categorical form of {name}`presentationRingEquiv`. As there, the construction is
conditional: equality of rational subsets must separately supply the two comparison maps and
their compatibility with the structure maps from {lean}`A`. -/
noncomputable def completionLocObjIso [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S),
      Continuous g → Continuous h →
      g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden' →
      h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T s S hden →
      (completionLocObj P T s S hden ≅ completionLocObj P T' s' S' hden') := by
  let _ := locUniformSpace P T s S hden
  let _ := isUniformAddGroup_locUniformSpace P T s S hden
  let _ := isTopologicalRing_locUniformSpace P T s S hden
  let _ := locUniformSpace P T' s' S' hden'
  let _ := isUniformAddGroup_locUniformSpace P T' s' S' hden'
  let _ := isTopologicalRing_locUniformSpace P T' s' S' hden'
  intro g h hg hh hgc hhc
  refine
    { hom := completionLocObjHom P T s S hden T' s' S' hden' g hg
      inv := completionLocObjHom P T' s' S' hden' T s S hden h hh
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · have hcomp : (h.comp g).comp (toCompletionLoc P T s S hden) =
        toCompletionLoc P T s S hden := by
      rw [RingHom.comp_assoc, hgc, hhc]
    calc
      completionLocObjHom P T s S hden T' s' S' hden' g hg ≫
          completionLocObjHom P T' s' S' hden' T s S hden h hh =
        completionLocObjHom P T s S hden T s S hden (h.comp g) (hh.comp hg) :=
          (completionLocObjHom_eq_comp P T s S hden T' s' S' hden' T s S hden
            g h (h.comp g) hg hh (hh.comp hg) hgc hhc hcomp).symm
      _ = 𝟙 (completionLocObj P T s S hden) :=
        completionLocObjHom_eq_id P T s S hden (h.comp g) (hh.comp hg) hcomp
  · have hcomp : (g.comp h).comp (toCompletionLoc P T' s' S' hden') =
        toCompletionLoc P T' s' S' hden' := by
      rw [RingHom.comp_assoc, hhc, hgc]
    calc
      completionLocObjHom P T' s' S' hden' T s S hden h hh ≫
          completionLocObjHom P T s S hden T' s' S' hden' g hg =
        completionLocObjHom P T' s' S' hden' T' s' S' hden'
          (g.comp h) (hg.comp hh) :=
          (completionLocObjHom_eq_comp P T' s' S' hden' T s S hden T' s' S' hden'
            h g (g.comp h) hh hg (hg.comp hh) hhc hgc hcomp).symm
      _ = 𝟙 (completionLocObj P T' s' S' hden') :=
        completionLocObjHom_eq_id P T' s' S' hden' (g.comp h) (hg.comp hh) hcomp

/-- The forward morphism of {name}`completionLocObjIso` is the packaged forward comparison map. -/
@[simp]
theorem completionLocObjIso_hom [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S)
      (hg : Continuous g) (hh : Continuous h)
      (hgc : g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden')
      (hhc : h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T s S hden),
      (completionLocObjIso P T s S hden T' s' S' hden' g h hg hh hgc hhc).hom =
        completionLocObjHom P T s S hden T' s' S' hden' g hg := by
  intro g h hg hh hgc hhc
  rfl

/-- The inverse morphism of {name}`completionLocObjIso` is the packaged backward comparison map. -/
@[simp]
theorem completionLocObjIso_inv [IsTopologicalRing A]
    (P : PairOfDefinition A) (T : Finset A) (s : A)
    (S : Type u) [CommRing S] [Algebra A S] [IsLocalization.Away s S]
    (hden : HasDenominatorPower P T s S)
    (T' : Finset A) (s' : A)
    (S' : Type u) [CommRing S'] [Algebra A S'] [IsLocalization.Away s' S']
    (hden' : HasDenominatorPower P T' s' S') :
    letI := locUniformSpace P T s S hden
    letI := isUniformAddGroup_locUniformSpace P T s S hden
    letI := isTopologicalRing_locUniformSpace P T s S hden
    letI := locUniformSpace P T' s' S' hden'
    letI := isUniformAddGroup_locUniformSpace P T' s' S' hden'
    letI := isTopologicalRing_locUniformSpace P T' s' S' hden'
    ∀ (g : UniformSpace.Completion S →+* UniformSpace.Completion S')
      (h : UniformSpace.Completion S' →+* UniformSpace.Completion S)
      (hg : Continuous g) (hh : Continuous h)
      (hgc : g.comp (toCompletionLoc P T s S hden) = toCompletionLoc P T' s' S' hden')
      (hhc : h.comp (toCompletionLoc P T' s' S' hden') = toCompletionLoc P T s S hden),
      (completionLocObjIso P T s S hden T' s' S' hden' g h hg hh hgc hhc).inv =
        completionLocObjHom P T' s' S' hden' T s S hden h hh := by
  intro g h hg hh hgc hhc
  rfl

end PairOfDefinition

end

end TauCeti.Huber
