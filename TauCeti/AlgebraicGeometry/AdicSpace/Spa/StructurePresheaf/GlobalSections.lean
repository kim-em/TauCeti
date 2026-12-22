/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.BaseChange
public import TauCeti.RingTheory.Huber.LocalizationTopology.Trivial
import scripts.DocRoles

set_option doc.verso true

/-!
# Global sections of the presentation limit are $`A`

Let $`A` be a complete Hausdorff Huber ring and $`A^+` a subring of power-bounded elements. This
file identifies the value of
{name (full := TauCeti.ValuationSpectrum.presentationLimitPresheaf)}`presentationLimitPresheaf` on
the whole adic spectrum $`X = \operatorname{Spa}(A,A^+)` with $`A` itself, as an isomorphism of
complete separated topological rings, and says which map realises it: the canonical map from $`A`
to the sections over an open. This is Wedhorn's $`\mathcal{O}_X(X) = A` for a complete affinoid
ring, stated for {name (full := TauCeti.ValuationSpectrum.presentationLimit)}`presentationLimit`.

## The argument

For every presentation $`p` the structure map $`A \to A\langle p\rangle` is a morphism of
{forward_lean (ns := TauCeti.ValuationSpectrum)}`CompleteSeparatedTopCommRingCat`
({name (full := TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom)}`Presentation.toCompletionLocObjHom`),
and the restriction morphisms of refinements are compatible with these structure maps. They
therefore form a cone over the diagram of any open $`V`, whose lift is
{forward (full := TauCeti.ValuationSpectrum.toPresentationLimit)}`toPresentationLimit` :
$`A \longrightarrow \operatorname{presentationLimit}(V)`.

At $`V = \top` take the trivial presentation $`(\{1\}, 1)`. Its rational subset $`R(\{1\}/1)` is
the whole spectrum
({name (full := TauCeti.ValuationSpectrum.rationalSubset_singleton_one)}`rationalSubset_singleton_one`),
so the projection of the limit at it is an isomorphism
({name (full := TauCeti.ValuationSpectrum.isIso_presentationLimitπ)}`isIso_presentationLimitπ`); and
for complete Hausdorff $`A` its structure map $`A \to A\langle1/1\rangle` is an isomorphism
({name (full := TauCeti.Huber.PairOfDefinition.toCompletionLocHomeomorphDenomOne)}`toCompletionLocHomeomorphDenomOne`,
a consequence of the universal property of
$`A\langle T/s\rangle`). Since
{forward (full := TauCeti.ValuationSpectrum.toPresentationLimit)}`toPresentationLimit` followed by
that projection is that structure map, it is itself an isomorphism.

## Main definitions

* {name}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom` : the structure map
  $`A \to A\langle p\rangle` as a morphism of
  {forward_lean (ns := TauCeti.ValuationSpectrum)}`CompleteSeparatedTopCommRingCat`.
* {forward}`TauCeti.ValuationSpectrum.toPresentationLimit` : the canonical map
  $`A \longrightarrow \operatorname{presentationLimit}(V)`.
* {forward}`TauCeti.ValuationSpectrum.presentationLimitTopIso` : the isomorphism
  $`\operatorname{presentationLimit}(\top) \cong A`.

## Main results

* {name}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_completionLocObjHom`
  and {name}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_restrictionHom`:
  comparison and restriction morphisms commute with the structure maps.
* {forward}`TauCeti.ValuationSpectrum.toPresentationLimit_comp_πToPresentation` and
  {forward}`TauCeti.ValuationSpectrum.toPresentationLimit_comp_presentationLimitMap` : the canonical
  map projects to the structure maps and commutes with restriction.
* {forward}`TauCeti.ValuationSpectrum.toCompletionLocObjHom_comp_presentationLimitRationalIso_inv` :
  over a rational open $`R(p)`, the canonical map is the structure map $`A \to A\langle p\rangle`.
* {forward}`TauCeti.ValuationSpectrum.presentationLimit_spaBasicOpen_hom_ext` : morphisms out of the
  sections over a rational open are determined by their composites with the canonical map.
* {forward}`TauCeti.ValuationSpectrum.isIso_toPresentationLimit_top` : on the whole spectrum the
  canonical map is an isomorphism.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.1, where
  $`\mathcal{O}_X(X) = A` for a complete affinoid ring is the case $`U = X = R(\{1\}/1)` of
  $`\mathcal{O}_X(U) = A_U`.
-/

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace

public section

universe v

namespace TauCeti.ValuationSpectrum

open TauCeti.Huber TauCeti.Huber.PairOfDefinition

variable {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] {P : PairOfDefinition A}

/-! ## The canonical map from $`A` to the sections over an open -/

variable (Aplus : Subring A)

/-- *The canonical map $`A \longrightarrow \operatorname{presentationLimit}(V)`*: the lift of the
cone formed by the structure maps $`A \to A\langle T/s\rangle` of the presentations refining
{lean}`V`: Wedhorn's map $`A \to \mathcal{O}_X(V)`, stated for {name}`presentationLimit`. -/
noncomputable def toPresentationLimit (V : Opens ↥(spa Aplus)) :
    CompleteSeparatedTopCommRingCat.of A ⟶ presentationLimit (P := P) Aplus V :=
  eqToHom (presentationIndexCone_pt Aplus V _ (fun i ↦ i.pres.toCompletionLocObjHom)
      fun f ↦ Presentation.toCompletionLocObjHom_comp_restrictionHom f.le).symm ≫
    presentationLimitLift Aplus V (presentationIndexCone Aplus V _
      (fun i ↦ i.pres.toCompletionLocObjHom)
      fun f ↦ Presentation.toCompletionLocObjHom_comp_restrictionHom f.le)

/-- *The canonical map projects to the structure maps*: its component at a presentation
refining {lean}`V` is the structure map $`A \to A\langle T/s\rangle`. -/
@[reassoc (attr := simp)]
theorem toPresentationLimit_comp_πToPresentation (V : Opens ↥(spa Aplus))
    (i : PresentationIndex (P := P) Aplus V) :
    toPresentationLimit Aplus V ≫ presentationLimitπToPresentation Aplus V i =
      i.pres.toCompletionLocObjHom := by
  rw [toPresentationLimit, Category.assoc]
  exact presentationIndexCone_lift_comp_πToPresentation Aplus V _
    (fun i ↦ i.pres.toCompletionLocObjHom)
    (fun f ↦ Presentation.toCompletionLocObjHom_comp_restrictionHom f.le) i

/-- *The canonical map commutes with restriction*: restricting the image of {lean}`A` in the
sections over {lean}`V` to $`W \le V` gives its image in the sections over {lean}`W`. -/
@[reassoc (attr := simp)]
theorem toPresentationLimit_comp_presentationLimitMap {V W : Opens ↥(spa Aplus)} (h : W ≤ V) :
    toPresentationLimit Aplus V ≫ presentationLimitMap (P := P) h =
      toPresentationLimit Aplus W := by
  refine presentationLimit_hom_ext_toPresentation fun i ↦ ?_
  rw [Category.assoc, presentationLimitMap_comp_πToPresentation,
    toPresentationLimit_comp_πToPresentation_assoc, toPresentationLimit_comp_πToPresentation]
  -- the index of `V` obtained by restricting `i` has the same presentation as `i`
  have key {p q : Presentation P} (e : p = q) :
      p.toCompletionLocObjHom ≫ eqToHom (congrArg Presentation.completionLocObj e) =
        q.toCompletionLocObjHom := by
    subst e
    simp
  exact key (presentationIndexRestrict_obj_pres h i)

/-- *The canonical map commutes with transport along an equality of opens.* -/
theorem toPresentationLimit_comp_eqToHom {V W : Opens ↥(spa Aplus)} (e : V = W) :
    toPresentationLimit Aplus V ≫
        eqToHom (congrArg (presentationLimit (P := P) Aplus) e) =
      toPresentationLimit Aplus W := by
  subst e
  simp

/-- *The canonical map over a rational open is the structure map*: read through
{name}`presentationLimitRationalIso`, the canonical map from {lean}`A` to the sections over $`R(p)`
is the structure map $`A \to A\langle p\rangle`. -/
@[reassoc]
theorem toCompletionLocObjHom_comp_presentationLimitRationalIso_inv
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    p.toCompletionLocObjHom ≫ (presentationLimitRationalIso Aplus hAplus p hp).inv =
      toPresentationLimit Aplus (spaBasicOpen Aplus p.num p.den) := by
  rw [Iso.comp_inv_eq]
  simp

/-- *Morphisms out of the sections over a rational open are determined on {lean}`A`*: two morphisms
out of $`\operatorname{presentationLimit}(R(p))` into a complete separated topological ring agree
once they agree after the canonical map from {lean}`A`. The sections over $`R(p)` are
$`A\langle p\rangle`, in which the image of $`A[1/s]` is dense. -/
theorem presentationLimit_spaBasicOpen_hom_ext (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    {X : CompleteSeparatedTopCommRingCat.{v}}
    {f g : presentationLimit (P := P) Aplus (spaBasicOpen Aplus p.num p.den) ⟶ X}
    (h : toPresentationLimit Aplus _ ≫ f = toPresentationLimit Aplus _ ≫ g) : f = g := by
  rw [← (presentationLimitRationalIso Aplus hAplus p hp).hom_inv_id_assoc f,
    ← (presentationLimitRationalIso Aplus hAplus p hp).hom_inv_id_assoc g]
  refine congrArg _ (p.hom_ext ?_)
  -- through `presentationLimitRationalIso`, the canonical map is the structure map `A → A⟨p⟩`
  rw [← toCompletionLocObjHom_comp_presentationLimitRationalIso_inv Aplus hAplus p hp,
    Category.assoc, Category.assoc] at h
  have h' := congrArg (·.hom) h
  simp only [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom,
    Category.assoc] at h'
  rw [Presentation.toCompletionLocTopHom_eq, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.FullSubcategory.comp_hom, Category.assoc, Category.assoc]
  exact (cancel_epi (eqToHom _)).mp h'

/-! ## Global sections -/

/-- The structure map of the trivial presentation $`(\{1\}, 1)` is an isomorphism, for complete
Hausdorff {lean}`A`. -/
private theorem isIso_toCompletionLocObjHom_one :
    IsIso (Presentation.trivial P).toCompletionLocObjHom := by
  -- The projection equations identify the presentation for the denominator-one API.
  rw [show Presentation.trivial P =
    ⟨{1}, 1, hasDenominatorPower_denom_one P ({1} : Finset A) _⟩ from by ext <;> simp]
  have hpb : ∀ t ∈ ({1} : Finset A), IsPowerBounded t := fun t ht ↦ by
    rw [Finset.mem_singleton.mp ht]
    exact isPowerBounded_one
  let _ := locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let _ := isUniformAddGroup_locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let _ := isTopologicalRing_locUniformSpace P ({1} : Finset A) 1 (Localization.Away (1 : A))
    (hasDenominatorPower_denom_one P ({1} : Finset A) _)
  let r := toCompletionLocEquivDenomOne P ({1} : Finset A) hpb (Localization.Away (1 : A))
  let F : TopCommRingCat.of A ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away (1 : A))) :=
    ⟨_, continuous_toCompletionLoc P ({1} : Finset A) 1 _
      (hasDenominatorPower_denom_one P ({1} : Finset A) _)⟩
  let G : TopCommRingCat.of (UniformSpace.Completion (Localization.Away (1 : A))) ⟶
      TopCommRingCat.of A :=
    ⟨r.symm.toRingHom, continuous_toCompletionLocEquivDenomOne_symm P ({1} : Finset A) hpb _⟩
  have hFG : F ≫ G = 𝟙 _ := Subtype.ext <| RingHom.ext fun x ↦
    (congrArg r.symm (toCompletionLocEquivDenomOne_apply P ({1} : Finset A) hpb _ x).symm).trans
      (r.symm_apply_apply x)
  have hGF : G ≫ F = 𝟙 _ := Subtype.ext <| RingHom.ext fun x ↦
    (toCompletionLocEquivDenomOne_apply P ({1} : Finset A) hpb _ (r.symm x)).symm.trans
      (r.apply_symm_apply x)
  refine ⟨ObjectProperty.homMk
    (eqToHom (completionLocObj_obj P ({1} : Finset A) 1 _
      (hasDenominatorPower_denom_one P ({1} : Finset A) _)) ≫ G ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm), ?_, ?_⟩ <;>
    apply InducedCategory.hom_ext
  -- by `Presentation.toCompletionLocObjHom_hom`, the underlying morphism of the structure
  -- morphism is `F` between transports; `change` names it so that `hFG` and `hGF` apply
  · rw [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom]
    change (eqToHom _ ≫ F ≫ eqToHom _) ≫ eqToHom _ ≫ G ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hFG]
  · rw [ObjectProperty.FullSubcategory.comp_hom, Presentation.toCompletionLocObjHom_hom]
    change (eqToHom _ ≫ G ≫ eqToHom _) ≫ eqToHom _ ≫ F ≫ eqToHom _ = 𝟙 _
    simp [reassoc_of% hGF]

/-- The index of the whole spectrum given by the trivial presentation $`(\{1\}, 1)`: its rational
subset $`R(\{1\}/1)` is the whole adic spectrum. -/
private noncomputable def trivialIndex :
    PresentationIndex (P := P) Aplus ⊤ where
  pres := Presentation.trivial P
  isOpen_span := by simp
  le_open := le_top

/-- *On the whole spectrum the canonical map is an isomorphism*: for a complete Hausdorff Huber
ring and a subring $`A^+` of power-bounded elements, {lean}`A ⟶ presentationLimit Aplus ⊤` is an
isomorphism of complete separated topological rings. -/
theorem isIso_toPresentationLimit_top (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    IsIso (toPresentationLimit (P := P) Aplus ⊤) := by
  have hV : (⊤ : Opens ↥(spa Aplus)) ≤
      spaBasicOpen Aplus (trivialIndex (P := P) Aplus).pres.num
        (trivialIndex (P := P) Aplus).pres.den := fun v _ ↦
    mem_spaBasicOpen.mpr (by simp [trivialIndex])
  have := isIso_presentationLimitπ hAplus (trivialIndex Aplus) hV
  have : IsIso (trivialIndex (P := P) Aplus).pres.toCompletionLocObjHom :=
    isIso_toCompletionLocObjHom_one
  exact IsIso.of_isIso_fac_right
    (toPresentationLimit_comp_πToPresentation Aplus ⊤ (trivialIndex Aplus))

/-- *The global sections are {lean}`A`*: for a complete Hausdorff Huber ring and a subring $`A^+` of
power-bounded elements, the presentation limit over the whole adic spectrum is isomorphic to
{lean}`A` as a complete separated topological ring. This is Wedhorn §8.1's $`\mathcal{O}_X(X) = A`,
stated for {name}`presentationLimit`. Its inverse is the canonical map {name}`toPresentationLimit`
({forward}`presentationLimitTopIso_inv`). -/
noncomputable def presentationLimitTopIso (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    presentationLimit (P := P) Aplus ⊤ ≅ CompleteSeparatedTopCommRingCat.of A :=
  haveI := isIso_toPresentationLimit_top (P := P) Aplus hAplus
  (asIso (toPresentationLimit (P := P) Aplus ⊤)).symm

/-- The inverse of {name}`presentationLimitTopIso` is the canonical map from {lean}`A`. -/
@[simp]
theorem presentationLimitTopIso_inv (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) :
    (presentationLimitTopIso (P := P) Aplus hAplus).inv = toPresentationLimit Aplus ⊤ :=
  (rfl)

end TauCeti.ValuationSpectrum

end
