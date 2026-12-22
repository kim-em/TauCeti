/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.PresentationIndependence
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Basic
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
import scripts.DocRoles

set_option doc.verso true

/-!
# The presentation limit on a rational open is $`A\langle T/s\rangle`

Wedhorn §8.1 defines $`\mathcal{O}_X(V)` for an open $`V \subseteq \operatorname{Spa}(A, A^+)` as
the limit of $`A\langle T/s\rangle` over the rational subsets $`R(T/s) \subseteq V`, and states that
on a rational open $`U = R(T/s)` this limit is $`A_U = A\langle T/s\rangle` again. This file proves
that statement for {name (full := TauCeti.ValuationSpectrum.presentationLimit)}`presentationLimit`,
the limit indexed by admissible presentations: when $`A^+` consists of power-bounded elements, the
projection of $`\operatorname{presentationLimit}(A^+, R(T/s))` at the presentation $`(T, s)` itself
is an isomorphism, and under these isomorphisms the restriction maps of
{name (full := TauCeti.ValuationSpectrum.presentationLimitPresheaf)}`presentationLimitPresheaf`
between rational opens are the comparison maps of Wedhorn's Proposition 8.2(1).

## The argument

For a containment $`R(T'/s') \subseteq R(T/s)` there is a unique continuous homomorphism
$`A\langle T/s\rangle \to A\langle T'/s'\rangle` compatible with the structure maps from $`A`
({name (full := TauCeti.ValuationSpectrum.existsUnique_continuous_ringHom_of_rationalSubset_subset)}`existsUnique_continuous_ringHom_of_rationalSubset_subset`);
{name (full := TauCeti.ValuationSpectrum.homOfRationalSubsetSubset)}`homOfRationalSubsetSubset` is
it as a morphism of
{forward_lean (ns := TauCeti.Huber.PairOfDefinition.Presentation)}`CompleteSeparatedTopCommRingCat`.
Uniqueness makes these maps functorial, and identifies every restriction map of a refinement with
one of them.

If $`V \subseteq R(T/s)` and $`(T, s)` is an index of $`V`, the comparison maps out of
$`A\langle T/s\rangle` form a cone over the diagram of $`V`, which gives an inverse to the
projection at $`(T, s)`. That the projection is also injective comes from the key identity
{forward (full := TauCeti.ValuationSpectrum.presentationLimitπ_eq_π_comp)}`presentationLimitπ_eq_π_comp`:
the projection at any index $`j` factors through the projection at any index $`i` with
$`R(j) \subseteq R(i)`. To prove it, pass to the common refinement $`k` of $`i` and $`j`, which
presents $`R(i) \cap R(j) = R(j)`. The restriction map $`A_j \to A_k` is then a split monomorphism,
since the comparison map back is a left inverse.

## Main definitions

* {forward}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom` : the structure map
  $`A \to A\langle p\rangle` as a morphism of
  {forward_lean (ns := TauCeti.Huber.PairOfDefinition.Presentation)}`CompleteSeparatedTopCommRingCat`.
* {name}`TauCeti.ValuationSpectrum.homOfRationalSubsetSubset` : the comparison morphism
  $`A\langle T/s\rangle \longrightarrow A\langle T'/s'\rangle` of a containment
  $`R(T'/s') \subseteq R(T/s)`.
* {forward}`TauCeti.ValuationSpectrum.presentationLimitRationalIso` : the isomorphism
  $`\operatorname{presentationLimit}(A^+, R(T/s)) \cong A\langle T/s\rangle` for an admissible
  presentation $`(T, s)`.

## Main results

* {forward}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_completionLocObjHom`
  and
  {forward}`TauCeti.Huber.PairOfDefinition.Presentation.toCompletionLocObjHom_comp_restrictionHom` :
  comparison and restriction morphisms commute with the structure maps.
* {name}`TauCeti.ValuationSpectrum.restrictionHom_eq_homOfRationalSubsetSubset` : the restriction
  morphism of a refinement is the comparison morphism of the containment it induces.
* {forward}`TauCeti.ValuationSpectrum.presentationLimitπ_eq_π_comp` : projections of the limit
  factor through each other along comparison morphisms.
* {forward}`TauCeti.ValuationSpectrum.isIso_presentationLimitπ` : the projection at an index whose
  rational subset contains $`V` is an isomorphism.
* {forward}`TauCeti.ValuationSpectrum.bijective_presentationLimitRationalIso_hom` : sections over
  $`R(p)` are in bijection with $`A\langle p\rangle`, read through the isomorphism and the equality
  transport.
* {forward}`TauCeti.ValuationSpectrum.presentationLimitRationalIso_inv_comp_map_comp_hom` : between
  rational opens, the restriction maps of
  {name (full := TauCeti.ValuationSpectrum.presentationLimitPresheaf)}`presentationLimitPresheaf`
  are the comparison morphisms.

## References

* {cite "wedhorn_adic"}[T. Wedhorn, _Adic Spaces_] (arXiv:1910.05934v1), §8.1 and Proposition
  8.2(1).
-/

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace

public section

universe v

namespace TauCeti.Huber.PairOfDefinition

variable {A : Type v} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [CompleteSpace A] [T0Space A] {P : PairOfDefinition A}

/-! ### The structure maps as morphisms -/

/-- *The structure map $`A \to A\langle p\rangle`* of a presentation, as a morphism of
{name}`CompleteSeparatedTopCommRingCat` out of the complete Hausdorff ring {lean}`A`. -/
noncomputable def Presentation.toCompletionLocObjHom
    (p : Presentation P) : CompleteSeparatedTopCommRingCat.of A ⟶ p.completionLocObj := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  exact ObjectProperty.homMk (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A) ≫
    (⟨toCompletionLoc P p.num p.den _ p.hasDenominatorPower,
        continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩ :
      TopCommRingCat.of A ⟶
        TopCommRingCat.of (UniformSpace.Completion (Localization.Away p.den))) ≫
    eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm)

/-- The underlying morphism of {name}`Presentation.toCompletionLocObjHom` is the structure map
{name}`toCompletionLoc`, transported across {name}`CompleteSeparatedTopCommRingCat.of_obj` and
{name}`completionLocObj_obj`. -/
@[simp]
theorem Presentation.toCompletionLocObjHom_hom (p : Presentation P) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    p.toCompletionLocObjHom.hom = eqToHom (CompleteSeparatedTopCommRingCat.of_obj A) ≫
      (⟨toCompletionLoc P p.num p.den _ p.hasDenominatorPower,
          continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩ :
        TopCommRingCat.of A ⟶
          TopCommRingCat.of (UniformSpace.Completion (Localization.Away p.den))) ≫
      eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower).symm :=
  (rfl)

/-- The structure map $`A \to A\langle p\rangle` as a morphism of commutative rings, followed by the
comparison of $`A\langle p\rangle` with its object in {name}`CompleteSeparatedTopCommRingCat`, is
the underlying ring morphism of {name}`Presentation.toCompletionLocObjHom`. -/
theorem Presentation.ofHom_toCompletionLoc_comp_completionLocObjCommRingCatIso_inv
    (p : Presentation P) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    CommRingCat.ofHom (toCompletionLoc P p.num p.den _ p.hasDenominatorPower) ≫
        p.completionLocObjCommRingCatIso.inv =
      (forget₂ _root_.TopCommRingCat CommRingCat).map
          (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm) ≫
        (TopCommRingCat.isCompleteSeparated.ι ⋙ forget₂ TopCommRingCat CommRingCat).map
          p.toCompletionLocObjHom := by
  simp only [Presentation.completionLocObjCommRingCatIso_inv, Functor.comp_map,
    ObjectProperty.ι_map, Presentation.toCompletionLocObjHom_hom, Functor.map_comp]
  simp only [← Functor.map_comp_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  -- Both sides are now the same morphism up to the transport
  -- `CompleteSeparatedTopCommRingCat.of_obj`, which holds by `rfl`.
  rfl

/-- *Comparison morphisms over {lean}`A` commute with the structure maps*: a continuous ring
homomorphism $`A\langle p\rangle \to A\langle q\rangle` compatible with the structure maps from
{lean}`A`, as a morphism, carries the structure morphism of {lean}`p` to that of {lean}`q`. -/
theorem Presentation.toCompletionLocObjHom_comp_completionLocObjHom
    (p q : Presentation P) :
    letI := locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
    letI := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    ∀ (g : UniformSpace.Completion (Localization.Away p.den) →+*
        UniformSpace.Completion (Localization.Away q.den)) (hg : Continuous g),
      g.comp (toCompletionLoc P p.num p.den _ p.hasDenominatorPower) =
          toCompletionLoc P q.num q.den _ q.hasDenominatorPower →
        p.toCompletionLocObjHom ≫
            completionLocObjHom P p.num p.den _ p.hasDenominatorPower q.num q.den _
              q.hasDenominatorPower g hg =
          q.toCompletionLocObjHom := by
  let _ := locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := isUniformAddGroup_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := isTopologicalRing_locUniformSpace P p.num p.den _ p.hasDenominatorPower
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  intro g hg hgc
  let F : TopCommRingCat.of A ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away p.den)) :=
    ⟨_, continuous_toCompletionLoc P p.num p.den _ p.hasDenominatorPower⟩
  let G : TopCommRingCat.of (UniformSpace.Completion (Localization.Away p.den)) ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away q.den)) := ⟨g, hg⟩
  let H : TopCommRingCat.of A ⟶
      TopCommRingCat.of (UniformSpace.Completion (Localization.Away q.den)) :=
    ⟨_, continuous_toCompletionLoc P q.num q.den _ q.hasDenominatorPower⟩
  have hH : F ≫ G = H := Subtype.ext hgc
  apply InducedCategory.hom_ext
  rw [ObjectProperty.FullSubcategory.comp_hom, completionLocObjHom_hom,
    Presentation.toCompletionLocObjHom_hom, Presentation.toCompletionLocObjHom_hom]
  -- after the two `_hom` rewrites the underlying morphisms are `F`, `G` and `H` between
  -- transports; `change` names them so that `hH` applies
  change (eqToHom _ ≫ F ≫ eqToHom _) ≫ eqToHom _ ≫ G ≫ eqToHom _ = eqToHom _ ≫ H ≫ eqToHom _
  simp [reassoc_of% hH]

/-- *Restriction commutes with the structure maps*: the restriction morphism
$`A\langle p\rangle \to A\langle q\rangle` of a refinement $`p \le q` carries the structure morphism
of {lean}`p` to that of {lean}`q`. -/
@[reassoc (attr := simp)]
theorem Presentation.toCompletionLocObjHom_comp_restrictionHom
    {p q : Presentation P} (h : p ≤ q) :
    p.toCompletionLocObjHom ≫ Presentation.restrictionHom h = q.toCompletionLocObjHom := by
  obtain ⟨r, hr, hT⟩ := Presentation.le_def.mp h
  rw [Presentation.restrictionHom_eq h r hr hT, restrictionObjHom_eq_completionLocObjHom]
  exact p.toCompletionLocObjHom_comp_completionLocObjHom q _ _
    (restrictionRingHom_comp_toCompletionLoc P _ _ _ _ _ _ _ _ r hr hT)

end TauCeti.Huber.PairOfDefinition

namespace TauCeti.ValuationSpectrum

open CategoryTheory CategoryTheory.Limits _root_.TopologicalSpace TauCeti.Huber
  TauCeti.Huber.PairOfDefinition

variable {A : Type v} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  {P : PairOfDefinition A}

/-! ### The projections of the presentation limit -/

variable {Aplus : Subring A} {V : Opens ↥(spa Aplus)}

/-- *Projections factor through comparison morphisms*: if $`R(j) \subseteq R(i)` for two indices of
{lean}`V`, the projection of the limit at {lean}`j` is the projection at {lean}`i` followed by the
comparison morphism $`A\langle i\rangle \to A\langle j\rangle`. -/
theorem presentationLimitπ_eq_π_comp (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (i j : PresentationIndex (P := P) Aplus V)
    (h : rationalSubset Aplus j.pres.num j.pres.den ⊆ rationalSubset Aplus i.pres.num i.pres.den) :
    presentationLimitπToPresentation Aplus V j =
      presentationLimitπToPresentation Aplus V i ≫
        homOfRationalSubsetSubset Aplus hAplus h := by
  -- `k` refines `j` and `i`, and presents `R(j) ∩ R(i) = R(j)`
  let k := j.commonRefinement i
  have hk : rationalSubset Aplus j.pres.num j.pres.den ⊆
      rationalSubset Aplus k.pres.num k.pres.den := by
    rw [PresentationIndex.commonRefinement_pres, rationalSubset_commonRefinement]
    exact Set.subset_inter subset_rfl h
  -- the restriction `A_j → A_k` has the comparison map back as a left inverse
  have hsplit : Presentation.restrictionHom (j.le_commonRefinement_left i) ≫
      homOfRationalSubsetSubset Aplus hAplus hk = 𝟙 _ := by
    rw [restrictionHom_eq_homOfRationalSubsetSubset Aplus hAplus, homOfRationalSubsetSubset_comp,
      homOfRationalSubsetSubset_self]
  calc presentationLimitπToPresentation Aplus V j
      = presentationLimitπToPresentation Aplus V j ≫
          Presentation.restrictionHom (j.le_commonRefinement_left i) ≫
          homOfRationalSubsetSubset Aplus hAplus hk := by rw [hsplit, Category.comp_id]
    _ = presentationLimitπToPresentation Aplus V k ≫
        homOfRationalSubsetSubset Aplus hAplus hk := by
        rw [← Category.assoc, presentationLimitπ_comp_restriction (P := P)
          (j.le_commonRefinement_left i)]
    _ = presentationLimitπToPresentation Aplus V i ≫
        homOfRationalSubsetSubset Aplus hAplus h := by
        rw [← presentationLimitπ_comp_restriction (P := P)
            (j.le_commonRefinement_right i),
          Category.assoc, restrictionHom_eq_homOfRationalSubsetSubset Aplus hAplus,
          homOfRationalSubsetSubset_comp]

/-- *The projection at an index whose rational subset contains {lean}`V` is an isomorphism*: then
$`R(i) = V`, and the limit over the presentations inside {lean}`V` is $`A\langle i\rangle`. -/
theorem isIso_presentationLimitπ (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (i : PresentationIndex (P := P) Aplus V) (hV : V ≤ spaBasicOpen Aplus i.pres.num i.pres.den) :
    IsIso (presentationLimitπToPresentation Aplus V i) := by
  -- the comparison morphisms out of `A⟨i⟩` form a cone over the diagram of `V`
  let app (j : PresentationIndex (P := P) Aplus V) :=
    homOfRationalSubsetSubset Aplus hAplus (j.rationalSubset_subset hV)
  have naturality {j₁ j₂ : PresentationIndex (P := P) Aplus V} (f : j₁ ⟶ j₂) :
      app j₁ ≫ Presentation.restrictionHom f.le = app j₂ := by
    dsimp [app]
    rw [restrictionHom_eq_homOfRationalSubsetSubset Aplus hAplus,
      homOfRationalSubsetSubset_comp]
  let c := presentationIndexCone Aplus V i.pres.completionLocObj app naturality
  let inv := eqToHom
      (presentationIndexCone_pt Aplus V i.pres.completionLocObj app naturality).symm ≫
    presentationLimitLift Aplus V c
  refine ⟨inv, ?_, ?_⟩
  · refine presentationLimit_hom_ext_toPresentation fun j ↦ ?_
    dsimp [inv, c]
    simp only [Category.assoc]
    rw [presentationIndexCone_lift_comp_πToPresentation]
    exact (presentationLimitπ_eq_π_comp hAplus i j _).symm
  · dsimp [inv, c]
    simp only [Category.assoc]
    rw [presentationIndexCone_lift_comp_πToPresentation]
    exact homOfRationalSubsetSubset_self Aplus hAplus _

variable (Aplus) in
/-- *The presentation limit on a rational open is its coordinate ring*: for an admissible
presentation {lean}`p`, the limit over the presentations inside $`R(p)` is isomorphic to
$`A\langle p\rangle` by the projection at {lean}`p` itself
({forward}`presentationLimitRationalIso_hom`). This is Wedhorn §8.1's $`\mathcal{O}_X(U) = A_U`,
stated for {name}`presentationLimit`. -/
noncomputable def presentationLimitRationalIso (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    presentationLimit (P := P) Aplus (spaBasicOpen Aplus p.num p.den) ≅ p.completionLocObj :=
  haveI := isIso_presentationLimitπ (V := spaBasicOpen Aplus p.num p.den) hAplus ⟨p, hp, le_rfl⟩
    le_rfl
  asIso (presentationLimitπToPresentation Aplus _ ⟨p, hp, le_rfl⟩)

variable (Aplus) in
/-- The isomorphism {name}`presentationLimitRationalIso` is the projection at the presentation
itself. -/
@[simp]
theorem presentationLimitRationalIso_hom (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    (presentationLimitRationalIso Aplus hAplus p hp).hom =
      presentationLimitπToPresentation Aplus (spaBasicOpen Aplus p.num p.den)
        ⟨p, hp, le_rfl⟩ :=
  (rfl)

variable (Aplus) in
/-- The inverse of {name}`presentationLimitRationalIso`, followed by the projection at an index
{lean}`j`, is the comparison morphism $`A\langle p\rangle \to A\langle j\rangle`. -/
@[simp]
theorem presentationLimitRationalIso_inv_comp_π (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : Presentation P) (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    (j : PresentationIndex (P := P) Aplus (spaBasicOpen Aplus p.num p.den)) :
    (presentationLimitRationalIso Aplus hAplus p hp).inv ≫
        presentationLimitπToPresentation Aplus (spaBasicOpen Aplus p.num p.den) j =
      homOfRationalSubsetSubset Aplus hAplus (j.rationalSubset_subset le_rfl) := by
  rw [Iso.inv_comp_eq, presentationLimitRationalIso_hom]
  exact presentationLimitπ_eq_π_comp hAplus _ j _

variable (Aplus) in
/-- Read through {name}`presentationLimitRationalIso` and the transport along the equality of
objects {name}`completionLocObj_obj`, sections of the presentation limit over $`R(p)` are in
bijection with the elements of the completed rational localisation $`A\langle p\rangle`. -/
theorem bijective_presentationLimitRationalIso_hom
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (p : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A)) :
    Function.Bijective fun z : presentationLimit (P := P) Aplus (spaBasicOpen Aplus p.num p.den) ↦
      (eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower)).val
        ((presentationLimitRationalIso Aplus hAplus p hp).hom.hom.val z) :=
  (ConcreteCategory.bijective_of_isIso
    (eqToHom (completionLocObj_obj P p.num p.den _ p.hasDenominatorPower))).comp
    (ConcreteCategory.bijective_of_isIso (presentationLimitRationalIso Aplus hAplus p hp).hom)

/-- A comparison morphism followed by the transport along an equality of presentations is again
a comparison morphism. -/
theorem homOfRationalSubsetSubset_comp_eqToHom
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) {p q q' : Presentation P} (e : q = q')
    (h : rationalSubset Aplus q.num q.den ⊆ rationalSubset Aplus p.num p.den)
    (h' : rationalSubset Aplus q'.num q'.den ⊆ rationalSubset Aplus p.num p.den)
    (e' : q.completionLocObj = q'.completionLocObj) :
    homOfRationalSubsetSubset Aplus hAplus h ≫ eqToHom e' =
      homOfRationalSubsetSubset Aplus hAplus h' := by
  subst e
  rw [eqToHom_refl, Category.comp_id]

variable (Aplus) in
/-- *Between rational opens, restriction is the comparison morphism*: for admissible presentations
{lean}`p` and {lean}`q` with $`R(q) \subseteq R(p)`, the restriction map of the presentation limit
from $`R(p)` to $`R(q)` becomes, under {name}`presentationLimitRationalIso`, the comparison morphism
of Wedhorn's Proposition 8.2(1). -/
theorem presentationLimitRationalIso_inv_comp_map_comp_hom
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a) (p q : Presentation P)
    (hp : IsOpen (Ideal.span (p.num : Set A) : Set A))
    (hq : IsOpen (Ideal.span (q.num : Set A) : Set A))
    (h : spaBasicOpen Aplus q.num q.den ≤ spaBasicOpen Aplus p.num p.den) :
    (presentationLimitRationalIso Aplus hAplus p hp).inv ≫ presentationLimitMap (P := P) h ≫
        (presentationLimitRationalIso Aplus hAplus q hq).hom =
      homOfRationalSubsetSubset Aplus hAplus
        (spaBasicOpen_le_spaBasicOpen_iff.mp h) := by
  rw [presentationLimitRationalIso_hom, presentationLimitMap_comp_πToPresentation,
    reassoc_of% presentationLimitRationalIso_inv_comp_π]
  exact homOfRationalSubsetSubset_comp_eqToHom hAplus (presentationIndexRestrict_obj_pres h _) _ _ _

end TauCeti.ValuationSpectrum

end
