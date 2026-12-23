/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import TauCeti.AlgebraicGeometry.Birational.RationalMap.Over
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import scripts.DocRoles

set_option doc.verso true

/-!
# Rational maps into proper schemes from schemes with valuation rings as local rings

Let $`X` be an integral $`S`-scheme all of whose local rings are valuation rings, for instance a
regular integral scheme of dimension one (a normal curve), and let $`Y` be an $`S`-scheme which is
universally closed and locally of finite type over $`S`. Then every $`S`-rational map
{forward_lean (ns := AlgebraicGeometry.Scheme)}`X ⤏ Y` is defined everywhere
({forward}`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_valuationRing`).

At a point $`x` of $`X`, the rational map gives a morphism
$`\operatorname{Spec} K(X) \longrightarrow Y` from the generic point, and whenever
$`\mathcal{O}_{X,x}` is a valuation ring with fraction field $`K(X)`, the existence part of the
valuative criterion lifts this morphism to
$`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow Y`, and the lift spreads out to a partial
map defined at $`x` which represents the same rational map
({forward}`AlgebraicGeometry.Scheme.exists_partialMap_of_valuationRing`).

When $`Y` is moreover separated over $`S`, these partial maps agree on the overlaps of their
domains, since they agree on the generic point, which is dense; so they glue to a morphism. This
gives the extension theorem: every $`S`-morphism $`\operatorname{Spec} K(X) \longrightarrow Y`
extends uniquely to an $`S`-morphism $`X \longrightarrow Y`
({forward}`AlgebraicGeometry.Scheme.homOfFunctionField`). Only the relative separatedness of $`Y` is
used; the base $`S` need not be separated. For curves this is the statement that a rational map from
a normal curve to a proper scheme extends to a morphism, through which morphisms of normal proper
curves are read off from embeddings of their function fields.

Taking $`X = S` gives the sections of a proper morphism over a base whose local rings are valuation
rings, for instance a Dedekind scheme (a locally Noetherian normal integral scheme of dimension at
most one, such as the spectrum of a Dedekind domain): restriction to the generic point identifies
the sections of a proper $`f : X \longrightarrow S` with the morphisms
$`\operatorname{Spec} K(S) \longrightarrow X` over the generic point of $`S`, that is with the
rational points of the generic fibre
({forward}`AlgebraicGeometry.Scheme.Hom.sectionEquivOfValuationRing`). On a model of a curve over a
Dedekind base, this extends every rational point of the generic fibre to a section, along which it
specializes to each closed fibre.

## Main definitions

* {forward}`AlgebraicGeometry.Scheme.homOfFunctionField`: the morphism $`X \longrightarrow Y`
  extending an $`S`-morphism $`\operatorname{Spec} K(X) \longrightarrow Y`.
* {forward}`AlgebraicGeometry.Scheme.Hom.sectionEquivOfValuationRing`: sections of a proper morphism
  over a base whose local rings are valuation rings correspond to morphisms from the generic point.

## Main results

* {forward}`AlgebraicGeometry.Scheme.exists_partialMap_of_valuationRing`: for $`X` integral over
  $`S` and $`Y` universally closed and locally of finite type over $`S`, for each point $`x` of $`X`
  whose local ring is a valuation ring, any $`S`-morphism
  $`\operatorname{Spec} K(X) \longrightarrow Y` extends to an $`S`-partial map defined at $`x`.
* {forward}`AlgebraicGeometry.Scheme.RationalMap.domain_eq_top_of_valuationRing`: an $`S`-rational
  map from an integral scheme whose local rings are valuation rings to a universally closed
  $`S`-scheme locally of finite type is defined everywhere.
* {forward}`AlgebraicGeometry.Scheme.fromSpecStalk_homOfFunctionField` and
  {forward}`AlgebraicGeometry.Scheme.eq_homOfFunctionField_iff`:
  {forward (full := AlgebraicGeometry.Scheme.homOfFunctionField)}`homOfFunctionField` extends the
  given morphism, and is the only $`S`-morphism that does.
* {forward}`AlgebraicGeometry.Scheme.Hom.existsUnique_section_of_valuationRing` and
  {forward}`AlgebraicGeometry.Scheme.Hom.existsUnique_section_of_isNormalScheme`: a morphism from
  the generic point of the base into a proper scheme extends uniquely to a section, over a base
  whose local rings are valuation rings and over a Dedekind scheme respectively.

## References

* R. Hartshorne, _Algebraic Geometry_, GTM 52, Springer, 1977, Proposition I.6.8 (the case of a
  nonsingular curve and a projective variety) and Theorem II.4.7 (the valuative criterion).
* The Stacks Project, Tag 0BX6 (spreading out morphisms from local rings).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y S : Scheme.{u}}

/-- The canonical morphisms from the spectra of stalks into an open subscheme are compatible with
generization: for a generization {lean}`y` of a point {lean}`x` of {lean}`U`, the morphism
$`\operatorname{Spec} \mathcal{O}_{X,y} \longrightarrow U` is the morphism
$`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow U` precomposed with {name}`Spec` of the
specialization map. -/
@[reassoc]
theorem Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem (U : X.Opens) {x y : X} (h : y ⤳ x)
    (hx : x ∈ U) :
    Spec.map (X.presheaf.stalkSpecializes h) ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem y (h.mem_open U.is_open' hx) := by
  rw [← cancel_mono U.ι]
  simp [SpecMap_stalkSpecializes_fromSpecStalk]

/-- The morphism $`\operatorname{Spec} K(X) \longrightarrow Y` of a partial map is its morphism
$`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow Y` at any point {lean}`x` of its domain,
precomposed with {name}`Spec` of the specialization map from the generic point. -/
@[reassoc]
theorem PartialMap.SpecMap_stalkSpecializes_fromSpecStalkOfMem [IrreducibleSpace X]
    (g : X.PartialMap Y) {x : X} (hx : x ∈ g.domain) :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      g.fromSpecStalkOfMem hx = g.fromFunctionField := by
  simp only [PartialMap.fromSpecStalkOfMem, Opens.SpecMap_stalkSpecializes_fromSpecStalkOfMem_assoc]

/-! ### Rational maps into universally closed schemes -/

section LocalExtension

/-- The valuative square with {lean}`φ` on top and
$`\operatorname{Spec} \mathcal{O}_{X,x} \longrightarrow S` at the bottom. -/
private noncomputable def valuativeSquare (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    (φ : Spec X.functionField ⟶ Y) (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : ValuativeCommSq sY where
  R := X.presheaf.stalk x
  domain := inferInstanceAs (IsDomain (X.presheaf.stalk x))
  valuationRing := ‹ValuationRing (X.presheaf.stalk x)›
  K := X.functionField
  i₁ := φ
  i₂ := X.fromSpecStalk x ≫ sX
  commSq := ⟨by
    rw [hφ, ← SpecMap_stalkSpecializes_fromSpecStalk_assoc (genericPoint_specializes x),
      RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]⟩

/-- The lift of {lean}`φ` to $`\operatorname{Spec} \mathcal{O}_{X,x}` given by the existence part of
the valuative criterion. -/
private noncomputable def valuativeLift (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    (valuativeSquare sX sY φ hφ x).commSq.LiftStruct :=
  ((UniversallyClosed.eq_valuativeCriterion.le _ _ sY ‹_›).1
    (valuativeSquare sX sY φ hφ x)).exists_lift.some

private theorem valuativeLift_comp (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    (valuativeLift sX sY φ hφ x).l ≫ sY = X.fromSpecStalk x ≫ sX :=
  (valuativeLift sX sY φ hφ x).fac_right

private theorem SpecMap_stalkSpecializes_valuativeLift (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
      (valuativeLift sX sY φ hφ x).l = φ :=
  (valuativeLift sX sY φ hφ x).fac_left

/-- The valuative lift at {lean}`x`, spread out to a partial map defined at {lean}`x`. -/
private noncomputable def localExtension (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] : X.PartialMap Y :=
  PartialMap.ofFromSpecStalk sX sY (valuativeLift sX sY φ hφ x).l
    (valuativeLift_comp sX sY φ hφ x)

private theorem mem_domain_localExtension (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ (localExtension sX sY φ hφ x).domain :=
  PartialMap.mem_domain_ofFromSpecStalk _ _ _ _

private theorem localExtension_hom_comp (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)] :
    (localExtension sX sY φ hφ x).hom ≫ sY = (localExtension sX sY φ hφ x).domain.ι ≫ sX :=
  PartialMap.ofFromSpecStalk_comp _ _ _ _

/-- At the generic point, the local extension at any point is {lean}`φ`. -/
private theorem fromSpecStalkOfMem_localExtension (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX)
    (x : X) [ValuationRing (X.presheaf.stalk x)]
    (h : genericPoint X ∈ (localExtension sX sY φ hφ x).domain) :
    (localExtension sX sY φ hφ x).fromSpecStalkOfMem h = φ := by
  refine Eq.trans ?_ (SpecMap_stalkSpecializes_valuativeLift sX sY φ hφ x)
  rw [← PartialMap.fromSpecStalkOfMem_ofFromSpecStalk sX sY _
    (valuativeLift_comp sX sY φ hφ x)]
  exact ((localExtension sX sY φ hφ x).SpecMap_stalkSpecializes_fromSpecStalkOfMem
    (mem_domain_localExtension sX sY φ hφ x)).symm

/-- *Local extension of a morphism from the generic point at a valuation-ring point*: let {lean}`X`
be an integral scheme over {lean}`S` via {lean}`sX`, let {lean}`Y` be universally closed and locally
of finite type over {lean}`S` via {lean}`sY`, and let $`x : X` be a point whose local ring is a
valuation ring. Then any {lean}`S`-morphism $`\varphi : \operatorname{Spec} K(X) \longrightarrow Y`
extends to an {lean}`S`-partial map {lean}`X ⤏ Y` defined at {lean}`x`. -/
theorem exists_partialMap_of_valuationRing (sX : X ⟶ S) (sY : Y ⟶ S) [IsIntegral X]
    [UniversallyClosed sY] [LocallyOfFiniteType sY] (φ : Spec X.functionField ⟶ Y)
    (hφ : φ ≫ sY = X.fromSpecStalk (genericPoint X) ≫ sX) (x : X)
    [ValuationRing (X.presheaf.stalk x)] :
    ∃ g : X.PartialMap Y, x ∈ g.domain ∧ g.IsOver sX sY ∧ g.fromFunctionField = φ :=
  ⟨localExtension sX sY φ hφ x, mem_domain_localExtension sX sY φ hφ x,
    ⟨localExtension_hom_comp sX sY φ hφ x⟩, fromSpecStalkOfMem_localExtension sX sY φ hφ x _⟩

end LocalExtension

section DomainOver

variable {X Y S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} [IsIntegral X]
  [UniversallyClosed sY] [LocallyOfFiniteType sY] (f : X ⤏ Y) [f.IsOver sX sY]

/-- Every point whose local ring is a valuation ring lies in the relative domain of definition of
an {lean}`S`-rational map into a universally closed, locally of finite type {lean}`S`-scheme. -/
theorem RationalMap.mem_domainOver_of_valuationRing (x : X) [ValuationRing (X.presheaf.stalk x)] :
    x ∈ f.domainOver sX sY := by
  obtain ⟨g, hx, hover, hff⟩ :=
    exists_partialMap_of_valuationRing sX sY f.fromFunctionField
      (f.fromFunctionField_comp_over sX sY) x
  have hgf : g.toRationalMap = f :=
    RationalMap.eq_of_fromFunctionField_eq _ _
      (by rw [RationalMap.fromFunctionField_toRationalMap, hff])
  exact RationalMap.mem_domainOver.mpr ⟨g, hover, hx, hgf⟩

end DomainOver

section UniversallyClosed

variable [X.Over S] [Y.Over S] [IsIntegral X] [UniversallyClosed (Y ↘ S)]
  [LocallyOfFiniteType (Y ↘ S)]
  (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x)) (φ : Spec X.functionField ⟶ Y)
  (hφ : φ ≫ Y ↘ S = X.fromSpecStalk _ ≫ X ↘ S)

private noncomputable abbrev localExt (x : X) : X.PartialMap Y :=
  haveI := hX x
  localExtension (X ↘ S) (Y ↘ S) φ hφ x

include hX in
/-- *Rational maps from schemes with valuation rings as local rings into universally closed schemes
are defined everywhere*: let {lean}`X` be an integral {lean}`S`-scheme whose local rings are
valuation rings (for instance a normal curve) and {lean}`Y` an {lean}`S`-scheme universally closed
and locally of finite type over {lean}`S`. Then every {lean}`S`-rational map {lean}`X ⤏ Y` is
defined at every point of {lean}`X`. -/
theorem RationalMap.domain_eq_top_of_valuationRing (f : X ⤏ Y) [f.IsOver (X ↘ S) (Y ↘ S)] :
    f.domain = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  have := hX x
  exact f.domainOver_le_domain (X ↘ S) (Y ↘ S) (f.mem_domainOver_of_valuationRing x)

include hX in
/-- *Rational maps from schemes with valuation rings as local rings into universally closed schemes
are defined everywhere*, in the form of the rational map spread out from an {lean}`S`-morphism
$`\varphi : \operatorname{Spec} K(X) \longrightarrow Y`. At a point $`x`, the valuative criterion
lifts {lean}`φ` to $`\operatorname{Spec} \mathcal{O}_{X,x}`, and the lift spreads out to a partial
map defined at $`x`. -/
theorem RationalMap.domain_ofFunctionField_eq_top :
    (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).domain = ⊤ := by
  have : (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ).IsOver (X ↘ S) (Y ↘ S) :=
    ⟨⟨PartialMap.ofFromSpecStalk (X ↘ S) (Y ↘ S) φ hφ,
      ⟨PartialMap.ofFromSpecStalk_comp _ _ _ _⟩, rfl⟩⟩
  exact domain_eq_top_of_valuationRing (S := S) hX (ofFunctionField (X ↘ S) (Y ↘ S) φ hφ)

/-! ### Extending morphisms from the generic point -/

private theorem isOpenCover_domain_localExtension :
    TopologicalSpace.IsOpenCover fun x ↦ (localExt hX φ hφ x).domain :=
  eq_top_iff.mpr fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr
    ⟨x, haveI := hX x; mem_domain_localExtension (X ↘ S) (Y ↘ S) φ hφ x⟩

variable [IsSeparated (Y ↘ S)]

/-- Two local extensions agree on the overlap of their domains: they are equivalent partial maps,
since both restrict to {lean}`φ` on the generic point, and {lean}`Y` is separated over {lean}`S`. -/
private theorem localExtension_compat (x y : X) :
    pullback.fst (localExt hX φ hφ x).domain.ι (localExt hX φ hφ y).domain.ι ≫
        (localExt hX φ hφ x).hom =
      pullback.snd _ _ ≫ (localExt hX φ hφ y).hom := by
  have := hX x
  have := hX y
  set g := localExt hX φ hφ x
  set g' := localExt hX φ hφ y
  have hη : genericPoint X ∈ g.domain :=
    (genericPoint_specializes x).mem_open g.domain.is_open'
      (mem_domain_localExtension (X ↘ S) (Y ↘ S) φ hφ x)
  have hη' : genericPoint X ∈ g'.domain :=
    (genericPoint_specializes y).mem_open g'.domain.is_open'
      (mem_domain_localExtension (X ↘ S) (Y ↘ S) φ hφ y)
  have : g.IsOver (X ↘ S) (Y ↘ S) := ⟨localExtension_hom_comp (X ↘ S) (Y ↘ S) φ hφ x⟩
  have : g'.IsOver (X ↘ S) (Y ↘ S) := ⟨localExtension_hom_comp (X ↘ S) (Y ↘ S) φ hφ y⟩
  have H := (PartialMap.equiv_iff_of_isSeparated (X ↘ S) (Y ↘ S)).mp
    (PartialMap.equiv_of_fromSpecStalkOfMem_eq g g' hη hη'
      ((fromSpecStalkOfMem_localExtension (X ↘ S) (Y ↘ S) φ hφ x hη).trans
        (fromSpecStalkOfMem_localExtension (X ↘ S) (Y ↘ S) φ hφ y hη').symm))
  rw [← cancel_epi (isPullback_opens_inf g.domain g'.domain).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
  exact H

/-- *A morphism from the generic point extends to the whole scheme*: for an integral
{lean}`S`-scheme {lean}`X` whose local rings are valuation rings and an {lean}`S`-scheme {lean}`Y`
universally closed, locally of finite type and separated over {lean}`S` (for instance proper over
{lean}`S`), the {lean}`S`-morphism $`X \longrightarrow Y` extending an {lean}`S`-morphism
$`\varphi : \operatorname{Spec} K(X) \longrightarrow Y`
({forward}`fromSpecStalk_homOfFunctionField`), which is unique
({forward}`eq_homOfFunctionField_iff`). The base {lean}`S` need not be separated. -/
noncomputable def homOfFunctionField : X ⟶ Y :=
  (X.openCoverOfIsOpenCover _ (isOpenCover_domain_localExtension hX φ hφ)).glueMorphisms
    (fun x ↦ (localExt hX φ hφ x).hom) (localExtension_compat hX φ hφ)

@[reassoc]
private theorem ι_homOfFunctionField (x : X) :
    (localExt hX φ hφ x).domain.ι ≫ homOfFunctionField hX φ hφ =
      (localExt hX φ hφ x).hom :=
  Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ (isOpenCover_domain_localExtension hX φ hφ))
    _ _ x

/-- {name}`homOfFunctionField` extends the morphism from the generic point. -/
@[reassoc (attr := simp)]
theorem fromSpecStalk_homOfFunctionField :
    X.fromSpecStalk (genericPoint X) ≫ homOfFunctionField hX φ hφ = φ := by
  have := hX (genericPoint X)
  have hη := mem_domain_localExtension (X ↘ S) (Y ↘ S) φ hφ (genericPoint X)
  rw [← Opens.fromSpecStalkOfMem_ι _ _ hη, Category.assoc, ι_homOfFunctionField]
  exact fromSpecStalkOfMem_localExtension (X ↘ S) (Y ↘ S) φ hφ _ hη

/-- {name}`homOfFunctionField` is a morphism over {lean}`S`. -/
instance isOver_homOfFunctionField : (homOfFunctionField hX φ hφ).IsOver S := by
  rw [Hom.isOver_iff]
  refine (X.openCoverOfIsOpenCover _ (isOpenCover_domain_localExtension hX φ hφ)).hom_ext _ _
    fun x ↦ ?_
  have := hX x
  -- the cover's inclusions are the inclusions of the domains of the local extensions
  exact (ι_homOfFunctionField_assoc hX φ hφ x _).trans
    (localExtension_hom_comp (X ↘ S) (Y ↘ S) φ hφ x)

/-- *The extension of a morphism from the generic point is unique*: an {lean}`S`-morphism
$`X \longrightarrow Y` is {lean}`homOfFunctionField hX φ hφ` exactly when it restricts to {lean}`φ`
on the generic point. -/
theorem eq_homOfFunctionField_iff (f : X ⟶ Y) [f.IsOver S] :
    f = homOfFunctionField hX φ hφ ↔ X.fromSpecStalk (genericPoint X) ≫ f = φ := by
  refine ⟨fun h ↦ h ▸ fromSpecStalk_homOfFunctionField hX φ hφ, fun h ↦ ?_⟩
  exact ext_of_isDominant_of_isSeparated' S (X.fromSpecStalk (genericPoint X))
    (by rw [h, fromSpecStalk_homOfFunctionField])

end UniversallyClosed

/-! ### Sections over a base whose local rings are valuation rings -/

section Sections

variable [IsIntegral S] (hS : ∀ s : S, ValuationRing (S.presheaf.stalk s)) (f : X ⟶ S)
  [UniversallyClosed f] [LocallyOfFiniteType f] [IsSeparated f]

/-- *Sections of a proper morphism are the rational points of its generic fibre*: over an integral
scheme {lean}`S` whose local rings are valuation rings, such as a Dedekind scheme, restriction to
the generic point identifies the sections of a morphism $`f : X \longrightarrow S` which is
universally closed, separated and locally of finite type (for instance proper) with the morphisms
$`\operatorname{Spec} K(S) \longrightarrow X` lying over the generic point of {lean}`S`, that is
with the $`K(S)`-rational points of the generic fibre. The base {lean}`S` need not be separated. -/
noncomputable def Hom.sectionEquivOfValuationRing :
    {σ : S ⟶ X // σ ≫ f = 𝟙 S} ≃
      {x : Spec S.functionField ⟶ X // x ≫ f = S.fromSpecStalk (genericPoint S)} :=
  letI : X.Over S := ⟨f⟩
  haveI : UniversallyClosed (X ↘ S) := ‹UniversallyClosed f›
  haveI : LocallyOfFiniteType (X ↘ S) := ‹LocallyOfFiniteType f›
  haveI : IsSeparated (X ↘ S) := ‹IsSeparated f›
  { toFun σ := ⟨S.fromSpecStalk (genericPoint S) ≫ σ.val, by
      rw [Category.assoc, σ.property, Category.comp_id]⟩
    invFun x := ⟨homOfFunctionField hS x.val (x.property.trans (Category.comp_id _).symm),
      (Hom.isOver_iff _).mp (isOver_homOfFunctionField hS _ _)⟩
    left_inv σ := by
      have : σ.val.IsOver S := (Hom.isOver_iff _).mpr σ.property
      exact Subtype.ext ((eq_homOfFunctionField_iff hS _ _ σ.val).mpr rfl).symm
    right_inv x := Subtype.ext (fromSpecStalk_homOfFunctionField hS _ _) }

/-- The section-to-generic-point map restricts a section to the generic point of the base. -/
@[simp]
theorem Hom.sectionEquivOfValuationRing_apply_coe (σ : {σ : S ⟶ X // σ ≫ f = 𝟙 S}) :
    (f.sectionEquivOfValuationRing hS σ : Spec S.functionField ⟶ X) =
      S.fromSpecStalk (genericPoint S) ≫ σ.val :=
  (rfl)

/-- The section attached to a morphism from the generic point of the base extends it. -/
@[reassoc (attr := simp)]
theorem Hom.fromSpecStalk_sectionEquivOfValuationRing_symm_apply_coe
    (x : {x : Spec S.functionField ⟶ X // x ≫ f = S.fromSpecStalk (genericPoint S)}) :
    S.fromSpecStalk (genericPoint S) ≫ ((f.sectionEquivOfValuationRing hS).symm x).val = x.val := by
  rw [← sectionEquivOfValuationRing_apply_coe hS f, Equiv.apply_symm_apply]

include hS in
/-- *A rational point of the generic fibre extends uniquely to a section*: over an integral scheme
{lean}`S` whose local rings are valuation rings, a morphism
$`\operatorname{Spec} K(S) \longrightarrow X` over the generic point of {lean}`S` is the restriction
of a unique section of $`f : X \longrightarrow S`, when {lean}`f` is universally closed, separated
and locally of finite type (for instance proper). -/
theorem Hom.existsUnique_section_of_valuationRing (x : Spec S.functionField ⟶ X)
    (hx : x ≫ f = S.fromSpecStalk (genericPoint S)) :
    ∃! σ : S ⟶ X, σ ≫ f = 𝟙 S ∧ S.fromSpecStalk (genericPoint S) ≫ σ = x := by
  obtain ⟨⟨σ, hσ⟩, h⟩ := (f.sectionEquivOfValuationRing hS).surjective ⟨x, hx⟩
  have hσx : S.fromSpecStalk (genericPoint S) ≫ σ = x := congrArg Subtype.val h
  refine ⟨σ, ⟨hσ, hσx⟩, fun τ hτ ↦ ?_⟩
  exact congrArg Subtype.val <| (f.sectionEquivOfValuationRing hS).injective
    (a₁ := ⟨τ, hτ.1⟩) (a₂ := ⟨σ, hσ⟩) (Subtype.ext (hτ.2.trans hσx.symm))

omit hS in
/-- *Sections of proper schemes over a Dedekind base*: let {lean}`S` be a locally Noetherian normal
integral scheme of dimension at most one, for instance the spectrum of a Dedekind domain or of a
field. A morphism $`\operatorname{Spec} K(S) \longrightarrow X` over the generic point of {lean}`S`
is the restriction of a unique section of $`f : X \longrightarrow S`, when {lean}`f` is universally
closed, separated and locally of finite type (for instance proper). -/
theorem Hom.existsUnique_section_of_isNormalScheme [IsLocallyNoetherian S]
    [TauCeti.AlgebraicGeometry.IsNormalScheme S] (hdim : topologicalKrullDim S ≤ 1)
    (x : Spec S.functionField ⟶ X) (hx : x ≫ f = S.fromSpecStalk (genericPoint S)) :
    ∃! σ : S ⟶ X, σ ≫ f = 𝟙 S ∧ S.fromSpecStalk (genericPoint S) ≫ σ = x :=
  have (y : TauCeti.AlgebraicGeometry.CodimensionOnePoint S) :
      IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk y.val y.property
  f.existsUnique_section_of_valuationRing
    (TauCeti.AlgebraicGeometry.Scheme.valuationRing_stalk_of_topologicalKrullDim_le_one hdim) x hx

end Sections

end AlgebraicGeometry.Scheme
