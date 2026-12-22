/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Comp.SpectralSequence
import scripts.DocRoles

set_option doc.verso true

/-!
# The abutment of the spectral sequence of a composite of right derived functors

Let $`F \colon C \to D` and $`G \colon D \to E` be additive functors between abelian categories with
K-injective replacements. The spectral sequence of the composite,
$`E_2^{p,q} = R^pG(R^qF(X)) \Rightarrow H^{p+q}(RG(RF(X[0])))`
({name}`CategoryTheory.Functor.rightDerivedCompSpectralSequence`), abuts to the right derived
functors of the composite when $`F` sends K-injective complexes to K-injective complexes: the
abutment in degree $`n` is $`R^n(F \ggg G)(X)`, naturally in $`X`
({forward}`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`). This is the abutment
identification {name}`CategoryTheory.Functor.rightDerivedSpectralObjectAbutmentIso` of the
truncation spectral object for $`H = H^0 \circ RG`, applied to the composite isomorphism
$`R^n(F \ggg G)(X) \cong H^n(RG(RF(X[0])))`
({name}`CategoryTheory.Functor.rightDerivedCompHomologyIso`).

The hypothesis holds when $`F` is right adjoint to a functor preserving finite limits
({forward}`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction`). For the
direct images $`f_*`, $`g_*` of sheaves along morphisms of sites, whose inverse images are exact,
this is the relative Leray spectral sequence
$`R^p g_* R^q f_* F \Rightarrow R^{p+q}(g \circ f)_* F`.

## Main definitions and results

* {forward}`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso`: the abutment in
  degree $`n` is $`R^n(F \ggg G)(X)`, with its naturality
  {forward (full := CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIso_hom_naturality)}`rightDerivedCompSpectralObjectAbutmentIso_hom_naturality`.
* {forward}`CategoryTheory.Functor.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction`: the same
  for a right adjoint $`F` whose left adjoint preserves finite limits.

## References

* [Stacks Project, Lemma 21.14.7 (Tag 0734)](https://stacks.math.columbia.edu/tag/0734), the
  relative Leray spectral sequence.
-/

public section

open CategoryTheory DerivedCategory Triangulated Abelian.SpectralObject Limits

universe w w' w'' v v' v'' u u' u''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasInjectiveResolutions C]
  [HasDerivedCategory.{w} C] [TauCeti.HasKInjectiveResolutions C]
  {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w'} D] [TauCeti.HasKInjectiveResolutions D]
  {E : Type u''} [Category.{v''} E] [Abelian E] [HasDerivedCategory.{w''} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]

/-- If {lean}`F` sends K-injective complexes to K-injective complexes, the abutment in degree
{lean}`n` of the spectral sequence $`R^pG(R^qF(X)) \Rightarrow H^{p+q}(RG(RF(X[0])))` of a composite
is $`R^n(F \ggg G)(X)`. The {lean}`n`th shift of $`H^0 \circ RG` (for the composite shift sequence)
is $`RG \ggg \operatorname{homologyFunctor}(E, n)` by definition, so the inverse of
{name}`rightDerivedCompHomologyIso` identifies it with $`R^n(F \ggg G)` on $`RF(X[0])`. -/
noncomputable def rightDerivedCompSpectralObjectAbutmentIso
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  F.rightDerivedSpectralObjectAbutmentIso (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0) X n
    (F.rightDerivedCompHomologyIso G hF n).symm

/-- The identification of the abutment with $`R^n(F \ggg G)(X)` is the identification of the
abutment of the truncation spectral object with the $`n`th shift of $`H^0 \circ RG` evaluated at
$`RF(X[0])`, which is $`H^n(RG(RF(X[0])))`, followed by the inverse of
{name}`rightDerivedCompHomologyIso`. -/
lemma rightDerivedCompSpectralObjectAbutmentIso_hom
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I)) (X : C) (n : ℕ) :
    (F.rightDerivedCompSpectralObjectAbutmentIso G hF X n).hom =
      (TStructure.t.abutmentMapHomologicalFunctorSpectralObjectIso
          (G.rightDerivedFunctor ⋙ homologyFunctor E 0)
          (F.rightDerivedFunctor.obj ((singleFunctor C 0).obj X)) n).hom ≫
        (F.rightDerivedCompHomologyIso G hF n).inv.app X :=
  F.rightDerivedSpectralObjectAbutmentIso_hom X n _

/-- The identification of the abutment with $`R^n(F \ggg G)(X)` is natural in {lean}`X`. -/
@[reassoc]
lemma rightDerivedCompSpectralObjectAbutmentIso_hom_naturality
    (hF : ∀ (I : CochainComplex C ℤ), I.IsKInjective →
      CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj I))
    {X Y : C} (f : X ⟶ Y) (n : ℕ) :
    (((rightDerivedCompSpectralObjectFunctor F G).map f).hom (n : ℤ)).app
        (ComposableArrows.mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ ⊤))) ≫
      (F.rightDerivedCompSpectralObjectAbutmentIso G hF Y n).hom =
    (F.rightDerivedCompSpectralObjectAbutmentIso G hF X n).hom ≫
      ((F ⋙ G).rightDerived n).map f :=
  F.rightDerivedSpectralObjectAbutmentIso_hom_naturality
    (H := G.rightDerivedFunctor ⋙ homologyFunctor E 0) f n
    (F.rightDerivedCompHomologyIso G hF n).symm

/-- If {lean}`F` is right adjoint to a functor preserving finite limits, the abutment in degree
{lean}`n` of the spectral sequence $`R^pG(R^qF(X)) \Rightarrow H^{p+q}(RG(RF(X[0])))` of a composite
is $`R^n(F \ggg G)(X)`. For direct images of sheaves this is the abutment $`R^{p+q}(g \circ f)_* F`
of the relative Leray spectral sequence. -/
noncomputable def rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction {L : D ⥤ C}
    (adj : L ⊣ F) [PreservesFiniteLimits L] (X : C) (n : ℕ) :
    (rightDerivedCompSpectralObject F G X).abutment n ≅ ((F ⋙ G).rightDerived n).obj X :=
  F.rightDerivedCompSpectralObjectAbutmentIso G
    (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I) X n

/-- The abutment identification for a right adjoint {lean}`F` is
{name}`rightDerivedCompSpectralObjectAbutmentIso`, so its lemmas
{name}`rightDerivedCompSpectralObjectAbutmentIso_hom` and
{name}`rightDerivedCompSpectralObjectAbutmentIso_hom_naturality` apply to it.
-/
lemma rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction_eq {L : D ⥤ C} (adj : L ⊣ F)
    [PreservesFiniteLimits L] (X : C) (n : ℕ) :
    F.rightDerivedCompSpectralObjectAbutmentIsoOfAdjunction G adj X n =
      F.rightDerivedCompSpectralObjectAbutmentIso G
        (fun I _ ↦ CochainComplex.isKInjective_map_of_adjunction adj I) X n :=
  (rfl)

end CategoryTheory.Functor
