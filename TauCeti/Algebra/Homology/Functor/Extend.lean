/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import TauCeti.Algebra.Homology.Embedding.MapExtend
import scripts.DocRoles

set_option doc.verso true

/-!
# Functors applied to complexes extended by zero

Let $`e`, a term of {name}`ComplexShape.Embedding` from $`c` to $`c'`, be an embedding of complex
shapes and $`F \colon C \to D` a functor preserving zero morphisms between categories with zero
objects. Applying $`F` termwise to the extension $`\operatorname{extend}(K, e)` of a complex $`K`
gives the extension of $`F(K)`: in the degrees of the image of $`e` both complexes have the terms
of $`F(K)`, and in the other degrees both are zero. This is
{forward}`CategoryTheory.Functor.mapHomologicalComplexExtendIso`, a natural isomorphism
{name}`ComplexShape.Embedding.extendFunctor` (for $`e` and $`C`) followed by
{name}`CategoryTheory.Functor.mapHomologicalComplex` (for $`F` and $`c'`), isomorphic to
{name}`CategoryTheory.Functor.mapHomologicalComplex` (for $`F` and $`c`) followed by
{name}`ComplexShape.Embedding.extendFunctor` (for $`e` and $`D`) whose components are the
isomorphisms {name}`HomologicalComplex.mapExtendIso`. For an additive functor it descends to
homotopy categories ({forward}`CategoryTheory.Functor.mapHomotopyCategoryExtendIso`).

For instance, an injective resolution indexed by $`\mathbb{N}` becomes a complex indexed by
$`\mathbb{Z}` by extension along {name}`ComplexShape.embeddingUpNat`, and these isomorphisms say
that applying a functor commutes with this reindexing.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D]

section ZeroMorphisms

variable [HasZeroMorphisms C] [HasZeroObject C] [HasZeroMorphisms D] [HasZeroObject D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms] (e : c.Embedding c')

/-- Applying {lean}`F` to extensions of complexes gives the extensions of {lean}`F` applied to them,
naturally. Its components are {name}`HomologicalComplex.mapExtendIso`. -/
def mapHomologicalComplexExtendIso :
    e.extendFunctor C ⋙ F.mapHomologicalComplex c' ≅
      F.mapHomologicalComplex c ⋙ e.extendFunctor D :=
  NatIso.ofComponents (fun K ↦ HomologicalComplex.mapExtendIso F K e)
    (fun φ ↦ HomologicalComplex.mapExtendIso_hom_naturality F e φ)

@[simp]
lemma mapHomologicalComplexExtendIso_hom_app (K : HomologicalComplex C c) :
    (F.mapHomologicalComplexExtendIso e).hom.app K = (HomologicalComplex.mapExtendIso F K e).hom :=
  (rfl)

end ZeroMorphisms

variable [Preadditive C] [HasZeroObject C] [Preadditive D] [HasZeroObject D] (F : C ⥤ D)
  [F.Additive] (e : c.Embedding c') [e.IsRelIff]

/-- Applying an additive functor {lean}`F` commutes with extension along {lean}`e` on homotopy
categories. -/
def mapHomotopyCategoryExtendIso :
    e.extendHomotopyFunctor C ⋙ F.mapHomotopyCategory c' ≅
      F.mapHomotopyCategory c ⋙ e.extendHomotopyFunctor D :=
  Quotient.natIsoLift _
    (isoWhiskerRight (F.mapHomologicalComplexExtendIso e) (HomotopyCategory.quotient D c'))

@[simp]
lemma mapHomotopyCategoryExtendIso_hom_app_quotient_obj (K : HomologicalComplex C c) :
    (F.mapHomotopyCategoryExtendIso e).hom.app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient D c').map (HomologicalComplex.mapExtendIso F K e).hom :=
  (rfl)

end CategoryTheory.Functor
