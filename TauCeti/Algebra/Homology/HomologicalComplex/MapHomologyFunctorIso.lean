/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Squares of mapped complexes on homology

Let $`G : C \to D` be a functor preserving zero morphisms and homology. Homology of complexes
commutes with $`G` through
{name}`CategoryTheory.Functor.mapHomologicalComplexCompHomologyFunctorIso`. A comparison of $`G`
applied to a complex $`K` with a complex $`M` over $`D` therefore induces a comparison
$`G (H_i(K)) \cong H_i(M)`. This file shows that a commutative square relating $`G` applied to a
morphism $`\varphi : K \longrightarrow K'` with a morphism $`\psi : M \longrightarrow M'`, through
such comparisons, gives the corresponding square on homology
({forward}`CategoryTheory.Functor.map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv`).
It is the step that makes comparisons of homology induced by comparisons of complexes natural.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] [CategoryWithHomology C] [CategoryWithHomology D]
  (G : C ⥤ D) [G.PreservesZeroMorphisms] [G.PreservesHomology] {ι : Type*} {c : ComplexShape ι}

/-- A square of complexes relating {lean}`G` applied to {lean}`φ` with {lean}`ψ`, through
comparisons {lean}`e`, {lean}`e'` of the images under {lean}`G` of the sources and targets of
{lean}`φ` with those of {lean}`ψ`, gives the corresponding square on homology, through the
comparison of the image of the homology with the homology of the image complex. -/
@[reassoc]
lemma map_homologyMap_comp_mapHomologicalComplexCompHomologyFunctorIso_inv
    {K K' : HomologicalComplex C c} {M M' : HomologicalComplex D c} (φ : K ⟶ K') (ψ : M ⟶ M')
    (e : (G.mapHomologicalComplex c).obj K ≅ M) (e' : (G.mapHomologicalComplex c).obj K' ≅ M')
    (h : (G.mapHomologicalComplex c).map φ ≫ e'.hom = e.hom ≫ ψ) (i : ι) :
    G.map (HomologicalComplex.homologyMap φ i) ≫
        (G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K' ≫
          HomologicalComplex.homologyMap e'.hom i =
      (G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.app K ≫
          HomologicalComplex.homologyMap e.hom i ≫ HomologicalComplex.homologyMap ψ i := by
  have hi := (G.mapHomologicalComplexCompHomologyFunctorIso c i).inv.naturality φ
  dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor_map] at hi
  rw [reassoc_of% hi, ← HomologicalComplex.homologyMap_comp, h,
    HomologicalComplex.homologyMap_comp]

end CategoryTheory.Functor
