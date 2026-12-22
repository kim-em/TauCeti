/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Functors commute with the extension of complexes

Let $`e`, a {name}`ComplexShape.Embedding` from $`c` to $`c'`, be an embedding of complex shapes and
$`F \colon C \to D` a functor between categories with zero objects which preserves zero morphisms.
Extending a complex $`K` of shape $`c` along $`e` ({name}`HomologicalComplex.extend`) puts zero
objects in the degrees outside the image of $`e.f`. Applying $`F` degreewise to
$`\operatorname{extend}(K, e)` therefore gives $`F(0)` in those degrees, which is again a zero
object, so the result is isomorphic to the extension of the image of $`K` under $`F`
({forward}`HomologicalComplex.mapExtendIso`).

This lets statements about complexes indexed by $`\mathbb{N}`, such as Čech complexes, be
transported to their extensions to $`\mathbb{Z}`, which is the indexing used for bounded complexes,
compatibly with operations applied degreewise such as extension of scalars.

For the same reason, extension commutes with colimits: in a degree $`e.f(i)` the functor
{name}`ComplexShape.Embedding.extendFunctor` of $`e` and $`C` is evaluation in degree $`i`, and in
the other degrees it is zero. So a colimit of complexes indexed by $`\mathbb{N}`, such as relative
singular chains along a decreasing family of closed sets, remains a colimit after extension to
$`\mathbb{Z}`.

## Main definitions

* {forward}`HomologicalComplex.mapExtendIso`: the isomorphism
  $`F(\operatorname{extend}(K, e)) \cong \operatorname{extend}(F(K), e)` of complexes of shape
  $`c'`, natural in $`K` ({forward}`HomologicalComplex.mapExtendIso_hom_naturality`), with
  components given by {forward}`HomologicalComplex.mapExtendIso_hom_f` and
  {forward}`HomologicalComplex.mapExtendIso_inv_f`.

## Main results

* An instance saying that {name}`ComplexShape.Embedding.extendFunctor` of $`e` and $`C` preserves
  colimits of every shape that $`C` has.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D) [F.PreservesZeroMorphisms]
  (K : HomologicalComplex C c) (e : c.Embedding c')

namespace extend

/-- The canonical isomorphism $`F(X(K, i)) \cong X(F(K), i)` between the terms of the extension of
{lean}`K`, mapped by {lean}`F`, and those of the extension of the image of {lean}`K` under
{lean}`F`. -/
def mapXIso (i : Option ι) :
    F.obj (X K i) ≅ X ((F.mapHomologicalComplex c).obj K) i :=
  match i with
  | some _ => Iso.refl _
  | none => IsZero.iso (F.map_isZero (isZero_X _ rfl)) (isZero_X _ rfl)

/-- On a term {lean}`X K (some a)`, {name}`mapXIso` is the identity of {lean}`F.obj (K.X a)`, up to
the identifications {name}`HomologicalComplex.extend.XIso`. -/
lemma mapXIso_hom_of_eq_some {i : Option ι} {a : ι} (hi : i = some a) :
    (mapXIso F K i).hom =
      F.map (XIso K hi).hom ≫ (XIso ((F.mapHomologicalComplex c).obj K) hi).inv := by
  subst hi
  rw [XIso, XIso, eqToIso.hom, eqToIso.inv, eqToHom_map, eqToHom_trans]
  -- both sides are identities, of objects which agree up to unfolding the match defining `X`
  exact (eqToHom_refl _ _).symm

@[reassoc]
lemma mapXIso_hom_d (i j : Option ι) :
    (mapXIso F K i).hom ≫ d ((F.mapHomologicalComplex c).obj K) i j =
      F.map (d K i j) ≫ (mapXIso F K j).hom :=
  match i, j with
  | none, _ => by simp only [d_none_eq_zero, comp_zero, Functor.map_zero, zero_comp]
  -- `mapXIso` is `Iso.refl` on `some _`, and `d` of either extension at `some _, some _` is the
  -- differential of the complex, so both sides are `F.map (K.d _ _)` up to identities
  | some _, some _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | some _, none => by simp only [d_none_eq_zero', comp_zero, Functor.map_zero, zero_comp]

end extend

/-- *Functors commute with extension of complexes.* For a functor {lean}`F` preserving zero
morphisms between categories with zero objects, applying {lean}`F` degreewise to the extension
{lean}`K.extend e` gives the extension of the image of {lean}`K` under {lean}`F`. -/
def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  Hom.isoOfComponents (fun i' ↦ extend.mapXIso F K (e.r i'))
    fun i' j' _ ↦ extend.mapXIso_hom_d F K (e.r i') (e.r j')

/-- In a degree {lean}`e.f j`, the component of {name}`mapExtendIso` is the identity of
{lean}`F.obj (K.X j)`, up to the identifications {name}`HomologicalComplex.extendXIso` of the terms
of both extensions. -/
lemma mapExtendIso_hom_f {j : ι} {j' : ι'} (h : e.f j = j') :
    (mapExtendIso F K e).hom.f j' =
      F.map (K.extendXIso e h).hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  subst h
  exact extend.mapXIso_hom_of_eq_some F K (e.r_f j)

/-- In a degree {lean}`e.f j`, the component of the inverse of {name}`mapExtendIso` is the identity
of {lean}`F.obj (K.X j)`, up to the identifications {name}`HomologicalComplex.extendXIso` of the
terms of both extensions. -/
lemma mapExtendIso_inv_f {j : ι} {j' : ι'} (h : e.f j = j') :
    (mapExtendIso F K e).inv.f j' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom ≫
        F.map (K.extendXIso e h).inv := by
  rw [← cancel_epi ((mapExtendIso F K e).hom.f j'), ← comp_f, Iso.hom_inv_id, id_f,
    mapExtendIso_hom_f F K e h]
  simp [← F.map_comp]

variable {K} {L : HomologicalComplex C c}

/-- The isomorphism {name}`mapExtendIso` is natural in the complex: for a chain map
$`\varphi : K \longrightarrow L`, applying {lean}`F` to the extension of {lean}`φ` corresponds to
extending the image of {lean}`φ` under {lean}`F`. -/
@[reassoc]
lemma mapExtendIso_hom_naturality (φ : K ⟶ L) :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapExtendIso F L e).hom =
      (mapExtendIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext i'
  by_cases hi' : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi'
    simp only [comp_f, Functor.mapHomologicalComplex_map_f, extendMap_f _ e hi,
      mapExtendIso_hom_f F _ e hi, Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc,
      Iso.inv_hom_id_assoc]
  · exact (((F.mapHomologicalComplex c).obj L).isZero_extend_X e i'
      fun i hi ↦ hi' ⟨i, hi⟩).eq_of_tgt _ _

end HomologicalComplex

namespace ComplexShape.Embedding

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
  (C : Type*) [Category* C] [HasZeroMorphisms C] [HasZeroObject C]
  {J : Type*} [Category* J] [HasColimitsOfShape J C]

/-- Extension by zero along an embedding of complex shapes preserves colimits: in a degree that is
the image of $`i` under {name}`ComplexShape.Embedding.f` of $`e` it is evaluation in degree $`i`,
and in the other degrees it is zero. -/
instance : PreservesColimitsOfShape J (e.extendFunctor C) :=
  HomologicalComplex.preservesColimitsOfShape_of_eval _ fun i' ↦ by
    by_cases hi' : ∃ i, e.f i = i'
    · obtain ⟨i, hi⟩ := hi'
      exact preservesColimitsOfShape_of_natIso (e.extendFunctorCompEvalIso C hi).symm
    · exact Functor.preservesColimitsOfShape_of_isZero _
        (Functor.isZero _ fun K ↦ K.isZero_extend_X e i' fun i h ↦ hi' ⟨i, h⟩) _

end ComplexShape.Embedding
