/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.AlgebraicTopology.ClassifyingSpace.HomotopyFunctor
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental group is left adjoint to the classifying space

Let $`\mathcal{C}` be the full subcategory of the pointed homotopy category on the path-connected
Hausdorff CW complexes, with an arbitrary base point
({forward}`TauCeti.PointedHomotopyCat.isPathConnectedCWComplex`). Milnor's classifying space lands
in $`\mathcal{C}`, so the classifying-space functor restricts to a functor
{forward}`TauCeti.classifyingSpaceCWFunctor` from {name}`GrpCat` to $`\mathcal{C}`. The fundamental
group, restricted to $`\mathcal{C}`, is its left adjoint
({forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction`): the hom-set
bijection $`(\pi_1(X, x) \longrightarrow G) \simeq (X \longrightarrow BG)` is the inverse
of {name}`TauCeti.classifyingSpaceHomotopyFunctorHomEquiv`, which sends a pointed homotopy
class to the homomorphism it induces, read through $`\pi_1(BG) \cong G`. The counit is the natural
isomorphism {name}`TauCeti.classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso` from
$`\pi_1 \circ B` to the identity
({forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction_counit_app`).

The CW hypothesis on the source is needed: the Warsaw circle has trivial fundamental group but
maps to the circle, a model of $`B \mathbb{Z}`, by a map that is not null-homotopic.

## Main definitions

* {forward}`TauCeti.PointedHomotopyCat.isPathConnectedCWComplex`: the path-connected Hausdorff CW
  complexes in the pointed homotopy category.
* {forward}`TauCeti.classifyingSpaceCWFunctor`: the classifying-space functor into them.
* {forward}`TauCeti.fundamentalGroupCWFunctor`: the fundamental group on them.
* {forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction`: the adjunction $`\pi_1 \dashv B`.
* {forward}`TauCeti.classifyingSpaceCWFunctorFullyFaithful`: as the counit is an isomorphism, $`B`
  is fully faithful, with the corresponding {name}`CategoryTheory.Functor.Full` and
  {name}`CategoryTheory.Functor.Faithful` instances.

## Main results

* {forward}`TauCeti.PointedHomotopyCat.isPathConnectedCWComplex_iff`,
  {forward}`TauCeti.PointedHomotopyCat.isPathConnectedCWComplex_of`: membership in the subcategory.

* {forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction_homEquiv_symm_apply`,
  {forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction_homEquiv_apply`: the hom-set
  bijection sends a pointed homotopy class to the homomorphism it induces on fundamental groups.
* {forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction_unit_app`: the unit is the class
  $`X \longrightarrow B(\pi_1(X))` inducing the identity.
* {forward}`TauCeti.fundamentalGroupClassifyingSpaceAdjunction_counit_app`: the counit is
  {forward_lean (ns := TauCeti.PointedHomotopyCat)}`classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso`.

## References

* A. Hatcher, _Algebraic Topology_, Cambridge University Press, 2002, Section 1.B, Proposition
  1B.9.
-/

public section

noncomputable section

open CategoryTheory

universe u

namespace TauCeti

namespace PointedHomotopyCat

/-- The objects of the pointed homotopy category whose based space is a path-connected Hausdorff
CW complex, with an arbitrary base point. -/
def isPathConnectedCWComplex : ObjectProperty PointedHomotopyCat.{u} :=
  fun X ↦ T2Space X.as.carrier ∧ Nonempty (Topology.CWComplex (Set.univ : Set X.as.carrier)) ∧
    PathConnectedSpace X.as.carrier

theorem isPathConnectedCWComplex_iff {X : PointedHomotopyCat.{u}} :
    isPathConnectedCWComplex X ↔ T2Space X.as.carrier ∧
      Nonempty (Topology.CWComplex (Set.univ : Set X.as.carrier)) ∧
        PathConnectedSpace X.as.carrier :=
  Iff.rfl

/-- A path-connected Hausdorff CW complex lies in {name}`isPathConnectedCWComplex`. -/
theorem isPathConnectedCWComplex_of {X : PointedHomotopyCat.{u}} [T2Space X.as.carrier]
    [Topology.CWComplex (Set.univ : Set X.as.carrier)] [PathConnectedSpace X.as.carrier] :
    isPathConnectedCWComplex X :=
  ⟨‹_›, ⟨‹_›⟩, ‹_›⟩

instance (X : isPathConnectedCWComplex.{u}.FullSubcategory) : T2Space X.obj.as.carrier :=
  (isPathConnectedCWComplex_iff.1 X.property).1

instance (X : isPathConnectedCWComplex.{u}.FullSubcategory) :
    PathConnectedSpace X.obj.as.carrier :=
  (isPathConnectedCWComplex_iff.1 X.property).2.2

/-- A CW structure on an object of {name}`isPathConnectedCWComplex`, chosen from its property. It is
a local instance only: the property records that a CW structure exists, not which one. -/
@[instance_reducible] private def cwComplex (X : isPathConnectedCWComplex.{u}.FullSubcategory) :
    Topology.CWComplex (Set.univ : Set X.obj.as.carrier) :=
  (isPathConnectedCWComplex_iff.1 X.property).2.1.some

end PointedHomotopyCat

open PointedHomotopyCat

attribute [local instance] PointedHomotopyCat.cwComplex

/-- Milnor's classifying space is a path-connected Hausdorff CW complex. -/
theorem isPathConnectedCWComplex_classifyingSpaceHomotopyFunctor_obj (G : GrpCat.{u}) :
    isPathConnectedCWComplex (classifyingSpaceHomotopyFunctor.obj G) :=
  ⟨inferInstanceAs (T2Space (classifyingSpaceFunctor.obj G).carrier),
    ⟨inferInstanceAs (Topology.CWComplex (Set.univ : Set (classifyingSpaceFunctor.obj G).carrier))⟩,
    inferInstanceAs (PathConnectedSpace (classifyingSpaceFunctor.obj G).carrier)⟩

/-- The classifying-space functor, as a functor into the path-connected Hausdorff CW complexes of
the pointed homotopy category. -/
@[expose] def classifyingSpaceCWFunctor : GrpCat.{u} ⥤ isPathConnectedCWComplex.FullSubcategory :=
  ObjectProperty.lift _ classifyingSpaceHomotopyFunctor
    isPathConnectedCWComplex_classifyingSpaceHomotopyFunctor_obj

-- Not `@[simp]`: it rewrites objects inside the types of morphisms.
theorem classifyingSpaceCWFunctor_obj_obj (G : GrpCat.{u}) :
    (classifyingSpaceCWFunctor.obj G).obj = classifyingSpaceHomotopyFunctor.obj G :=
  rfl

@[simp]
theorem classifyingSpaceCWFunctor_map_hom {G G' : GrpCat.{u}} (φ : G ⟶ G') :
    (classifyingSpaceCWFunctor.map φ).hom = classifyingSpaceHomotopyFunctor.map φ :=
  rfl

/-- The fundamental group of a path-connected Hausdorff CW complex in the pointed homotopy
category. -/
@[expose] def fundamentalGroupCWFunctor :
    isPathConnectedCWComplex.{u}.FullSubcategory ⥤ GrpCat.{u} :=
  isPathConnectedCWComplex.ι ⋙ fundamentalGroupFunctor

-- Not `@[simp]`: it rewrites objects inside the types of morphisms.
theorem fundamentalGroupCWFunctor_obj (X : isPathConnectedCWComplex.{u}.FullSubcategory) :
    fundamentalGroupCWFunctor.obj X = fundamentalGroupFunctor.obj X.obj :=
  rfl

@[simp]
theorem fundamentalGroupCWFunctor_map {X Y : isPathConnectedCWComplex.{u}.FullSubcategory}
    (f : X ⟶ Y) : fundamentalGroupCWFunctor.map f = fundamentalGroupFunctor.map f.hom :=
  rfl

/-- The identification $`\pi_1(BG) \cong G` of
{name}`classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso`, typed for the objects of
{name}`classifyingSpaceCWFunctor` (definitionally {lean}`classifyingSpaceHomotopyFunctor.obj G`). -/
private def counitApp (G : GrpCat.{u}) :
    fundamentalGroupFunctor.obj (classifyingSpaceCWFunctor.obj G).obj ⟶ G :=
  classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.app G

private theorem map_comp_counitApp {G G' : GrpCat.{u}} (φ : G ⟶ G') :
    fundamentalGroupFunctor.map (classifyingSpaceCWFunctor.map φ).hom ≫ counitApp G' =
      counitApp G ≫ φ :=
  classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.naturality φ

/-- The bijection $`(\pi_1(X) \longrightarrow G) \simeq (X \longrightarrow BG)` underlying the
adjunction: the inverse of {name}`classifyingSpaceHomotopyFunctorHomEquiv`, transported along the
inclusion of the full subcategory. The object {lean}`X.obj` is
{lean}`PointedHomotopyCat.quotient.obj X.obj.as` by definition. -/
private def homEquiv (X : isPathConnectedCWComplex.{u}.FullSubcategory) (G : GrpCat.{u}) :
    (fundamentalGroupCWFunctor.obj X ⟶ G) ≃ (X ⟶ classifyingSpaceCWFunctor.obj G) :=
  (classifyingSpaceHomotopyFunctorHomEquiv X.obj.as G).symm.trans
    (isPathConnectedCWComplex.fullyFaithfulι.homEquiv (X := X)
      (Y := classifyingSpaceCWFunctor.obj G)).symm

private theorem homEquiv_symm_apply (X : isPathConnectedCWComplex.{u}.FullSubcategory)
    (G : GrpCat.{u}) (f : X ⟶ classifyingSpaceCWFunctor.obj G) :
    (homEquiv X G).symm f = fundamentalGroupFunctor.map f.hom ≫ counitApp G :=
  classifyingSpaceHomotopyFunctorHomEquiv_apply X.obj.as G f.hom

/-- *The fundamental group is left adjoint to the classifying space* on path-connected Hausdorff CW
complexes: pointed homotopy classes $`X \longrightarrow BG` correspond to homomorphisms
$`\pi_1(X) \longrightarrow G`. -/
def fundamentalGroupClassifyingSpaceAdjunction :
    fundamentalGroupCWFunctor.{u} ⊣ classifyingSpaceCWFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun f g ↦ by
        rw [homEquiv_symm_apply, homEquiv_symm_apply, ObjectProperty.FullSubcategory.comp_hom,
          Functor.map_comp, Category.assoc, fundamentalGroupCWFunctor_map]
        -- As in `homEquiv_naturality_right`, the sides differ only in implicit objects, related
        -- by `fundamentalGroupCWFunctor_obj` and `classifyingSpaceCWFunctor_obj_obj`.
        rfl
      homEquiv_naturality_right := fun {X G G'} f φ ↦ (homEquiv X G').symm.injective <| by
        simp only [Equiv.symm_apply_apply, homEquiv_symm_apply,
          ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc,
          map_comp_counitApp]
        rw [← Category.assoc, ← homEquiv_symm_apply, Equiv.symm_apply_apply]
        -- The two sides differ only in the implicit source, `fundamentalGroupCWFunctor.obj X`
        -- against `fundamentalGroupFunctor.obj X.obj`, equal by `fundamentalGroupCWFunctor_obj`.
        rfl }

/-- The hom-set bijection of {name}`fundamentalGroupClassifyingSpaceAdjunction` sends a pointed
homotopy class $`X \longrightarrow BG` to the homomorphism it induces, read through
$`\pi_1(BG) \cong G`. -/
@[simp]
theorem fundamentalGroupClassifyingSpaceAdjunction_homEquiv_symm_apply
    (X : isPathConnectedCWComplex.{u}.FullSubcategory) (G : GrpCat.{u})
    (f : X ⟶ classifyingSpaceCWFunctor.obj G) :
    (fundamentalGroupClassifyingSpaceAdjunction.homEquiv X G).symm f =
      fundamentalGroupFunctor.map f.hom ≫
        classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.app G := by
  rw [fundamentalGroupClassifyingSpaceAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact homEquiv_symm_apply X G f

/-- The hom-set bijection of {name}`fundamentalGroupClassifyingSpaceAdjunction` sends a homomorphism
$`\varphi : \pi_1(X) \longrightarrow G` to the pointed homotopy class $`X \longrightarrow BG`
inducing {lean}`φ`, read through $`\pi_1(BG) \cong G`. It is stated without naming a CW structure on
{lean}`X`, which {name}`isPathConnectedCWComplex` only asserts to exist. -/
theorem fundamentalGroupClassifyingSpaceAdjunction_homEquiv_apply
    (X : isPathConnectedCWComplex.{u}.FullSubcategory) (G : GrpCat.{u})
    (φ : fundamentalGroupCWFunctor.obj X ⟶ G) :
    fundamentalGroupFunctor.map (fundamentalGroupClassifyingSpaceAdjunction.homEquiv X G φ).hom ≫
        classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.app G = φ := by
  rw [← fundamentalGroupClassifyingSpaceAdjunction_homEquiv_symm_apply, Equiv.symm_apply_apply]

/-- The unit of {name}`fundamentalGroupClassifyingSpaceAdjunction` at {lean}`X` is the pointed
homotopy class $`X \longrightarrow B(\pi_1(X))` inducing the identity of $`\pi_1(X)`, read through
$`\pi_1(B(\pi_1(X))) \cong \pi_1(X)`. -/
theorem fundamentalGroupClassifyingSpaceAdjunction_unit_app
    (X : isPathConnectedCWComplex.{u}.FullSubcategory) :
    fundamentalGroupFunctor.map (fundamentalGroupClassifyingSpaceAdjunction.unit.app X).hom ≫
        classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.app
          (fundamentalGroupCWFunctor.obj X) = 𝟙 _ := by
  rw [← Adjunction.homEquiv_id, fundamentalGroupClassifyingSpaceAdjunction_homEquiv_apply]
  -- Both identities are on `π₁(X)`: `(𝟭 _).obj X` is `X` and `fundamentalGroupCWFunctor.obj X` is
  -- `fundamentalGroupFunctor.obj X.obj` (`fundamentalGroupCWFunctor_obj`).
  rfl

/-- The counit of {name}`fundamentalGroupClassifyingSpaceAdjunction` is the identification
$`\pi_1(BG) \cong G` of {name}`classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso`. -/
@[simp]
theorem fundamentalGroupClassifyingSpaceAdjunction_counit_app (G : GrpCat.{u}) :
    fundamentalGroupClassifyingSpaceAdjunction.counit.app G =
      classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.hom.app G := by
  have h := fundamentalGroupClassifyingSpaceAdjunction_homEquiv_symm_apply _ G (𝟙 _)
  simp only [Adjunction.homEquiv_counit, ObjectProperty.FullSubcategory.id_hom,
    fundamentalGroupCWFunctor_map, CategoryTheory.Functor.map_id] at h
  exact h

instance (G : GrpCat.{u}) : IsIso (fundamentalGroupClassifyingSpaceAdjunction.counit.app G) := by
  rw [fundamentalGroupClassifyingSpaceAdjunction_counit_app]
  exact Iso.isIso_hom (classifyingSpaceHomotopyFunctorCompFundamentalGroupFunctorIso.app G)

instance : IsIso fundamentalGroupClassifyingSpaceAdjunction.{u}.counit :=
  NatIso.isIso_of_isIso_app _

/-- The classifying space is fully faithful as a functor into the path-connected Hausdorff CW
complexes, since the counit of {name}`fundamentalGroupClassifyingSpaceAdjunction` is an isomorphism.
-/
def classifyingSpaceCWFunctorFullyFaithful : classifyingSpaceCWFunctor.{u}.FullyFaithful :=
  fundamentalGroupClassifyingSpaceAdjunction.fullyFaithfulROfIsIsoCounit

instance : classifyingSpaceCWFunctor.{u}.Full := classifyingSpaceCWFunctorFullyFaithful.full

instance : classifyingSpaceCWFunctor.{u}.Faithful := classifyingSpaceCWFunctorFullyFaithful.faithful

end TauCeti
