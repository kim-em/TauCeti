/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import TauCeti.RepresentationTheory.Quiver.Representation.AsModule
public import TauCeti.RepresentationTheory.Quiver.Representation.Projective.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The vertex projective as a module over the path algebra

{name}`TauCeti.indecProjRep` is the vertex projective $`P_i` in the category of representations of a
quiver, while constructions such as $`\operatorname{Ext}` live in the category
$`\operatorname{ModuleCat}(kQ)` of modules over the path algebra. This file carries $`P_i` across
the equivalence {name}`TauCeti.quiverRepFunctor`: it names the module
{forward}`TauCeti.indecProjModule` whose representation is $`P_i`, records that it is a projective
object, and transports the universal property {name}`TauCeti.indecProjRepHomEquiv` of $`P_i` to it.
What comes out of the universal property is the dimension of the morphism space,

$`\dim_k \operatorname{Hom}(P_i, Y) = (\dim Y)_i`,

together with the finite-dimensionality of that space. The transport is $`k`-linear, and not merely
a bijection, because {name}`TauCeti.quiverRepFunctor` is a $`k`-linear functor; that is what lets a
dimension computed for representations be read as one for $`kQ`-modules.

As with {name}`TauCeti.indecProjRep`, indecomposability of the vertex projective is not proved here;
the name follows that of the representation it carries.

## Main definitions

* {forward}`TauCeti.indecProjModule` applied to $`k`, $`Q` and $`i`: the $`kQ`-module carrying the
  vertex projective $`P_i`, with {forward}`TauCeti.indecProjModuleIso` identifying its
  representation with $`P_i`.
* {forward}`TauCeti.indecProjModuleHomEquiv`: the universal property of $`P_i` in the module
  category, the $`k`-linear isomorphism $`(P_i \longrightarrow Y) \simeq_{k} Y_i`.

## Main results

* {forward}`TauCeti.finrank_hom_indecProjModule`: $`\dim_k \operatorname{Hom}(P_i, Y)` is the
  $`i`-th coordinate of the dimension vector of $`Y`.
* {forward}`TauCeti.finiteDimensional_hom_indecProjModule`: $`\operatorname{Hom}(P_i, Y)` is
  finite-dimensional as soon as the vertex space of $`Y` at $`i` is.

## References

* Ibrahim Assem, Daniel Simson and Andrzej Skowroński, *Elements of the Representation Theory of
  Associative Algebras I*, Chapter III, Section 2, for the vertex projective as the left ideal
  $`kQ \cdot e_i` and its Hom functor.
-/

public section

namespace TauCeti

open CategoryTheory

open scoped ModuleCat

universe u v w

variable (k : Type u) (Q : Type v) [Field k] [Quiver.{w} Q] [Finite Q]

/-- *The vertex projective $`P_i` as a module over the path algebra.* It is a preimage of the
representation {name}`TauCeti.indecProjRep` under the equivalence {name}`TauCeti.quiverRepFunctor`;
under the usual identification of representations with left modules it is the left ideal
$`kQ \cdot e_i`.
-/
noncomputable def indecProjModule (i : Q) : ModuleCat (pathAlgebra k Q) :=
  (quiverRepFunctor k Q).objPreimage (indecProjRep k Q i)

/-- The representation carried by {name}`TauCeti.indecProjModule` is the vertex projective $`P_i`.
-/
noncomputable def indecProjModuleIso (i : Q) :
    (quiverRepFunctor k Q).obj (indecProjModule k Q i) ≅ indecProjRep k Q i :=
  (quiverRepFunctor k Q).objObjPreimageIso _

instance (i : Q) : Projective ((quiverRepFunctor k Q).obj (indecProjModule k Q i)) :=
  Projective.of_iso (indecProjModuleIso k Q i).symm inferInstance

instance (i : Q) : Projective (indecProjModule k Q i) :=
  Projective.of_iso ((quiverRepFunctor k Q).asEquivalence.unitIso.app (indecProjModule k Q i)).symm
    ((quiverRepFunctor k Q).inv.projective_obj_of_projective
      (inferInstanceAs (Projective ((quiverRepFunctor k Q).obj (indecProjModule k Q i)))))

/-- *The universal property of the vertex projective in the module category*: a $`kQ`-linear map out
of {name}`TauCeti.indecProjModule` is, {lean}`k`-linearly in the map, an element of the {lean}`i`-th
vertex space of the target. {forward}`TauCeti.finrank_hom_indecProjModule` and
{forward}`TauCeti.finiteDimensional_hom_indecProjModule` below read the dimension and the
finite-dimensionality of $`\operatorname{Hom}(P_i, Y)` off it. -/
noncomputable def indecProjModuleHomEquiv (i : Q) (Y : ModuleCat (pathAlgebra k Q)) :
    (indecProjModule k Q i ⟶ Y) ≃ₗ[k] ((quiverRepFunctor k Q).obj Y).obj ((Paths.of Q).obj i) :=
  (((quiverRepFunctor k Q).homLinearEquiv k (indecProjModule k Q i) Y).trans
      (Linear.homCongr k (indecProjModuleIso k Q i) (Iso.refl _))).trans
    (indecProjRepHomEquiv i _)

/-- *The morphisms out of a vertex projective are its vertex space.* The dimension of
$`\operatorname{Hom}(P_i, Y)` is the {lean}`i`-th coordinate of the dimension vector of the
representation of {lean}`Y`. -/
@[simp]
theorem finrank_hom_indecProjModule (i : Q) (Y : ModuleCat (pathAlgebra k Q)) :
    Module.finrank k (indecProjModule k Q i ⟶ Y)
      = dimVector ((quiverRepFunctor k Q).obj Y) i :=
  (indecProjModuleHomEquiv k Q i Y).finrank_eq.trans (dimVector_apply _ _).symm

/-- *One vertex space suffices for $`\operatorname{Hom}`-finiteness*: the morphisms out of $`P_i`
are the vertex space of {lean}`Y` at {lean}`i`, so their finite-dimensionality asks nothing of the
other vertex spaces. -/
theorem finiteDimensional_hom_indecProjModule (i : Q) (Y : ModuleCat (pathAlgebra k Q))
    (hY : FiniteDimensional k (((quiverRepFunctor k Q).obj Y).obj ((Paths.of Q).obj i))) :
    FiniteDimensional k (indecProjModule k Q i ⟶ Y) :=
  haveI := hY
  Module.Finite.equiv (indecProjModuleHomEquiv k Q i Y).symm

-- The instance is the whole-module case of `TauCeti.finiteDimensional_hom_indecProjModule`, not the
-- general statement: a vertex space of the associated representation is a `TauCeti.vertexComponent`
-- only after the functor is unfolded, so instance search cannot discharge the general hypothesis on
-- its own, and a target that is finite-dimensional overall is the case automation meets.
instance (i : Q) (Y : ModuleCat (pathAlgebra k Q)) [FiniteDimensional k Y] :
    FiniteDimensional k (indecProjModule k Q i ⟶ Y) :=
  finiteDimensional_hom_indecProjModule k Q i Y
    (inferInstanceAs (FiniteDimensional k (vertexComponent k (Y : Type _) i)))

end TauCeti
