/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Sheaf
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Equivalence
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.Transport
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Stack
import scripts.DocRoles

set_option doc.verso true

/-!
# The classifying stack of an affine group scheme

Let $`G` be a group scheme over $`S`, that is a group object of $`\operatorname{Over}(S)`, and let
$`h_G` be its sheaf of points on the big fppf site $`\operatorname{Over}(S)`. The stack of torsors
under $`h_G` ({name}`CategoryTheory.Sheaf.torsorPseudofunctor`) has as fibre over a scheme $`T` over
$`S` the groupoid $`\operatorname{Torsor}(\operatorname{over}(h_G, T))` of torsors under the
restriction of $`h_G` to the slice site of $`\operatorname{Over}(S)` over $`T`. This file identifies
this fibre with the groupoid of torsors under the base change $`G_T = G \times_S T`, a group scheme
over $`T`, for $`G` affine over $`S`: this is the fibre over $`T` of the classifying stack $`BG`
(Stacks, Lemma 78.24.1 (044X)).

The comparison has three steps.

* The slice of the big site $`\operatorname{Over}(S)` over $`T` is equivalent to the big site
  $`\operatorname{Over}(\operatorname{left}(T))` of $`T` (Mathlib's
  {name}`CategoryTheory.Over.iteratedSliceEquiv`), compatibly with the fppf topologies, so
  restriction along this equivalence is an equivalence of categories of torsors
  ({name}`CategoryTheory.Sheaf.Torsor.isEquivalence_restrictFunctor_inverse`).
* Over $`W : \operatorname{Over}(\operatorname{left}(T))`, the sections of the restriction of $`h_G`
  are the morphisms $`\operatorname{Over.map}(\operatorname{hom}(T))(W) \longrightarrow G` of
  schemes over $`S`, which correspond to the morphisms $`W \longrightarrow G_T` of schemes over
  $`T` by the adjunction
  $`\operatorname{Over.map}(\operatorname{hom}(T)) \dashv \operatorname{Over.pullback}(\operatorname{hom}(T))`
  ({name}`CategoryTheory.Over.mapPullbackAdj`), multiplicatively
  ({name}`TauCeti.GroupScheme.baseChangePointMulEquiv`). So the restriction of $`h_G` is the sheaf
  of points of $`G_T` ({name}`TauCeti.GroupScheme.uliftYonedaGrpOverIso`, in
  {module}`TauCeti.AlgebraicGeometry.GroupScheme.BaseChange.Sheaf`).
* $`G_T` is affine over $`T`, so its torsors are the torsors under its sheaf of points
  ({name}`TauCeti.GroupScheme.isEquivalence_toTorsorFunctor`).

The comparison is natural in $`T`: for $`g : T' \longrightarrow T` over $`S`, the pullback functor
of the stack of torsors corresponds to the restriction of torsors along
$`\operatorname{Over.map}(\operatorname{left}(g))` ({name}`CategoryTheory.Over.map`), on which
the sheaf of points of $`G_T` restricts to that of $`G_{T'}`
({name}`TauCeti.GroupScheme.uliftYonedaGrpOverMapIso`).

Transporting the stack of torsors under the sheaf of points of $`G` along these equivalences gives
the stack of $`G_T`-torsors on $`\operatorname{Over}(S)`, with values in
$`\operatorname{Cat}_{u, u + 1}` ({forward}`TauCeti.GroupScheme.torsorPseudofunctor`, a stack by
{name}`CategoryTheory.Pseudofunctor.isStack_transport_iff`), and its extension to all schemes
({name}`CategoryTheory.Pseudofunctor.sigmaOver`, a stack by
{name}`CategoryTheory.Pseudofunctor.isStack_sigmaOver`) is the classifying stack $`BG`
({forward}`TauCeti.GroupScheme.classifyingStack`), a stack in groupoids on the big fppf site of all
schemes. No descent argument beyond that for torsors under a sheaf of groups is needed.

## Main declarations

* {forward}`TauCeti.GroupScheme.torsorOverPointsEquivalence`: the fibre over $`T` of the stack of
  torsors is equivalent to the torsors under the sheaf of points of $`G_T`, for any group scheme
  $`G`.
* {forward}`TauCeti.GroupScheme.torsorOverEquivalence`: for $`G` affine over $`S`, the fibre over
  $`T` of the stack of torsors is equivalent to the groupoid of $`G_T`-torsors.
* {forward}`TauCeti.GroupScheme.torsorOverPointsEquivalenceFunctorIso` and
  {forward}`TauCeti.GroupScheme.torsorOverEquivalenceFunctorIso`: their naturality in $`T`.
* {forward}`TauCeti.GroupScheme.torsorPseudofunctor`: the stack of $`G_T`-torsors on the big fppf
  site of $`S`, for $`G` affine over $`S`.
* {forward}`TauCeti.GroupScheme.classifyingStack`: the classifying stack $`BG`, whose fibre over a
  scheme $`T` is the groupoid of pairs of a morphism $`T \longrightarrow S` and a $`G_T`-torsor.

## References

* [Stacks Project, Lemma 78.24.1](https://stacks.math.columbia.edu/tag/044X)
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj

universe w u

namespace TauCeti.GroupScheme

open GrothendieckTopology

variable {S : Scheme.{u}} (G : Grp (Over S)) (T : Over S)

/-- *The fibres of the stack of torsors, as torsors of points.* The torsors under the restriction of
the sheaf of points of {lean}`G` to the slice of the big fppf site of {lean}`S` over {lean}`T`,
which form the fibre over {lean}`T` of the stack of torsors
{name}`CategoryTheory.Sheaf.torsorPseudofunctor`, are equivalent to the torsors under the sheaf of
points of the base change $`G_T = G \times_S T` on the big fppf site of {lean}`T`. It restricts
torsors along {name}`Over.iteratedSliceEquiv` and identifies the group through
{name}`uliftYonedaGrpOverIso`; it needs no hypothesis on {lean}`G`.

The body is exposed so that its functor is, by definition, this restriction followed by
{name}`Sheaf.Torsor.ofIsoFunctor`, as {forward}`torsorOverPointsEquivalence_functor` states. -/
@[expose]
noncomputable def torsorOverPointsEquivalence :
    Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≌
      Sheaf.Torsor ((Scheme.fppfTopology.over T.left).uliftYonedaGrp.{w}.obj
        ((Over.pullback T.hom).mapGrp.obj G)) :=
  (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left) T.iteratedSliceEquiv.inverse
    _).asEquivalence.trans (Sheaf.Torsor.congr (uliftYonedaGrpOverIso G T))

/-- The functor of {name}`torsorOverPointsEquivalence` restricts a torsor to the big site of
{lean}`T` and lets the sheaf of points of $`G_T` act through {name}`uliftYonedaGrpOverIso`. -/
lemma torsorOverPointsEquivalence_functor :
    (torsorOverPointsEquivalence G T).functor =
      Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T.left)
        T.iteratedSliceEquiv.inverse _ ⋙ Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverIso G T) :=
  (rfl)

/-- The functor of {name}`torsorOverPointsEquivalence` keeps the underlying morphisms of sheaves,
restricted to the big site of {lean}`T`. -/
@[simp]
lemma torsorOverPointsEquivalence_functor_map_hom {P Q : Sheaf.Torsor
      (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)} (φ : P ⟶ Q) :
    ((torsorOverPointsEquivalence G T).functor.map φ).hom =
      (T.iteratedSliceEquiv.inverse.sheafPushforwardContinuous (Type (max u w))
        (Scheme.fppfTopology.over T.left) ((Scheme.fppfTopology.over S).over T)).map φ.hom :=
  Sheaf.Torsor.restrictMap_hom _ _ φ

section Naturality

variable {T} {T' : Over S} (g : T' ⟶ T)

/-- *Naturality of {name}`torsorOverPointsEquivalence` in {lean}`T`.* For
$`g : T' \longrightarrow T` over {lean}`S`, restricting a torsor of the fibre over {lean}`T` to the
fibre over {lean}`T'`, which is the pullback functor of the stack of torsors
({name}`CategoryTheory.Sheaf.torsorPseudofunctor_map_toFunctor`), and then passing to the torsors of
points of $`G_{T'}` is isomorphic to passing to the torsors of points of $`G_T` and then restricting
along {lean}`Over.map g.left`, with the group identified by {name}`uliftYonedaGrpOverMapIso`. The
underlying isomorphisms of sheaves are the restrictions along
{lean}`Over.iteratedSliceBackwardNaturalityIso g`. -/
noncomputable def torsorOverPointsEquivalenceFunctorIso :
    Sheaf.Torsor.overMapPullback g ⋙ (torsorOverPointsEquivalence G T').functor ≅
      (torsorOverPointsEquivalence G T).functor ⋙
        Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g) :=
  letI := Functor.isContinuous_comp T'.iteratedSliceBackward (Over.map g)
    (Scheme.fppfTopology.over T'.left) ((Scheme.fppfTopology.over S).over T')
    ((Scheme.fppfTopology.over S).over T)
  letI := Functor.isContinuous_comp (Over.map g.left) T.iteratedSliceBackward
    (Scheme.fppfTopology.over T'.left) (Scheme.fppfTopology.over T.left)
    ((Scheme.fppfTopology.over S).over T)
  let e := Functor.sheafPushforwardContinuousIso (Over.iteratedSliceBackwardNaturalityIso g)
    (Type (max u w)) (Scheme.fppfTopology.over T'.left) ((Scheme.fppfTopology.over S).over T)
  NatIso.ofComponents
    (fun P ↦ Sheaf.Torsor.isoMk (e.app P.sheaf) fun W h p ↦
      -- The section `h` acts through the inverse of `uliftYonedaGrpOverIso` for `T'` before the
      -- restriction, and through `uliftYonedaGrpOverMapIso` and `uliftYonedaGrpOverIso` for `T`
      -- after it.
      (P.map_smul ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).op _ p).trans
        (congrArg (· • _) (uliftYonedaGrpOverIso_inv_uliftYonedaGrpOverMapIso_inv G g W h).symm))
    -- All functors involved restrict the underlying morphisms of sheaves.
    (fun φ ↦ Sheaf.Torsor.isoMk_hom_naturality _ _ _ _ (by
      rw [Functor.comp_map, Functor.comp_map, Functor.comp_map, Sheaf.Torsor.ofIsoFunctor_map_hom,
        Sheaf.Torsor.restrictFunctor_map, Sheaf.Torsor.restrictMap_hom,
        torsorOverPointsEquivalence_functor_map_hom, torsorOverPointsEquivalence_functor_map_hom,
        Sheaf.Torsor.overMapPullback_map_hom]
      exact e.hom.naturality φ.hom))

/-- Over {name}`W`, the isomorphism {lean}`torsorOverPointsEquivalenceFunctorIso G g` restricts
sections of {lean}`P` along the inverse of {lean}`Over.iteratedSliceBackwardNaturalityIso g`. -/
@[simp]
lemma torsorOverPointsEquivalenceFunctorIso_hom_app_hom_hom_app
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T))
    (W : (Over T'.left)ᵒᵖ) :
    ((torsorOverPointsEquivalenceFunctorIso G g).hom.app P).hom.hom.app W =
      P.sheaf.obj.map ((Over.iteratedSliceBackwardNaturalityIso g).inv.app W.unop).op := by
  rw [torsorOverPointsEquivalenceFunctorIso]
  -- The components are built by `Sheaf.Torsor.isoMk`, whose body is not exposed; its source and
  -- target agree with those of the goal only up to unfolding the functors, hence `erw`.
  erw [Sheaf.Torsor.isoMk_hom_hom]
  rfl

/-- Over {name}`W`, the inverse of {lean}`torsorOverPointsEquivalenceFunctorIso G g` restricts
sections of {lean}`P` along {lean}`Over.iteratedSliceBackwardNaturalityIso g`. -/
@[simp]
lemma torsorOverPointsEquivalenceFunctorIso_inv_app_hom_hom_app
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T))
    (W : (Over T'.left)ᵒᵖ) :
    ((torsorOverPointsEquivalenceFunctorIso G g).inv.app P).hom.hom.app W =
      P.sheaf.obj.map ((Over.iteratedSliceBackwardNaturalityIso g).hom.app W.unop).op := by
  rw [torsorOverPointsEquivalenceFunctorIso]
  -- The components are built by `Sheaf.Torsor.isoMk`, whose body is not exposed; its source and
  -- target agree with those of the goal only up to unfolding the functors, hence `erw`.
  erw [Sheaf.Torsor.isoMk_inv_hom]
  rfl

end Naturality

variable [IsAffineHom G.X.hom]

/-- *The fibres of the stack of torsors under an affine group scheme.* For a group scheme {lean}`G`
affine over {lean}`S` and a scheme {lean}`T` over {lean}`S`, the torsors under the restriction of
the sheaf of points of {lean}`G` to the slice of the big fppf site of {lean}`S` over {lean}`T`,
which form the fibre over {lean}`T` of the stack of torsors
{name}`CategoryTheory.Sheaf.torsorPseudofunctor`, are equivalent to the torsors under the base
change $`G_T = G \times_S T` for the fppf topology of {lean}`T`. It is
{name}`torsorOverPointsEquivalence` followed by the inverse of the functor of points, an equivalence
because $`G_T` is affine over {lean}`T` ({name}`isEquivalence_toTorsorFunctor`). -/
noncomputable def torsorOverEquivalence :
    Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T) ≌
      ((Scheme.fppfTopology.over T.left).torsorProperty
        ((Over.pullback T.hom).mapGrp.obj G)).FullSubcategory :=
  (torsorOverPointsEquivalence G T).trans ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
    ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.symm

/-- The torsor of points of the $`G_T`-torsor attached by {name}`torsorOverEquivalence` to a torsor
$`P` under the restriction of the sheaf of points of {lean}`G` is the image of $`P` by
{name}`torsorOverPointsEquivalence`. -/
noncomputable def torsorOverEquivalenceFunctorCompIso :
    (torsorOverEquivalence G T).functor ⋙
        (Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
          ((Over.pullback T.hom).mapGrp.obj G) ≅
      (torsorOverPointsEquivalence G T).functor :=
  Functor.isoWhiskerLeft (torsorOverPointsEquivalence G T).functor
    ((Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
      ((Over.pullback T.hom).mapGrp.obj G)).asEquivalence.counitIso

/-- *Naturality of {name}`torsorOverEquivalence` in {lean}`T`.* For $`g : T' \longrightarrow T` over
{lean}`S`, restricting a torsor of the fibre over {lean}`T` to the fibre over {lean}`T'` and then
passing to $`G_{T'}`-torsors and their torsors of points is isomorphic to passing to $`G_T`-torsors
and their torsors of points and then restricting along {lean}`Over.map g.left`, with the group
identified by {name}`uliftYonedaGrpOverMapIso`. -/
noncomputable def torsorOverEquivalenceFunctorIso {T' : Over S} (g : T' ⟶ T) :
    Sheaf.Torsor.overMapPullback g ⋙ (torsorOverEquivalence G T').functor ⋙
        (Scheme.fppfTopology.over T'.left).toTorsorFunctor.{w}
          ((Over.pullback T'.hom).mapGrp.obj G) ≅
      (torsorOverEquivalence G T).functor ⋙
        (Scheme.fppfTopology.over T.left).toTorsorFunctor.{w}
          ((Over.pullback T.hom).mapGrp.obj G) ⋙
        Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g) :=
  Functor.isoWhiskerLeft _ (torsorOverEquivalenceFunctorCompIso G T') ≪≫
    torsorOverPointsEquivalenceFunctorIso G g ≪≫
    Functor.isoWhiskerRight (torsorOverEquivalenceFunctorCompIso G T).symm _ ≪≫
    Functor.associator _ _ _

/-- The components of {lean}`torsorOverEquivalenceFunctorIso G T g` are those of
{lean}`torsorOverPointsEquivalenceFunctorIso G g`, conjugated by the comparisons
{name}`torsorOverEquivalenceFunctorCompIso` for {lean}`T'` and {lean}`T`. -/
lemma torsorOverEquivalenceFunctorIso_hom_app {T' : Over S} (g : T' ⟶ T)
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)) :
    (torsorOverEquivalenceFunctorIso G T g).hom.app P =
      (torsorOverEquivalenceFunctorCompIso G T').hom.app
          ((Sheaf.Torsor.overMapPullback g).obj P) ≫
        (torsorOverPointsEquivalenceFunctorIso G g).hom.app P ≫
        (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g)).map
            ((torsorOverEquivalenceFunctorCompIso G T).inv.app P) := by
  simp [torsorOverEquivalenceFunctorIso]

/-- The components of the inverse of {lean}`torsorOverEquivalenceFunctorIso G T g` are those of the
inverse of {lean}`torsorOverPointsEquivalenceFunctorIso G g`, conjugated by the comparisons
{name}`torsorOverEquivalenceFunctorCompIso` for {lean}`T` and {lean}`T'`. -/
lemma torsorOverEquivalenceFunctorIso_inv_app {T' : Over S} (g : T' ⟶ T)
    (P : Sheaf.Torsor (((Scheme.fppfTopology.over S).uliftYonedaGrp.{w}.obj G).over T)) :
    (torsorOverEquivalenceFunctorIso G T g).inv.app P =
      (Sheaf.Torsor.restrictFunctor (Scheme.fppfTopology.over T'.left) (Over.map g.left) _ ⋙
          Sheaf.Torsor.ofIsoFunctor (uliftYonedaGrpOverMapIso G g)).map
            ((torsorOverEquivalenceFunctorCompIso G T).hom.app P) ≫
        (torsorOverPointsEquivalenceFunctorIso G g).inv.app P ≫
        (torsorOverEquivalenceFunctorCompIso G T').inv.app
          ((Sheaf.Torsor.overMapPullback g).obj P) := by
  simp [torsorOverEquivalenceFunctorIso]

/-! ### The classifying stack -/

section ClassifyingStack

open Bicategory

/-- *The stack of $`G_T`-torsors on the big fppf site of {lean}`S`.* For a group scheme {lean}`G`
affine over {lean}`S`, the pseudofunctor on {lean}`Over S` whose fibre over $`T` is the groupoid of
torsors under the base change $`G_T = G \times_S T`, with values in {lean}`Cat.{u, u + 1}`. It is
the stack of torsors under the sheaf of points of {lean}`G`
({name}`CategoryTheory.Sheaf.torsorPseudofunctor`), taken with values in {lean}`Type (u + 1)` so
that the torsors under it form a stack, and thus with values in {lean}`Cat.{u + 1, u + 2}`,
transported along the equivalences {name}`torsorOverEquivalence` of its fibres. -/
-- The body is exposed so that the fibre over `T` is, by definition, the category of `G_T`-torsors,
-- as the statements of `torsorPseudofunctor_map_toFunctor` and its siblings need.
@[expose]
noncomputable def torsorPseudofunctor : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  (Sheaf.torsorPseudofunctor ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G)).transport
    fun T ↦ torsorOverEquivalence.{u + 1} G T.unop

/-- The fibre of {lean}`torsorPseudofunctor G` over {lean}`T` is the category of torsors under the
base change $`G_T` for the fppf topology of {lean}`T`. -/
@[simp]
lemma torsorPseudofunctor_obj (T : Over S) :
    (torsorPseudofunctor G).obj (.mk (op T)) =
      Cat.of ((Scheme.fppfTopology.over T.left).torsorProperty
        ((Over.pullback T.hom).mapGrp.obj G)).FullSubcategory :=
  rfl

/-- The pullback functors of {lean}`torsorPseudofunctor G` are those of the stack of torsors under
the sheaf of points of {lean}`G`, conjugated by the equivalences {name}`torsorOverEquivalence`. -/
@[simp]
lemma torsorPseudofunctor_map_toFunctor {T T' : LocallyDiscrete (Over S)ᵒᵖ} (f : T ⟶ T') :
    ((torsorPseudofunctor G).map f).toFunctor =
      (torsorOverEquivalence.{u + 1} G T.as.unop).inverse ⋙
        ((Sheaf.torsorPseudofunctor
          ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G)).map f).toFunctor ⋙
          (torsorOverEquivalence.{u + 1} G T'.as.unop).functor :=
  rfl

/-- The unit isomorphisms of {lean}`torsorPseudofunctor G` are those of the stack of torsors under
the sheaf of points of {lean}`G`, conjugated by the equivalences {name}`torsorOverEquivalence`,
followed by the counit. -/
@[simp]
lemma torsorPseudofunctor_mapId_hom_toNatTrans_app (T : LocallyDiscrete (Over S)ᵒᵖ)
    (x : (torsorPseudofunctor G).obj T) :
    ((torsorPseudofunctor G).mapId T).hom.toNatTrans.app x =
      (torsorOverEquivalence.{u + 1} G T.as.unop).functor.map
        (((Sheaf.torsorPseudofunctor
          ((Scheme.fppfTopology.over S).uliftYonedaGrp.{u + 1}.obj G)).mapId T).hom.toNatTrans.app
            ((torsorOverEquivalence.{u + 1} G T.as.unop).inverse.obj x)) ≫
        (torsorOverEquivalence.{u + 1} G T.as.unop).counit.app x :=
  Pseudofunctor.transport_mapId_hom_toNatTrans_app T x

/-- The fibres of {lean}`torsorPseudofunctor G` are groupoids. -/
instance (T : LocallyDiscrete (Over S)ᵒᵖ) : IsGroupoid ((torsorPseudofunctor G).obj T) where
  all_isIso f := isIso_of_fully_faithful (torsorOverEquivalence.{u + 1} G T.as.unop).inverse f

/-- The pseudofunctor of $`G_T`-torsors is a stack for the fppf topology on {lean}`Over S`: it is
the stack of torsors under the sheaf of points of {lean}`G`
({name}`CategoryTheory.Sheaf.isStack_torsorPseudofunctor`) transported along equivalences of fibres.
-/
instance isStack_torsorPseudofunctor :
    (torsorPseudofunctor G).IsStack (Scheme.fppfTopology.over S) :=
  (Pseudofunctor.isStack_transport_iff _ _).2 (Sheaf.isStack_torsorPseudofunctor.{0} _)

/-- *The classifying stack $`BG` of a group scheme {lean}`G` affine over {lean}`S`.* The stack in
groupoids on the big fppf site of all schemes whose fibre over a scheme $`T` is the groupoid of
pairs of a morphism $`a : T \longrightarrow S` and a torsor under the base change $`G_T` of
{lean}`G` along $`a`. It is the extension {name}`Pseudofunctor.sigmaOver` of the stack of
$`G_T`-torsors on {lean}`Over S` ({lean}`torsorPseudofunctor G`) to all schemes, a stack by
{name}`Pseudofunctor.isStack_sigmaOver` since the fppf topology is subcanonical. -/
noncomputable def classifyingStack : AlgebraicGeometry.StackInGroupoids.{u} where
  toSchPseudofunctor := Pseudofunctor.sigmaOver (torsorPseudofunctor G)
  isGroupoid _ := inferInstanceAs (IsGroupoid (Pseudofunctor.sigmaOver.Obj _ _))
  isStack := Pseudofunctor.isStack_sigmaOver.{u, u + 1} _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The pseudofunctor of the classifying stack $`BG` is the extension to all schemes of the stack
of $`G_T`-torsors on {lean}`Over S`: its fibre over a scheme $`T` consists of pairs of a morphism
$`a : T \longrightarrow S` and a torsor under the base change of {lean}`G` along $`a`. -/
@[simp]
lemma classifyingStack_toSchPseudofunctor :
    (classifyingStack G).toSchPseudofunctor = Pseudofunctor.sigmaOver (torsorPseudofunctor G) :=
  (rfl)

end ClassifyingStack

end TauCeti.GroupScheme
