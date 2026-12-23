/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme
import scripts.DocRoles

set_option doc.verso true

/-!
# The Mumford map into $`\operatorname{Pic}^0`

Let $`G` be a monoid scheme over $`S` and $`L` a line bundle on $`G`. The Mumford family
{name}`TauCeti.GroupScheme.mumfordPicardMap` of $`L` sends a point $`a : T \longrightarrow G` to the
rigidified class $`\varphi_L(a)` of $`t_a^*L_T \otimes L_T^{-1}`, corrected by classes from $`T`, on
$`G_T = T \times_S G`. This file shows that when the cube class of $`L` is trivial, every
$`\varphi_L(a)` lies in the translation-invariant subfunctor $`\operatorname{Pic}^0` of the
rigidified Picard functor ({name}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`). So $`\varphi_L`
is a homomorphism from the points of $`G` to $`\operatorname{Pic}^0`, natural in the test scheme; on
a group scheme its kernel is $`K(L)`. For an abelian scheme $`A`, the dual abelian scheme $`A^\vee`
(not constructed here) represents $`\operatorname{Pic}^0`, and through it this is the Mumford
homomorphism $`\varphi_L : A \longrightarrow A^\vee` on points.

Membership in $`\operatorname{Pic}^0` only asks for conditions on the geometric fibres of $`T`. The
class $`\varphi_L(a)` satisfies the stronger condition over the whole of $`T`: its Mumford class on
$`G_T \times_T G_T` is trivial
({name}`TauCeti.GroupScheme.mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one`). Restricted
to a point $`x` of $`G_T`, $`\varphi_L(a)` is the pairing $`\langle a, x\rangle` of $`L`, so its
Mumford class at two points $`x`, $`y` is
$`\langle a, x y\rangle \langle a, x\rangle^{-1} \langle a, y\rangle^{-1}`. A trivial cube class
makes the pairing multiplicative in its second argument
({name (full := TauCeti.AlgebraicGeometry.LineBundleClass.pairing_mul_right_of_cubeClass_eq_one)}`LineBundleClass.pairing_mul_right_of_cubeClass_eq_one`).

On an abelian scheme the cube class of every line bundle is trivial by the theorem of the cube,
which is not proved here; the results below are stated for an arbitrary monoid scheme under this
hypothesis, as for {name}`TauCeti.GroupScheme.mumfordPicardHom`.

## Main results

* {forward}`TauCeti.GroupScheme.mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup`:
  $`\varphi_L(a)` lies in $`\operatorname{Pic}^0(T)`.
* {forward}`TauCeti.GroupScheme.mumfordPicardZeroMap`: the Mumford family as a natural
  transformation from the points of $`G` to $`\operatorname{Pic}^0`, lifting
  $`\operatorname{mumfordPicardMap}(L)` through the inclusion of $`\operatorname{Pic}^0`.
* {forward}`TauCeti.GroupScheme.mumfordPicardZeroHom`: on $`T`-points, the homomorphism $`\varphi_L`
  to $`\operatorname{Pic}^0(T)`, natural in $`T`
  ({forward}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom`).
* {forward}`TauCeti.GroupScheme.ker_mumfordPicardZeroHom`: on a group scheme its kernel is the
  kernel $`K(L)` of the pairing of $`L`.

## References

* D. Mumford, _Abelian Varieties_, §8: by the theorem of the square, $`t_x^*L \otimes L^{-1}` lies
  in $`\operatorname{Pic}^0`, so $`\varphi_L` maps $`A` to $`A^\vee`.
* G. Faltings and C.-L. Chai, _Degeneration of Abelian Varieties_, Chapter I, §1.
* B. Conrad, _Polarizations_, Example 2.2.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} {G : Over S} [MonObj G]

/-- *The Mumford family lands in $`\operatorname{Pic}^0`.* If the cube class of {lean}`L` is
trivial, then $`\varphi_L(a)` is a section of $`\operatorname{Pic}^0` for every point
$`a : T \longrightarrow G`. -/
theorem mumfordPicardMap_app_mem_rigidifiedPicardZeroSubgroup {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    ((mumfordPicardMap L).app (op T) ⟨a⟩ : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) ∈
      rigidifiedPicardZeroSubgroup G T :=
  mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G
    (mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc a)

/-- *The Mumford map to $`\operatorname{Pic}^0`.* For a line bundle {lean}`L` with trivial cube
class, the Mumford family as a natural transformation from the points of {lean}`G` to the
translation-invariant rigidified Picard functor. For an abelian scheme this is
$`\varphi_L : A \longrightarrow A^\vee` on points. -/
def mumfordPicardZeroMap {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    uliftYoneda.{u + 1}.obj G ⟶ rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat :=
  uliftYonedaEquiv.symm <| rigidifiedPicardZeroFunctor.mk G
    (RigidifiedLineBundleClass.mk (mumfordRigidifiedLineBundle L)) <|
      mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G <| by
        have h := mumfordClass_toLineBundleClass_mumfordPicardMap_app_eq_one hc (𝟙 G)
        rwa [← uliftYonedaEquiv_apply, uliftYonedaEquiv_mumfordPicardMap] at h

/-- The Mumford map to $`\operatorname{Pic}^0` followed by the inclusion of $`\operatorname{Pic}^0`
is the Mumford family. -/
@[reassoc (attr := simp)]
theorem mumfordPicardZeroMap_comp_ι {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) :
    mumfordPicardZeroMap hc ≫ Functor.whiskerRight (rigidifiedPicardZeroFunctorι G)
      (forget CommGrpCat) = mumfordPicardMap L := by
  apply uliftYonedaEquiv.injective
  rw [uliftYonedaEquiv_comp, mumfordPicardZeroMap, Equiv.apply_symm_apply,
    uliftYonedaEquiv_mumfordPicardMap]
  exact rigidifiedPicardZeroFunctorι_app_mk G _ _

/-- The Mumford map to $`\operatorname{Pic}^0` at a point {lean}`a`, included into the rigidified
Picard functor, is $`\varphi_L(a)`. -/
theorem rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctorι G).app (op T) ((mumfordPicardZeroMap hc).app (op T) ⟨a⟩) =
      (mumfordPicardMap L).app (op T) ⟨a⟩ :=
  types_congr_hom (NatTrans.congr_app (mumfordPicardZeroMap_comp_ι hc) (op T)) ⟨a⟩

/-- *The Mumford homomorphism to $`\operatorname{Pic}^0`.* For a line bundle {lean}`L` with trivial
cube class, the Mumford map to $`\operatorname{Pic}^0` on {lean}`T`-points as a monoid homomorphism.
-/
def mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (T ⟶ G) →* (rigidifiedPicardZeroFunctor G).obj (op T) where
  toFun a := (mumfordPicardZeroMap hc).app (op T) ⟨a⟩
  map_one' := rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_one]
    exact mumfordPicardMap_app_one L T
  map_mul' a b := rigidifiedPicardZeroFunctorι_app_injective G (op T) <| by
    rw [rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app, map_mul,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app,
      rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]
    exact mumfordPicardMap_app_mul_of_cubeClass_eq_one hc a b

/-- The Mumford homomorphism to $`\operatorname{Pic}^0` evaluates the Mumford map to
$`\operatorname{Pic}^0`. -/
@[simp]
theorem mumfordPicardZeroHom_apply {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T : Over S} (a : T ⟶ G) :
    mumfordPicardZeroHom hc T a = (mumfordPicardZeroMap hc).app (op T) ⟨a⟩ :=
  (rfl)

/-- The Mumford homomorphism to $`\operatorname{Pic}^0` is natural in the test scheme: pulling
$`\varphi_L(a)` back along $`g : T' \longrightarrow T` gives $`\varphi_L(g \gg a)`. -/
theorem rigidifiedPicardZeroFunctor_map_mumfordPicardZeroHom {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) {T T' : Over S} (g : T' ⟶ T)
    (a : T ⟶ G) :
    (rigidifiedPicardZeroFunctor G).map g.op (mumfordPicardZeroHom hc T a) =
      mumfordPicardZeroHom hc T' (g ≫ a) := by
  simp only [mumfordPicardZeroHom_apply]
  exact (types_congr_hom ((mumfordPicardZeroMap hc).naturality g.op) ⟨a⟩).symm

/-- *The kernel of $`\varphi_L : G \longrightarrow \operatorname{Pic}^0` is $`K(L)`.* On a group
scheme, for a line bundle {lean}`L` with trivial cube class, the kernel of the Mumford homomorphism
to $`\operatorname{Pic}^0(T)` is the kernel of the pairing of {lean}`L` on {lean}`T`-points. -/
theorem ker_mumfordPicardZeroHom {G : Over S} [GrpObj G] {L : InvertibleSheaf G.left}
    (hc : LineBundleClass.cubeClass (LineBundleClass.mk L) = 1) (T : Over S) :
    (mumfordPicardZeroHom hc T).ker = LineBundleClass.pairingKernel (LineBundleClass.mk L) T := by
  ext a
  rw [MonoidHom.mem_ker, ← mumfordPicardMap_app_eq_one_iff L a,
    ← (rigidifiedPicardZeroFunctorι_app_injective G (op T)).eq_iff, map_one,
    mumfordPicardZeroHom_apply, rigidifiedPicardZeroFunctorι_app_mumfordPicardZeroMap_app]

end

end TauCeti.GroupScheme
