/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import scripts.DocRoles

set_option doc.verso true

/-!
# Products of torsor classes under a commutative group object

Let $`(C, J)` be a subcanonical site, where $`C` is cartesian monoidal, and let $`G` be a
commutative group object of $`C`, for instance a commutative group scheme over $`S` in
{name}`CategoryTheory.Over` $`S` with the fppf topology. The sheaf of points $`h_G` is then a sheaf
of commutative groups
({name}`CategoryTheory.GrothendieckTopology.isMulCommutative_uliftYonedaGrp_obj_obj`), so the
classes of $`h_G`-torsors form a commutative monoid under the contracted product
({name}`CategoryTheory.Sheaf.NonabelianH1.mk_mul_mk`).

For torsors $`X`, $`Y` and $`Z` of $`C` under $`G`, this file computes the product of the classes of
$`X` and $`Y` by morphisms in $`C`: it is the class of $`Z` exactly when there is a morphism
$`m : X \otimes Y \longrightarrow Z` which is $`G`-equivariant in each variable,
$`m (g \cdot x, y) = g \cdot m (x, y) = m (x, g \cdot y)`. Such an $`m` induces a morphism of
torsors from the contracted product $`X \land Y` to $`Z`, hence an isomorphism. Conversely, a
morphism of torsors $`X \land Y \longrightarrow Z` is determined by its composite with
$`X \times Y \longrightarrow X \land Y`, a bi-equivariant morphism of sheaves, which by the Yoneda
lemma is represented by a morphism $`X \otimes Y \longrightarrow Z`. For instance, the tensor
product of line bundles
$`\operatorname{Pic}^d \times_S \operatorname{Pic}^e \longrightarrow \operatorname{Pic}^{d+e}` is
such a morphism between components of a Picard scheme.

## Main declarations

* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_mul_mk_toTorsor_iff`: the
  product of the classes of $`X` and $`Y` is the class of $`Z` if and only if there is a
  bi-equivariant morphism $`X \otimes Y \longrightarrow Z`;
* {forward}`CategoryTheory.GrothendieckTopology.IsTorsor.mk_toTorsor_mul_mk_toTorsor`: a
  bi-equivariant morphism $`X \otimes Y \longrightarrow Z` identifies the product of the classes of
  $`X` and $`Y` with the class of $`Z`.

## References

* J. Giraud, _Cohomologie non abélienne_, Chapitre III, §1.3, for the contracted product of
  torsors under a commutative group.
-/

public section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe w v u

namespace CategoryTheory.GrothendieckTopology

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : GrothendieckTopology C} [J.Subcanonical] {G : Grp C} [IsCommMonObj G.X]

namespace IsTorsor

variable [HasWeakSheafify J (Type (max v w))] [J.WEqualsLocallyBijective (Type (max v w))]
  {X Y Z : C} [ModObj G.X X] [ModObj G.X Y] [ModObj G.X Z]
  (hX : J.IsTorsor G X) (hY : J.IsTorsor G Y) (hZ : J.IsTorsor G Z)

omit [BraidedCategory C] [IsCommMonObj G.X] [HasWeakSheafify J (Type (max v w))]
  [J.WEqualsLocallyBijective (Type (max v w))] in
/-- The morphism of sheaves of points $`(x, y) \mapsto m (x, y)` induced by
$`m : X \otimes Y \longrightarrow Z`. -/
private noncomputable def sheafLift (m : X ⊗ Y ⟶ Z) :
    (toTorsor.{w} hX).sheaf ⊗ (toTorsor.{w} hY).sheaf ⟶ (toTorsor.{w} hZ).sheaf :=
  ObjectProperty.homMk
    { app T := ↾fun x : (toTorsor.{w} hX).sheaf.obj.obj T × (toTorsor.{w} hY).sheaf.obj.obj T ↦
        (hZ.toTorsorSectionEquiv T).symm
          (lift (hX.toTorsorSectionEquiv T x.1) (hY.toTorsorSectionEquiv T x.2) ≫ m)
      naturality T T' f := by
        ext x
        apply (hZ.toTorsorSectionEquiv T').injective
        simp only [ObjectProperty.tensorObj_obj, Monoidal.tensorObj_obj, Monoidal.tensorObj_map,
          comp_apply, TypeCat.Fun.toFun_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Equiv.apply_symm_apply, toTorsorSectionEquiv_map, comp_lift_assoc]
        -- The components of `(F ⊗ G).map f x` are `F.map f x.1` and `G.map f x.2` in `Type`.
        exact congrArg (· ≫ m) (congrArg₂ lift (hX.toTorsorSectionEquiv_map f x.1)
          (hY.toTorsorSectionEquiv_map f x.2)) }

omit [BraidedCategory C] [IsCommMonObj G.X] [HasWeakSheafify J (Type (max v w))]
  [J.WEqualsLocallyBijective (Type (max v w))] in
/-- The morphism of sheaves induced by $`m : X \otimes Y \longrightarrow Z` sends $`(x, y)` to
$`m(x, y)`. -/
private lemma toTorsorSectionEquiv_sheafLift_hom_app (m : X ⊗ Y ⟶ Z) {T : Cᵒᵖ}
    (x : (toTorsor.{w} hX).sheaf.obj.obj T) (y : (toTorsor.{w} hY).sheaf.obj.obj T) :
    hZ.toTorsorSectionEquiv T ((sheafLift hX hY hZ m).hom.app T (x, y)) =
      lift (hX.toTorsorSectionEquiv T x) (hY.toTorsorSectionEquiv T y) ≫ m :=
  Equiv.apply_symm_apply _ _

/-- A morphism of torsors $`X \land Y \longrightarrow Z` from the contracted product is given on
classes $`[x, y]` of points $`x : T \longrightarrow X` and $`y : T \longrightarrow Y` by
{lean}`lift x y` composed with $`m` for the morphism $`m : X \otimes Y \longrightarrow Z` it assigns
to the universal pair of points ({name (full := CategoryTheory.CartesianMonoidalCategory.fst)}`fst`,
{name (full := CategoryTheory.CartesianMonoidalCategory.snd)}`snd`). -/
private lemma lift_comp_eq_toTorsorSectionEquiv_hom_app
    (F : (toTorsor.{w} hX).mul (toTorsor.{w} hY) ⟶ toTorsor.{w} hZ) {T : C} (x : T ⟶ X)
    (y : T ⟶ Y) :
    lift x y ≫ hZ.toTorsorSectionEquiv (op (X ⊗ Y)) (F.hom.hom.app (op (X ⊗ Y))
        (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm (fst X Y))
          ((hY.toTorsorSectionEquiv _).symm (snd X Y)))) =
      hZ.toTorsorSectionEquiv (op T) (F.hom.hom.app (op T)
        (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm x)
          ((hY.toTorsorSectionEquiv _).symm y))) := by
  rw [← Quiver.Hom.unop_op (lift x y), ← toTorsorSectionEquiv_map,
    ← NatTrans.naturality_apply F.hom.hom, Sheaf.Torsor.map_mulMk, toTorsorSectionEquiv_symm_map,
    toTorsorSectionEquiv_symm_map, Quiver.Hom.unop_op, lift_fst, lift_snd]

/-- *Products of torsor classes under a commutative group object.* For torsors {lean}`X`, {lean}`Y`
and {lean}`Z` under a commutative group object {lean}`G`, the product of the classes of {lean}`X`
and {lean}`Y` under the contracted product is the class of {lean}`Z` if and only if there is a
morphism $`m : X \otimes Y \longrightarrow Z` which is {lean}`G`-equivariant in each variable. -/
theorem mk_toTorsor_mul_mk_toTorsor_iff :
    Sheaf.NonabelianH1.mk (toTorsor.{w} hX) * Sheaf.NonabelianH1.mk (toTorsor.{w} hY) =
        Sheaf.NonabelianH1.mk (toTorsor.{w} hZ) ↔
      ∃ m : X ⊗ Y ⟶ Z, ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
        lift (g • x) y ≫ m = g • (lift x y ≫ m) ∧ lift x (g • y) ≫ m = g • (lift x y ≫ m) := by
  rw [Sheaf.NonabelianH1.mk_mul_mk, Sheaf.NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨e⟩
    -- The morphism `m` is the value of `e` on the class of the universal pair `(fst, snd)`.
    refine ⟨hZ.toTorsorSectionEquiv _ (e.hom.hom.hom.app (op (X ⊗ Y))
      (Sheaf.Torsor.mulMk ((hX.toTorsorSectionEquiv _).symm (fst X Y))
        ((hY.toTorsorSectionEquiv _).symm (snd X Y)))), fun T g x y ↦ ?_⟩
    -- The objects are given explicitly: `simp` does not unify `unop (op T)` with `T`.
    simp only [lift_comp_eq_toTorsorSectionEquiv_hom_app (T := T),
      toTorsorSectionEquiv_symm_smul (T := op T), Sheaf.Torsor.mulMk_smul_left,
      Sheaf.Torsor.mulMk_smul_right, e.hom.map_smul, toTorsorSectionEquiv_smul (T := op T),
      MulEquiv.apply_symm_apply, and_self]
  · rintro ⟨m, hm⟩
    refine ⟨asIso (Sheaf.Torsor.mulLift (sheafLift hX hY hZ m) (fun U a p q ↦ ?_)
      (fun U a p q ↦ ?_))⟩ <;>
      apply (hZ.toTorsorSectionEquiv U).injective <;>
      rw [toTorsorSectionEquiv_sheafLift_hom_app, toTorsorSectionEquiv_smul,
        toTorsorSectionEquiv_smul, toTorsorSectionEquiv_sheafLift_hom_app]
    -- The first obligation is equivariance in the left factor, the second in the right one.
    exacts [(hm _ _ _ _).1, (hm _ _ _ _).2]

/-- A morphism $`m : X \otimes Y \longrightarrow Z` which is {lean}`G`-equivariant in each variable
identifies the product of the classes of the torsors {lean}`X` and {lean}`Y` under a commutative
group object {lean}`G` with the class of {lean}`Z`.
-/
theorem mk_toTorsor_mul_mk_toTorsor (m : X ⊗ Y ⟶ Z)
    (hl : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
      lift (g • x) y ≫ m = g • (lift x y ≫ m))
    (hr : ∀ (T : C) (g : T ⟶ G.X) (x : T ⟶ X) (y : T ⟶ Y),
      lift x (g • y) ≫ m = g • (lift x y ≫ m)) :
    Sheaf.NonabelianH1.mk (toTorsor.{w} hX) * Sheaf.NonabelianH1.mk (toTorsor.{w} hY) =
      Sheaf.NonabelianH1.mk (toTorsor.{w} hZ) :=
  (mk_toTorsor_mul_mk_toTorsor_iff hX hY hZ).2 ⟨m, fun T g x y ↦ ⟨hl T g x y, hr T g x y⟩⟩

end IsTorsor

end CategoryTheory.GrothendieckTopology
