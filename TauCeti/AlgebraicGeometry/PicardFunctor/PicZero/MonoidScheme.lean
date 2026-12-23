/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The translation-invariant rigidified Picard functor of a monoid scheme

Let $`G` be a monoid scheme over $`S`, rigidified along its unit section $`e`. For a scheme $`T`
over $`S`, the rigidified Picard functor sends $`T` to the group of classes of line bundles on
$`G_T = T \times_S G` rigidified along $`e_T`. This file defines its subfunctor
$`\operatorname{Pic}^0`: a rigidified class $`\xi` lies in $`\operatorname{Pic}^0(T)` when, for
every point $`t : \operatorname{Spec} \Omega \longrightarrow T` with values in an algebraically
closed field, the restriction $`\xi_t` of $`\xi` to the geometric fibre
$`G_t = \operatorname{Spec} \Omega \times_S G` has trivial normalized Mumford class
$`m^*\xi_t \otimes p_1^*\xi_t^{-1} \otimes p_2^*\xi_t^{-1} \otimes \pi^*e^*\xi_t` on
$`G_t \times_\Omega G_t`. Restricting this class to $`G_t \times \{x\}` shows that such $`\xi_t` is
invariant under translation by every $`\Omega`-point $`x` of $`G_t`, $`t_x^*\xi_t \cong \xi_t`; for
an abelian variety the converse is the seesaw theorem. No condition is imposed on $`\xi` over $`T`
beyond its geometric fibres, so infinitesimal deformations of trivial classes over nonreduced $`T`
are kept.

For an abelian variety $`A` over an algebraically closed field, the line bundles with trivial
Mumford class are exactly those in the identity component of the Picard scheme (Mumford, _Abelian
Varieties_, §8 and §13). So for an abelian scheme $`A/S` this is the functor
$`\operatorname{Pic}^0_{A/S}` of rigidified line bundles lying fibrewise in the identity component,
which the dual abelian scheme represents; that comparison with the identity component of a
represented Picard scheme is not proved here.

The definition is stable under pullback, so $`\operatorname{Pic}^0` is a presheaf of commutative
groups with an inclusion into the rigidified Picard functor, a monomorphism injective on every test
scheme, and a universal property for morphisms landing in it. At a geometric point
$`g : \operatorname{Spec} \Omega \longrightarrow S` its value is exactly the kernel of the Mumford
class of the fibre
({forward (full := TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_mk_iff)}`mem_rigidifiedPicardZeroSubgroup_mk_iff`):
the condition at all other points with values in algebraically closed fields follows from the one at
$`g`, because the Mumford class commutes with restriction to fibres. Formation of
$`\operatorname{Pic}^0` commutes with arbitrary base change $`S' \longrightarrow S`
({forward (full := TauCeti.GroupScheme.rigidifiedPicardZeroFunctorBaseChangeIso)}`rigidifiedPicardZeroFunctorBaseChangeIso`).

## Main declarations

* {forward}`TauCeti.GroupScheme.rigidifiedPicardZeroSubgroup`: the subgroup of rigidified classes on
  $`G_T` whose restrictions to all geometric fibres have trivial Mumford class;
* {forward}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor`: these subgroups as a presheaf of
  commutative groups, with inclusion {forward}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctorι` and
  lifts {forward}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctor.lift`;
* {forward}`TauCeti.GroupScheme.mem_rigidifiedPicardZeroSubgroup_mk_iff`: over a geometric point of
  the base, membership is triviality of the Mumford class;
* {forward}`TauCeti.GroupScheme.rigidifiedPicardZeroFunctorBaseChangeIso`: base change of
  $`\operatorname{Pic}^0`, the restriction of
  {name}`TauCeti.AlgebraicGeometry.rigidifiedPicardFunctorBaseChangeIso`.

## References

* D. Mumford, _Abelian Varieties_, §8 (the group $`\operatorname{Pic}^0` of translation-invariant
  line bundles) and §13 (its identification with the identity component of the Picard scheme).
* G. Faltings and C.-L. Chai, _Degeneration of Abelian Varieties_, Chapter I, §1.
* S. Kleiman, _The Picard scheme_, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Section 9.5.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

noncomputable section

attribute [local instance] baseChangeMonObj

variable {S : Scheme.{u}} (G : Over S) [MonObj G]

/-- *The translation-invariant rigidified classes.* For a scheme {lean}`T` over {lean}`S`, the
subgroup of classes of line bundles on $`G_T = T \times_S G` rigidified along the unit section whose
restriction to every geometric fibre $`\operatorname{Spec} \Omega \times_S G`, for
$`t : \operatorname{Spec} \Omega \longrightarrow T` with $`\Omega` algebraically closed, has trivial
Mumford class. For an abelian scheme these are the rigidified classes lying fibrewise in
$`\operatorname{Pic}^0`. -/
def rigidifiedPicardZeroSubgroup (T : Over S) :
    Subgroup (RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) where
  carrier := {a | ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
    mumfordClass (Over.mk (pullback.fst (t ≫ T.hom) G.hom))
      (LineBundleClass.pullback (fiberToBaseChange G.hom t)
        (RigidifiedLineBundleClass.toLineBundleClass a)) = 1}
  one_mem' _ _ _ _ := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_one, LineBundleClass.pullback_one, map_one]
  mul_mem' ha hb Ω _ _ t := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_mul, LineBundleClass.pullback_mul, map_mul,
      ha Ω t, hb Ω t, _root_.mul_one]
  inv_mem' ha Ω _ _ t := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_inv, LineBundleClass.pullback_inv, map_inv,
      ha Ω t, inv_one]

/-- A rigidified class lies in $`\operatorname{Pic}^0` exactly when its restriction to every
geometric fibre has trivial Mumford class. -/
lemma mem_rigidifiedPicardZeroSubgroup_iff {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)} :
    a ∈ rigidifiedPicardZeroSubgroup G T ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ T.left),
        mumfordClass (Over.mk (pullback.fst (t ≫ T.hom) G.hom))
          (LineBundleClass.pullback (fiberToBaseChange G.hom t)
            (RigidifiedLineBundleClass.toLineBundleClass a)) = 1 :=
  Iff.rfl

/-- A rigidified class on $`G_T` whose Mumford class on $`G_T \times_T G_T` is trivial lies in
$`\operatorname{Pic}^0`: the Mumford class of its restriction to each geometric fibre is the
restriction of its Mumford class. -/
lemma mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one {T : Over S}
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : mumfordClass (Over.mk (pullback.fst T.hom G.hom))
      (RigidifiedLineBundleClass.toLineBundleClass a) = 1) :
    a ∈ rigidifiedPicardZeroSubgroup G T := fun _ _ _ t ↦ by
  rw [← pullback_map_mumfordClass_baseChange, ha, LineBundleClass.pullback_one]

/-- *$`\operatorname{Pic}^0` at a geometric point.* Over a point
$`g : \operatorname{Spec} \Omega \longrightarrow S` with values in an algebraically closed field, a
rigidified class on the fibre $`\operatorname{Spec} \Omega \times_S G` lies in
$`\operatorname{Pic}^0` exactly when its Mumford class is trivial: the conditions at the other
geometric points of $`\operatorname{Spec} \Omega` follow by restriction. -/
@[simp]
theorem mem_rigidifiedPicardZeroSubgroup_mk_iff {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (g : Spec (.of Ω) ⟶ S)
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))) :
    a ∈ rigidifiedPicardZeroSubgroup G (Over.mk g) ↔
      mumfordClass (Over.mk (pullback.fst g G.hom))
        (RigidifiedLineBundleClass.toLineBundleClass a) = 1 := by
  refine ⟨fun ha ↦ ?_, mem_rigidifiedPicardZeroSubgroup_of_mumfordClass_eq_one G (T := Over.mk g)⟩
  · have h := ha Ω (𝟙 (Over.mk g).left)
    rwa [fiberToBaseChange_id, mumfordClass_pullback_congrHom_eq_one_iff] at h

/-- Pullback along a morphism of test schemes preserves $`\operatorname{Pic}^0`. -/
lemma pullback_mem_rigidifiedPicardZeroSubgroup {T T' : Over S} (φ : T' ⟶ T)
    {a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)}
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T) :
    RigidifiedLineBundleClass.pullback
        (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ) a ∈
      rigidifiedPicardZeroSubgroup G T' := by
  intro Ω _ _ t'
  rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, LineBundleClass.pullback_comp,
    fiberToBaseChange_comp_pullback_map, ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_congrHom_eq_one_iff]
  exact ha Ω (t' ≫ φ.left)

/-- *The translation-invariant rigidified Picard functor* $`\operatorname{Pic}^0` of a monoid
scheme. It sends a scheme $`T` over {lean}`S` to the group of rigidified line-bundle classes on
$`G_T` whose restrictions to all geometric fibres have trivial Mumford class, and a morphism of test
schemes to pullback. -/
def rigidifiedPicardZeroFunctor : (Over S)ᵒᵖ ⥤ CommGrpCat.{u + 1} where
  obj T := CommGrpCat.of (rigidifiedPicardZeroSubgroup G T.unop)
  map φ := CommGrpCat.ofHom <|
    ((RigidifiedLineBundleClass.pullbackHom
      (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ.unop)).comp
        (rigidifiedPicardZeroSubgroup G _).subtype).codRestrict _ fun a ↦ by
          simpa only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
            RigidifiedLineBundleClass.pullbackHom_apply] using
            pullback_mem_rigidifiedPicardZeroSubgroup G φ.unop a.property
  map_id T := by
    ext a
    simpa using RigidifiedLineBundleClass.pullback_id (by simp) (by simp) _ a.val
  map_comp φ ψ := by
    ext a
    simp only [CommGrpCat.hom_comp, CommGrpCat.hom_ofHom, MonoidHom.coe_comp,
      Function.comp_apply, MonoidHom.codRestrict_apply, Subgroup.coe_subtype,
      RigidifiedLineBundleClass.pullbackHom_apply]
    refine (RigidifiedLineBundleClass.pullback_comp ?_ (by simp) _ _ _ a.val).symm
    rw [← Over.comp_left, ← Functor.map_comp, ← unop_comp]

/-- The value of $`\operatorname{Pic}^0` at {lean}`T` is the subgroup of translation-invariant
rigidified classes. -/
lemma rigidifiedPicardZeroFunctor_obj (T : (Over S)ᵒᵖ) :
    (rigidifiedPicardZeroFunctor G).obj T =
      CommGrpCat.of (rigidifiedPicardZeroSubgroup G T.unop) :=
  (rfl)

/-- A translation-invariant rigidified class regarded as a section of $`\operatorname{Pic}^0`. -/
def rigidifiedPicardZeroFunctor.mk {T : (Over S)ᵒᵖ}
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctor G).obj T :=
  ⟨a, ha⟩

/-- $`\operatorname{Pic}^0` acts on sections by pullback of rigidified classes. -/
@[simp]
lemma rigidifiedPicardZeroFunctor_map_mk {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctor G).map φ (rigidifiedPicardZeroFunctor.mk G a ha) =
      rigidifiedPicardZeroFunctor.mk G
        (RigidifiedLineBundleClass.pullback
          (baseChangeSection_comp_pullback_map G.hom η[G].left _ φ.unop) a)
        (pullback_mem_rigidifiedPicardZeroSubgroup G φ.unop ha) :=
  Subtype.ext (RigidifiedLineBundleClass.pullbackHom_apply _ a)

/-- The inclusion of $`\operatorname{Pic}^0` into the rigidified Picard functor. -/
def rigidifiedPicardZeroFunctorι :
    rigidifiedPicardZeroFunctor G ⟶
      rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) where
  app T := CommGrpCat.ofHom (rigidifiedPicardZeroSubgroup G T.unop).subtype

/-- The inclusion of $`\operatorname{Pic}^0` forgets the proof of translation invariance. -/
@[simp]
lemma rigidifiedPicardZeroFunctorι_app_mk {T : (Over S)ᵒᵖ}
    (a : RigidifiedLineBundleClass
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T.unop))
    (ha : a ∈ rigidifiedPicardZeroSubgroup G T.unop) :
    (rigidifiedPicardZeroFunctorι G).app T (rigidifiedPicardZeroFunctor.mk G a ha) = a :=
  (rfl)

/-- The inclusion of $`\operatorname{Pic}^0` is injective on every test scheme. -/
lemma rigidifiedPicardZeroFunctorι_app_injective (T : (Over S)ᵒᵖ) :
    Function.Injective ((rigidifiedPicardZeroFunctorι G).app T) :=
  Subtype.val_injective

/-- The inclusion of $`\operatorname{Pic}^0` into the rigidified Picard functor is a monomorphism.
-/
instance rigidifiedPicardZeroFunctorι_mono : Mono (rigidifiedPicardZeroFunctorι G) :=
  suffices ∀ T, Mono ((rigidifiedPicardZeroFunctorι G).app T) from NatTrans.mono_of_mono_app _
  fun T ↦ ConcreteCategory.mono_of_injective _ (rigidifiedPicardZeroFunctorι_app_injective G T)

/-- The image of a section of $`\operatorname{Pic}^0` is translation-invariant. -/
lemma rigidifiedPicardZeroFunctorι_app_mem {T : (Over S)ᵒᵖ}
    (a : (rigidifiedPicardZeroFunctor G).obj T) :
    (rigidifiedPicardZeroFunctorι G).app T a ∈ rigidifiedPicardZeroSubgroup G T.unop :=
  a.property

/-- Lift a morphism into the rigidified Picard functor (restricted along {lean}`H`) whose sections
are all translation-invariant to a morphism into $`\operatorname{Pic}^0`. -/
def rigidifiedPicardZeroFunctor.lift {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}}
    (α : F ⟶ H ⋙ rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    (hα : ∀ T c, α.app T c ∈ rigidifiedPicardZeroSubgroup G (H.obj T).unop) :
    F ⟶ H ⋙ rigidifiedPicardZeroFunctor G where
  app T := CommGrpCat.ofHom ((α.app T).hom.codRestrict _ (hα T))
  naturality _ _ φ := CommGrpCat.ext fun c ↦ Subtype.ext <|
    NatTrans.naturality_apply α φ c

/-- The lift of {lean}`α` followed by the inclusion of $`\operatorname{Pic}^0` is {lean}`α`. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctor.lift_comp_ι {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}}
    (α : F ⟶ H ⋙ rigidifiedPicardFunctor G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom))
    (hα : ∀ T c, α.app T c ∈ rigidifiedPicardZeroSubgroup G (H.obj T).unop) :
    rigidifiedPicardZeroFunctor.lift G α hα ≫
        Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G) = α :=
  (rfl)

/-- Two morphisms into $`\operatorname{Pic}^0` (restricted along {lean}`H`) are equal once they
agree after the inclusion into the rigidified Picard functor. -/
@[ext]
lemma rigidifiedPicardZeroFunctor.hom_ext {C : Type*} [Category C] {H : C ⥤ (Over S)ᵒᵖ}
    {F : C ⥤ CommGrpCat.{u + 1}} {α β : F ⟶ H ⋙ rigidifiedPicardZeroFunctor G}
    (h : α ≫ Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G) =
      β ≫ Functor.whiskerLeft H (rigidifiedPicardZeroFunctorι G)) : α = β :=
  NatTrans.ext <| funext fun T ↦ CommGrpCat.hom_ext <| MonoidHom.ext fun c ↦
    rigidifiedPicardZeroFunctorι_app_injective G (H.obj T)
      (ConcreteCategory.congr_hom (NatTrans.congr_app h T) c)

section BaseChange

variable {S' : Scheme.{u}} (g : S' ⟶ S)

/-- The fibre over {lean}`t` of the base change of $`G_{S'}` to {lean}`T` is the fibre over
{lean}`t` of the base change of {lean}`G` to {lean}`T`, regarded over {lean}`S`, and triviality of
Mumford classes corresponds. -/
private lemma mumfordClass_fiber_baseChange_eq_one_iff {T : Over S'} {Ω : Type u} [Field Ω]
    (t : Spec (.of Ω) ⟶ T.left)
    (c : LineBundleClass (pullback T.hom (Over.mk (pullback.fst g G.hom)).hom)) :
    mumfordClass (Over.mk (pullback.fst (t ≫ ((Over.map g).obj T).hom) G.hom))
        (LineBundleClass.pullback (fiberToBaseChange G.hom (T := (Over.map g).obj T) t)
          (LineBundleClass.pullback (pullbackRightPullbackFstIso g G.hom T.hom).inv c)) = 1 ↔
      mumfordClass
          (Over.mk (pullback.fst (t ≫ T.hom) (Over.mk (pullback.fst g G.hom)).hom))
        (LineBundleClass.pullback (fiberToBaseChange (Over.mk (pullback.fst g G.hom)).hom t) c) =
        1 := by
  rw [LineBundleClass.pullback_comp, fiberToBaseChange_comp_pullbackRightPullbackFstIso_inv,
    ← LineBundleClass.pullback_comp, mumfordClass_pullback_congrHom_eq_one_iff,
    ← LineBundleClass.pullback_comp,
    mumfordClass_pullback_pullbackRightPullbackFstIso_inv_eq_one_iff]
  -- The shared lemma names the projection `pullback.fst g G.hom` rather than its `Over.mk`.
  exact Iff.rfl

/-- *$`\operatorname{Pic}^0` commutes with base change.* For a scheme {lean}`T` over {lean}`S'`,
pullback along $`T \times_S G \cong T \times_{S'} G_{S'}` identifies the rigidified classes on the
base change of $`G_{S'} = S' \times_S G` to {lean}`T` with those on the base change of {lean}`G` to
{lean}`T` regarded over {lean}`S` ({name}`rigidifiedPicardFunctorBaseChangeIso`). A class is
translation-invariant on the geometric fibres of $`G_{S'}` exactly when its image is so on those of
{lean}`G`. -/
theorem pullback_mem_rigidifiedPicardZeroSubgroup_map_iff (T : Over S')
    (a : RigidifiedLineBundleClass (baseChangeSection (pullback.fst g G.hom)
      (baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g))
      (baseChangeSection_fst G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) (Over.mk g)) T)) :
    RigidifiedLineBundleClass.pullback (baseChangeSection_comp_pullbackRightPullbackFstIso_inv
        G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) g T) a ∈
        rigidifiedPicardZeroSubgroup G ((Over.map g).obj T) ↔
      a ∈ rigidifiedPicardZeroSubgroup (Over.mk (pullback.fst g G.hom)) T := by
  -- The two subgroups live on the same carrier only up to unfolding the unit section of the
  -- base change, so the membership conditions are compared by `exact` rather than `rw`.
  refine (mem_rigidifiedPicardZeroSubgroup_iff G).trans (Iff.trans ?_
    (mem_rigidifiedPicardZeroSubgroup_iff _).symm)
  refine forall_congr' fun Ω ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun t ↦ ?_
  exact (Iff.of_eq (congrArg
    (fun c ↦ mumfordClass (Over.mk (pullback.fst (t ≫ ((Over.map g).obj T).hom) G.hom))
      (LineBundleClass.pullback (fiberToBaseChange G.hom (T := (Over.map g).obj T) t) c) = 1)
    (RigidifiedLineBundleClass.toLineBundleClass_pullback _ a))).trans
      (mumfordClass_fiber_baseChange_eq_one_iff G g t _)

/-- The base-change comparison of rigidified Picard functors carries $`\operatorname{Pic}^0` into
$`\operatorname{Pic}^0`. -/
private lemma rigidifiedPicardFunctorBaseChangeIso_hom_app_mem {T : (Over S')ᵒᵖ}
    (c : (rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom))).obj T) :
    (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).hom.app T
        ((rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app T c) ∈
      rigidifiedPicardZeroSubgroup G ((Over.map g).obj T.unop) := by
  have hb := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) T
    ((rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom))).app T c)
  exact hb ▸ (pullback_mem_rigidifiedPicardZeroSubgroup_map_iff G g T.unop _).mpr
    (rigidifiedPicardZeroFunctorι_app_mem _ c)

/-- The inverse base-change comparison of rigidified Picard functors carries $`\operatorname{Pic}^0`
into $`\operatorname{Pic}^0`. -/
private lemma rigidifiedPicardFunctorBaseChangeIso_inv_app_mem {T : (Over S')ᵒᵖ}
    (c : ((Over.map g).op ⋙ rigidifiedPicardZeroFunctor G).obj T) :
    (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).inv.app T
        ((rigidifiedPicardZeroFunctorι G).app ((Over.map g).op.obj T) c) ∈
      rigidifiedPicardZeroSubgroup (Over.mk (pullback.fst g G.hom)) T.unop := by
  let e := rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom)
  let x := (rigidifiedPicardZeroFunctorι G).app ((Over.map g).op.obj T) c
  have hb := rigidifiedPicardFunctorBaseChangeIso_hom_app_apply G.hom g η[G].left
    (η[G].w.trans Over.tensorUnit_hom) T (e.inv.app T x)
  rw [Iso.inv_hom_id_app_apply] at hb
  exact (pullback_mem_rigidifiedPicardZeroSubgroup_map_iff G g T.unop _).mp
    (hb ▸ rigidifiedPicardZeroFunctorι_app_mem G c)

/-- *Base change of $`\operatorname{Pic}^0`.* For $`g : S' \longrightarrow S`, the
translation-invariant rigidified Picard functor of the base change $`G_{S'} = S' \times_S G` is that
of {lean}`G` restricted to schemes over {lean}`S'` along {lean}`Over.map g`. It is the restriction
of {name}`rigidifiedPicardFunctorBaseChangeIso`
({forward}`rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι`). -/
def rigidifiedPicardZeroFunctorBaseChangeIso :
    rigidifiedPicardZeroFunctor (Over.mk (pullback.fst g G.hom)) ≅
      (Over.map g).op ⋙ rigidifiedPicardZeroFunctor G where
  hom := rigidifiedPicardZeroFunctor.lift G (H := (Over.map g).op)
    (rigidifiedPicardZeroFunctorι _ ≫ (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).hom)
    fun _ c ↦ rigidifiedPicardFunctorBaseChangeIso_hom_app_mem G g c
  inv := rigidifiedPicardZeroFunctor.lift _ (H := 𝟭 _)
    (Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) ≫
      (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
        (η[G].w.trans Over.tensorUnit_hom)).inv)
    fun _ c ↦ rigidifiedPicardFunctorBaseChangeIso_inv_app_mem G g c
  hom_inv_id := by
    apply rigidifiedPicardZeroFunctor.hom_ext (Over.mk (pullback.fst g G.hom)) (H := 𝟭 _)
    ext T c
    exact (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).hom_inv_id_app_apply T _
  inv_hom_id := by
    apply rigidifiedPicardZeroFunctor.hom_ext G (H := (Over.map g).op)
    ext T c
    exact (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
      (η[G].w.trans Over.tensorUnit_hom)).inv_hom_id_app_apply T _

/-- {name}`rigidifiedPicardZeroFunctorBaseChangeIso` is the restriction of the base-change
comparison {name}`rigidifiedPicardFunctorBaseChangeIso` of the rigidified Picard functors. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctorBaseChangeIso_hom_comp_ι :
    (rigidifiedPicardZeroFunctorBaseChangeIso G g).hom ≫
        Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) =
      rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom)) ≫
        (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
          (η[G].w.trans Over.tensorUnit_hom)).hom :=
  rigidifiedPicardZeroFunctor.lift_comp_ι G _ _

/-- The inverse of {name}`rigidifiedPicardZeroFunctorBaseChangeIso` is the restriction of the
inverse of the base-change comparison {name}`rigidifiedPicardFunctorBaseChangeIso`. -/
@[reassoc (attr := simp)]
lemma rigidifiedPicardZeroFunctorBaseChangeIso_inv_comp_ι :
    (rigidifiedPicardZeroFunctorBaseChangeIso G g).inv ≫
        rigidifiedPicardZeroFunctorι (Over.mk (pullback.fst g G.hom)) =
      Functor.whiskerLeft (Over.map g).op (rigidifiedPicardZeroFunctorι G) ≫
        (rigidifiedPicardFunctorBaseChangeIso G.hom g η[G].left
          (η[G].w.trans Over.tensorUnit_hom)).inv :=
  rigidifiedPicardZeroFunctor.lift_comp_ι _ _ _

end BaseChange

end

end TauCeti.GroupScheme
