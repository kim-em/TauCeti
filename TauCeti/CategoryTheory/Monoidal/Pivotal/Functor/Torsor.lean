/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Functor.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Torsor
import scripts.DocRoles

set_option doc.verso true

/-!
# Torsor modifications of pivotal structures and functorial preservation

On a rigid monoidal category $`C`, the commutative group $`\operatorname{Aut}(\mathbb{1}_C)` of
monoidal natural automorphisms of the identity functor acts freely and transitively on
{name}`TauCeti.PivotalCategory` $`C` by
$`\operatorname{pivotalIso}(u \cdot P) = u \ggg \operatorname{pivotalIso}(P)`
({name}`TauCeti.PivotalCategory.instTorsor`).

This file records how torsor modifications interact with induced twists and with pivotal- and
twist-preserving functors:

* On a braided rigid category $`C`, twisting a pivotal structure $`P` by $`u` multiplies its induced
  twist {name}`TauCeti.balancedOfBraidedPivotal` by $`u`:
  $`\operatorname{twist}(\operatorname{balancedOfBraidedPivotal}(u \cdot P)) = u \ggg \operatorname{twist}(\operatorname{balancedOfBraidedPivotal}(C))`.
  In particular, when $`C` is symmetric rigid and $`P` is its canonical Drinfeld pivotal structure
  (whose twist is $`𝟙`), the twist induced by $`u \cdot P` is $`u` itself.
* If $`F : C \rightarrow D` is a strong monoidal functor already pivotal for $`(P, Q)`, then $`F` is
  pivotal for $`(v \cdot P, u \cdot Q)` if and only if $`F(v_X) = u_{F(X)}` for every $`X : C`. When
  $`F` is strong braided, the exact same criterion governs twist preservation for the induced
  balanced structures, both globally and objectwise.
* Specializing to $`F = \mathbb{1}_C`, the identity functor is pivotal (and, in the braided case,
  balanced for the induced twists) from $`v \cdot P` to $`u \cdot P` if and only if $`v = u`, and
  from $`P` to $`u \cdot P` if and only if $`u = 1`. In a symmetric rigid category, modifying the
  canonical pivotal structure by a nontrivial monoidal automorphism $`u` (such as a nontrivial
  grading character) therefore causes both pivotal preservation and twist preservation for
  $`\mathbb{1}_C` to fail at every object $`X` with $`u_X \ne 𝟙 X`.

## Main declarations

* {forward}`TauCeti.balancedOfBraidedPivotal_smul_twist` and
  {forward}`TauCeti.balancedOfBraidedPivotal_smul_twist_hom_app`: twisting a pivotal structure by
  $`u` precomposes the induced twist with $`u`;
* {forward}`TauCeti.balancedOfBraidedPivotal_smul_canonical_twist`: in a symmetric rigid category,
  twisting the canonical pivotal structure by $`u` yields induced twist $`u`;
* {forward}`CategoryTheory.Functor.isPivotal_smul_iff` and
  {forward}`CategoryTheory.Functor.isBalanced_balancedOfBraidedPivotal_smul_iff`: criterion for a
  pivotal (or braided pivotal) functor $`F` to remain pivotal or balanced after torsor modifications
  on source and target;
* {forward}`CategoryTheory.Functor.isPivotal_id_smul_iff` and
  {forward}`CategoryTheory.Functor.isBalanced_id_balancedOfBraidedPivotal_smul_iff`: $`\mathbb{1}_C`
  preserves pivotal structures or induced twists between torsor translates if and only if the
  translates coincide.

## References

* {cite "egno15"}[P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, _Tensor categories_], §§4.7, 8.10
* A. Henriques, D. Penneys, J. Tener, *Categorified trace for module tensor categories over
  braided tensor categories*, [arXiv:1509.02937](https://arxiv.org/abs/1509.02937), §2.1
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace TauCeti

universe v u

section Twist

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Twisting a pivotal structure {lean}`P` on a braided rigid category by a monoidal natural
automorphism {lean}`u` of {lean}`𝟭 C` precomposes the induced twist with {lean}`u`. -/
@[simp]
theorem balancedOfBraidedPivotal_smul_twist [BraidedCategory C] [RigidCategory C]
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (P : PivotalCategory C) :
    (@balancedOfBraidedPivotal C _ _ _ _ (u • P)).twist =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso ≪≫
        (@balancedOfBraidedPivotal C _ _ _ _ P).twist := by
  ext X
  simp [balancedOfBraidedPivotal_twist_hom_app, PivotalCategory.smul_pivotalIsoApp]

/-- At an object {lean}`X`, the twist induced by $`u \cdot P` is $`u_X` followed by the twist
induced by {lean}`P`. -/
theorem balancedOfBraidedPivotal_smul_twist_hom_app [BraidedCategory C] [RigidCategory C]
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (P : PivotalCategory C) (X : C) :
    (@balancedOfBraidedPivotal C _ _ _ _ (u • P)).twist.hom.app X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X ≫
        (@balancedOfBraidedPivotal C _ _ _ _ P).twist.hom.app X := by
  rw [balancedOfBraidedPivotal_smul_twist, Iso.trans_hom, NatTrans.comp_app]

/-- In a symmetric rigid category, twisting the canonical Drinfeld pivotal structure by a monoidal
natural automorphism {lean}`u` of {lean}`𝟭 C` produces the balanced structure whose twist is
{lean}`u`. -/
theorem balancedOfBraidedPivotal_smul_canonical_twist [SymmetricCategory C] [RigidCategory C]
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    (@balancedOfBraidedPivotal C _ _ _ _ (u • (inferInstance : PivotalCategory C))).twist =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso := by
  rw [balancedOfBraidedPivotal_smul_twist, balancedOfBraidedPivotal_twist_eq_refl, Iso.trans_refl]

/-- At an object {lean}`X` of a symmetric rigid category, the twist induced by modifying the
canonical pivotal structure by {lean}`u` has component $`u_X`. -/
theorem balancedOfBraidedPivotal_smul_canonical_twist_hom_app [SymmetricCategory C]
    [RigidCategory C] (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) :
    (@balancedOfBraidedPivotal C _ _ _ _
        (u • (inferInstance : PivotalCategory C))).twist.hom.app X =
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X := by
  rw [balancedOfBraidedPivotal_smul_canonical_twist]

end Twist

end TauCeti

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

section Rigid

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]

/-- If {lean}`F : C ⥤ D` is pivotal for $`(P, Q)`, then at a fixed object $`X : C` it satisfies the
pivotal preservation equation for $`(v \cdot P, u \cdot Q)` if and only if $`F(v_X) = u_{F(X)}`.
-/
theorem map_smul_pivotalIsoApp_comp_mapDoubleRightDualIso_iff
    [P : PivotalCategory C] [Q : PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (v : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : Aut (LaxMonoidalFunctor.of (𝟭 D))) (X : C) :
    F.map (@pivotalIsoApp C _ _ _ (v • P) X).hom ≫ (F.mapDoubleRightDualIso X).hom =
        (@pivotalIsoApp D _ _ _ (u • Q) (F.obj X)).hom ↔
      F.map ((LaxMonoidalFunctor.forgetAut (𝟭 C) v).asIso.hom.app X) =
        (LaxMonoidalFunctor.forgetAut (𝟭 D) u).asIso.hom.app (F.obj X) := by
  have hX : F.map (@pivotalIsoApp C _ _ _ P X).hom ≫ (F.mapDoubleRightDualIso X).hom =
      (@pivotalIsoApp D _ _ _ Q (F.obj X)).hom :=
    (isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom (F := F)).mp
      inferInstance X
  rw [PivotalCategory.smul_pivotalIsoApp, PivotalCategory.smul_pivotalIsoApp]
  simp only [Iso.trans_hom, Iso.app_hom, F.map_comp, Category.assoc, hX]
  exact cancel_mono (@pivotalIsoApp D _ _ _ Q (F.obj X)).hom

/-- A strong monoidal functor {lean}`F : C ⥤ D` that is pivotal for $`(P, Q)` remains pivotal after
modifying {lean}`P` by {lean}`v` and {lean}`Q` by {lean}`u` if and only if $`F(v_X) = u_{F(X)}`
for all $`X : C`. -/
theorem isPivotal_smul_iff [P : PivotalCategory C] [Q : PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsPivotal]
    (v : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : Aut (LaxMonoidalFunctor.of (𝟭 D))) :
    @IsPivotal C _ _ D _ _ _ (v • P) _ (u • Q) F _ ↔
      ∀ X : C, F.map ((LaxMonoidalFunctor.forgetAut (𝟭 C) v).asIso.hom.app X) =
        (LaxMonoidalFunctor.forgetAut (𝟭 D) u).asIso.hom.app (F.obj X) := by
  rw [@isPivotal_iff_map_pivotalIsoApp_hom_comp_mapDoubleRightDualIso_hom C _ _ D _ _ _
    (v • P) _ (u • Q) F _]
  exact forall_congr' (F.map_smul_pivotalIsoApp_comp_mapDoubleRightDualIso_iff v u)

/-- A pivotal functor {lean}`F : C ⥤ D` remains pivotal when the target pivotal structure {lean}`Q`
is modified by {lean}`u` if and only if {lean}`u` is the identity on every object in the image of
{lean}`F`. -/
theorem isPivotal_smul_right_iff [P : PivotalCategory C] [Q : PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (u : Aut (LaxMonoidalFunctor.of (𝟭 D))) :
    @IsPivotal C _ _ D _ _ _ P _ (u • Q) F _ ↔
      ∀ X : C, (LaxMonoidalFunctor.forgetAut (𝟭 D) u).asIso.hom.app (F.obj X) = 𝟙 (F.obj X) := by
  have h := F.isPivotal_smul_iff (1 : Aut (LaxMonoidalFunctor.of (𝟭 C))) u
  rw [one_smul] at h
  simpa [eq_comm] using h

/-- A pivotal functor {lean}`F : C ⥤ D` remains pivotal when the source pivotal structure {lean}`P`
is modified by {lean}`v` if and only if {lean}`F` maps every component of {lean}`v` to an identity
morphism. -/
theorem isPivotal_smul_left_iff [P : PivotalCategory C] [Q : PivotalCategory D]
    (F : C ⥤ D) [F.Monoidal] [F.IsPivotal] (v : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    @IsPivotal C _ _ D _ _ _ (v • P) _ Q F _ ↔
      ∀ X : C, F.map ((LaxMonoidalFunctor.forgetAut (𝟭 C) v).asIso.hom.app X) = 𝟙 (F.obj X) := by
  have h := F.isPivotal_smul_iff v (1 : Aut (LaxMonoidalFunctor.of (𝟭 D)))
  rw [one_smul] at h
  simpa using h

/-- The identity functor {lean}`𝟭 C` is pivotal from $`v \cdot P` to $`u \cdot P` if and only if
$`v = u`. -/
theorem isPivotal_id_smul_iff (P : PivotalCategory C)
    (v u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    @IsPivotal C _ _ C _ _ _ (v • P) _ (u • P) (𝟭 C) _ ↔ v = u := by
  simp

/-- The identity functor {lean}`𝟭 C` is pivotal from {lean}`P` to $`u \cdot P` if and only if
$`u = 1`. -/
theorem isPivotal_id_smul_right_iff (P : PivotalCategory C)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    @IsPivotal C _ _ C _ _ _ P _ (u • P) (𝟭 C) _ ↔ u = 1 := by
  simp

end Rigid

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]

/-- A strong braided functor {lean}`F : C ⥤ D` that is pivotal for $`(P, Q)` preserves the twists
induced by $`(v \cdot P, u \cdot Q)` if and only if $`F(v_X) = u_{F(X)}` for every $`X : C`. -/
theorem isBalanced_balancedOfBraidedPivotal_smul_iff [P : PivotalCategory C] [Q : PivotalCategory D]
    (F : C ⥤ D) [F.Braided] [F.IsPivotal]
    (v : Aut (LaxMonoidalFunctor.of (𝟭 C))) (u : Aut (LaxMonoidalFunctor.of (𝟭 D))) :
    @IsBalanced C _ _ _ (@balancedOfBraidedPivotal C _ _ _ _ (v • P))
        D _ _ _ (@balancedOfBraidedPivotal D _ _ _ _ (u • Q)) F _ ↔
      ∀ X : C, F.map ((LaxMonoidalFunctor.forgetAut (𝟭 C) v).asIso.hom.app X) =
        (LaxMonoidalFunctor.forgetAut (𝟭 D) u).asIso.hom.app (F.obj X) :=
  (@isBalanced_iff_isPivotal C _ _ _ _ D _ _ _ _ (v • P) (u • Q) F _).trans
    (F.isPivotal_smul_iff v u)

/-- The identity braided functor {lean}`𝟭 C` preserves the twists induced by $`v \cdot P` and
$`u \cdot P` if and only if $`v = u`. -/
theorem isBalanced_id_balancedOfBraidedPivotal_smul_iff (P : PivotalCategory C)
    (v u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    @IsBalanced C _ _ _ (@balancedOfBraidedPivotal C _ _ _ _ (v • P))
        C _ _ _ (@balancedOfBraidedPivotal C _ _ _ _ (u • P)) (𝟭 C) _ ↔ v = u := by
  simp

/-- The identity braided functor {lean}`𝟭 C` preserves the twist from {lean}`P` to $`u \cdot P` if
and only if $`u = 1`. -/
theorem isBalanced_id_balancedOfBraidedPivotal_smul_right_iff (P : PivotalCategory C)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    @IsBalanced C _ _ _ (@balancedOfBraidedPivotal C _ _ _ _ P)
        C _ _ _ (@balancedOfBraidedPivotal C _ _ _ _ (u • P)) (𝟭 C) _ ↔ u = 1 := by
  simp

/-- At a fixed object $`X : C`, the identity braided functor {lean}`𝟭 C` preserves the twist from
{lean}`P` to $`u \cdot P` if and only if $`u_X = 𝟙 X`. -/
theorem id_map_balancedOfBraidedPivotal_smul_twist_iff (P : PivotalCategory C)
    (u : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) :
    (𝟭 C).map ((@balancedOfBraidedPivotal C _ _ _ _ P).twist.hom.app X) =
        (@balancedOfBraidedPivotal C _ _ _ _ (u • P)).twist.hom.app X ↔
      (LaxMonoidalFunctor.forgetAut (𝟭 C) u).asIso.hom.app X = 𝟙 X := by
  rw [Functor.id_map, balancedOfBraidedPivotal_smul_twist_hom_app]
  -- Chain `Category.id_comp` with `Eq.trans` so `(𝟭 C).obj X` and `X` unify definitionally.
  refine ⟨fun h ↦ ?_, fun h ↦ (Category.id_comp _).symm.trans (congrArg (· ≫ _) h.symm)⟩
  exact (cancel_mono ((@balancedOfBraidedPivotal C _ _ _ _ P).twist.hom.app X)).mp
    (h.symm.trans (Category.id_comp _).symm)

end Braided

end CategoryTheory.Functor
