/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.ZMod
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.Algebra.Module.LinearMap.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# $`N`-torsion of line-bundle classes and linear pullback

For every natural number $`N`, the $`N`-torsion subgroup
{forward_lean (ns := TauCeti.AlgebraicGeometry.LineBundleClass)}`AddSubgroup.torsionBy (Additive (LineBundleClass X)) (N : ℤ)`
of the additively written Picard group of a scheme $`X` carries the canonical
{forward_lean}`ZMod N`-module structure {name}`AddSubgroup.torsionBy.zmodModule`, and the
$`\mathbb{Z}`-linear pullback {name}`AlgebraicGeometry.Scheme.Hom.picardPullbackLinearMap` of $`f`
along a morphism $`f : X \longrightarrow Y` restricts to a {forward_lean}`ZMod N`-linear map
{forward}`AlgebraicGeometry.Scheme.Hom.picardPullbackTorsionLinearMap` of $`f` and $`N` via
{name}`AddMonoidHom.torsionByZModLinearMap`.

## Main definitions

* {forward}`TauCeti.AlgebraicGeometry.LineBundleClass.torsionByModule`: the canonical
  {forward_lean}`ZMod N`-module structure on $`\operatorname{Pic}(X)[N]`.
* {forward}`AlgebraicGeometry.Scheme.Hom.picardPullbackTorsionLinearMap`:
  {forward_lean}`ZMod N`-linear pullback on $`N`-torsion line-bundle classes, upgraded to
  {forward}`CategoryTheory.Iso.picardPullbackTorsionLinearEquiv` for scheme isomorphisms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.LineBundleClass

universe u

/-- The canonical {lean}`ZMod N`-module structure on the {lean}`N`-torsion subgroup
$`\operatorname{Pic}(X)[N]` of {lean}`Additive (LineBundleClass X)`. -/
instance torsionByModule (X : Scheme.{u}) (N : ℕ) :
    Module (ZMod N) (AddSubgroup.torsionBy (Additive (LineBundleClass X)) (N : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule

end TauCeti.AlgebraicGeometry.LineBundleClass

namespace AlgebraicGeometry.Scheme.Hom

open TauCeti.AlgebraicGeometry (LineBundleClass)

universe u

variable {X Y Z : Scheme.{u}}

/-- Pullback of {lean}`N`-torsion line-bundle classes along a scheme morphism
$`f : X \longrightarrow Y`, packaged as a {lean}`ZMod N`-linear map
from $`\operatorname{Pic}(Y)[N]` to $`\operatorname{Pic}(X)[N]`. -/
def picardPullbackTorsionLinearMap (f : X ⟶ Y) (N : ℕ) :
    AddSubgroup.torsionBy (Additive (LineBundleClass Y)) (N : ℤ) →ₗ[ZMod N]
      AddSubgroup.torsionBy (Additive (LineBundleClass X)) (N : ℤ) :=
  f.picardPullbackLinearMap.toAddMonoidHom.torsionByZModLinearMap N

/-- On underlying additive Picard classes, {lean}`f.picardPullbackTorsionLinearMap N` acts as
{lean}`f.picardPullbackLinearMap`. -/
@[simp]
lemma coe_picardPullbackTorsionLinearMap_apply (f : X ⟶ Y) (N : ℕ)
    (a : AddSubgroup.torsionBy (Additive (LineBundleClass Y)) (N : ℤ)) :
    (f.picardPullbackTorsionLinearMap N a : Additive (LineBundleClass X)) =
      f.picardPullbackLinearMap a.val := by
  rw [picardPullbackTorsionLinearMap, AddMonoidHom.coe_torsionByZModLinearMap_apply,
    LinearMap.toAddMonoidHom_coe]

/-- Pullback of {lean}`N`-torsion along the identity morphism is the identity {lean}`ZMod N`-linear
map. -/
@[simp]
lemma picardPullbackTorsionLinearMap_id (X : Scheme.{u}) (N : ℕ) :
    picardPullbackTorsionLinearMap (𝟙 X) N = LinearMap.id := by
  rw [picardPullbackTorsionLinearMap, picardPullbackLinearMap_id, LinearMap.toAddMonoidHom_id]
  exact AddMonoidHom.torsionByZModLinearMap_id N

/-- {name}`picardPullbackTorsionLinearMap` is contravariantly functorial under composition of scheme
morphisms. -/
@[simp]
lemma picardPullbackTorsionLinearMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (N : ℕ) :
    picardPullbackTorsionLinearMap (f ≫ g) N =
      f.picardPullbackTorsionLinearMap N ∘ₗ g.picardPullbackTorsionLinearMap N := by
  rw [picardPullbackTorsionLinearMap, picardPullbackTorsionLinearMap,
    picardPullbackTorsionLinearMap, picardPullbackLinearMap_comp, LinearMap.toAddMonoidHom_comp]
  exact AddMonoidHom.torsionByZModLinearMap_comp
    f.picardPullbackLinearMap.toAddMonoidHom g.picardPullbackLinearMap.toAddMonoidHom N

/-- Post-composing {lean}`g.picardPullbackTorsionLinearMap N` with a {lean}`ZMod N`-torsion
restriction of {lean}`φ` agrees with restricting {lean}`φ ∘ₗ g.picardPullbackLinearMap`. -/
lemma torsionByZModLinearMap_comp_picardPullbackTorsionLinearMap {A : Type*} [AddCommGroup A]
    (N : ℕ) [Module (ZMod N) (AddSubgroup.torsionBy A (N : ℤ))]
    (φ : Additive (LineBundleClass X) →ₗ[ℤ] A) (g : X ⟶ Y) :
    φ.toAddMonoidHom.torsionByZModLinearMap N ∘ₗ g.picardPullbackTorsionLinearMap N =
      (φ ∘ₗ g.picardPullbackLinearMap).toAddMonoidHom.torsionByZModLinearMap N := by
  rw [picardPullbackTorsionLinearMap, LinearMap.toAddMonoidHom_comp]
  exact (AddMonoidHom.torsionByZModLinearMap_comp φ.toAddMonoidHom
    g.picardPullbackLinearMap.toAddMonoidHom N).symm

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.Iso

open TauCeti.AlgebraicGeometry (LineBundleClass)

universe u

variable {X Y Z : Scheme.{u}}

/-- The underlying additive homomorphism of
{lean}`MulEquiv.toAdditive (LineBundleClass.pullbackEquiv e)` agrees with
{lean}`e.hom.picardPullbackLinearMap.toAddMonoidHom`. -/
private lemma toAddMonoidHom_toAdditive_pullbackEquiv (e : X ≅ Y) :
    (MulEquiv.toAdditive (LineBundleClass.pullbackEquiv e)).toAddMonoidHom =
      e.hom.picardPullbackLinearMap.toAddMonoidHom := by
  ext a
  apply Additive.toMul.injective
  simp

/-- An isomorphism of schemes induces a {lean}`ZMod N`-linear equivalence on {lean}`N`-torsion
Picard subgroups.
-/
def picardPullbackTorsionLinearEquiv (e : X ≅ Y) (N : ℕ) :
    AddSubgroup.torsionBy (Additive (LineBundleClass Y)) (N : ℤ) ≃ₗ[ZMod N]
      AddSubgroup.torsionBy (Additive (LineBundleClass X)) (N : ℤ) :=
  (MulEquiv.toAdditive (LineBundleClass.pullbackEquiv e)).torsionByZModLinearEquiv N

/-- The underlying {lean}`ZMod N`-linear map of {lean}`e.picardPullbackTorsionLinearEquiv N` is
{lean}`e.hom.picardPullbackTorsionLinearMap N`. -/
@[simp]
lemma toLinearMap_picardPullbackTorsionLinearEquiv (e : X ≅ Y) (N : ℕ) :
    (e.picardPullbackTorsionLinearEquiv N).toLinearMap =
      e.hom.picardPullbackTorsionLinearMap N := by
  rw [picardPullbackTorsionLinearEquiv, AddEquiv.toLinearMap_torsionByZModLinearEquiv,
    toAddMonoidHom_toAdditive_pullbackEquiv,
    AlgebraicGeometry.Scheme.Hom.picardPullbackTorsionLinearMap]

/-- Applying {lean}`e.picardPullbackTorsionLinearEquiv N` agrees with
{lean}`e.hom.picardPullbackTorsionLinearMap N`. -/
@[simp]
lemma picardPullbackTorsionLinearEquiv_apply (e : X ≅ Y) (N : ℕ)
    (a : AddSubgroup.torsionBy (Additive (LineBundleClass Y)) (N : ℤ)) :
    e.picardPullbackTorsionLinearEquiv N a = e.hom.picardPullbackTorsionLinearMap N a := by
  rw [← LinearEquiv.coe_toLinearMap, toLinearMap_picardPullbackTorsionLinearEquiv]

/-- The inverse of {lean}`e.picardPullbackTorsionLinearEquiv N` is
{lean}`e.symm.picardPullbackTorsionLinearEquiv N`. -/
@[simp]
lemma picardPullbackTorsionLinearEquiv_symm (e : X ≅ Y) (N : ℕ) :
    (e.picardPullbackTorsionLinearEquiv N).symm = e.symm.picardPullbackTorsionLinearEquiv N := by
  rw [picardPullbackTorsionLinearEquiv, AddEquiv.torsionByZModLinearEquiv_symm,
    picardPullbackTorsionLinearEquiv]
  congr 1
  ext a
  apply Additive.toMul.injective
  simp

/-- {name}`picardPullbackTorsionLinearEquiv` of the identity scheme isomorphism is the identity
{lean}`ZMod N`-linear equivalence. -/
@[simp]
lemma picardPullbackTorsionLinearEquiv_refl (X : Scheme.{u}) (N : ℕ) :
    picardPullbackTorsionLinearEquiv (Iso.refl X) N = LinearEquiv.refl (ZMod N) _ := by
  ext a
  simp

/-- {name}`picardPullbackTorsionLinearEquiv` reverses composition of scheme isomorphisms. -/
@[simp]
lemma picardPullbackTorsionLinearEquiv_trans (e : X ≅ Y) (f : Y ≅ Z) (N : ℕ) :
    picardPullbackTorsionLinearEquiv (e ≪≫ f) N =
      (f.picardPullbackTorsionLinearEquiv N).trans (e.picardPullbackTorsionLinearEquiv N) := by
  ext a
  simp [LineBundleClass.pullback_comp]

end CategoryTheory.Iso

end
