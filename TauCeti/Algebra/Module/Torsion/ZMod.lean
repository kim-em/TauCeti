/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Module.Torsion.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# {forward_lean}`ZMod n`-linear restriction of additive homomorphisms to $`n`-torsion

Any additive homomorphism $`f : A \to_{+} B` between additive commutative groups carries the
$`n`-torsion subgroup $`A[n]` = {forward_lean}`AddSubgroup.torsionBy A (n : ℤ)` into $`B[n]` =
{forward_lean}`AddSubgroup.torsionBy B (n : ℤ)`. When both torsion subgroups are equipped with
{forward_lean}`ZMod n`-module structures (for instance {name}`AddSubgroup.torsionBy.zmodModule`),
this restriction upgrades via {name}`AddMonoidHom.toZModLinearMap` to a
{forward_lean}`ZMod n`-linear map
$`\operatorname{torsionByZModLinearMap}(f, n) : A[n] \to_{\mathbb{Z}/n\mathbb{Z}} B[n]`.

## Main definitions

* {forward}`AddMonoidHom.torsionByZModLinearMap`: the {forward_lean}`ZMod n`-linear restriction of
  $`f : A \to_{+} B` to a map $`A[n] \to_{\mathbb{Z}/n\mathbb{Z}} B[n]`.

## Main results

* {forward}`AddMonoidHom.coe_torsionByZModLinearMap_apply`: the coercion of
  $`\operatorname{torsionByZModLinearMap}(f, n)(x)` to $`B` is $`f(x)`.
* {forward}`AddMonoidHom.torsionByZModLinearMap_id`,
  {forward}`AddMonoidHom.torsionByZModLinearMap_comp`: functoriality of
  {forward (full := AddMonoidHom.torsionByZModLinearMap)}`torsionByZModLinearMap`.
* {forward}`AddMonoidHom.torsionByZModLinearMap_zero`,
  {forward}`AddMonoidHom.torsionByZModLinearMap_add`,
  {forward}`AddMonoidHom.torsionByZModLinearMap_neg`: additivity of
  {forward (full := AddMonoidHom.torsionByZModLinearMap)}`torsionByZModLinearMap`.
* {forward}`AddMonoidHom.injective_torsionByZModLinearMap`: injectivity is preserved on
  $`n`-torsion.
* {forward}`AddEquiv.torsionByZModLinearEquiv`: the {forward_lean}`ZMod n`-linear equivalence
  induced by $`e : A \simeq_{+} B` on $`n`-torsion subgroups.
-/

public section

namespace AddMonoidHom

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Restrict an additive homomorphism {lean}`f : A →+ B` to a {lean}`ZMod n`-linear map
{lean}`AddSubgroup.torsionBy A (n : ℤ) →ₗ[ZMod n] AddSubgroup.torsionBy B (n : ℤ)`. -/
def torsionByZModLinearMap (f : A →+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    AddSubgroup.torsionBy A (n : ℤ) →ₗ[ZMod n] AddSubgroup.torsionBy B (n : ℤ) :=
  (TauCeti.torsionByMap (n : ℤ) f.toIntLinearMap).toAddMonoidHom.toZModLinearMap n

/-- Evaluating {lean}`f.torsionByZModLinearMap n` and coercing to {lean}`B` agrees with {lean}`f`.
-/
@[simp]
theorem coe_torsionByZModLinearMap_apply (f : A →+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))]
    (x : AddSubgroup.torsionBy A (n : ℤ)) :
    (f.torsionByZModLinearMap n x : B) = f x := by
  rw [torsionByZModLinearMap, AddMonoidHom.coe_toZModLinearMap, LinearMap.toAddMonoidHom_coe,
    TauCeti.coe_torsionByMap_apply, AddMonoidHom.coe_toIntLinearMap]

/-- The identity additive homomorphism restricts to the identity {lean}`ZMod n`-linear map on
{lean}`n`-torsion. -/
@[simp]
theorem torsionByZModLinearMap_id (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))] :
    (AddMonoidHom.id A).torsionByZModLinearMap n = LinearMap.id :=
  LinearMap.coe_injective <| by
    rw [torsionByZModLinearMap, AddMonoidHom.coe_toZModLinearMap, LinearMap.toAddMonoidHom_coe]
    exact congrArg DFunLike.coe (TauCeti.torsionByMap_id (n : ℤ) (M := A))

/-- Restriction to {lean}`n`-torsion commutes with composition of additive homomorphisms. -/
@[simp]
theorem torsionByZModLinearMap_comp (g : B →+ C) (f : A →+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy C (n : ℤ))] :
    (g.comp f).torsionByZModLinearMap n =
      g.torsionByZModLinearMap n ∘ₗ f.torsionByZModLinearMap n :=
  LinearMap.coe_injective <| by
    simp only [torsionByZModLinearMap, AddMonoidHom.coe_toZModLinearMap,
      LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp]
    exact congrArg DFunLike.coe
      (TauCeti.torsionByMap_comp (n : ℤ) g.toIntLinearMap f.toIntLinearMap)

/-- The zero additive homomorphism restricts to the zero {lean}`ZMod n`-linear map on
{lean}`n`-torsion. -/
@[simp]
theorem torsionByZModLinearMap_zero (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    (0 : A →+ B).torsionByZModLinearMap n = 0 :=
  LinearMap.coe_injective <| by
    rw [torsionByZModLinearMap, AddMonoidHom.coe_toZModLinearMap, LinearMap.toAddMonoidHom_coe]
    exact congrArg DFunLike.coe (TauCeti.torsionByMap_zero (n : ℤ) (M := A) (N := B))

/-- Restriction to {lean}`n`-torsion preserves addition of additive homomorphisms. -/
@[simp]
theorem torsionByZModLinearMap_add (f g : A →+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    (f + g).torsionByZModLinearMap n =
      f.torsionByZModLinearMap n + g.torsionByZModLinearMap n := by
  ext x
  rw [coe_torsionByZModLinearMap_apply, AddMonoidHom.add_apply, LinearMap.add_apply,
    AddSubgroup.coe_add, coe_torsionByZModLinearMap_apply, coe_torsionByZModLinearMap_apply]

/-- Restriction to {lean}`n`-torsion preserves negation of additive homomorphisms. -/
@[simp]
theorem torsionByZModLinearMap_neg (f : A →+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    (-f).torsionByZModLinearMap n = -(f.torsionByZModLinearMap n) := by
  ext x
  rw [coe_torsionByZModLinearMap_apply, AddMonoidHom.neg_apply, LinearMap.neg_apply,
    AddSubgroup.coe_neg, coe_torsionByZModLinearMap_apply]

/-- If {lean}`f : A →+ B` is injective, then its {lean}`ZMod n`-linear restriction to
{lean}`n`-torsion is injective. -/
theorem injective_torsionByZModLinearMap {f : A →+ B} (hf : Function.Injective f) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    Function.Injective (f.torsionByZModLinearMap n) := by
  have hcoe : ⇑(f.torsionByZModLinearMap n) = ⇑(TauCeti.torsionByMap (n : ℤ) f.toIntLinearMap) := by
    rw [torsionByZModLinearMap, AddMonoidHom.coe_toZModLinearMap, LinearMap.toAddMonoidHom_coe]
  rw [hcoe]
  exact TauCeti.injective_torsionByMap hf

end AddMonoidHom

namespace AddEquiv

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Restrict an additive equivalence {lean}`e : A ≃+ B` to a {lean}`ZMod n`-linear equivalence
{lean}`AddSubgroup.torsionBy A (n : ℤ) ≃ₗ[ZMod n] AddSubgroup.torsionBy B (n : ℤ)`. -/
def torsionByZModLinearEquiv (e : A ≃+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    AddSubgroup.torsionBy A (n : ℤ) ≃ₗ[ZMod n] AddSubgroup.torsionBy B (n : ℤ) :=
  { e.torsionByCongr (n : ℤ) with
    map_smul' := ZMod.map_smul (e.torsionByCongr (n : ℤ)).toAddMonoidHom }

/-- The underlying {lean}`ZMod n`-linear map of {lean}`e.torsionByZModLinearEquiv n` is
{lean}`e.toAddMonoidHom.torsionByZModLinearMap n`. -/
@[simp]
theorem toLinearMap_torsionByZModLinearEquiv (e : A ≃+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    (e.torsionByZModLinearEquiv n).toLinearMap = e.toAddMonoidHom.torsionByZModLinearMap n := by
  ext x
  rw [LinearEquiv.coe_toLinearMap, AddMonoidHom.coe_torsionByZModLinearMap_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact AddEquiv.torsionByCongr_apply_coe e (n : ℤ) x

/-- Applying {lean}`e.torsionByZModLinearEquiv n` agrees with
{lean}`e.toAddMonoidHom.torsionByZModLinearMap n`.
-/
@[simp]
theorem torsionByZModLinearEquiv_apply (e : A ≃+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))]
    (x : AddSubgroup.torsionBy A (n : ℤ)) :
    e.torsionByZModLinearEquiv n x = e.toAddMonoidHom.torsionByZModLinearMap n x :=
  LinearMap.congr_fun (e.toLinearMap_torsionByZModLinearEquiv n) x

/-- Evaluating {lean}`e.torsionByZModLinearEquiv n` and coercing to {lean}`B` agrees with {lean}`e`.
-/
theorem coe_torsionByZModLinearEquiv_apply (e : A ≃+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))]
    (x : AddSubgroup.torsionBy A (n : ℤ)) :
    (e.torsionByZModLinearEquiv n x : B) = e x := by
  rw [torsionByZModLinearEquiv_apply, AddMonoidHom.coe_torsionByZModLinearMap_apply,
    AddEquiv.coe_toAddMonoidHom]

/-- The inverse of {lean}`e.torsionByZModLinearEquiv n` is
{lean}`e.symm.torsionByZModLinearEquiv n`. -/
@[simp]
theorem torsionByZModLinearEquiv_symm (e : A ≃+ B) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))] :
    (e.torsionByZModLinearEquiv n).symm = e.symm.torsionByZModLinearEquiv n := by
  ext x
  rw [coe_torsionByZModLinearEquiv_apply]
  exact AddEquiv.torsionByCongr_symm_apply_coe e (n : ℤ) x

/-- The identity additive equivalence restricts to the identity {lean}`ZMod n`-linear equivalence on
{lean}`n`-torsion. -/
@[simp]
theorem torsionByZModLinearEquiv_refl (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))] :
    (AddEquiv.refl A).torsionByZModLinearEquiv n = LinearEquiv.refl (ZMod n) _ := by
  ext x
  simp

/-- Restriction of additive equivalences to {lean}`n`-torsion respects composition. -/
@[simp]
theorem torsionByZModLinearEquiv_trans (e₁ : A ≃+ B) (e₂ : B ≃+ C) (n : ℕ)
    [Module (ZMod n) (AddSubgroup.torsionBy A (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy B (n : ℤ))]
    [Module (ZMod n) (AddSubgroup.torsionBy C (n : ℤ))] :
    (e₁.trans e₂).torsionByZModLinearEquiv n =
      (e₁.torsionByZModLinearEquiv n).trans (e₂.torsionByZModLinearEquiv n) := by
  ext x
  simp

end AddEquiv
