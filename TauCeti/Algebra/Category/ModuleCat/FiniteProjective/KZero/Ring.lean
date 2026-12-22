/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Rank
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.StableEquivalent
public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Products and integer rank equivalences in projective $`K_0` of a commutative ring

For a commutative ring $`R`, the tensor product makes the split Grothendieck group of finitely
generated projective $`R`-modules a commutative ring ({name}`TauCeti.SplitK0.instCommRing`, with the
symmetric monoidal structure of {name}`TauCeti.finiteProjectiveModulesSymmetricCategory`). This file
records that ring structure in terms of modules: the class of $`R` is the unit, the class of $`R^n`
is the integer $`n`, and the class of a tensor product $`M \otimes_{R} N` is the product of the
classes of $`M` and $`N`. Extension of scalars along a ring homomorphism of commutative rings
preserves the unit.

When $`R` is nontrivial and every finitely generated projective $`R`-module is stably free (in
particular, over any commutative principal ideal domain), this upgrades to a ring isomorphism
$`K_0(\operatorname{proj} R) \simeq_{+*} \mathbb{Z}`
({forward}`TauCeti.FiniteProjectiveModules.rankEquivIntOfForallIsStablyFree`,
{forward}`TauCeti.FiniteProjectiveModules.rankEquivIntOfIsPrincipalIdealRing`).

## Main definitions

* {forward}`TauCeti.FiniteProjectiveModules.rankEquivIntOfForallIsStablyFree` and
  {forward}`TauCeti.FiniteProjectiveModules.rankEquivIntOfIsPrincipalIdealRing`: the ring
  isomorphism $`K_0(\operatorname{proj} R) \simeq_{+*} \mathbb{Z}` for a nontrivial commutative ring
  whose finitely generated projective modules are stably free, and in particular for a commutative
  principal ideal domain.

## Main results

* {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_self`: $`[R] = 1`.
* {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_fin`: $`[R^n] = n`.
* {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_tensorProduct`:
  $`[M \otimes_{R} N] = [M] \cdot [N]`.
* {forward}`TauCeti.FiniteProjectiveModules.splitK0_of_eq_classOf_add`: $`[M] = ([M] - n[R]) + n`.
* {forward}`TauCeti.SplitK0.map_extendScalars_one`: extension of scalars sends $`1 = [R]` to
  $`1 = [S]`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2,
  pp. 69–70.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

namespace FiniteProjectiveModules

universe u

variable (R : Type u) [CommRing R]

/-- The class of the regular module is the unit of projective $`K_0`: {lean}`R` is the tensor unit
of finite projective {lean}`R`-modules. -/
@[simp]
theorem splitK0_of_self : SplitK0.of.{u} (of R R) = 1 :=
  SplitK0.one_def.symm

/-- The class of {lean}`TauCeti.finiteProjectiveModulesRegular R` is the unit of projective $`K_0`.
-/
@[simp]
theorem splitK0_of_finiteProjectiveModulesRegular :
    SplitK0.of.{u} (finiteProjectiveModulesRegular R) = 1 :=
  splitK0_of_self R

/-- The class of the free module $`R^n` is the integer {lean}`n` in projective $`K_0`. -/
theorem splitK0_of_fin (n : ℕ) : SplitK0.of.{u} (freeProjective R n) = n := by
  rw [of_freeProjective, splitK0_of_finiteProjectiveModulesRegular, nsmul_one]

/-- If {lean}`R` is nontrivial and every finitely generated projective {lean}`R`-module is stably
free, then the integer cast gives a ring isomorphism
$`K_0(\operatorname{proj} R) \simeq_{+*} \mathbb{Z}`. -/
noncomputable def rankEquivIntOfForallIsStablyFree [Nontrivial R]
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj) :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ≃+* ℤ where
  __ := rankEquiv R h
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := (rankEquiv R h).symm.surjective x
    obtain ⟨b, rfl⟩ := (rankEquiv R h).symm.surjective y
    simp only [AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, AddEquiv.coe_toEquiv,
      AddEquiv.apply_symm_apply]
    rw [rankEquiv_symm_apply, rankEquiv_symm_apply, smul_mul_smul_comm,
      splitK0_of_finiteProjectiveModulesRegular R, mul_one,
      ← splitK0_of_finiteProjectiveModulesRegular R,
      rankEquiv_zsmul_of_finiteProjectiveModulesRegular]

/-- The ring equivalence {name}`rankEquivIntOfForallIsStablyFree` agrees pointwise with the additive
equivalence {name}`rankEquiv`. -/
theorem rankEquivIntOfForallIsStablyFree_apply_eq_rankEquiv [Nontrivial R]
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    rankEquivIntOfForallIsStablyFree R h x = rankEquiv R h x :=
  (rfl)

@[simp]
theorem rankEquivIntOfForallIsStablyFree_of [Nontrivial R]
    (h : ∀ P : (finiteProjectiveModules R).FullSubcategory, Module.IsStablyFree R P.obj)
    (P : (finiteProjectiveModules R).FullSubcategory) [Module.Free R P.obj] :
    rankEquivIntOfForallIsStablyFree R h (SplitK0.of.{u} P) = (Module.finrank R P.obj : ℤ) :=
  (rankEquivIntOfForallIsStablyFree_apply_eq_rankEquiv R h _).trans (rankEquiv_of R h P)

/-- Over a principal ideal domain, every finitely generated projective module is stably free. -/
theorem forall_isStablyFree_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R]
    (P : (finiteProjectiveModules R).FullSubcategory) : Module.IsStablyFree R P.obj :=
  have : Module.Free R P.obj := Module.free_of_finite_type_torsion_free'
  inferInstance

/-- *PID $`K_0` classification.* Over a principal ideal domain {lean}`R`, every finitely generated
projective module is free, so stalk rank gives a ring isomorphism
$`K_0(\operatorname{proj} R) \simeq_{+*} \mathbb{Z}`. -/
noncomputable def rankEquivIntOfIsPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R] :
    SplitK0.{u} (finiteProjectiveModules R).FullSubcategory ≃+* ℤ :=
  rankEquivIntOfForallIsStablyFree R (forall_isStablyFree_of_isPrincipalIdealRing R)

@[simp]
theorem rankEquivIntOfIsPrincipalIdealRing_of [IsDomain R] [IsPrincipalIdealRing R]
    (P : (finiteProjectiveModules R).FullSubcategory) :
    rankEquivIntOfIsPrincipalIdealRing R (SplitK0.of.{u} P) = (Module.finrank R P.obj : ℤ) :=
  haveI : Module.Free R P.obj := Module.free_of_finite_type_torsion_free'
  rankEquivIntOfForallIsStablyFree_of R (forall_isStablyFree_of_isPrincipalIdealRing R) P

variable {R}

/-- The class of a tensor product of finite projective modules is the product of their classes. -/
theorem splitK0_of_tensorProduct (M N : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [AddCommGroup N] [Module R N] [Module.Finite R N]
    [Module.Projective R N] :
    SplitK0.of.{u} (of R (M ⊗[R] N)) = SplitK0.of.{u} (of R M) * SplitK0.of.{u} (of R N) :=
  (SplitK0.of_congr (ObjectProperty.isoMk _ (LinearEquiv.refl R (M ⊗[R] N)).toModuleIso)).trans
    (SplitK0.of_mul_of _ _).symm

/-- The class of a finite projective module {lean}`M` is its reduced class $`[M] - n[R]`
({name}`TauCeti.FiniteProjectiveModules.classOf`) plus the integer {lean}`n` in the ring projective
$`K_0`. -/
theorem splitK0_of_eq_classOf_add (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] (n : ℕ) :
    SplitK0.of.{u} (of R M) = classOf R M n + n := by
  rw [classOf_def, splitK0_of_self, nsmul_one, sub_add_cancel]

end FiniteProjectiveModules

namespace SplitK0

open FiniteProjectiveModules

/-- Extension of scalars along a ring homomorphism {lean}`f : R →+* S` of commutative rings sends
the unit $`[R]` of projective $`K_0(R)` to the unit $`[S]` of projective $`K_0(S)`. -/
@[simp]
theorem map_extendScalars_one {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars 1 = 1 := by
  rw [← splitK0_of_finiteProjectiveModulesRegular, SplitK0.map_of,
    of_extendScalars_obj_finiteProjectiveModulesRegular, splitK0_of_finiteProjectiveModulesRegular]

end SplitK0

end TauCeti
