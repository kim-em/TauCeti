/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Ring
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.ScalarChange
import scripts.DocRoles

set_option doc.verso true

/-!
# The projection formula for the transfer on projective $`K_0`

The transfer $`f_*`, an additive homomorphism from $`K_0(S)` to $`K_0(R)`, on projective $`K_0`
along a ring homomorphism $`f \colon R \to S`, together with its basic properties and functoriality,
is developed in {module}`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic`.
This file proves the *projection formula* for that transfer over commutative rings.

For commutative rings $`K_0` is a commutative ring under the tensor product, and the transfer
satisfies the *projection formula* $`f_*(y \cdot f^* x) = f_*(y) \cdot x`. This comes from the
$`R`-linear isomorphism $`Q \otimes_S (S \otimes_R P) \cong Q \otimes_R P`
({name}`TauCeti.BalancedExtension.restrictScalarsTensorIso`). Taking $`y = 1` gives
$`f_*(f^* x) = [S] \cdot x`, where $`[S]` is the class of $`S` as an $`R`-module. When $`S` has a
basis of $`n` elements over $`R` this is $`n \cdot x`; so, for instance, extension along the
diagonal $`k \to k \times k` followed by the transfer is multiplication by $`2` on $`K_0(k)`.

## Main definitions

* {name}`RingHom.finiteProjectiveModulesK0Restrict`: the transfer (an additive homomorphism from
  $`K_0(S)` to $`K_0(R)`). The transfer itself and its ring-level functoriality live in
  {module}`TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Transfer.Basic`, whose import
  cone is light; this file adds the projection formula for commutative rings.

## Main results

* {forward}`RingHom.finiteProjectiveModulesK0Restrict_mul_map_extendScalars` and
  {forward}`RingHom.finiteProjectiveModulesK0Restrict_map_extendScalars_mul`: the projection formula
  for commutative rings.
* {forward}`RingHom.finiteProjectiveModulesK0Restrict_map_extendScalars`:
  $`f_*(f^* x) = [S] \cdot x`, and
  {forward}`RingHom.finiteProjectiveModulesK0Restrict_map_extendScalars_of_basis`:
  $`f_*(f^* x) = n \cdot x` when $`S` has a basis of $`n` elements over $`R`.

## References

* Charles A. Weibel, _The K-book: An Introduction to Algebraic K-theory_, Chapter II, §2.8, for
  the transfer on $`K_0` along a ring homomorphism making $`S` a finitely generated projective
  $`R`-module and its projection formula, and Chapter V, §3.3, for the general transfer.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe u

namespace RingHom


/-! ### The projection formula -/

section CommRing

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
  (hfin : letI := f.toModule; Module.Finite R S)
  (hproj : letI := f.toModule; Module.Projective R S)

/-- The projection formula on classes: $`f_*([Q] \cdot [S \otimes_R P]) = f_*[Q] \cdot [P]`. -/
private theorem finiteProjectiveModulesK0Restrict_of_mul_map_extendScalars_of
    (Q : (finiteProjectiveModules S).FullSubcategory)
    (P : (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj
        (SplitK0.of.{u} Q *
          SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars (SplitK0.of.{u} P)) =
      f.finiteProjectiveModulesK0Restrict hfin hproj (SplitK0.of.{u} Q) * SplitK0.of.{u} P := by
  rw [SplitK0.map_of, SplitK0.of_mul_of, finiteProjectiveModulesK0Restrict_of,
    finiteProjectiveModulesK0Restrict_of, SplitK0.of_mul_of]
  -- `Q ⊗_S (S ⊗_R P)`, with scalars restricted to `R`, is `Q ⊗_R P`.
  exact SplitK0.of_congr <| ObjectProperty.isoMk _ <|
    eqToIso (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj _) ≪≫
      (ModuleCat.restrictScalars f).mapIso
        (whiskerLeftIso Q.obj (eqToIso (f.finiteProjectiveModulesExtendScalars_obj_obj P))) ≪≫
      BalancedExtension.restrictScalarsTensorIso f Q.obj P.obj ≪≫
      whiskerRightIso
        (eqToIso (f.finiteProjectiveModulesRestrictScalars_obj_obj hfin hproj Q).symm) P.obj

/-- *The projection formula.* For commutative rings, the transfer satisfies
$`f_*(y \cdot f^* x) = f_*(y) \cdot x`, where $`f^*` is extension of scalars. -/
theorem finiteProjectiveModulesK0Restrict_mul_map_extendScalars
    (y : SplitK0.{u} (finiteProjectiveModules S).FullSubcategory)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj
        (y * SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) =
      f.finiteProjectiveModulesK0Restrict hfin hproj y * x := by
  -- Both sides are biadditive, so it suffices to compare them on classes.
  have h (Q : (finiteProjectiveModules S).FullSubcategory) :
      (f.finiteProjectiveModulesK0Restrict hfin hproj).comp
          ((AddMonoidHom.mulLeft (SplitK0.of.{u} Q)).comp
            (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars)) =
        AddMonoidHom.mulLeft (f.finiteProjectiveModulesK0Restrict hfin hproj (SplitK0.of Q)) :=
    SplitK0.hom_ext
      (f.finiteProjectiveModulesK0Restrict_of_mul_map_extendScalars_of hfin hproj Q)
  have h' : (f.finiteProjectiveModulesK0Restrict hfin hproj).comp
      (AddMonoidHom.mulRight (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x)) =
        (AddMonoidHom.mulRight x).comp (f.finiteProjectiveModulesK0Restrict hfin hproj) :=
    SplitK0.hom_ext fun Q ↦ DFunLike.congr_fun (h Q) x
  exact DFunLike.congr_fun h' y

/-- *The projection formula.* For commutative rings, the transfer satisfies
$`f_*(f^* x \cdot y) = x \cdot f_*(y)`, where $`f^*` is extension of scalars. -/
theorem finiteProjectiveModulesK0Restrict_map_extendScalars_mul
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory)
    (y : SplitK0.{u} (finiteProjectiveModules S).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x * y) =
      x * f.finiteProjectiveModulesK0Restrict hfin hproj y := by
  rw [mul_comm, finiteProjectiveModulesK0Restrict_mul_map_extendScalars, mul_comm]

/-- *Transfer after extension of scalars.* For commutative rings, $`f_*(f^* x) = [S] \cdot x`,
where $`[S]` is the class of {lean}`S` as an {lean}`R`-module through {lean}`f`. -/
theorem finiteProjectiveModulesK0Restrict_map_extendScalars
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict hfin hproj
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) =
      SplitK0.of.{u} ((f.finiteProjectiveModulesRestrictScalars hfin hproj).obj
        (finiteProjectiveModulesRegular S)) * x := by
  have h := f.finiteProjectiveModulesK0Restrict_mul_map_extendScalars hfin hproj 1 x
  rwa [one_mul, ← FiniteProjectiveModules.splitK0_of_finiteProjectiveModulesRegular,
    finiteProjectiveModulesK0Restrict_of] at h

/-- *Transfer after extension of scalars along a free extension.* For commutative rings, if
{lean}`S` has a basis of $`n` elements as an {lean}`R`-module through {lean}`f`, then
$`f_*(f^* x) = n \cdot x`. For a finite field extension of degree $`d` this is multiplication by
$`d`.
-/
theorem finiteProjectiveModulesK0Restrict_map_extendScalars_of_basis {ι : Type*} [Fintype ι]
    (b : letI := f.toModule; Module.Basis ι R S)
    (x : SplitK0.{u} (finiteProjectiveModules R).FullSubcategory) :
    f.finiteProjectiveModulesK0Restrict (letI := f.toModule; .of_basis b)
        (letI := f.toModule; .of_basis b)
        (SplitK0.map.{u, u} f.finiteProjectiveModulesExtendScalars x) =
      Fintype.card ι • x := by
  let := f.toModule
  -- `S`, as an `R`-module through `f`, is `R^ι`. The ascription relies on the module structure
  -- `f.toModule` of `b` being, by definition, that of `ModuleCat.restrictScalars f` on `S`.
  let e : (ModuleCat.restrictScalars f).obj (ModuleCat.of S S) ≃ₗ[R] (Fin (Fintype.card ι) → R) :=
    (b.reindex (Fintype.equivFin ι)).equivFun
  rw [finiteProjectiveModulesK0Restrict_map_extendScalars,
    SplitK0.of_eq_nsmul_of_linearEquiv_fin (R' := finiteProjectiveModulesRegular R)
      (((f.finiteProjectiveModulesRestrictScalarsCompιIso _ _).app
        (finiteProjectiveModulesRegular S)).toLinearEquiv.trans e) (.refl _ _),
    FiniteProjectiveModules.splitK0_of_finiteProjectiveModulesRegular, nsmul_one, nsmul_eq_mul]

end CommRing

end RingHom
