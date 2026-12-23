/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField
public import TauCeti.AlgebraicTopology.Singular.Coefficients.ULift

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.AlgebraicTopology.Singular.Reduced
import scripts.DocRoles

set_option doc.verso true

/-!
# Integral and mod-two singular homology

The singular homology of a space with coefficients in $`\mathbb{Z}/2` can be formed in two ways:
with the integer module $`\mathbb{Z}/2` as coefficients in {lean}`ModuleCat ℤ`, which is how it
appears in the coefficient long exact sequence of
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2 \longrightarrow 0`,
or with the field {forward_lean}`𝔽₂ = ZMod 2` as coefficients in
$`\operatorname{ModuleCat}(\mathbb{F}_2)`, which is how mod-two homology is computed, for instance
by a spectral sequence of $`\mathbb{F}_2`-vector spaces. The two agree: restriction of scalars along
$`\mathbb{Z} \to \mathbb{F}_2` preserves coproducts and homology, so the integer-module homology is
the mod-two homology with its scalars restricted ({forward}`TopCat.singularHomologyModTwoIso`). In
particular one vanishes exactly when the other does
({forward}`TopCat.isZero_singularHomology_modTwo_iff`, and
{name}`TopCat.isZero_singularHomology_zmod_iff_of_ringEquiv` of
{module}`TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField` for any coefficient ring
isomorphic to $`\mathbb{F}_2`, such as $`\mathbb{F}_2` itself for a space in the lowest universe).

The coefficient long exact sequence of
$`0 \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z} \longrightarrow \mathbb{Z}/2 \longrightarrow 0`
relates integral homology to mod-two homology. Its first map induces multiplication by two on
$`H_n(X; \mathbb{Z})` and its second map induces the reduction
$`\rho : H_n(X; \mathbb{Z}) \longrightarrow H_n(X; \mathbb{Z}/2)`, the case $`m = 2` of
{name}`TopCat.singularHomologyReductionMod` of
{module}`TauCeti.AlgebraicTopology.Singular.Coefficients.PrimeField`. There exactness shows that a
class reduces to zero exactly when it is twice a class
({name}`TopCat.ker_singularHomologyReductionMod`), and that the reduction is onto in degree $`n + 1`
exactly when multiplication by two is injective on $`H_n(X; \mathbb{Z})`
({name}`TopCat.surjective_singularHomologyReductionMod_succ_iff`).

The zeroth integral homology is a free abelian group, so the reduction is onto in degree one
({forward}`TopCat.surjective_singularHomologyReductionMod_two_one`), and it identifies the first
mod-two homology with the first integral homology modulo two
({forward}`TopCat.singularHomologyOneModTwoAddEquiv`):

$`H_1(X; \mathbb{Z}) / 2 H_1(X; \mathbb{Z}) \simeq H_1(X; \mathbb{Z}/2)`.

So the first mod-two homology vanishes exactly when multiplication by two is onto
$`H_1(X; \mathbb{Z})` ({forward}`TopCat.subsingleton_singularHomology_one_iff_surjective_zsmul`).

For a space in the lowest universe the reduction can also be read with values in the homology over
the field $`\mathbb{F}_2` with coefficients $`\mathbb{F}_2` itself, as an additive map
$`\rho : H_n(X; \mathbb{Z}) \to_{+} H_n(X; \mathbb{F}_2)`
({forward}`TopCat.singularHomologyReductionModTwo`). It is natural in the space, its kernel is
$`2 H_n(X; \mathbb{Z})` ({forward}`TopCat.ker_singularHomologyReductionModTwo`), and it is onto
in degree $`n + 1` exactly when multiplication by two is injective on $`H_n(X; \mathbb{Z})`
({forward}`TopCat.surjective_singularHomologyReductionModTwo_succ_iff`).

The companion statement that mod-two acyclicity in two adjacent degrees makes multiplication by two
bijective is
{name (scope := "TauCeti.AlgebraicTopology.Singular.Coefficients.TwoDivisible")}`TopCat.isUniquelyTwoDivisible_singularHomology_of_isZero_mod_two`.

## References

* A. Hatcher, [_Algebraic Topology_](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.A (change of coefficients) and Section 3.E (Bockstein homomorphisms).
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology

universe u

namespace TopCat

/-! ### Comparison with homology over $`\mathbb{F}_2` -/

/-- *Integral homology with $`\mathbb{Z}/2` coefficients is mod-two homology*: the singular homology
with coefficients in the integer module $`\mathbb{Z}/2` is the singular homology with coefficients
in the field $`\mathbb{F}_2`, with its scalars restricted to $`\mathbb{Z}`. -/
def singularHomologyModTwoIso (X : TopCat.{u}) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X ≅
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).obj
        (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
          (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj X) :=
  ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).mapIso
      (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2)
        (ULift.{u} (ZMod 2))).symm).app X ≪≫
    ((Functor.singularHomologyFunctorObjCompIso
      (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod 2)))
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n).app X).symm

/-- The identification of integral $`\mathbb{Z}/2` homology with mod-two homology is the inverse of
the identification of $`\mathbb{Z}/2` with the restriction of $`\mathbb{F}_2`, followed by the
inverse of the comparison of restricted mod-two homology with integral homology. -/
theorem singularHomologyModTwoIso_hom (X : TopCat.{u}) (n : ℕ) :
    (X.singularHomologyModTwoIso n).hom =
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).map
          (ModuleCat.restrictScalarsAlgebraMapIso (R := ℤ) (S := ZMod 2)
            (ULift.{u} (ZMod 2))).inv).app X ≫
        (Functor.singularHomologyFunctorObjCompIso
          (ModuleCat.restrictScalars.{u} (algebraMap ℤ (ZMod 2)))
            (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2))) n).inv.app X :=
  (rfl)

/-- The identification of integral $`\mathbb{Z}/2` homology with mod-two homology is natural in the
space. -/
@[reassoc, elementwise]
theorem singularHomologyModTwoIso_hom_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).map f ≫ (Y.singularHomologyModTwoIso n).hom =
      (X.singularHomologyModTwoIso n).hom ≫
        (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
            (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).map f) := by
  rw [singularHomologyModTwoIso_hom, singularHomologyModTwoIso_hom, NatTrans.naturality_assoc]
  exact congrArg _ ((Functor.singularHomologyFunctorObjCompIso _ _ n).inv.naturality f)

/-- Singular homology with coefficients in the integer module $`\mathbb{Z}/2` vanishes exactly when
singular homology with coefficients in the field $`\mathbb{F}_2` does. -/
theorem isZero_singularHomology_modTwo_iff (X : TopCat.{u}) (n : ℕ) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X) ↔
      IsZero (((singularHomologyFunctor (ModuleCat.{u} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ULift.{u} (ZMod 2)))).obj X) := by
  rw [Iso.isZero_iff (singularHomologyModTwoIso X n), ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  -- restriction of scalars does not change the underlying abelian group
  rfl

/-! ### The reduction modulo two -/

/-- The reduction modulo two is onto in degree one: the zeroth integral homology is a free abelian
group, so multiplication by two is injective on it. -/
theorem surjective_singularHomologyReductionMod_two_one (X : TopCat.{u}) :
    Function.Surjective (X.singularHomologyReductionMod 2 1) := by
  -- the zeroth integral homology is free (`ModuleCat.free_singularHomology_zero`)
  exact (X.surjective_singularHomologyReductionMod_succ_iff 2 0).2
    (smul_right_injective _ (Nat.cast_ne_zero.2 two_ne_zero))

/-- *The first mod-two homology is the first integral homology modulo two*: reduction modulo two
induces $`H_1(X; \mathbb{Z}) / 2 H_1(X; \mathbb{Z}) \simeq H_1(X; \mathbb{Z}/2)`. -/
def singularHomologyOneModTwoAddEquiv (X : TopCat.{u}) :
    (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ⧸
        LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) 2)) ≃+
      ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} (ZMod 2)))).obj X :=
  ((Submodule.quotEquivOfEq _ _
      (by rw [X.ker_singularHomologyReductionMod 2 1, Nat.cast_ofNat])).trans
    ((X.singularHomologyReductionMod 2 1).hom.quotKerEquivOfSurjective
      X.surjective_singularHomologyReductionMod_two_one) : _ ≃+ _)

/-- The identification $`H_1(X; \mathbb{Z}) / 2 H_1(X; \mathbb{Z}) \simeq H_1(X; \mathbb{Z}/2)`
sends the class of an integral class to its reduction modulo two. -/
@[simp]
theorem singularHomologyOneModTwoAddEquiv_mk (X : TopCat.{u})
    (x : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) :
    X.singularHomologyOneModTwoAddEquiv (Submodule.Quotient.mk x) =
      X.singularHomologyReductionMod 2 1 x := by
  simp [singularHomologyOneModTwoAddEquiv]

/-- *The first mod-two homology vanishes exactly when $`H_1(X; \mathbb{Z})` is two-divisible*: with
coefficients in a ring {lean}`k` isomorphic to {lean}`ZMod 2`, $`H_1(X; k) = 0` exactly when
multiplication by two is onto $`H_1(X; \mathbb{Z})`. -/
theorem subsingleton_singularHomology_one_iff_surjective_zsmul (X : TopCat.{u}) {k : Type u}
    [CommRing k] (e : k ≃+* ZMod 2) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (ModuleCat.of k k)).obj X) ↔
      Function.Surjective fun y : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X ↦ (2 : ℤ) • y := by
  rw [← ModuleCat.isZero_iff_subsingleton,
    ← X.isZero_singularHomology_zmod_iff_of_ringEquiv 2 e, ModuleCat.isZero_iff_subsingleton,
    ← X.singularHomologyOneModTwoAddEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    LinearMap.range_eq_top]
  -- the integer action of the integer module agrees with that of the abelian group
  refine Iff.of_eq (congrArg Function.Surjective (funext fun y ↦ ?_))
  simp [two_smul, two_zsmul]

/-! ### The reduction modulo two into homology over $`\mathbb{F}_2` -/

section ReductionModTwo

variable (X : TopCat.{0}) (n : ℕ)

/-- The *reduction modulo two* $`\rho : H_n(X; \mathbb{Z}) \to H_n(X; \mathbb{F}_2)` (an additive
map) from integral singular homology to singular homology over the field $`\mathbb{F}_2`: the map
induced by the coefficient map $`\mathbb{Z} \to \mathbb{Z}/2`
({name}`TopCat.singularHomologyReductionMod`), read in homology over $`\mathbb{F}_2`
({name}`TopCat.singularHomologyModTwoIso`), after identifying the coefficients $`\mathbb{Z}` and
$`\mathbb{F}_2` with their lifts to the lowest universe. -/
def singularHomologyReductionModTwo :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X →+
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj X :=
  (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map
      TauCeti.uliftIntIso.inv).app X ≫
    X.singularHomologyReductionMod 2 n ≫ (X.singularHomologyModTwoIso n).hom ≫
    (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
      (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
        (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app X)).hom.toAddMonoidHom

variable {X n}

/-- The reduction modulo two of an integral class {lean}`x` is the reduction of {lean}`x` modulo two
with values in integral $`\mathbb{Z}/2` homology ({name}`TopCat.singularHomologyReductionMod`), read
in homology over $`\mathbb{F}_2` ({name}`TopCat.singularHomologyModTwoIso`). -/
theorem singularHomologyReductionModTwo_apply
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    X.singularHomologyReductionModTwo n x =
      (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).map
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).map
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso.hom).app X)
        ((X.singularHomologyModTwoIso n).hom (X.singularHomologyReductionMod 2 n
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).map TauCeti.uliftIntIso.inv).app X
            x))) :=
  (rfl)

/-- *Naturality of the reduction modulo two*: $`\rho f_* x = f_* \rho x` for a continuous map
{lean}`f`. -/
theorem singularHomologyReductionModTwo_naturality {Y : TopCat.{0}} (f : X ⟶ Y)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).obj X) :
    Y.singularHomologyReductionModTwo n
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)).map f x) =
      ((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).map f (X.singularHomologyReductionModTwo n x) := by
  -- each step of the reduction is natural in the space
  simp only [singularHomologyReductionModTwo_apply, ModuleCat.restrictScalars.map_apply]
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply,
    singularHomologyModTwoIso_hom_naturality_apply]
  -- the unit coefficient module `𝟙_ (ModuleCat 𝔽₂)` is `𝔽₂`
  exact NatTrans.naturality_apply _ f _

/-- Multiplication by two on $`H_m(X; \operatorname{ULift} \mathbb{Z})` is multiplication by two on
$`H_m(X; \mathbb{Z})`, transported along the coefficient isomorphism {name}`TauCeti.uliftIntIso`, as
in {name}`TauCeti.uliftIntHomologyIso`. -/
private theorem lsmul_two_eq_conj_uliftIntHomologyIso (m : ℕ) :
    LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) ((2 : ℕ) : ℤ) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) m).mapIso TauCeti.uliftIntIso).app
        X).symm.toLinearEquiv.conj (LinearMap.lsmul ℤ _ 2) := by
  ext y
  simp [LinearEquiv.conj_apply, ← ModuleCat.comp_apply]

/-- The reduction modulo two is the reduction with values in integral $`\mathbb{Z}/2` homology
between two isomorphisms, which identify the coefficients $`\mathbb{Z}` and $`\mathbb{F}_2` with
their lifts and read integral $`\mathbb{Z}/2` homology in homology over $`\mathbb{F}_2`. -/
private theorem singularHomologyReductionModTwo_eq_comp :
    ⇑(X.singularHomologyReductionModTwo n) =
      ⇑(X.singularHomologyModTwoIso n ≪≫ (ModuleCat.restrictScalars (algebraMap ℤ (ZMod 2))).mapIso
          (((singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).mapIso
            (ULift.moduleEquiv (R := ZMod 2) (M := ZMod 2)).toModuleIso).app X)).toLinearEquiv ∘
        X.singularHomologyReductionMod 2 n ∘
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso TauCeti.uliftIntIso).app
            X).symm.toLinearEquiv := by
  funext x
  simp [singularHomologyReductionModTwo_apply]

/-- *The kernel of the reduction modulo two*: an integral class reduces to zero in homology over
$`\mathbb{F}_2` exactly when it is twice a class. -/
theorem ker_singularHomologyReductionModTwo :
    (X.singularHomologyReductionModTwo n).ker =
      (LinearMap.range (LinearMap.lsmul ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X) 2)).toAddSubgroup := by
  ext x
  have hx : X.singularHomologyReductionModTwo n x = 0 ↔ X.singularHomologyReductionMod 2 n
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso TauCeti.uliftIntIso).app
        X).symm.toLinearEquiv x) = 0 := by
    rw [singularHomologyReductionModTwo_eq_comp, Function.comp_apply, Function.comp_apply]
    exact EmbeddingLike.map_eq_zero_iff
  rw [AddMonoidHom.mem_ker, hx, ← LinearMap.mem_ker, ker_singularHomologyReductionMod,
    lsmul_two_eq_conj_uliftIntHomologyIso]
  simp [LinearEquiv.conj_apply, -Iso.toLinearMap_toLinearEquiv, LinearMap.range_comp,
    Submodule.mem_map_equiv, ← ConcreteCategory.comp_apply]

variable (X n) in
/-- *The reduction modulo two is onto in degree $`n + 1`* exactly when multiplication by two is
injective on $`H_n(X; \mathbb{Z})`, by the coefficient long exact sequence of
$`0 \to \mathbb{Z} \to \mathbb{Z} \to \mathbb{Z}/2 \to 0`. -/
theorem surjective_singularHomologyReductionModTwo_succ_iff :
    Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) ↔
      Function.Injective fun y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
        (ModuleCat.of ℤ ℤ)).obj X ↦ (2 : ℤ) • y := by
  have hρ : Function.Surjective (X.singularHomologyReductionModTwo (n + 1)) ↔
      Function.Surjective (X.singularHomologyReductionMod 2 (n + 1)) := by
    rw [singularHomologyReductionModTwo_eq_comp]
    exact EquivLike.comp_surjective _ _ |>.trans (EquivLike.surjective_comp _ _)
  rw [hρ, X.surjective_singularHomologyReductionMod_succ_iff,
    lsmul_two_eq_conj_uliftIntHomologyIso]
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    EquivLike.injective_comp, EquivLike.comp_injective]
  -- the action of the integer module agrees with that of the abelian group
  exact Iff.of_eq (congrArg Function.Injective (funext (int_smul_eq_zsmul _ 2)))

end ReductionModTwo

end TopCat
