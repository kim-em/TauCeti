/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Abelian.LeftDerived
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Restriction
import TauCeti.LinearAlgebra.TensorProduct.Balanced.Unit
import scripts.DocRoles

set_option doc.verso true

/-!
# Tor over a ring

For an algebra $`A` over a commutative ring $`R`, {forward}`TauCeti.BalancedTor` applied to $`R`,
$`A` and $`n` sends a right $`A`-module $`M` and a left $`A`-module $`N` to
$`\operatorname{Tor}_n^A(M, N)`, the degree-$`n` left derived functor of the balanced tensor product
$`M \otimes_A -` ({name}`TauCeti.BalancedTensorProduct.functor`) at $`N`, as an $`R`-module. Since
$`M \otimes_A -` is right exact, degree-zero {forward (full := TauCeti.BalancedTor)}`BalancedTor` is
the balanced tensor product ({forward}`TauCeti.fromBalancedTorZero` is an isomorphism), so
$`\operatorname{Tor}_0^A(A, N)` vanishes only for $`N = 0`
({forward}`TauCeti.isZero_balancedTor_zero_obj_iff`), and positive-degree
{forward (full := TauCeti.BalancedTor)}`BalancedTor` vanishes when the left module is projective
({forward}`TauCeti.isZero_balancedTor_succ_of_projective`).

Under the equivalences {forward_lean (ns := TauCeti)}`moduleCatMulOppositeEquivModCatOp` and
{forward_lean (ns := TauCeti)}`moduleCatEquivModCat` between modules over $`A` and modules over the
one-object category {forward_lean (ns := TauCeti)}`CategoryTheory.SingleObj Aᵐᵒᵖ`, forgetting the
$`R`-module structure on {forward (full := TauCeti.BalancedTor)}`BalancedTor` recovers the
preadditive {name (full := TauCeti.ModCat.tor)}`ModCat.tor`, naturally in both modules
({forward}`TauCeti.balancedTorForgetIso`). Likewise, forgetting the $`R`-module structure on
{forward (full := TauCeti.BalancedTor)}`BalancedTor` for $`A^{\mathrm{op}}` recovers
{name (full := TauCeti.ModCat.tor)}`ModCat.tor` over the opposite
category {forward_lean (ns := TauCeti)}`(CategoryTheory.SingleObj Aᵐᵒᵖ)ᵒᵖ`
({forward}`TauCeti.balancedTorOpForgetIso`). This rests on the corresponding comparison of tensor
products ({name}`TauCeti.BalancedTensorProduct.functorForgetIso` and
{name}`TauCeti.BalancedTensorProduct.functorOpForgetIso`), the commutation of left derived functors
with the exact forgetful functor ({name}`CategoryTheory.Functor.leftDerivedCompIso`), and their
commutation with precomposition by an equivalence
({name}`CategoryTheory.Functor.leftDerivedPrecompIso`). In particular
{forward (full := TauCeti.BalancedTor)}`BalancedTor` vanishes exactly when the corresponding
{name (full := TauCeti.ModCat.tor)}`ModCat.tor` does
({forward}`TauCeti.isZero_balancedTor_obj_obj_iff`), whatever $`R` is, and likewise over the small
model in $`v` of {forward_lean (ns := TauCeti)}`CategoryTheory.SingleObj Aᵐᵒᵖ`
({forward}`TauCeti.isZero_balancedTor_obj_obj_iff_smallModel`).

The same argument applies to any preadditive category $`C` whose coend tensor product is identified
with the balanced tensor product along functors from $`A`-modules to $`C`-modules, the one on left
modules preserving homology and projective objects
({forward}`TauCeti.balancedTorForgetIsoOfFunctorForgetIso`); this also covers the category algebra
of a category with finitely many objects.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Theorem 2.7.2, p. 58, where
  $`\operatorname{Tor}_n^R(A, B)` for a right $`R`-module $`A` and a left $`R`-module $`B` is
  $`L_n(A \otimes_R -)(B)`.
* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §6, for the tensor product over
  a ring as the tensor product of functors on the one-object category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace TauCeti

variable (R : Type t) [CommRing R] (A : Type u) [Ring A] [Algebra R A] [Small.{v} A]

/-- The $`\operatorname{Tor}` bifunctor $`\operatorname{Tor}_n^A(M, N)` over {lean}`A`, valued in
{lean}`R`-modules and obtained by deriving the balanced tensor product in the left module. Its
slices reduce to the corresponding left derived functors, so their morphisms can be used directly
with the projective resolution API. -/
@[expose]
def BalancedTor (n : ℕ) : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModuleCat.{v} A ⥤ ModuleCat.{v} R :=
  (BalancedTensorProduct.functor.{v} R A).leftDerivedLeft n

@[simp]
theorem balancedTor_obj (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTor R A n).obj M = ((BalancedTensorProduct.functor R A).obj M).leftDerived n :=
  (BalancedTensorProduct.functor.{v} R A).leftDerivedLeft_obj n M

@[simp]
theorem balancedTor_map (n : ℕ) {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M') :
    (BalancedTor R A n).map f =
      NatTrans.leftDerived ((BalancedTensorProduct.functor R A).map f) n :=
  (BalancedTensorProduct.functor.{v} R A).leftDerivedLeft_map n f

/-- On a projective resolution {lean}`P` of the left module, the map induced by {lean}`f` on
{name}`BalancedTor` is the homology of the chain map $`f \otimes_A P`. -/
@[reassoc]
theorem balancedTor_map_app_comp_isoLeftDerivedObj_hom {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M')
    {N : ModuleCat.{v} A} (P : ProjectiveResolution N) (n : ℕ) :
    ((BalancedTor R A n).map f).app N ≫
        (P.isoLeftDerivedObj ((BalancedTensorProduct.functor R A).obj M') n).hom =
      (P.isoLeftDerivedObj ((BalancedTensorProduct.functor R A).obj M) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((BalancedTensorProduct.functor R A).map f) _).app
            P.complex) n :=
  -- `(BalancedTor R A n).map f` is `NatTrans.leftDerived ((functor R A).map f) n` by definition
  -- (`balancedTor_map`).
  P.leftDerived_app_comp_isoLeftDerivedObj_hom ((BalancedTensorProduct.functor R A).map f) n

/-- {name}`BalancedTor` is additive in the right module. -/
instance (n : ℕ) : (BalancedTor.{v} R A n).Additive :=
  inferInstanceAs ((BalancedTensorProduct.functor.{v} R A).leftDerivedLeft n).Additive

/-- For a fixed right module, {name}`BalancedTor` is additive in the left module. -/
instance (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) : ((BalancedTor R A n).obj M).Additive :=
  inferInstanceAs (((BalancedTensorProduct.functor.{v} R A).leftDerivedLeft n).obj M).Additive

section Linear

open scoped ModuleCat.Algebra

/-- {name}`BalancedTor` is {lean}`R`-linear in the right module, for the {lean}`R`-linear structure
{name}`ModuleCat.Algebra.instLinear` of {lean}`ModuleCat Aᵐᵒᵖ`, where {lean}`R` acts through
{lean}`algebraMap R Aᵐᵒᵖ`. In particular, the {lean}`R`-module structure of
$`\operatorname{Tor}_n^A(M, N)` is the one induced by multiplication by $`r` on $`M`. -/
instance (n : ℕ) : (BalancedTor.{v} R A n).Linear R :=
  inferInstanceAs (((BalancedTensorProduct.functor.{v} R A).leftDerivedLeft n).Linear R)

/-- For a fixed right module, {name}`BalancedTor` is {lean}`R`-linear in the left module, for the
{lean}`R`-linear structure {name}`ModuleCat.Algebra.instLinear` of {lean}`ModuleCat A`, where
{lean}`R` acts through {lean}`algebraMap R A`. In particular, the {lean}`R`-module structure of
$`\operatorname{Tor}_n^A(M, N)` is also the one induced by multiplication by $`r` on $`N`. -/
instance (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) : ((BalancedTor R A n).obj M).Linear R :=
  inferInstanceAs ((((BalancedTensorProduct.functor.{v} R A).leftDerivedLeft n).obj M).Linear R)

end Linear

/-- The canonical comparison from degree-zero {name}`BalancedTor` to the balanced tensor product. -/
def fromBalancedTorZero : BalancedTor.{v} R A 0 ⟶ BalancedTensorProduct.functor R A where
  app M := ((BalancedTensorProduct.functor R A).obj M).fromLeftDerivedZero
  naturality _ _ f :=
    NatTrans.leftDerived_zero_comp_fromLeftDerivedZero ((BalancedTensorProduct.functor R A).map f)

@[simp]
theorem fromBalancedTorZero_app (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (fromBalancedTorZero R A).app M =
      ((BalancedTensorProduct.functor R A).obj M).fromLeftDerivedZero :=
  (rfl)

/-- Since the balanced tensor product is right exact in the left module, degree-zero
{name}`BalancedTor` agrees with the balanced tensor product. -/
instance isIso_fromBalancedTorZero : IsIso (fromBalancedTorZero.{v} R A) := by
  have (M : ModuleCat.{v} Aᵐᵒᵖ) : IsIso ((fromBalancedTorZero R A).app M) := by
    rw [fromBalancedTorZero_app]
    exact ((BalancedTensorProduct.functor R A).obj M).leftDerivedZeroIsoSelf.isIso_hom
  exact NatIso.isIso_of_isIso_app _

/-- Positive-degree {name}`BalancedTor` vanishes when the left module is projective. -/
theorem isZero_balancedTor_succ_of_projective (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    [Projective N] (n : ℕ) : IsZero (((BalancedTor R A (n + 1)).obj M).obj N) :=
  (BalancedTensorProduct.functor.{v} R A).isZero_leftDerivedLeft_succ_of_projective M N n

/-- $`\operatorname{Tor}_0^A(M, N)` against a copy {lean}`M` of the regular right module vanishes
exactly when {lean}`N` does, since $`\operatorname{Tor}_0^A(A, N) \cong A \otimes_A N \cong N`. -/
theorem isZero_balancedTor_zero_obj_iff {M : ModuleCat.{v} Aᵐᵒᵖ} (e : M ≃ₗ[Aᵐᵒᵖ] A)
    (N : ModuleCat.{v} A) : IsZero (((BalancedTor R A 0).obj M).obj N) ↔ IsZero N := by
  let := BalancedTensorProduct.moduleRight R M
  let := BalancedTensorProduct.moduleLeft R N
  have := BalancedTensorProduct.isScalarTower_moduleRight R M
  have := BalancedTensorProduct.isScalarTower_moduleLeft R N
  let f : BalancedTensorProduct R A M N ≃ₗ[R] N :=
    (BalancedTensorProduct.congr (e.restrictScalars R) (LinearEquiv.refl R N)
      (fun a m ↦ e.map_smul (MulOpposite.op a) m) fun _ _ ↦ rfl).trans
      (BalancedTensorProduct.lid R A N)
  rw [(((asIso (fromBalancedTorZero R A)).app M).app N).isZero_iff,
    BalancedTensorProduct.functor_obj_obj, ModuleCat.isZero_iff_subsingleton,
    ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun _ ↦ f.symm.subsingleton, fun _ ↦ f.subsingleton⟩

section Comparison

variable {R A} {C : Type*} [Category* C] [Preadditive C] [EssentiallySmall.{v} C]
  {F : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModCat.{v} Cᵒᵖ} {V : ModuleCat.{v} A ⥤ ModCat.{v} C} [V.Additive]
  [V.PreservesHomology] [V.PreservesProjectiveObjects]

/-- The component at a right module {lean}`M` of a comparison {lean}`e` of tensor products, with its
target written as a composite so that its additivity is found by instance search. -/
private abbrev functorForgetIsoApp
    (e : BalancedTensorProduct.functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj V) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTensorProduct.functor R A).obj M ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      V ⋙ ModCat.tensor.obj (F.obj M) :=
  e.app M

/-- The component at a right module {lean}`M` of {forward}`balancedTorForgetIsoOfFunctorForgetIso`,
obtained from the comparison of tensor products through
{name (full := CategoryTheory.Functor.leftDerivedCompIso)}`leftDerivedCompIso` and
{name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso`. -/
private def balancedTorForgetIsoApp
    (e : BalancedTensorProduct.functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTor R A n).obj M ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      V ⋙ (ModCat.tensor.obj (F.obj M)).leftDerived n :=
  ((BalancedTensorProduct.functor R A).obj M).leftDerivedCompIso _ _
      (functorForgetIsoApp e M) n ≪≫
    (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).symm

private theorem balancedTorForgetIsoApp_naturality
    (e : BalancedTensorProduct.functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M') :
    Functor.whiskerRight ((BalancedTor R A n).map f) (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≫
        (balancedTorForgetIsoApp e n M').hom =
      (balancedTorForgetIsoApp e n M).hom ≫
        Functor.whiskerLeft V (NatTrans.leftDerived (ModCat.tensor.map (F.map f)) n) := by
  let τ := ModCat.tensor.map (F.map f)
  have hcomp := Functor.leftDerivedCompIso_naturality (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    (functorForgetIsoApp e M) (functorForgetIsoApp e M')
    ((BalancedTensorProduct.functor R A).map f) (Functor.whiskerLeft V τ) (e.hom.naturality f) n
  have hpre := Functor.leftDerivedPrecompIso_naturality (V := V) (Iso.refl _) (Iso.refl _) τ
    (Functor.whiskerLeft V τ) (by simp) n
  let P (X : ModuleCat.{v} Aᵐᵒᵖ) := Functor.leftDerivedPrecompIso V
    (Iso.refl (V ⋙ ModCat.tensor.obj (F.obj X))) n
  have key : NatTrans.leftDerived (Functor.whiskerLeft V τ) n ≫ (P M').inv =
      (P M).inv ≫ Functor.whiskerLeft V (NatTrans.leftDerived τ n) := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre, Iso.inv_hom_id_assoc]
  -- `(BalancedTor R A n).map f` is `NatTrans.leftDerived ((functor R A).map f) n` only up to
  -- unfolding `BalancedTor.obj`, so rewriting with `balancedTor_map` leaves an ill-typed goal;
  -- the composite is instead assembled from `hcomp` and `key` by associativity.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (P M').inv) hcomp).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

variable (R A) in
/-- *$`\operatorname{Tor}` along a comparison of tensor products.* Let {lean}`C` be an essentially
small preadditive category, {lean}`F` a functor from right {lean}`A`-modules to right
{lean}`C`-modules, and {lean}`V` a functor from left {lean}`A`-modules to left {lean}`C`-modules
preserving homology and projective objects (for instance an equivalence). An identification
{lean}`e` of the underlying abelian groups of $`M \otimes_A N` with the coend tensor products
$`F(M) \otimes_C V(N)`, natural in both modules, induces one of $`\operatorname{Tor}_n^A(M, N)` with
{name (full := TauCeti.ModCat.tor)}`ModCat.tor` in degree {lean}`n` of $`F(M)` and $`V(N)`,
naturally in both modules. -/
def balancedTorForgetIsoOfFunctorForgetIso
    (e : BalancedTensorProduct.functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ) :
    BalancedTor R A n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tor (C := C) n ⋙ (Functor.whiskeringLeft _ _ _).obj V :=
  NatIso.ofComponents (balancedTorForgetIsoApp e n) fun f ↦
    balancedTorForgetIsoApp_naturality e n f

/-- The component of {name}`balancedTorForgetIsoOfFunctorForgetIso` at a right module {lean}`M`
compares the left derived functors through
{name (full := CategoryTheory.Functor.leftDerivedCompIso)}`leftDerivedCompIso` for the forgetful
functor and {name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for
{lean}`V`. -/
@[simp]
theorem balancedTorForgetIsoOfFunctorForgetIso_hom_app
    (e : BalancedTensorProduct.functor.{v} R A ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      F ⋙ ModCat.tensor ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorForgetIsoOfFunctorForgetIso R A e n).hom.app M =
      (((BalancedTensorProduct.functor R A).obj M).leftDerivedCompIso _
          (V ⋙ ModCat.tensor.obj (F.obj M)) (e.app M) n).hom ≫
        (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).inv :=
  (rfl)

end Comparison

/-- Forgetting the {lean}`R`-module structure on {lean}`BalancedTor R A n` recovers the preadditive
{lean}`ModCat.tor (C := SingleObj Aᵐᵒᵖ) n` over the one-object category {lean}`SingleObj Aᵐᵒᵖ`,
naturally in both modules. -/
def balancedTorForgetIso (n : ℕ) :
    BalancedTor R A n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙
        ModCat.tor (C := SingleObj Aᵐᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor :=
  balancedTorForgetIsoOfFunctorForgetIso R A (BalancedTensorProduct.functorForgetIso R A) n

/-- The component of {name}`balancedTorForgetIso` at a right module {lean}`M` compares the left
derived functors through
{name (full := CategoryTheory.Functor.leftDerivedCompIso)}`leftDerivedCompIso` for the forgetful
functor and {name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for
the equivalence {name}`moduleCatEquivModCat`. -/
@[simp]
theorem balancedTorForgetIso_hom_app (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorForgetIso R A n).hom.app M =
      (((BalancedTensorProduct.functor R A).obj M).leftDerivedCompIso _
          ((moduleCatEquivModCat.{v} A).functor ⋙
            ModCat.tensor.obj ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M))
          ((BalancedTensorProduct.functorForgetIso R A).app M) n).hom ≫
        (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).inv :=
  (rfl)

/-- Forgetting the {lean}`R`-module structure on {lean}`BalancedTor R Aᵐᵒᵖ n` recovers the
preadditive $`\operatorname{Tor}` over {lean}`(SingleObj Aᵐᵒᵖ)ᵒᵖ`: a right $`A^{mop}`-module is a
left {lean}`A`-module through {lean}`RingEquiv.opOp A`, hence a left module over
{lean}`SingleObj Aᵐᵒᵖ`, that is, a right module over {lean}`(SingleObj Aᵐᵒᵖ)ᵒᵖ`. -/
def balancedTorOpForgetIso (n : ℕ) :
    BalancedTor R Aᵐᵒᵖ n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom ⋙
          (moduleCatEquivModCat.{v} A).functor ⋙
            (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor) ⋙
        ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor :=
  balancedTorForgetIsoOfFunctorForgetIso R Aᵐᵒᵖ (BalancedTensorProduct.functorOpForgetIso R A) n

/-- The component of {name}`balancedTorOpForgetIso` at a right $`A^{mop}`-module {lean}`P` compares
the left derived functors through
{name (full := CategoryTheory.Functor.leftDerivedCompIso)}`leftDerivedCompIso` for the forgetful
functor and {name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for
the equivalence {name}`moduleCatMulOppositeEquivModCatOp`. -/
@[simp]
theorem balancedTorOpForgetIso_hom_app (n : ℕ) (P : ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ) :
    (balancedTorOpForgetIso R A n).hom.app P =
      (((BalancedTensorProduct.functor R Aᵐᵒᵖ).obj P).leftDerivedCompIso _
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙
            ModCat.tensor.obj ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.obj
              ((moduleCatEquivModCat.{v} A).functor.obj
                ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).toRingHom).obj P))))
          ((BalancedTensorProduct.functorOpForgetIso R A).app P) n).hom ≫
        (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).inv :=
  (rfl)

/-- $`\operatorname{Tor}_n^A(M, N)` vanishes exactly when {name}`ModCat.tor` over
{lean}`SingleObj Aᵐᵒᵖ` vanishes at the modules corresponding to {lean}`M` and {lean}`N`; in
particular, its vanishing does not depend on {lean}`R`. -/
theorem isZero_balancedTor_obj_obj_iff (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    IsZero (((BalancedTor R A n).obj M).obj N) ↔
      IsZero (((ModCat.tor n).obj ((moduleCatMulOppositeEquivModCatOp A).functor.obj M)).obj
        ((moduleCatEquivModCat A).functor.obj N)) :=
  Iff.trans ⟨Functor.map_isZero (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}), fun h ↦
      @ModuleCat.isZero_of_subsingleton _ _ _ (AddCommGrpCat.subsingleton_of_isZero h)⟩
    (((balancedTorForgetIso R A n).app M).app N).isZero_iff

open scoped SmallModel in
/-- $`\operatorname{Tor}_n^A(M, N)` vanishes exactly when {name}`ModCat.tor` vanishes at the modules
corresponding to {lean}`M` and {lean}`N` over the small model in $`v` of {lean}`SingleObj Aᵐᵒᵖ`. -/
theorem isZero_balancedTor_obj_obj_iff_smallModel (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) :
    IsZero (((BalancedTor R A n).obj M).obj N) ↔
      IsZero (((ModCat.tor n).obj
        ((moduleCatMulOppositeEquivModCatSmallModelOp A).functor.obj M)).obj
          ((moduleCatEquivModCatSmallModel A).functor.obj N)) :=
  (isZero_balancedTor_obj_obj_iff R A n M N).trans
    ((equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).symm.isZero_tor_restrictModCat_iff n _ _).symm

/-- For $`R = \mathbb{Z}`, the comparison of {name}`BalancedTor` with {name}`ModCat.tor` over
{lean}`SingleObj Aᵐᵒᵖ`. -/
theorem nonempty_balancedTorIsoTorSingleObj (n : ℕ) :
    Nonempty (BalancedTor.{v} ℤ A n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}) ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙
        ModCat.tor (C := SingleObj Aᵐᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor) :=
  ⟨balancedTorForgetIso ℤ A n⟩

end TauCeti
