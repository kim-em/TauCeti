/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear
import scripts.DocRoles

set_option doc.verso true

/-!
# $`R`-linear comparison of $`\operatorname{Tor}` over a ring with $`\operatorname{Tor}` over a
linear category

Let $`A` be an algebra over a commutative ring $`R` and $`C` an essentially small $`R`-linear
preadditive category. Suppose that a functor $`F` from right $`A`-modules to right $`C`-modules and
a functor $`V` from left $`A`-modules to left $`C`-modules, the latter preserving homology and
projective objects (for instance an equivalence), carry the balanced tensor product over $`A` to the
$`R`-linear coend tensor product over $`C`, as $`R`-modules and naturally in both modules. Deriving
this comparison in the left module identifies $`\operatorname{Tor}_n^A(M, N)` with the $`R`-linear
$`\operatorname{Tor}` {name (full := TauCeti.ModCat.linearTor)}`ModCat.linearTor` of $`F(M)` and
$`V(N)` in degree $`n`, as $`R`-modules and naturally in both modules
({forward}`TauCeti.balancedTorLinearIsoOfFunctorLinearIso`).

This is the $`R`-linear counterpart of {name}`TauCeti.balancedTorForgetIsoOfFunctorForgetIso`, which
compares the underlying abelian groups with {name (full := TauCeti.ModCat.tor)}`ModCat.tor`.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Theorem 2.7.2, p. 58, where
  $`\operatorname{Tor}_n^R(A, B)` for a right $`R`-module $`A` and a left $`R`-module $`B` is
  $`L_n(A \otimes_R -)(B)`.
* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §11, pp. 50–52, for modules and
  tensor products over a linear category over a commutative ring.
-/

public section

noncomputable section

open CategoryTheory

universe v u t

namespace TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {C : Type*} [Category* C] [Preadditive C] [Linear R C] [EssentiallySmall.{v} C]
  {F : ModuleCat.{v} Aᵐᵒᵖ ⥤ ModCat.{v} Cᵒᵖ} {V : ModuleCat.{v} A ⥤ ModCat.{v} C} [V.Additive]
  [V.PreservesHomology] [V.PreservesProjectiveObjects]

/-- The left derived functor of the comparison of tensor products at a right module {lean}`M`,
followed by {name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for
{lean}`V`. -/
private def balancedTorLinearIsoApp
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (BalancedTor R A n).obj M ≅ V ⋙ ((ModCat.linearTensor R).obj (F.obj M)).leftDerived n :=
  NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n ≪≫
    (Functor.leftDerivedPrecompIso _ (Iso.refl _) n).symm

private theorem balancedTorLinearIsoApp_naturality
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    {M M' : ModuleCat.{v} Aᵐᵒᵖ} (f : M ⟶ M') :
    (BalancedTor R A n).map f ≫ (balancedTorLinearIsoApp e n M').hom =
      (balancedTorLinearIsoApp e n M).hom ≫
        Functor.whiskerLeft V (NatTrans.leftDerived ((ModCat.linearTensor R).map (F.map f)) n) := by
  -- The slices of the composite are those of `linearTensor R` precomposed with `V`, but instance
  -- search does not unfold `Functor.comp`.
  have (X : ModuleCat.{v} Aᵐᵒᵖ) :
      ((F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V).obj X).Additive :=
    inferInstanceAs (V ⋙ (ModCat.linearTensor R).obj (F.obj X)).Additive
  let τ := (ModCat.linearTensor R).map (F.map f)
  -- The naturality square of `e` at `f`, derived in degree `n`.
  have hder : NatTrans.leftDerived ((BalancedTensorProduct.functor R A).map f) n ≫
      (NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M')) (e.app M') n).hom =
        (NatIso.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n).hom ≫
          NatTrans.leftDerived (Functor.whiskerLeft V τ) n := by
    rw [NatIso.leftDerived_hom, NatIso.leftDerived_hom, ← NatTrans.leftDerived_comp,
      ← NatTrans.leftDerived_comp]
    exact congrArg (NatTrans.leftDerived · n) (e.hom.naturality f)
  have hpre := Functor.leftDerivedPrecompIso_naturality (V := V) (Iso.refl _) (Iso.refl _) τ
    (Functor.whiskerLeft V τ) (by simp) n
  let P (X : ModuleCat.{v} Aᵐᵒᵖ) := Functor.leftDerivedPrecompIso V
    (Iso.refl (V ⋙ (ModCat.linearTensor R).obj (F.obj X))) n
  have key : NatTrans.leftDerived (Functor.whiskerLeft V τ) n ≫ (P M').inv =
      (P M).inv ≫ Functor.whiskerLeft V (NatTrans.leftDerived τ n) := by
    rw [Iso.comp_inv_eq, Category.assoc, hpre, Iso.inv_hom_id_assoc]
  -- `(BalancedTor R A n).map f` is `NatTrans.leftDerived ((functor R A).map f) n` only up to
  -- unfolding `BalancedTor.obj`, so the composite is assembled from `hder` and `key` by
  -- associativity rather than by rewriting with `balancedTor_map`.
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (P M').inv) hder).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) key).trans (Category.assoc _ _ _).symm)))

variable (R A) in
/-- *{lean}`R`-linear $`\operatorname{Tor}` along a comparison of tensor products.* Let {lean}`C` be
an essentially small {lean}`R`-linear preadditive category, {lean}`F` a functor from right
{lean}`A`-modules to right {lean}`C`-modules, and {lean}`V` a functor from left {lean}`A`-modules to
left {lean}`C`-modules preserving homology and projective objects (for instance an equivalence). An
identification {lean}`e` of the {lean}`R`-modules $`M \otimes_A N` with the {lean}`R`-linear coend
tensor products $`F(M) \otimes_C V(N)`, natural in both modules, induces one of the
{lean}`R`-modules $`\operatorname{Tor}_n^A(M, N)` with the value of
{name (full := TauCeti.ModCat.linearTor)}`ModCat.linearTor` at {lean}`R`, {lean}`n`, $`F(M)` and
$`V(N)`, naturally in both modules.
-/
def balancedTorLinearIsoOfFunctorLinearIso
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ) :
    BalancedTor R A n ≅ F ⋙ ModCat.linearTor R n ⋙ (Functor.whiskeringLeft _ _ _).obj V :=
  NatIso.ofComponents (fun M ↦ balancedTorLinearIsoApp e n M ≪≫
      Functor.isoWhiskerLeft V (eqToIso (ModCat.linearTor_obj R n (F.obj M)).symm))
    fun {M M'} f ↦ by
      simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom, eqToIso.hom, Functor.comp_map,
        Functor.whiskeringLeft_obj_map, ModCat.linearTor_map, ← Category.assoc,
        balancedTorLinearIsoApp_naturality]
      simp only [Category.assoc, ← Functor.whiskerLeft_comp]
      congr 2
      simp

/-- The component of {name}`balancedTorLinearIsoOfFunctorLinearIso` at a right module {lean}`M` is
the left derived functor of the comparison of tensor products at {lean}`M`, followed by
{name (full := CategoryTheory.Functor.leftDerivedPrecompIso)}`leftDerivedPrecompIso` for {lean}`V`.
-/
theorem balancedTorLinearIsoOfFunctorLinearIso_hom_app
    (e : BalancedTensorProduct.functor.{v} R A ≅
      F ⋙ ModCat.linearTensor R ⋙ (Functor.whiskeringLeft _ _ _).obj V) (n : ℕ)
    (M : ModuleCat.{v} Aᵐᵒᵖ) :
    (balancedTorLinearIsoOfFunctorLinearIso R A e n).hom.app M =
      NatTrans.leftDerived (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.hom.app M) n ≫
        (Functor.leftDerivedPrecompIso V
          (Iso.refl (V ⋙ (ModCat.linearTensor R).obj (F.obj M))) n).inv ≫
        Functor.whiskerLeft V (eqToHom (ModCat.linearTor_obj R n (F.obj M)).symm) :=
  (Category.assoc _ _ _).trans (congrArg (· ≫ _)
    (NatIso.leftDerived_hom (G := V ⋙ (ModCat.linearTensor R).obj (F.obj M)) (e.app M) n))

end TauCeti
