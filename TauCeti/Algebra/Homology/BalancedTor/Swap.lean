/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Swap
import scripts.DocRoles

set_option doc.verso true

/-!
# Swapping the arguments of Tor over a ring

For an algebra $`A` over a commutative ring $`R`, a right $`A`-module $`M` and a left $`A`-module
$`N`, this file constructs an $`R`-linear isomorphism
$`\operatorname{Tor}_n^A(M, N) \cong \operatorname{Tor}_n^{A^{mop}}(N, M)`, natural in both modules
({forward}`TauCeti.balancedTorSwapIso`). Here $`N` is a right $`A^{mop}`-module through the ring
isomorphism {name}`RingEquiv.opOp` from $`A` to $`A^{mop\,mop}`, and
$`M` is a left $`A^{mop}`-module. Since
{forward_lean (ns := TauCeti)}`BalancedTor` is derived in its left module, the swap shows that
$`\operatorname{Tor}_n^A(M, N)` is also computed by a projective resolution of the right module
$`M`. In particular, positive-degree $`\operatorname{Tor}` vanishes when the right module is
projective ({forward}`TauCeti.isZero_balancedTor_succ_of_projective_right`).

The swap is deduced from the swap for modules over a preadditive category,
{name}`TauCeti.ModCat.torSwapIso`, applied to the one-object category
$`\operatorname{SingleObj}(A^{mop})`. On the side of $`A`, forgetting the $`R`-module structure on
$`\operatorname{Tor}` recovers $`\operatorname{Tor}` over $`\operatorname{SingleObj}(A^{mop})`
({name}`TauCeti.balancedTorForgetIso`). On the side of $`A^{mop}`, it recovers $`\operatorname{Tor}`
over the opposite category $`\operatorname{SingleObj}(A^{mop})^{op}`
({name}`TauCeti.balancedTorOpForgetIso`), because reversing the factors of $`N \otimes_{A^{mop}} M`
gives $`M \otimes_A N`, the coend tensor product over $`\operatorname{SingleObj}(A^{mop})`, and
swapping the factors of a coend tensor product passes to the opposite category
({name}`TauCeti.ModCat.tensorObjSwapIso`). On underlying abelian groups the swap is the composite of
these comparisons with {name}`TauCeti.ModCat.torSwapIso`
({forward}`TauCeti.forget₂_map_balancedTorSwapIso_hom_app_app`).

The resulting isomorphism of abelian groups is $`R`-linear: multiplication by $`r` on
$`\operatorname{Tor}_n^A(M, N)` is induced by multiplication by $`r` on $`N`, and multiplication by
$`r` on $`\operatorname{Tor}_n^{A^{mop}}(N, M)` is induced by multiplication by $`r` on the same
module $`N` (the $`R`-linearity of {forward_lean (ns := TauCeti)}`BalancedTor` in each variable), so
naturality in $`N` matches the two actions.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Theorem 2.7.2, p. 58, for the balance of Tor.
* B. Mitchell, _Rings with several objects_, Adv. Math. 8 (1972), §6, for the tensor product over
  a ring as the tensor product of functors on the one-object category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace TauCeti

section Forget

variable (R : Type t) [CommRing R] (A : Type u) [Ring A] [Algebra R A] [Small.{v} A]

/-- The swap of $`\operatorname{Tor}` on underlying abelian groups. -/
private def balancedTorSwapForgetIso (n : ℕ) :
    BalancedTor R A n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
          BalancedTor R Aᵐᵒᵖ n).flip ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
  balancedTorForgetIso R A n ≪≫
    Functor.isoWhiskerLeft (moduleCatMulOppositeEquivModCatOp.{v} A).functor
      (Functor.isoWhiskerRight (ModCat.torSwapIso n)
        ((Functor.whiskeringLeft _ _ _).obj (moduleCatEquivModCat.{v} A).functor)) ≪≫
    -- Regard the swapped bifunctor as a functor of the left `A`-module.
    (Iso.refl _ : _ ≅ ((moduleCatEquivModCat.{v} A).functor ⋙
      (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor ⋙
        ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
          (Functor.whiskeringLeft _ _ _).obj
            (moduleCatMulOppositeEquivModCatOp.{v} A).functor).flip) ≪≫
    (flipFunctor _ _ _).mapIso ((Functor.leftUnitor _).symm ≪≫
      Functor.isoWhiskerRight
        (ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A) :
          ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ ≌ ModuleCat.{v} A).counitIso.symm
        ((moduleCatEquivModCat.{v} A).functor ⋙
          (ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor ⋙ ModCat.tor (C := (SingleObj Aᵐᵒᵖ)ᵒᵖ) n ⋙
            (Functor.whiskeringLeft _ _ _).obj (moduleCatMulOppositeEquivModCatOp.{v} A).functor) ≪≫
      Functor.associator _ _ _) ≪≫
    (flipFunctor _ _ _).mapIso (Functor.isoWhiskerLeft
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom)
      (balancedTorOpForgetIso R A n).symm)

section Linear

open scoped ModuleCat.Algebra

/-- The component of the additive swap at {lean}`M` and {lean}`N`, as an equivalence of the
underlying groups. -/
private def balancedTorSwapAddEquiv (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((BalancedTor R A n).obj M).obj N ≃+
      ((BalancedTor R Aᵐᵒᵖ n).obj
        ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).obj N)).obj M :=
  (((balancedTorSwapForgetIso R A n).app M).app N).addCommGroupIsoToAddEquiv

/-- The additive swap is {lean}`R`-linear. Multiplication by {lean}`r` on both sides is induced by
multiplication by {lean}`r` on the left {lean}`A`-module, so this is naturality in that module. -/
private theorem balancedTorSwapAddEquiv_smul (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) (r : R) (x : ((BalancedTor R A n).obj M).obj N) :
    balancedTorSwapAddEquiv R A n M N (r • x) = r • balancedTorSwapAddEquiv R A n M N x := by
  have h₁ : ((BalancedTor R A n).obj M).map (r • 𝟙 N) = r • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id]
  -- Restriction of scalars along `(RingEquiv.opOp A).symm` is restriction along the `R`-algebra
  -- map `(AlgEquiv.opOp R A).symm`, which is `R`-linear.
  have : (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).Linear R :=
    inferInstanceAs
      ((ModuleCat.restrictScalars.{v} (AlgEquiv.opOp R A).symm.toAlgHom.toRingHom).Linear R)
  have h₂ : ((BalancedTor R Aᵐᵒᵖ n).map
      ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).map (r • 𝟙 N))).app M =
        r • 𝟙 _ := by
    rw [Functor.map_smul, CategoryTheory.Functor.map_id, Functor.map_smul,
      CategoryTheory.Functor.map_id, NatTrans.app_smul, NatTrans.id_app]
  have h := ((balancedTorSwapForgetIso R A n).hom.app M).naturality (r • 𝟙 N)
  dsimp only [Functor.comp_obj, Functor.flip_obj_obj, Functor.whiskeringRight_obj_obj,
    Functor.comp_map, Functor.flip_obj_map, Functor.whiskeringRight_obj_map,
    Functor.whiskerRight_app] at h
  rw [h₁, h₂] at h
  exact ConcreteCategory.congr_hom h x

/-- The {lean}`R`-linear swap at {lean}`M` and {lean}`N`. -/
private def balancedTorSwapLinearIso (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) :
    ((BalancedTor R A n).obj M).obj N ≅
      ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
        BalancedTor R Aᵐᵒᵖ n).flip.obj M).obj N :=
  ((balancedTorSwapAddEquiv R A n M N).toLinearEquiv
    (balancedTorSwapAddEquiv_smul R A n M N)).toModuleIso

/-- On elements, the {lean}`R`-linear swap is the additive swap. -/
private theorem balancedTorSwapLinearIso_hom_apply (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) (x : ((BalancedTor R A n).obj M).obj N) :
    (balancedTorSwapLinearIso R A n M N).hom.hom x =
      ((balancedTorSwapForgetIso R A n).hom.app M).app N x :=
  (rfl)

/-- *Balance of $`\operatorname{Tor}` over a ring.* For a right {lean}`A`-module $`M` and a left
{lean}`A`-module $`N`, $`\operatorname{Tor}_n^A(M, N) \cong \operatorname{Tor}_n^{A^{mop}}(N, M)` as
{lean}`R`-modules, naturally in both modules. Here $`N` is a right $`A^{mop}`-module through
{lean}`RingEquiv.opOp A`, and $`M` is a left $`A^{mop}`-module. -/
def balancedTorSwapIso (n : ℕ) :
    BalancedTor.{v} R A n ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
        BalancedTor.{v} R Aᵐᵒᵖ n).flip :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (balancedTorSwapLinearIso R A n M)
      fun g ↦ by
        ext x
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, balancedTorSwapLinearIso_hom_apply]
        exact ConcreteCategory.congr_hom
          (((balancedTorSwapForgetIso R A n).hom.app M).naturality g) x)
    fun f ↦ by
      ext N x
      simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply,
        NatIso.ofComponents_hom_app, balancedTorSwapLinearIso_hom_apply]
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app ((balancedTorSwapForgetIso R A n).hom.naturality f) N) x

/-- *Balance of $`\operatorname{Tor}` over a ring*, as an existence statement:
$`\operatorname{Tor}_n^A(M, N) \cong \operatorname{Tor}_n^{A^{mop}}(N, M)` as {lean}`R`-modules,
naturally in the right {lean}`A`-module $`M` and the left {lean}`A`-module $`N`. See
{name}`balancedTorSwapIso` for the isomorphism. -/
theorem nonempty_balancedTorSwapIso (n : ℕ) :
    Nonempty (BalancedTor.{v} R A n ≅
      (ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom ⋙
        BalancedTor.{v} R Aᵐᵒᵖ n).flip) :=
  ⟨balancedTorSwapIso R A n⟩

/-- On underlying abelian groups, {name}`balancedTorSwapIso` is the comparison with
$`\operatorname{Tor}` over {lean}`SingleObj Aᵐᵒᵖ`, followed by the preadditive swap
{name}`ModCat.torSwapIso`, the identification of {lean}`N` with the restriction of scalars of its
right $`A^{mop}`-module, and the comparison with $`\operatorname{Tor}` over $`A^{mop}`. -/
theorem forget₂_map_balancedTorSwapIso_hom_app_app (n : ℕ) (M : ModuleCat.{v} Aᵐᵒᵖ)
    (N : ModuleCat.{v} A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map
        (((balancedTorSwapIso R A n).hom.app M).app N) =
      ((balancedTorForgetIso R A n).hom.app M).app N ≫
        ((ModCat.torSwapIso n).hom.app
            ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M)).app
          ((moduleCatEquivModCat.{v} A).functor.obj N) ≫
        ((ModCat.tor n).map ((ModCat.opOpEquiv.{v} (SingleObj Aᵐᵒᵖ)).functor.map
          ((moduleCatEquivModCat.{v} A).functor.map
            ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (RingEquiv.opOp A) :
              ModuleCat.{v} Aᵐᵒᵖᵐᵒᵖ ≌ ModuleCat.{v} A).counitIso.inv.app N)))).app
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) ≫
        ((balancedTorOpForgetIso R A n).inv.app
          ((ModuleCat.restrictScalars.{v} (RingEquiv.opOp A).symm.toRingHom).obj N)).app M :=
  (rfl)

/-- Positive-degree $`\operatorname{Tor}` vanishes when the right module is projective. -/
theorem isZero_balancedTor_succ_of_projective_right (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A)
    [Projective M] (n : ℕ) : IsZero (((BalancedTor R A (n + 1)).obj M).obj N) :=
  (isZero_balancedTor_succ_of_projective R Aᵐᵒᵖ _ M n).of_iso
    (((balancedTorSwapIso R A (n + 1)).app M).app N)

end Linear

end Forget

end TauCeti
