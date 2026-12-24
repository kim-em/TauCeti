/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Swap
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Balance
import scripts.DocRoles

set_option doc.verso true

/-!
# Swapping the arguments of Tor

For an essentially small preadditive category $`C`, a right module $`G` and a left module $`F`,
$`\operatorname{Tor}^{(c)}_n(G, F) \cong \operatorname{Tor}^{(cop)}_n(F, G)` naturally in both
modules ({forward}`TauCeti.ModCat.torSwapIso`), where the left $`C`-module $`F` is viewed as a right
$`C^{\mathrm{op}}`-module through {name}`TauCeti.ModCat.opOpEquiv`.

The balance isomorphism {name}`TauCeti.ModCat.torIsoTorRightFlip` computes
$`\operatorname{Tor}^{(c)}_n(G, F)` by deriving $`- \otimes_C F` in $`G`, and the swap
{name}`TauCeti.ModCat.tensorSwapIso` identifies $`- \otimes_C F` with
$`F \otimes_{C^{\mathrm{op}}} -`, whose left derived functors are
$`\operatorname{Tor}^{(cop)}_n(F, -)`. Consequently $`\operatorname{Tor}^{(c)}_i(G, -)` vanishes
identically exactly when $`\operatorname{Tor}^{(cop)}_i(-, G)` does
({forward}`TauCeti.ModCat.forall_isZero_tor_op_iff`).

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge University Press, 1994,
  Theorem 2.7.2, pp. 58–59, for the balance of Tor.
* U. Oberst and H. Röhrl, _Flat and coherent functors_, J. Algebra 14 (1970), 91–105,
  §1, pp. 93–94, for the swap of the tensor product over a category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

/-- The tensor product derived in the right module agrees with Tor over the opposite category,
naturally in the left module: left derivation
({name}`CategoryTheory.AdditiveFunctor.leftDerivedFunctor`) applied to the tensor swap. -/
def torRightIsoTorOp (n : ℕ) :
    torRight (C := C) n ≅ (opOpEquiv.{w} C).functor ⋙ tor (C := Cᵒᵖ) n :=
  -- Left derivation is functorial on additive functors, so we lift both sides of the tensor
  -- swap into `ModCat Cᵒᵖ ⥤+ AddCommGrpCat`.
  (NatIso.ofComponents (fun F ↦ eqToIso (by simp))
      (G := (additiveFunctor _ _).lift (tensor (C := C)).flip
        (fun _ ↦ (additiveFunctor_iff _).2 inferInstance) ⋙ AdditiveFunctor.leftDerivedFunctor n)
      fun f ↦ by
        simp [torRight_map]
        -- The remaining `eqToHom`s are between definitionally equal objects.
        rfl) ≪≫
    Functor.isoWhiskerRight
      (((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
        (X := (additiveFunctor _ _).lift (tensor (C := C)).flip
          fun _ ↦ (additiveFunctor_iff _).2 inferInstance)
        (Y := (additiveFunctor _ _).lift ((opOpEquiv.{w} C).functor ⋙ tensor) fun F ↦
          (additiveFunctor_iff _).2 <|
            inferInstanceAs (tensor.obj ((opOpEquiv C).functor.obj F)).Additive)
        ((flipFunctor _ _ _).mapIso tensorSwapIso))
      (AdditiveFunctor.leftDerivedFunctor n)

/-- The component of {name}`TauCeti.ModCat.torRightIsoTorOp` at a left module {lean}`F` is the left
derivation of the tensor swap at {lean}`F`. -/
@[simp]
theorem torRightIsoTorOp_app (n : ℕ) (F : ModCat.{w} C) :
    (torRightIsoTorOp n).app F = eqToIso (torRight_obj n F) ≪≫
      NatIso.leftDerived (F := tensor.flip.obj F) (G := tensor.obj ((opOpEquiv C).functor.obj F))
        (((flipFunctor _ _ _).mapIso tensorSwapIso).app F) n := by
  ext1
  rw [Iso.trans_hom, NatIso.leftDerived_hom]
  -- Both sides now unfold to the same composite in the definition of `torRightIsoTorOp`.
  rfl

/-- Swapping the two modules identifies Tor over {lean}`C` with Tor over $`C^{\mathrm{op}}`:
$`\operatorname{Tor}^{(c)}_n(G, F) \cong \operatorname{Tor}^{(cop)}_n(F, G)`, naturally in the right
module $`G` and the left module $`F`. -/
def torSwapIso (n : ℕ) :
    tor (C := C) n ≅ ((opOpEquiv.{w} C).functor ⋙ tor (C := Cᵒᵖ) n).flip :=
  torIsoTorRightFlip n ≪≫ (flipFunctor _ _ _).mapIso (torRightIsoTorOp n)

/-- The Tor swap is the balance isomorphism followed by the comparison of the tensor product
derived in the right module with Tor over $`C^{\mathrm{op}}`. -/
@[simp]
theorem torSwapIso_app_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((torSwapIso n).app G).app F =
      ((torIsoTorRightFlip n).app G).app F ≪≫ ((torRightIsoTorOp n).app F).app G := by
  ext1
  rfl

/-- $`\operatorname{Tor}^{(cop)}_i(-, G)` vanishes on every right $`C^{\mathrm{op}}`-module exactly
when $`\operatorname{Tor}^{(c)}_i(G, -)` vanishes on every left {lean}`C`-module. -/
theorem forall_isZero_tor_op_iff (i : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (∀ F : ModCat.{w} Cᵒᵖᵒᵖ, IsZero (((tor i).obj F).obj G)) ↔
      ∀ F : ModCat.{w} C, IsZero (((tor i).obj G).obj F) := by
  refine ⟨fun h F ↦ (h _).of_iso (((torSwapIso i).app G).app F), fun h F ↦ ?_⟩
  -- Every right `Cᵒᵖ`-module comes from a left `C`-module.
  exact (h _).of_iso ((((torSwapIso i).app G).app ((opOpEquiv C).inverse.obj F)) ≪≫
    ((tor i).mapIso ((opOpEquiv C).counitIso.app F)).app G).symm

end TauCeti.ModCat
