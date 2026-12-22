/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.BalancedTor.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.LongExact
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimension shifting for $`\operatorname{Tor}` over a ring

Let $`0 \to N_1 \to N_2 \to N_3 \to 0` be a short exact sequence of left modules over a ring $`A`
and $`M` a right $`A`-module. If $`\operatorname{Tor}_{n+1}^A(M, N_2)` vanishes and
$`\operatorname{Tor}_n^A(M, N_1 \to N_2)` is zero, then the connecting map of the long exact
sequence of $`\operatorname{Tor}` in the left module identifies the underlying abelian groups of
$`\operatorname{Tor}_{n+1}^A(M, N_3)` and $`\operatorname{Tor}_n^A(M, N_1)`
({forward}`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso`, whose underlying map is
described by {forward}`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). When $`N_2`
is projective, both hypotheses hold in every degree $`n \ge 1`, so $`\operatorname{Tor}` can be
computed one step at a time along a periodic resolution, as over the dual numbers
$`k[\varepsilon] = k[x] / (x^2)`.

The connecting map is the one of the corresponding long exact sequence for modules over a
preadditive category ({name}`CategoryTheory.ShortComplex.ShortExact.torConnectingObj`, an
isomorphism by {name}`CategoryTheory.ShortComplex.ShortExact.isIso_torConnectingObj`), transported
along the comparison {name}`TauCeti.balancedTorForgetIso` of {name}`TauCeti.BalancedTor` with
{name}`TauCeti.ModCat.tor` over
{forward_lean (ns := CategoryTheory.ShortComplex.ShortExact)}`SingleObj Aᵐᵒᵖ`, which identifies the
underlying abelian groups.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace CategoryTheory.ShortComplex.ShortExact

open TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {S : ShortComplex (ModuleCat.{v} A)}

/-- Under the hypotheses of {forward}`balancedTorSuccIso`, the connecting map of
$`\operatorname{Tor}` for the image of {lean}`S` in modules over {lean}`SingleObj Aᵐᵒᵖ` is an
isomorphism. -/
private theorem isIso_torConnectingObj_map (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    IsIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) := by
  let V := (moduleCatEquivModCat.{v} A).functor
  let G := (moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M
  have h₂' : IsZero (((ModCat.tor (n + 1)).obj G).obj (V.obj S.X₂)) :=
    (isZero_balancedTor_obj_obj_iff R A (n + 1) M S.X₂).1 h₂
  -- The comparison is natural in the left module, so it carries `hf` to `ModCat.tor`.
  have hf' : ((ModCat.tor n).obj G).map (V.map S.f) = 0 := by
    refine (NatIso.naturality_1 ((balancedTorForgetIso R A n).app M) S.f).symm.trans ?_
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map, hf,
      Functor.map_zero, zero_comp, comp_zero]
  exact (hS.map_of_exact V).isIso_torConnectingObj G n h₂' hf'

/-- *Dimension shifting for $`\operatorname{Tor}` over a ring.* For a short exact sequence {lean}`S`
of left modules, if $`\operatorname{Tor}_{n+1}^A(M, X_2)` (with $`X_2` = {lean}`S.X₂`) vanishes and
$`\operatorname{Tor}_n^A(M, f)` (with $`f` = {lean}`S.f`) is zero, then the connecting map of the
long exact sequence of $`\operatorname{Tor}` in the left module is an isomorphism of the underlying
abelian groups of $`\operatorname{Tor}_{n+1}^A(M, X_3)` (with $`X_3` = {lean}`S.X₃`) and
$`\operatorname{Tor}_n^A(M, X_1)` (with $`X_1` = {lean}`S.X₁`). The connecting map is the one for
modules over {lean}`SingleObj Aᵐᵒᵖ`, read through the comparison
{name}`TauCeti.balancedTorForgetIso`
({forward}`CategoryTheory.ShortComplex.ShortExact.balancedTorSuccIso_hom`). -/
def balancedTorSuccIso (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A (n + 1)).obj M).obj S.X₃) ≅
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).obj (((BalancedTor R A n).obj M).obj S.X₁) :=
  haveI := isIso_torConnectingObj_map hS M n h₂ hf
  ((balancedTorForgetIso R A (n + 1)).app M).app S.X₃ ≪≫
    asIso ((hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
      ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n) ≪≫
    (((balancedTorForgetIso R A n).app M).app S.X₁).symm

/-- The isomorphism {name}`balancedTorSuccIso` is the connecting map of $`\operatorname{Tor}` over
{lean}`SingleObj Aᵐᵒᵖ`, conjugated by the comparisons {name}`TauCeti.balancedTorForgetIso` in
degrees $`n + 1` and {lean}`n`. -/
theorem balancedTorSuccIso_hom (hS : S.ShortExact) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h₂ : IsZero (((BalancedTor R A (n + 1)).obj M).obj S.X₂))
    (hf : ((BalancedTor R A n).obj M).map S.f = 0) :
    (hS.balancedTorSuccIso M n h₂ hf).hom =
      ((balancedTorForgetIso R A (n + 1)).hom.app M).app S.X₃ ≫
        (hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).torConnectingObj
          ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) n ≫
        ((balancedTorForgetIso R A n).inv.app M).app S.X₁ :=
  (rfl)

end CategoryTheory.ShortComplex.ShortExact
