/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import TauCeti.Algebra.Homology.BalancedTor.Basic

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Colimits
import scripts.DocRoles

set_option doc.verso true

/-!
# Tor over a ring and colimits

For an algebra $`A` over a commutative ring $`R`, $`\operatorname{Tor}_n^A(M, N)`
({forward}`TauCeti.BalancedTor` applied to $`R`, $`A` and $`n`) commutes in each variable with small
colimits of every shape whose colimits of abelian groups are exact, in particular with small
filtered colimits and with direct sums. Consequently, vanishing of $`\operatorname{Tor}_n^A` passes
from the terms of such a diagram to its colimit.

These statements are deduced from the corresponding statements for $`\operatorname{Tor}` over the
one-object category {forward_lean}`CategoryTheory.SingleObj Aᵐᵒᵖ`
({name}`TauCeti.ModCat.preservesColimitsOfShape_tor_obj` and
{name}`TauCeti.ModCat.preservesColimitsOfShape_tor_flip_obj`). After forgetting the $`R`-module
structure, {forward_lean (ns := TauCeti)}`BalancedTor` is
{name (full := TauCeti.ModCat.tor)}`ModCat.tor` precomposed with the equivalences between modules
over $`A` and over {forward_lean}`CategoryTheory.SingleObj Aᵐᵒᵖ`
({name}`TauCeti.balancedTorForgetIso`), and the forgetful functor from $`R`-modules to abelian
groups preserves and reflects colimits.

## Main results

* {forward}`TauCeti.preservesColimitsOfShape_balancedTor_obj` and
  {forward}`TauCeti.preservesColimitsOfShape_balancedTor_flip_obj`: $`\operatorname{Tor}_n^A(M, -)`
  and $`\operatorname{Tor}_n^A(-, N)` preserve small colimits of every shape with exact colimits of
  abelian groups.
* {forward}`TauCeti.preservesFilteredColimits_balancedTor_obj` and
  {forward}`TauCeti.preservesFilteredColimits_balancedTor_flip_obj`: $`\operatorname{Tor}_n^A(M, -)`
  and $`\operatorname{Tor}_n^A(-, N)` commute with small filtered colimits.
* {forward}`TauCeti.isZero_balancedTor_obj_of_isColimit` and
  {forward}`TauCeti.isZero_balancedTor_flip_obj_of_isColimit`: vanishing of
  $`\operatorname{Tor}_n^A` passes to such colimits.

## References

* C. A. Weibel, _An Introduction to Homological Algebra_, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, Corollary 2.6.17, p. 58, for the left module
  variable.
* U. Oberst and H. Röhrl, _Flat and coherent functors_, J. Algebra 14 (1970), 91–105,
  Lemma 3.1, for modules over a preadditive category.
-/

public section

noncomputable section

open CategoryTheory Limits

universe v u t

namespace TauCeti

variable (R : Type t) [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]
  {J : Type v} [Category.{v} J] [HasExactColimitsOfShape J AddCommGrpCat.{v}]

/-- For a fixed right module {lean}`M`, $`\operatorname{Tor}_n^A(M, -)` preserves small colimits of
every shape whose colimits of abelian groups are exact. -/
instance preservesColimitsOfShape_balancedTor_obj (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    PreservesColimitsOfShape J ((BalancedTor R A n).obj M) := by
  -- The component of `balancedTorForgetIso` at `M`; its source and target are these composites
  -- after unfolding `Functor.comp_obj` and the whiskering functors.
  let e : (BalancedTor R A n).obj M ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      (moduleCatEquivModCat.{v} A).functor ⋙
        (ModCat.tor n).obj ((moduleCatMulOppositeEquivModCatOp.{v} A).functor.obj M) :=
    (balancedTorForgetIso R A n).app M
  have : PreservesColimitsOfShape J
      ((BalancedTor R A n).obj M ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    preservesColimitsOfShape_of_natIso e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{v})

/-- For a fixed left module {lean}`N`, $`\operatorname{Tor}_n^A(-, N)` preserves small colimits of
every shape whose colimits of abelian groups are exact. -/
instance preservesColimitsOfShape_balancedTor_flip_obj (N : ModuleCat.{v} A) (n : ℕ) :
    PreservesColimitsOfShape J ((BalancedTor R A n).flip.obj N) := by
  -- `balancedTorForgetIso` evaluated at `N`; its source and target are these composites after
  -- unfolding `Functor.comp_obj`, `Functor.flip` and the whiskering and evaluation functors.
  let e : (BalancedTor R A n).flip.obj N ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v} ≅
      (moduleCatMulOppositeEquivModCatOp.{v} A).functor ⋙
        (ModCat.tor n).flip.obj ((moduleCatEquivModCat.{v} A).functor.obj N) :=
    Functor.isoWhiskerRight (balancedTorForgetIso R A n) ((evaluation _ _).obj N)
  have : PreservesColimitsOfShape J
      ((BalancedTor R A n).flip.obj N ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}) :=
    preservesColimitsOfShape_of_natIso e.symm
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat.{v})

/-- For a fixed right module {lean}`M`, $`\operatorname{Tor}_n^A(M, -)` commutes with small filtered
colimits of left modules. -/
instance preservesFilteredColimits_balancedTor_obj (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ) :
    PreservesFilteredColimitsOfSize.{v, v} ((BalancedTor R A n).obj M) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- For a fixed left module {lean}`N`, $`\operatorname{Tor}_n^A(-, N)` commutes with small filtered
colimits of right modules. -/
instance preservesFilteredColimits_balancedTor_flip_obj (N : ModuleCat.{v} A) (n : ℕ) :
    PreservesFilteredColimitsOfSize.{v, v} ((BalancedTor R A n).flip.obj N) where
  preserves_filtered_colimits _ _ _ := inferInstance

/-- If $`\operatorname{Tor}_n^A(M, -)` vanishes on every term of a small diagram of left modules
whose shape has exact colimits of abelian groups, it vanishes on the colimit. -/
theorem isZero_balancedTor_obj_of_isColimit {D : J ⥤ ModuleCat.{v} A} {c : Cocone D}
    (hc : IsColimit c) (M : ModuleCat.{v} Aᵐᵒᵖ) (n : ℕ)
    (h : ∀ j, IsZero (((BalancedTor R A n).obj M).obj (D.obj j))) :
    IsZero (((BalancedTor R A n).obj M).obj c.pt) :=
  (isColimitOfPreserves ((BalancedTor R A n).obj M) hc).isZero_pt (Functor.isZero _ h)

/-- If $`\operatorname{Tor}_n^A(-, N)` vanishes on every term of a small diagram of right modules
whose shape has exact colimits of abelian groups, it vanishes on the colimit. -/
theorem isZero_balancedTor_flip_obj_of_isColimit {D : J ⥤ ModuleCat.{v} Aᵐᵒᵖ} {c : Cocone D}
    (hc : IsColimit c) (N : ModuleCat.{v} A) (n : ℕ)
    (h : ∀ j, IsZero (((BalancedTor R A n).obj (D.obj j)).obj N)) :
    IsZero (((BalancedTor R A n).obj c.pt).obj N) :=
  (isColimitOfPreserves ((BalancedTor R A n).flip.obj N) hc).isZero_pt (Functor.isZero _ h)

end TauCeti
