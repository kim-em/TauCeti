/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Replete
public import TauCeti.Algebra.Category.ModuleCat.Tower.MittagLeffler.Tower
public import TauCeti.Algebra.Category.ModuleCat.Tower.TowerLim
public import TauCeti.CategoryTheory.Abelian.Tower.MittagLeffler
public import TauCeti.Examples.CategoryTheory.Functor.MittagLefflerTower

set_option doc.verso true

/-!
# $`\lim^1` of Mittag–Leffler towers of modules

{name}`ModuleCat` is replete ({name}`TauCeti.isReplete_moduleCat`), so
{name}`CategoryTheory.Functor.IsMittagLefflerTower.isZero_towerLimOne` applies to towers of modules.
Two Checks:

* a tower of finite abelian groups is Mittag–Leffler, hence has vanishing $`\lim^1`;
* for a tower of modules the general theorem agrees with the concrete one,
  {name}`TauCeti.ModuleTower.subsingleton_limOne_of_isMittagLeffler`: through
  {name}`TauCeti.ModuleTower.isMittagLeffler_iff_isMittagLefflerTower` and
  {name}`TauCeti.ModuleTower.towerLimOneIso` it recovers the vanishing of the module $`\lim^1 F`.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti

namespace MittagLefflerTowerExamples

/-- *A tower of finite abelian groups has vanishing $`\lim^1`.* -/
theorem isZero_towerLimOne_of_finite (F : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (hF : ∀ n, Finite (F.obj (op n))) : IsZero F.towerLimOne :=
  (isMittagLefflerTower_of_finite F hF).isZero_towerLimOne

universe v u

/-- The general theorem recovers `ModuleTower.subsingleton_limOne_of_isMittagLeffler`. -/
example {R : Type u} [Ring R] (F : ModuleTower.{v} R) (hF : F.IsMittagLeffler) :
    Subsingleton F.limOne :=
  ModuleCat.subsingleton_of_isZero <|
    ((F.isMittagLeffler_iff_isMittagLefflerTower.1 hF).isZero_towerLimOne).of_iso
      F.towerLimOneIso.symm

end MittagLefflerTowerExamples

end TauCeti
