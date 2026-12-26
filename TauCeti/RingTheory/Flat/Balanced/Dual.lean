/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import TauCeti.Algebra.Module.CharacterModule.MulOpposite
public import TauCeti.RingTheory.Flat.Balanced.Dimension

import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Dual
import TauCeti.RingTheory.Flat.Balanced.Lambek
import scripts.DocRoles

set_option doc.verso true

/-!
# Flat dimension and character modules

The flat dimension of a left module $`M` over a ring $`A` is the injective dimension of its
character module $`M^+ = \operatorname{Hom}_{\mathbb{Z}}(M, \mathbb{Q} / \mathbb{Z})` as a right
$`A`-module ({forward}`TauCeti.flatDimension_eq_injectiveDimension_characterModule`).

This is deduced from the corresponding formula for modules over a preadditive category,
{name}`TauCeti.ModCat.flatDimension_eq_injectiveDimension_dual`, applied over the small model of the
one-object category {forward_lean (ns := CategoryTheory)}`SingleObj Aᵐᵒᵖ` to the injective
cogenerator $`\mathbb{Q} / \mathbb{Z}` of abelian groups. The dual commutes with restriction to the
small model ({name}`TauCeti.ModCat.dualRestrictIso`), and over
{forward_lean (ns := CategoryTheory)}`SingleObj Aᵐᵒᵖ` it is the right module corresponding to $`M^+`
({name}`ModuleCat.dualSingleObjIso`).

## References

* T. Y. Lam, _Lectures on modules and rings_, Graduate Texts in Mathematics 189, Springer, 1999,
  §5D, (5.57), p. 184.
-/

public section

open CategoryTheory Opposite CharacterModule

open scoped SmallModel

universe v u

namespace TauCeti

variable {A : Type u} [Ring A] [Small.{v} A]

/-- The flat dimension of a left module {lean}`M` is the injective dimension of its character module
$`M^+ = \operatorname{Hom}_{\mathbb{Z}}(M, \mathbb{Q} / \mathbb{Z})` as a right module. -/
theorem flatDimension_eq_injectiveDimension_characterModule (M : ModuleCat.{v} A) :
    flatDimension M = injectiveDimension (ModuleCat.of Aᵐᵒᵖ (CharacterModule M)) := by
  let e := (equivSmallModel.{v} (SingleObj Aᵐᵒᵖ)).symm
  rw [flatDimension_eq_smallModel, ModCat.flatDimension_eq_injectiveDimension_dual ℤ _
    ModuleCat.isCoseparator_uliftAddCircle]
  exact (injectiveDimension_eq_of_iso (ModCat.dualRestrictIso ℤ _ e.functor _ ≪≫
    e.op.restrictModCat.functor.mapIso (ModuleCat.dualSingleObjIso M))).trans
      ((moduleCatMulOppositeEquivModCatSmallModelOp.{v} A).injectiveDimension_functor_obj _)

end TauCeti
