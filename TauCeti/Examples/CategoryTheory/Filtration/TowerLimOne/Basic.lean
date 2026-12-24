/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.CategoryTheory.Filtration.TowerLimOne.Basic
public import TauCeti.Examples.CategoryTheory.Filtration.PadicInt

set_option doc.verso true

/-!
# Check: the steps of the $`\mathcal{l}`-adic filtration of $`\mathbb{Z}_{\mathcal{l}}` have
$`\lim^1 = 0`

The $`\mathcal{l}`-adic filtration of $`\mathbb{Z}_{\mathcal{l}}` is complete
({name}`TauCeti.Examples.PadicIntFiltration.isComplete_adicFiltration_padicInt`), so its step tower
$`n \mapsto \mathcal{l}^n \mathbb{Z}_{\mathcal{l}}` has $`\lim^1 = 0` by
{name}`CategoryTheory.FilteredObject.IsComplete.isZero_towerLimOne_stepTower`.
-/

public section

open CategoryTheory Limits

namespace TauCeti.Examples.PadicIntFiltration

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The step tower `n ↦ ℓ^n ℤ_ℓ` of the `ℓ`-adic filtration of `ℤ_ℓ` has `lim¹ = 0`. -/
example :
    IsZero (FilteredObject.adicFiltration (Ideal.span {(ℓ : ℤ_[ℓ])}) ℤ_[ℓ]).stepTower.towerLimOne :=
  (isComplete_adicFiltration_padicInt ℓ).isZero_towerLimOne_stepTower

end TauCeti.Examples.PadicIntFiltration
