/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
-- `PadicInt.finite_residueField` and `PadicInt.card_residueField`: the residue field of `ℤ_[p]`
-- has `p` elements.
public import TauCeti.NumberTheory.Padics.RingHoms
import scripts.DocRoles

set_option doc.verso true

/-!
# Iwahori subgroups of $`\operatorname{GL}_m(\mathbb{Z}_p)`

The residue field of $`\mathbb{Z}_p` has $`p` elements, so the general index formulas for Iwahori
subgroups over a local ring specialize to
$`[\operatorname{GL}_2(\mathbb{Z}_p) : \operatorname{Iw}] = p + 1` and
$`[\operatorname{Iw} : \operatorname{Iw}_1] = (p - 1)^{\# m}`.

In particular the pro-$`p` Iwahori subgroup $`\operatorname{Iw}_1` of
$`\operatorname{GL}_m(\mathbb{Z}_p)` is the whole Iwahori subgroup exactly when $`p = 2` or $`m` is
empty: over $`\mathbb{F}_2` every invertible upper-triangular matrix is unitriangular, whereas for
odd $`p` the diagonal quotient
$`\operatorname{Iw} / \operatorname{Iw}_1 \simeq (\mathbb{F}_p^\times)^m` is nontrivial.

## Main declarations

* {forward}`TauCeti.index_iwahori_fin_two_padicInt`:
  $`[\operatorname{GL}_2(\mathbb{Z}_p) : \operatorname{Iw}] = p + 1`.
* {forward}`TauCeti.relIndex_iwahoriOne_iwahori_padicInt`:
  $`[\operatorname{Iw} : \operatorname{Iw}_1] = (p - 1)^{\# m}`.
* {forward}`TauCeti.iwahoriOne_eq_iwahori_padicInt_iff`: $`\operatorname{Iw}_1 = \operatorname{Iw}`
  exactly when $`p = 2` or $`m` is empty.
-/

public section

namespace TauCeti

variable (m : Type*) [Fintype m] [LinearOrder m] (p : ℕ) [Fact p.Prime]

/-- The Iwahori subgroup of $`\operatorname{GL}_2(\mathbb{Z}_p)` has index $`p + 1`. -/
theorem index_iwahori_fin_two_padicInt : (iwahori (Fin 2) ℤ_[p]).index = p + 1 := by
  rw [index_iwahori_fin_two, PadicInt.card_residueField p]

/-- The pro-{lean}`p` Iwahori subgroup of $`\operatorname{GL}_m(\mathbb{Z}_p)` has index
$`(p - 1)^{\# m}` in the Iwahori subgroup. -/
theorem relIndex_iwahoriOne_iwahori_padicInt :
    (iwahoriOne m ℤ_[p]).relIndex (iwahori m ℤ_[p]) = (p - 1) ^ Fintype.card m := by
  rw [relIndex_iwahoriOne_iwahori, PadicInt.card_residueField p]

/-- The pro-{lean}`p` Iwahori subgroup of $`\operatorname{GL}_m(\mathbb{Z}_p)` is the whole Iwahori
subgroup exactly when $`p = 2` or {lean}`m` is empty. -/
theorem iwahoriOne_eq_iwahori_padicInt_iff :
    iwahoriOne m ℤ_[p] = iwahori m ℤ_[p] ↔ p = 2 ∨ IsEmpty m := by
  have hp := (Fact.out : p.Prime).two_le
  rw [le_antisymm_iff, and_iff_right iwahoriOne_le_iwahori, ← Subgroup.relIndex_eq_one,
    relIndex_iwahoriOne_iwahori_padicInt, Nat.pow_eq_one, ← Fintype.card_eq_zero_iff]
  omega

end TauCeti
