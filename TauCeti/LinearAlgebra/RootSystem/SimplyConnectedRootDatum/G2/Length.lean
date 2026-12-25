/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.RootLength
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.G2.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Squared lengths of the pinned $`G_2` roots

{name}`TauCeti.DynkinType.g2SimplyConnectedRootDatum` tabulates its twelve roots in the
fundamental-weight basis and its twelve coroots in the simple-coroot basis, and
{name}`TauCeti.DynkinType.g2Coeff` records their simple-root coordinates. None of those tables
displays how long a root is, which a consumer that has to distinguish long roots from short ones
needs, and which is what a characteristic-three special isogeny of type $`G_2` does.

This file supplies the missing squared-length table, in the pinned index order

```
α₁,  α₂,  α₁ + α₂,  2 α₁ + α₂,  3 α₁ + α₂,  3 α₁ + 2 α₂
```

on the positive roots, index $`k + 6` being the negative of index $`k`.

{forward}`TauCeti.DynkinType.g2Length` is normalised as {name}`TauCeti.DynkinType.rootLength`
normalises the simple roots: $`1` on the six short roots
$`\pm \alpha_1, \pm (\alpha_1 + \alpha_2), \pm (2 \alpha_1 + \alpha_2)` and $`3` on the six long
ones $`\pm \alpha_2, \pm (3 \alpha_1 + \alpha_2), \pm (3 \alpha_1 + 2 \alpha_2)`. That normalisation
is not a stipulation: {forward}`TauCeti.DynkinType.g2Length_mul_g2Coroot` derives the whole table
from the two simple lengths by expanding $`\beta\lor = 2 \beta / (\beta, \beta)` on the simple
coroots, and {forward}`TauCeti.DynkinType.eq_g2Length_of_mul_g2Coroot` shows those equations
determine it.

## Main definitions

* {forward}`TauCeti.DynkinType.g2Length`: the squared lengths of the twelve roots.

## Main results

* {forward}`TauCeti.DynkinType.g2Length_mul_g2Coroot` and
  {forward}`TauCeti.DynkinType.eq_g2Length_of_mul_g2Coroot`: the length table is the one forced by
  the two simple lengths.
* {forward}`TauCeti.DynkinType.g2Length_castLE`: on the two simple roots it is
  {name}`TauCeti.DynkinType.rootLength`.
* {forward}`TauCeti.DynkinType.isLongSimpleRoot_iff_g2Length_eq_three` and
  {forward}`TauCeti.DynkinType.g2Length_castLE_eq_one_iff`: the long simple root is the one of
  length three and the short one the one of length one.

## References

The coordinates and the node numbering follow Bourbaki, *Lie Groups and Lie Algebras, Chapters
4--6*, Plate IX. The tables are the type $`G_2` input of the special isogeny in characteristic
three, matching the rank-two type $`B` tables of
{module -checked}`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo`.
-/

public section

namespace TauCeti.DynkinType

open Function

/-- The squared lengths of the twelve roots of the pinned $`G_2` datum, normalised as
{name}`TauCeti.DynkinType.rootLength` normalises the simple ones: $`1` on the six short roots
$`\pm \alpha_1, \pm (\alpha_1 + \alpha_2), \pm (2 \alpha_1 + \alpha_2)` and $`3` on the six long
ones $`\pm \alpha_2, \pm (3 \alpha_1 + \alpha_2), \pm (3 \alpha_1 + 2 \alpha_2)`. -/
def g2Length : Fin 12 → ℤ := ![1, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3]

/-- The explicit entries of the squared-length table. -/
theorem g2Length_apply (i : Fin 12) :
    g2Length i = ![1, 3, 1, 1, 3, 3, 1, 3, 1, 1, 3, 3] i := (rfl)

/-- *The length table is the one forced by the simple lengths.* Writing
$`\beta = \Sigma c_i \alpha_i` and $`\beta\lor = \Sigma d_i \alpha_i\lor`, the identity
$`\beta\lor = 2 \beta / (\beta, \beta)` reads $`\mathcal{l}(\beta) d_i = c_i \mathcal{l}(\alpha_i)`
once both sides are expanded on the simple coroots. -/
theorem g2Length_mul_g2Coroot (k : Fin 12) (i : Fin 2) :
    g2Length k * g2Coroot k i = g2Coeff k i * G2.rootLength i := by
  rw [rootLength_G2, g2Coroot_apply, g2Coeff_apply]
  decide +revert

private lemma g2_exists_g2Coroot_ne_zero (k : Fin 12) : ∃ i, g2Coroot k i ≠ 0 := by
  rw [g2Coroot_apply]
  decide +revert

/-- No coroot vanishes, so {name}`TauCeti.DynkinType.g2Length_mul_g2Coroot` determines the length
table. -/
theorem eq_g2Length_of_mul_g2Coroot {k : Fin 12} {c : ℤ}
    (h : ∀ i, c * g2Coroot k i = g2Coeff k i * G2.rootLength i) : c = g2Length k := by
  obtain ⟨i, hi⟩ := g2_exists_g2Coroot_ne_zero k
  exact mul_right_cancel₀ hi ((h i).trans (g2Length_mul_g2Coroot k i).symm)

/-- On the two simple roots the length table is {name}`TauCeti.DynkinType.rootLength`. -/
@[simp] theorem g2Length_castLE (i : Fin 2) :
    g2Length (Fin.castLE (by omega) i) = G2.rootLength i := by
  rw [rootLength_G2]
  decide +revert

/-- A root and its negative have the same length. -/
@[simp] theorem g2Length_add_six (k : Fin 12) : g2Length (k + 6) = g2Length k := by
  decide +revert

/-- Every root of the pinned $`G_2` datum is short or long, of squared length $`1` or $`3`. -/
theorem g2Length_eq_one_or_eq_three (k : Fin 12) : g2Length k = 1 ∨ g2Length k = 3 := by
  decide +revert

/-- Every root of the pinned $`G_2` datum has positive squared length. -/
theorem g2Length_pos (k : Fin 12) : 0 < g2Length k := by
  decide +revert

/-- *The long simple root is the one of length three*, which is the convention
{name}`TauCeti.DynkinType.rootLength` fixes and the one a length-exchanging map is pinned against.
-/
theorem isLongSimpleRoot_iff_g2Length_eq_three (i : Fin 2) :
    G2.IsLongSimpleRoot i ↔ g2Length (Fin.castLE (by omega) i) = 3 := by
  rw [isLongSimpleRoot_G2]
  fin_cases i <;> norm_num [g2Length]

/-- *The short simple root is the one of length one.* This is the form in which a
characteristic-three special isogeny states which of its two rescaling exponents it attaches to
which node. -/
theorem g2Length_castLE_eq_one_iff (i : Fin 2) :
    g2Length (Fin.castLE (by omega) i) = 1 ↔ ¬ G2.IsLongSimpleRoot i := by
  rw [isLongSimpleRoot_iff_g2Length_eq_three]
  rcases g2Length_eq_one_or_eq_three (Fin.castLE (by omega : (2 : ℕ) ≤ 12) i) with h | h <;>
    rw [h] <;> norm_num

end TauCeti.DynkinType
