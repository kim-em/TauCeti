/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SignedQuotient
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ZMod.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Card

set_option doc.verso true

/-!
# {name}`Nat.card` formulas for $`\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z}) / \{\pm I\}`

When $`N \mid 2` ($`N = 1` or $`N = 2`), $`-I = I` modulo $`N`, so $`\{\pm I\}` is trivial and the
signed quotient $`Q_N =` {forward_lean}`TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)` has finite
order $`|\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})|` ($`6` at $`N = 2`). For $`\neg N \mid 2`
($`N \ge 3` or $`N = 0`), $`\{\pm I\}` has order $`2`, giving the equality of {name}`Nat.card`
values {forward_lean}`2 * Nat.card (TauCeti.Matrix.SignedQuotient (Fin 2) (ZMod N)) =
Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod N))`. For $`N \ge 3`, both groups are finite and
this relates their finite orders; at $`N = 0` ({lean}`ZMod 0 = ℤ`), both {name}`Nat.card` values
are $`0` because both $`Q_0 = \operatorname{PSL}_2(\mathbb{Z})` and
$`\operatorname{SL}_2(\mathbb{Z})` are infinite.

## References

* F. Diamond and J. Shurman, _A First Course in Modular Forms_, Graduate Texts in Mathematics 228,
  Springer, 2005, §1.2.
-/

public section

open scoped MatrixGroups

namespace TauCeti.Matrix.SignedQuotient

open _root_.Matrix.SpecialLinearGroup

/-- When $`N \mid 2` ($`N = 1` or $`N = 2`), $`-I = I` modulo {lean}`N`, so
$`|Q_N| = |\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})|`.
-/
theorem card_fin_two_zmod_of_dvd_two {N : ℕ} (h : N ∣ 2) :
    Nat.card (SignedQuotient (Fin 2) (ZMod N)) = Nat.card SL(2, ZMod N) :=
  card_of_neg_one_eq_one (neg_one_eq_one_iff_dvd_two.mpr h)

/-- Equality of {name}`Nat.card` values when $`\neg (N \mid 2)` ($`N \ge 3` or $`N = 0`):
{lean}`2 * Nat.card (SignedQuotient (Fin 2) (ZMod N)) = Nat.card SL(2, ZMod N)`. For $`N \ge 3` both
groups are finite and this relates their finite orders; at $`N = 0` ({lean}`ZMod 0 = ℤ`), both
{name}`Nat.card` values are $`0` because both $`Q_0 = \operatorname{PSL}_2(\mathbb{Z})` and
$`\operatorname{SL}_2(\mathbb{Z})` are infinite. -/
theorem two_mul_card_fin_two_zmod_of_not_dvd_two {N : ℕ} (h : ¬ N ∣ 2) :
    2 * Nat.card (SignedQuotient (Fin 2) (ZMod N)) = Nat.card SL(2, ZMod N) :=
  two_mul_card_of_neg_one_ne_one fun heq ↦ h (neg_one_eq_one_iff_dvd_two.mp heq)

/-- For $`N \ge 3`, $`2 \cdot |Q_N| = |\operatorname{SL}_2(\mathbb{Z}/N\mathbb{Z})|`. -/
theorem two_mul_card_fin_two_zmod {N : ℕ} (hN : 3 ≤ N) :
    2 * Nat.card (SignedQuotient (Fin 2) (ZMod N)) = Nat.card SL(2, ZMod N) :=
  two_mul_card_fin_two_zmod_of_not_dvd_two fun h ↦ by have := Nat.le_of_dvd two_pos h; omega

/-- At level $`2`, $`-I = I` modulo $`2`, so the signed quotient
$`Q_2 = \operatorname{SL}_2(\mathbb{Z}/2\mathbb{Z}) / \{\pm I\}` has order
$`6 = |\operatorname{SL}_2(\mathbb{F}_2)|`. -/
theorem card_fin_two_zmod_two : Nat.card (SignedQuotient (Fin 2) (ZMod 2)) = 6 := by
  rw [card_fin_two_zmod_of_dvd_two dvd_rfl, TauCeti.natCard_SL_fin_two_zmod]; norm_num

end TauCeti.Matrix.SignedQuotient
