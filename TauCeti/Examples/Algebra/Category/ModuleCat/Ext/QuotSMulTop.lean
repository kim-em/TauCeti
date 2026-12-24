/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.QuotientRing
public import TauCeti.Algebra.Category.ModuleCat.Ext.QuotSMulTop

set_option doc.verso true

/-!
# Checks for $`\operatorname{Ext}` of cyclic groups

For a nonzero integer $`n`,
$`\operatorname{Ext}^1_{\mathbb{Z}}(\mathbb{Z} / n, \mathbb{Z}) \simeq \mathbb{Z} / n`
({name}`ModuleCat.extOneQuotSMulTopEquiv`), so it is a finite group of order $`|n|`, and
$`\operatorname{Ext}^k_{\mathbb{Z}}(\mathbb{Z} / n, X) = 0` for $`k \ge 2`. For the Cuntz algebra
$`O_n` with $`n \ge 2`, whose $`K_0`-group is cyclic of order $`n - 1`, the $`\operatorname{Ext}`
term of the universal coefficient theorem is
$`\operatorname{Ext}^1_{\mathbb{Z}}(\mathbb{Z} / (n - 1), \mathbb{Z})`, of order $`n - 1`.
-/

public section

open CategoryTheory CategoryTheory.Abelian ModuleCat Pointwise

namespace TauCeti.ExtQuotSMulTopExample

/-- $`\mathbb{Z} / n \mathbb{Z}` has $`|n|` elements. -/
theorem natCard_quotSMulTop_int (n : ℤ) : Nat.card (QuotSMulTop n ℤ) = n.natAbs := by
  have h : (n • ⊤ : Submodule ℤ ℤ) = Ideal.span {n} := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top]
  rw [Nat.card_congr ((Submodule.quotEquivOfEq _ _ h).toEquiv.trans
    (Int.quotientSpanEquivZMod n).toEquiv), Nat.card_zmod]

/-- *$`\operatorname{Ext}^1(\mathbb{Z} / n, \mathbb{Z}) \simeq \mathbb{Z} / n`.* For $`n \ne 0`,
$`\operatorname{Ext}^1_{\mathbb{Z}}(\mathbb{Z} / n, \mathbb{Z})` has $`|n|` elements. -/
theorem natCard_ext_one_quotSMulTop_int {n : ℤ} (hn : n ≠ 0) :
    Nat.card (Ext.{0} (of ℤ (QuotSMulTop n ℤ)) (of ℤ ℤ) 1) = n.natAbs := by
  rw [Nat.card_congr (extOneQuotSMulTopEquiv (.of_ne_zero hn) (of ℤ ℤ)).toEquiv,
    natCard_quotSMulTop_int]

/-- Higher {name}`Ext` out of $`\mathbb{Z} / n` vanishes for $`n \ne 0`. -/
theorem ext_quotSMulTop_int_add_two_eq_zero {n : ℤ} (hn : n ≠ 0) (X : ModuleCat.{0} ℤ) (k : ℕ)
    (e : Ext.{0} (of ℤ (QuotSMulTop n ℤ)) X (k + 2)) : e = 0 :=
  ext_quotSMulTop_add_two_eq_zero (.of_ne_zero hn) X k e

/-- *The Cuntz algebra case.* For $`n \ge 2`,
$`\operatorname{Ext}^1_{\mathbb{Z}}(\mathbb{Z} / (n - 1), \mathbb{Z})`, the {name}`Ext` term of the
universal coefficient theorem for $`O_n`, has $`n - 1` elements. -/
theorem natCard_ext_one_cuntz {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Ext.{0} (of ℤ (QuotSMulTop ((n : ℤ) - 1) ℤ)) (of ℤ ℤ) 1) = n - 1 := by
  rw [natCard_ext_one_quotSMulTop_int (by omega)]
  omega

end TauCeti.ExtQuotSMulTopExample
