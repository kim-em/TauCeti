/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Basic

import TauCeti.Algebra.Polynomial.Splits
import TauCeti.NumberTheory.MulChar.ThetaChar.MulEquiv
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.LabelChar.Twist
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear-factor decomposition for Green's {name (full := TauCeti.HallAlgebra.labelChar)}`labelChar`

Let $`k` be a finite field, $`K` an extension of $`k`, and $`T` a {name}`MulChar` on $`K` with
values in $`\mathbb{C}`. This file decomposes {name}`TauCeti.HallAlgebra.labelChar` applied to $`T`
and $`c` for a split monic polynomial $`c \in k[X]` with nonzero constant term into a Hall-algebra
product of rank-one determinant characters
$`\operatorname{rankPart}(1, \operatorname{detChar}(\chi(i)))` (with distinct unit roots and
characters when $`c` is squarefree and $`T` is injective on $`(|k| - 1)`-th roots of unity).

## Main results

* {forward}`TauCeti.HallAlgebra.exists_labelChar_eq_prod_rankPart_detChar_of_splits`: decomposes
  $`\operatorname{labelChar}(T, c)` as
  $`\prod_i \operatorname{rankPart}(1, \operatorname{detChar}(\chi(i)))` for any split monic
  $`c \in k[X]` with $`\operatorname{coeff}(c, 0) \ne 0`.
* {forward}`TauCeti.HallAlgebra.exists_injective_labelChar_eq_prod_rankPart_detChar_of_splits`:
  strengthens the decomposition with {forward_lean}`Function.Injective a` and
  {forward_lean}`Function.Injective χ` when $`c` is squarefree and $`T` is injective on
  $`(|k| - 1)`-th roots of unity.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from
  [src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/LabelCharacters.lean)
  in grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC): the
  source's splitting lemma for labels and the source's variant for roots satisfying a
  power-of-cardinality condition.
-/

public section

open Polynomial

namespace TauCeti.HallAlgebra

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

/-- If $`c \in k[X]` is monic, splits over {lean}`k`, and has nonzero constant term, then {lean}`c`
factors as $`\prod_i (X - C(a(i)))` with $`a i : k^x` and
$`\operatorname{labelChar}(T, c) = \prod_i \operatorname{rankPart}(1, \operatorname{detChar}(\chi(i)))`.
-/
theorem exists_labelChar_eq_prod_rankPart_detChar_of_splits (T : MulChar K ℂ) {c : k[X]}
    (hc_monic : c.Monic) (hc_splits : c.Splits) (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, ha⟩ := hc_splits.exists_eq_prod_X_sub_C_units hc_monic hc_coeff.isUnit
  refine ⟨a, fun i ↦ T.thetaCharHom (a i), ha, fun i x ↦ T.thetaCharHom_apply (a i) x, ?_⟩
  conv_lhs => rw [ha]
  exact T.labelChar_prod_X_sub_C Finset.univ (fun i ↦ (a i : k)) (fun i ↦ T.thetaCharHom (a i))
    (fun i _ x ↦ T.thetaCharHom_apply (a i) x)

/-- If $`c \in k[X]` is monic, splits over {lean}`k`, is squarefree, and has nonzero constant term,
and {lean}`T` is injective on $`(|k| - 1)`-th roots of unity, then {lean}`c` factors into distinct
linear factors $`X - C(a(i))` ($`a i : k^x`) and {lean}`labelChar T c` decomposes as
$`\prod_i \operatorname{rankPart}(1, \operatorname{detChar}(\chi(i)))` with distinct characters
$`\chi(i)` of type {lean}`MulChar k ℂ`. -/
theorem exists_injective_labelChar_eq_prod_rankPart_detChar_of_splits
    (T : MulChar K ℂ) (hT : Set.InjOn T {x : K | x ^ (Nat.card k - 1) = 1}) {c : k[X]}
    (hc_monic : c.Monic) (hc_splits : c.Splits) (hc_sqfree : Squarefree c)
    (hc_coeff : c.coeff 0 ≠ 0) :
    ∃ (a : Fin c.natDegree → kˣ) (χ : Fin c.natDegree → MulChar k ℂ),
      Function.Injective a ∧ Function.Injective χ ∧
      c = ∏ i, (X - C (a i : k)) ∧
      (∀ i (x : k),
        χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x)) ∧
      labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
  obtain ⟨a, ha_inj, ha⟩ :=
    hc_splits.exists_injective_eq_prod_X_sub_C_units hc_monic hc_sqfree hc_coeff.isUnit
  let χ : Fin c.natDegree → MulChar k ℂ := fun i ↦ T.thetaCharHom (a i)
  have hχ : ∀ i (x : k),
      χ i x = T.thetaChar (Nat.card k - 1) (algebraMap k K (a i : k)) (algebraMap k K x) :=
    fun i x ↦ T.thetaCharHom_apply (a i) x
  have hlabel : labelChar T c = ∏ i, rankPart 1 (χ i).detChar := by
    conv_lhs => rw [ha]
    exact T.labelChar_prod_X_sub_C Finset.univ (fun i ↦ (a i : k)) χ fun i _ x ↦ hχ i x
  exact ⟨a, χ, ha_inj,
    (T.thetaCharHom_injective (MulChar.eq_one_of_injOn_rootsOfUnity hT)).comp ha_inj, ha, hχ,
    hlabel⟩

end TauCeti.HallAlgebra
