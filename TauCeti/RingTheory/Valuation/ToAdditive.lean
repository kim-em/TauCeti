/-
Copyright (c) 2026 William Coram. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Coram, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.GroupWithZero.NegLog
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import Mathlib.Algebra.Order.Monoid.TypeTags
import scripts.DocRoles

set_option doc.verso true

/-!
# Additive valuations attached to multiplicative valuations

A valuation with values in $`M^{m0}` $`=` {forward_lean}`WithZero (Multiplicative M)` carries the
same information as an additive valuation with values in
$`\operatorname{WithTop}(M) = M \cup \{\infty\}`, the dictionary between the two being
{name}`WithZero.negLog`, which sends {forward_lean}`WithZero.exp m` to $`-m` and $`0` to $`\infty`.
This file records that translation, in both directions.

{name}`Valuation.toAddValuation` already exhibits the bijection
$`\operatorname{Valuation}(R, \Gamma_0) \simeq \operatorname{AddValuation}(R, \operatorname{Additive}(\Gamma_0)^{\mathrm{od}})`,
but its codomain is a type synonym for $`\Gamma_0` itself, whereas an additive valuation is usually
taken to have values in a type of the shape $`M \cup \{\infty\}`. Composing it with the
order-and-additive isomorphism {name}`WithZero.orderAddIsoWithTop` lands in
{forward_lean}`WithTop M`.

Adapted from William Coram's [Mathlib PR
#43580](https://github.com/leanprover-community/mathlib4/pull/43580), revision
[d87db7956b7510870d514f10da52a0f22a5e54a6][mathlib4-d87db79].

## Main definitions

* {forward}`Valuation.addVal`: the additive valuation {forward_lean}`R → WithTop M` attached to a
  valuation $`v : \operatorname{Valuation}(R, M^{m0})`, sending $`x` to {name}`WithZero.negLog` of
  $`v(x)`.
* {forward}`Valuation.addValValueGroup`: the additive valuation attached to an arbitrary valuation
  $`v : \operatorname{Valuation}(R, \Gamma_0)`, with values in {name}`WithTop` of the value group of
  $`v` written additively.
* {forward}`AddValuation.expNeg`: the inverse conversion, sending an additive valuation
  $`v : R \to \operatorname{WithTop}(M)` to the valuation $`x \mapsto \exp(-v(x))` with values in
  $`M^{m0}`, such as the order of vanishing of meromorphic functions to a normalized discrete
  valuation $`R \to \mathbb{Z}^{m0}`.

## Main results

* {forward}`Valuation.addVal_apply` and {forward}`Valuation.addVal_eq_coe`: the characteristic
  equations of the conversion. In particular, {tactic}`simp` gives
  $`\operatorname{addVal}(v)(x) = \infty \iff v(x) = 0`.
* {forward}`Valuation.addVal_map`: {forward}`Valuation.addVal` is natural in $`M`, in the sense that
  pushing $`v` forward along the multiplicative form of $`f` pushes {forward}`Valuation.addVal` of
  $`v` forward along $`f`.
* {forward}`AddValuation.addVal_expNeg` and {forward}`Valuation.expNeg_addVal`:
  {forward}`AddValuation.expNeg` and {forward}`Valuation.addVal` are inverse to each other.
* {forward}`AddValuation.expNeg_le_expNeg_iff`: {forward}`AddValuation.expNeg` reverses the order,
  so that {tactic}`simp` gives $`\operatorname{expNeg}(v)(x) \le 1 \iff 0 \le v(x)`.

[mathlib4-d87db79]: https://github.com/leanprover-community/mathlib4/tree/d87db7956b7510870d514f10da52a0f22a5e54a6
-/

public section

open scoped WithZero

namespace Valuation

open WithZero

variable {R M N : Type*} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]
  [AddCommGroup N] [LinearOrder N] [IsOrderedAddMonoid N]

/-- The additive valuation with values in $`\operatorname{WithTop}(M) = M \cup \{\infty\}` attached
to a valuation {lean}`v` with values in $`M^{m0}`: it sends $`x` to {name}`WithZero.negLog` of
$`v(x)`, so that $`\operatorname{exp}(m) \mapsto -m` and $`0 \mapsto \infty`. -/
def addVal (v : Valuation R Mᵐ⁰) : AddValuation R (WithTop M) :=
  v.toAddValuation.map (OrderAddMonoidHom.ofClass (orderAddIsoWithTop M))
    ((orderAddIsoWithTop_apply _).trans negLog_zero)

/-- The conversion is the existing type-tagged additive valuation, followed by the
order-additive isomorphism to {lean}`WithTop M`. -/
lemma addVal_def (v : Valuation R Mᵐ⁰) :
    v.addVal = v.toAddValuation.map (OrderAddMonoidHom.ofClass (orderAddIsoWithTop M))
      ((orderAddIsoWithTop_apply _).trans negLog_zero) := (rfl)

@[simp]
lemma addVal_apply (v : Valuation R Mᵐ⁰) (x : R) : v.addVal x = negLog (v x) := by
  unfold addVal
  exact orderAddIsoWithTop_apply _

lemma addVal_eq_coe {v : Valuation R Mᵐ⁰} {x : R} {m : M} :
    v.addVal x = (m : WithTop M) ↔ v x = exp (-m) := by
  rw [addVal_apply, negLog_eq_coe]

/-- Pushing a valuation forward along an order-preserving additive map of value groups
commutes with conversion to an additive valuation. -/
lemma addVal_map (v : Valuation R Mᵐ⁰) {f : M →+ N} (hf : Monotone f) (x : R) :
    (v.map { map' (AddMonoidHom.toMultiplicative f) with
      monotone' := map'_mono (fun _ _ h ↦ hf h) }).addVal x =
    WithTop.map f (v.addVal x) := by
  simpa using negLog_map f (v x)

/-! ### The additive valuation with values in the value group -/

section ValueGroup

open MonoidWithZeroHom

variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- The additive valuation attached to an arbitrary valuation {lean}`v : Valuation R Γ₀`, with
values in {name}`WithTop` of the value group of {lean}`v` written additively. -/
noncomputable def addValValueGroup :
    AddValuation R (WithTop (Additive (valueGroup (v : R →*₀ Γ₀)))) :=
  addVal (M := Additive (valueGroup (v : R →*₀ Γ₀))) v.restrict

lemma addValValueGroup_apply (x : R) :
  v.addValValueGroup x = negLog (M := Additive (valueGroup (v : R →*₀ Γ₀))) (v.restrict x) := by
  unfold addValValueGroup
  exact addVal_apply (M := Additive (valueGroup (v : R →*₀ Γ₀))) v.restrict x

/-- The additive value is infinite exactly on the support of the original valuation. -/
@[simp]
lemma addValValueGroup_eq_top {x : R} : v.addValValueGroup x = ⊤ ↔ v x = 0 := by
  rw [addValValueGroup_apply]
  exact (negLog_eq_top (M := Additive (valueGroup (v : R →*₀ Γ₀)))) |>.trans
    v.restrict_eq_zero_iff

end ValueGroup

end Valuation

/-! ### The valuation attached to an additive valuation -/

namespace AddValuation

open WithZero

variable {R M : Type*} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M]

/-- The valuation with values in $`M^{m0}` attached to an additive valuation {lean}`v` with values
in $`\operatorname{WithTop}(M) = M \cup \{\infty\}`: it sends $`x` to $`\exp(-v(x))`, and to $`0`
when $`v x = \infty`. This is the inverse of {name}`Valuation.addVal`, defined through the inverse
of {name}`WithZero.orderAddIsoWithTop`. -/
def expNeg (v : AddValuation R (WithTop M)) : Valuation R Mᵐ⁰ :=
  Valuation.ofAddValuation
    (v.map (OrderAddMonoidHom.ofClass (orderAddIsoWithTop M).symm)
      ((orderAddIsoWithTop M).symm.toOrderIso.map_top))

/-- The conversion is the inverse of the order-additive isomorphism
{name}`WithZero.orderAddIsoWithTop`, applied to the values of {lean}`v`, read as a multiplicative
valuation. -/
lemma expNeg_def (v : AddValuation R (WithTop M)) :
    v.expNeg = Valuation.ofAddValuation
      (v.map (OrderAddMonoidHom.ofClass (orderAddIsoWithTop M).symm)
        ((orderAddIsoWithTop M).symm.toOrderIso.map_top)) := (rfl)

lemma expNeg_apply (v : AddValuation R (WithTop M)) (x : R) :
    v.expNeg x = (orderAddIsoWithTop M).symm (v x) := (rfl)

variable {v : AddValuation R (WithTop M)} {x y : R}

@[simp]
lemma negLog_expNeg (v : AddValuation R (WithTop M)) (x : R) : negLog (v.expNeg x) = v x :=
  (orderAddIsoWithTop_apply _).symm.trans ((orderAddIsoWithTop M).apply_symm_apply (v x))

lemma expNeg_eq_exp_iff {m : M} : v.expNeg x = exp (-m) ↔ v x = m := by
  rw [← negLog_eq_coe, negLog_expNeg]

@[simp]
lemma expNeg_eq_zero_iff : v.expNeg x = 0 ↔ v x = ⊤ := by
  rw [← negLog_eq_top, negLog_expNeg]

@[simp]
lemma expNeg_eq_one_iff : v.expNeg x = 1 ↔ v x = 0 := by
  simpa using expNeg_eq_exp_iff (v := v) (x := x) (m := 0)

/-- {name}`AddValuation.expNeg` reverses the order: a larger additive value means a smaller
valuation. -/
lemma expNeg_le_expNeg_iff : v.expNeg x ≤ v.expNeg y ↔ v y ≤ v x := by
  rw [← negLog_le_negLog, negLog_expNeg, negLog_expNeg]

lemma expNeg_lt_expNeg_iff : v.expNeg x < v.expNeg y ↔ v y < v x :=
  lt_iff_lt_of_le_iff_le expNeg_le_expNeg_iff

@[simp]
lemma expNeg_le_one_iff : v.expNeg x ≤ 1 ↔ 0 ≤ v x := by
  simpa using expNeg_le_expNeg_iff (v := v) (x := x) (y := 1)

@[simp]
lemma expNeg_lt_one_iff : v.expNeg x < 1 ↔ 0 < v x := by
  simpa using expNeg_lt_expNeg_iff (v := v) (x := x) (y := 1)

/-- {name}`AddValuation.expNeg` is a left inverse of {name}`Valuation.addVal`. -/
@[simp]
lemma addVal_expNeg (v : AddValuation R (WithTop M)) : v.expNeg.addVal = v :=
  AddValuation.ext fun x ↦ by rw [Valuation.addVal_apply, negLog_expNeg]

end AddValuation

/-- {name}`AddValuation.expNeg` is a right inverse of {name}`Valuation.addVal`. -/
@[simp]
lemma Valuation.expNeg_addVal {R M : Type*} [Ring R] [AddCommGroup M] [LinearOrder M]
    [IsOrderedAddMonoid M] (v : Valuation R Mᵐ⁰) : v.addVal.expNeg = v :=
  Valuation.ext fun x ↦ le_antisymm (WithZero.negLog_le_negLog.mp (by simp))
    (WithZero.negLog_le_negLog.mp (by simp))
