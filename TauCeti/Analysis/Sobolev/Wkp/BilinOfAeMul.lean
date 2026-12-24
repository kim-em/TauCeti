/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import TauCeti.MeasureTheory.Function.Lp.BilinOfAeEq
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication in $`W^{k,p}(\Omega)` from closure under products

Suppose that $`W^{k,p}(\Omega)` is closed under pointwise multiplication, in the sense that for any
two of its elements some third element has as value the pointwise product of their values. Then
multiplication on $`W^{k,p}(\Omega)` is a bounded bilinear map
({forward}`TauCeti.Wkp.bilinOfAeMul`), which is commutative and associative.

This is the generic closed-graph construction {name}`ContinuousLinearMap.bilinOfAeEq` for the value
embedding of $`W^{k,p}(\Omega)` in $`L^p(\Omega)`, which is injective since an element of
$`W^{k,p}(\Omega)` is determined by its value.

## Main declarations

* {forward}`TauCeti.Wkp.bilinOfAeMul`: multiplication on $`W^{k,p}(\Omega)` as a bounded bilinear
  map, characterized by {forward}`TauCeti.Wkp.value_bilinOfAeMul_ae` and
  {forward}`TauCeti.Wkp.eq_bilinOfAeMul_iff`.
* {forward}`TauCeti.Wkp.bilinOfAeMul_comm`, {forward}`TauCeti.Wkp.bilinOfAeMul_assoc`: the product
  is commutative and associative.

The closed-graph construction is that of Tau Ceti contribution
[#1135](https://git.taucetiproject.org/TauCetiProject/TauCeti/pulls/1135),
_multiplication in $`W^{k,p}(\mathbb{R}^n)` for $`p > n` at every order_.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal

namespace TauCeti

namespace Wkp

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ}
  {h : ∀ u w : Wkp mu Omega p k, ∃ z : Wkp mu Omega p k,
    (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x}

include h in
variable (h) in
/-- The closure hypothesis of {forward}`TauCeti.Wkp.bilinOfAeMul`, in the form taken by
{name}`ContinuousLinearMap.bilinOfAeEq`. -/
private theorem exists_valueL_ae_eq_mul (u w : Wkp mu Omega p k) :
    ∃ z : Wkp mu Omega p k, valueL k z =ᵐ[mu.restrict Omega]
      fun x => ContinuousLinearMap.mul ℝ ℝ (valueL k u x) (valueL k w x) := by
  simpa only [valueL_apply, ContinuousLinearMap.mul_apply'] using h u w

variable (k h) in
/-- *Multiplication in $`W^{k,p}(\Omega)`*, as a bounded bilinear map, when $`W^{k,p}(\Omega)` is
closed under pointwise products ({lean}`h`). The value of {forward}`TauCeti.Wkp.bilinOfAeMul`
applied to $`k`, $`h`, $`u` and $`w` is the pointwise product of the values of $`u` and $`w`
({forward}`TauCeti.Wkp.value_bilinOfAeMul_ae`), and this determines it
({forward}`TauCeti.Wkp.eq_bilinOfAeMul_iff`). -/
def bilinOfAeMul : Wkp mu Omega p k →L[ℝ] Wkp mu Omega p k →L[ℝ] Wkp mu Omega p k :=
  ContinuousLinearMap.bilinOfAeEq (ContinuousLinearMap.mul ℝ ℝ) (valueL k) (valueL k)
    (valueL_injective k) (exists_valueL_ae_eq_mul h)

/-- The value of the product {lean}`bilinOfAeMul k h u w` is the pointwise product of the values. -/
theorem value_bilinOfAeMul_ae (u w : Wkp mu Omega p k) :
    (value k (bilinOfAeMul k h u w) : E → ℝ) =ᵐ[mu.restrict Omega]
      fun x => value k u x * value k w x := by
  rw [bilinOfAeMul]
  simpa only [valueL_apply, ContinuousLinearMap.mul_apply'] using
    ContinuousLinearMap.coeFn_bilinOfAeEq (hiZ := valueL_injective k)
      (h := exists_valueL_ae_eq_mul h) u w

/-- The product {lean}`bilinOfAeMul k h u w` is the unique element of $`W^{k,p}(\Omega)` whose value
is the pointwise product of the values of {lean}`u` and {lean}`w`. -/
theorem eq_bilinOfAeMul_iff {u w z : Wkp mu Omega p k} :
    z = bilinOfAeMul k h u w ↔
      (value k z : E → ℝ) =ᵐ[mu.restrict Omega] fun x => value k u x * value k w x := by
  rw [bilinOfAeMul]
  simpa only [valueL_apply, ContinuousLinearMap.mul_apply'] using
    ContinuousLinearMap.eq_bilinOfAeEq_iff (hiZ := valueL_injective k)
      (h := exists_valueL_ae_eq_mul h) (x := u) (y := w) (z := z)

/-- The product {lean}`bilinOfAeMul k h` is commutative. -/
theorem bilinOfAeMul_comm (u w : Wkp mu Omega p k) :
    bilinOfAeMul k h u w = bilinOfAeMul k h w u := by
  refine eq_bilinOfAeMul_iff.2 ?_
  filter_upwards [value_bilinOfAeMul_ae (h := h) u w] with x hx
  rw [hx, mul_comm]

/-- The product {lean}`bilinOfAeMul k h` is associative. -/
theorem bilinOfAeMul_assoc (u w z : Wkp mu Omega p k) :
    bilinOfAeMul k h (bilinOfAeMul k h u w) z = bilinOfAeMul k h u (bilinOfAeMul k h w z) := by
  refine eq_bilinOfAeMul_iff.2 ?_
  filter_upwards [value_bilinOfAeMul_ae (h := h) (bilinOfAeMul k h u w) z,
    value_bilinOfAeMul_ae (h := h) u w, value_bilinOfAeMul_ae (h := h) w z] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, mul_assoc]

end Wkp

end TauCeti
