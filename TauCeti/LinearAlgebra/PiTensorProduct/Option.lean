/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Logic.Equiv.Option
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting off one factor of an {name}`Option`-indexed tensor product

A tensor product indexed by {forward_lean}`Option α` is the tensor product of the factors indexed by
$`\alpha` with the factor at {name}`none`:

```
⨂ₒ Pₒ ≃ (⨂ᵢ P (some i)) ⊗ P none,     ⨂ₜ mₒ ↦ (⨂ₜ m (some i)) ⊗ₜ m none.
```

This is the inductive step in constructions by induction on a finite index type, such as
{name (scope := "TauCeti.LinearAlgebra.PiTensorProduct.Sigma")}`PiTensorProduct.sigmaEquiv` and
{name (scope := "TauCeti.LinearAlgebra.PiTensorProduct.TensorProduct")}`PiTensorProduct.tensorDistribEquiv`.

## Main definitions

* {forward}`PiTensorProduct.optionEquiv`: splitting off the factor at {name}`none` of a tensor
  product indexed by {forward_lean}`Option α`.

## Main results

* {forward}`PiTensorProduct.optionEquiv_tprod` and {forward}`PiTensorProduct.optionEquiv_symm_tmul`:
  the formula on pure tensors in both directions.
-/

public section

open scoped TensorProduct

namespace PiTensorProduct

universe u v x

variable {R : Type u} [CommSemiring R]

/-- A tensor product indexed by {lean}`Option α` is the tensor product of the factors indexed by
{lean}`α` with the factor at {name}`none`. -/
noncomputable def optionEquiv {α : Type x} (P : Option α → Type v)
    [∀ o, AddCommMonoid (P o)] [∀ o, Module R (P o)] :
    (⨂[R] o, P o) ≃ₗ[R] (⨂[R] i : α, P (some i)) ⊗[R] P none :=
  (reindex R P (Equiv.optionEquivSumPUnit.{x, x} α)).trans
    ((tmulEquivDep R (fun z ↦ P ((Equiv.optionEquivSumPUnit.{x, x} α).symm z))).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R _) (subsingletonEquiv PUnit.unit)))

/-- Splitting off the factor at {name}`none` of a pure tensor. -/
@[simp]
theorem optionEquiv_tprod {α : Type x} (P : Option α → Type v)
    [∀ o, AddCommMonoid (P o)] [∀ o, Module R (P o)] (m : ∀ o, P o) :
    optionEquiv P (tprod R m) = tprod R (fun i ↦ m (some i)) ⊗ₜ m none := by
  simp only [optionEquiv, LinearEquiv.trans_apply, reindex_tprod, tmulEquivDep_symm_apply]
  exact (TensorProduct.congr_tmul _ _ _ _).trans
    (congrArg _ (subsingletonEquiv_apply_tprod PUnit.unit _))

/-- Reattaching the factor at {name}`none` to a pure tensor: the factors $`f(i)` and {lean}`y` are
assembled into the family {lean}`(Option.rec y f : ∀ o, P o)` indexed by {lean}`Option α`. -/
@[simp]
theorem optionEquiv_symm_tmul {α : Type x} (P : Option α → Type v)
    [∀ o, AddCommMonoid (P o)] [∀ o, Module R (P o)] (f : ∀ i, P (some i)) (y : P none) :
    (optionEquiv P).symm (tprod R f ⊗ₜ y) = tprod R (Option.rec y f) := by
  rw [LinearEquiv.symm_apply_eq, optionEquiv_tprod]

end PiTensorProduct
