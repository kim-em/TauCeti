/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.AbsoluteValue.Action
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import scripts.DocRoles

set_option doc.verso true

/-!
# The Galois action on infinite places as an action on absolute values

Mathlib's action of $`\operatorname{Gal}(K/k)` on the infinite places of $`K` is the restriction of
the action of $`K \simeq_{\mathrm{a}[k]} K` on all absolute values of $`K` by
$`\sigma \cdot w = w \circ \sigma^{-1}` ({name}`AbsoluteValue.instMulAction`, for the action
{name}`AlgEquiv.applyMulSemiringAction` of $`K \simeq_{\mathrm{a}[k]} K` on $`K`): the absolute
value underlying $`\sigma \cdot w` is $`\sigma` acting on the absolute value underlying $`w`
({forward}`NumberField.InfinitePlace.coe_smul`).
-/

public section

namespace NumberField.InfinitePlace

/-- Mathlib's action of the Galois group on the infinite places is the restriction of its action on
absolute values. -/
@[simp]
theorem coe_smul {k K : Type*} [Field k] [Field K] [Algebra k K] (σ : K ≃ₐ[k] K)
    (w : InfinitePlace K) :
    (σ • w).val = σ • w.val :=
  rfl

end NumberField.InfinitePlace
