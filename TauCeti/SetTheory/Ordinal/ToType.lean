/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inclusions between the canonical well-orders of ordinals

For ordinals $`o_1 \le o_2`, every ordinal below $`o_1` is below $`o_2`, which gives an order
embedding {forward_lean}`(o₁ : Ordinal).ToType ↪o (o₂ : Ordinal).ToType` of the canonical
well-orders.

## Main definitions

* {forward}`TauCeti.toTypeOrderEmbeddingOfLE`: the order embedding
  {forward_lean}`(o₁ : Ordinal).ToType ↪o (o₂ : Ordinal).ToType` for $`o_1 \le o_2`.

## Main results

* {forward}`TauCeti.toOrd_toTypeOrderEmbeddingOfLE`: the embedding preserves the ordinal represented
  by each element.
-/

public section

universe u

open Ordinal

namespace TauCeti

variable {o₁ o₂ : Ordinal.{u}}

/-- For $`o_1 \le o_2`, the order embedding {lean}`o₁.ToType ↪o o₂.ToType` sending the element
representing an ordinal $`a < o_1` to the element representing $`a < o_2`. -/
noncomputable def toTypeOrderEmbeddingOfLE (h : o₁ ≤ o₂) : o₁.ToType ↪o o₂.ToType :=
  OrderEmbedding.ofStrictMono
    (fun a => ToType.mk ⟨(ToType.toOrd a).val, (ToType.toOrd a).property.trans_le h⟩)
    fun _ _ hxy => ToType.mk.strictMono (Subtype.mk_lt_mk.2 (ToType.mk.symm.strictMono hxy))

/-- {name}`toTypeOrderEmbeddingOfLE` preserves the ordinal represented by each element. -/
@[simp]
theorem toOrd_toTypeOrderEmbeddingOfLE (h : o₁ ≤ o₂) (a : o₁.ToType) :
    (ToType.toOrd (toTypeOrderEmbeddingOfLE h a) : Ordinal) = ToType.toOrd a :=
  congrArg Subtype.val (ToType.mk.symm_apply_apply _)

end TauCeti
