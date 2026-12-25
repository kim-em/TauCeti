/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicAction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
import scripts.DocRoles

set_option doc.verso true

/-!
# The action of block-diagonal elements on adelic vectors

Let $`E` be a CM field and $`e : n_1 \oplus n_2 \simeq n` a bijection of finite sets, and let
$`s_1`, $`s_2` be signs on $`n_1`, $`n_2`. A block-diagonal element $`g \in G(s)` of the adelic
unitary group is the reindexing ({name}`TauCeti.adelicUnitaryGroup.reindexEquiv`) along $`e` of the
block-diagonal embedding $`\operatorname{diag}(g_1, g_2)`
({name}`TauCeti.adelicUnitaryGroup.sumHom`). Along the splitting
$`\mathbb{A}^{n_1} \times \mathbb{A}^{n_2} \simeq \mathbb{A}^n` ({name}`TauCeti.adelicSplitEquiv`),
such a $`g` acts on the two parts separately, by $`g_1` and by $`g_2`.

## Main results

* {forward}`TauCeti.adelicUnitaryGroup.smul_adelicSplitEquiv_of_blocks`: a block-diagonal element
  acts on the two parts of a vector separately.

## Attribution

This identity is used to port the source's lemma on the product form of $`\omega` (named
omega\_boxProd in the New.Space namespace) from
[src/Lib/Weil/Construction/ProductsAndTransport.lean][ProductsAndTransport] of the community Riemann
Hypothesis repository (https://github.com/leanprover-community/riemann-hypothesis, revision
bc0e48a9c6, Apache 2.0), which descends from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic, PBC).

[ProductsAndTransport]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/Construction/ProductsAndTransport.lean
-/

public section

open NumberField Matrix
open scoped NumberField.AdeleRing

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₁ n₂ : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] {s : n → ℤˣ}
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} {e : n₁ ⊕ n₂ ≃ n} {g : adelicUnitaryGroup E s}
  {g₁ : adelicUnitaryGroup E s₁} {g₂ : adelicUnitaryGroup E s₂}

/-- A block-diagonal element acts on the parts of a vector separately: if $`g \in G(s)` is the
block-diagonal element $`\operatorname{diag}(g_1, g_2)` reindexed along
$`e : n_1 \oplus n_2 \simeq n`, then {lean}`g` moves the vector with parts $`x_1`, $`x_2` to the
vector with parts $`g_1 x_1`, $`g_2 x_2`. -/
theorem smul_adelicSplitEquiv_of_blocks
    (hg : (g : GL n (InfiniteAdeleRing E) × GL n 𝔸ᶠ[E]) =
      reindexEquiv E e (Sum.elim s₁ s₂) (sumHom E s₁ s₂ (g₁, g₂)))
    (x : ((n₁ → InfiniteAdeleRing E) × (n₁ → 𝔸ᶠ[E])) ×
      ((n₂ → InfiniteAdeleRing E) × (n₂ → 𝔸ᶠ[E]))) :
    g • adelicSplitEquiv E e x = adelicSplitEquiv E e (g₁ • x.1, g₂ • x.2) := by
  simp only [smul_def, adelicSplitEquiv_apply, Subgroup.smul_def, Units.smul_def,
    Matrix.smul_eq_mulVec, coe_infinitePart, coe_finitePart, hg, coe_reindexEquiv, coe_sumHom,
    Equiv.coe_reindexGL, coe_fromBlocksGL, submatrix_mulVec_equiv, fromBlocks_mulVec,
    zero_mulVec, add_zero, zero_add, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, Sum.elim_comp_inl, Sum.elim_comp_inr]

end TauCeti.adelicUnitaryGroup
