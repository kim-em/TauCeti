/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import TauCeti.Algebra.Lie.GeneralLinear.Casimir.Relation

import Mathlib.Tactic.Positivity
import scripts.DocRoles

set_option doc.verso true

/-!
# Signature-adjoint representations and inner products of relation Casimir operators

Let $`\mathbb{k}` be $`\mathbb{R}` or $`\mathbb{C}` ({forward_lean}`[RCLike 𝕜]`), $`H` an inner
product space over $`\mathbb{k}`, and $`\rho : gl n \mathbb{k} \to \operatorname{End} \mathbb{k} H`
a representation. A representation satisfies the signed adjoint identity
$`\operatorname{IsSignatureAdjointOn}(\rho, \varepsilon, r)` for a signature
{forward_lean (ns := TauCeti)}`(ε : n → Bool)` on a relation
{forward_lean (ns := TauCeti)}`(r : n → n → Prop)` when, for every pair $`(a, b)` with $`r(a, b)`,
$`\rho(E(a, b))` pairs with $`\rho(E(b, a))` with sign $`+1` within a block
($`\varepsilon a = \varepsilon b`) and $`-1` across blocks ($`\varepsilon a \ne \varepsilon b`):
$`\langle \rho(E(a, b))(v), w \rangle_{\mathbb{k}} = (\text{if } \varepsilon(a) = \varepsilon(b) \text{ then } 1 \text{ else } -1) \cdot \langle v, \rho(E(b, a))(w) \rangle_{\mathbb{k}}`.

Under this signed adjoint pairing,
$`\langle x, \operatorname{glRelationCasimir}(\rho, r)(x) \rangle_{\mathbb{k}}` equals the real
signed sum of squared norms
$`\sum_{a} \sum_{b,\ r(a, b)} (\text{if } \varepsilon(a) = \varepsilon(b) \text{ then } 1 \text{ else } -1) \cdot \|\rho(E(b, a))(x)\|^2`
({forward}`TauCeti.inner_glRelationCasimir`). In particular, when $`r` is supported on noncompact
pairs ($`\varepsilon a \ne \varepsilon b`),
$`\operatorname{re} \langle x, \operatorname{glRelationCasimir}(\rho, r)(x) \rangle_{\mathbb{k}} \le 0`
({forward}`TauCeti.re_inner_glRelationCasimir_nonpos`).

## Main definitions

* {forward}`TauCeti.IsSignatureAdjointOn`: the signed adjoint pairing $`\rho(E(a, b))` vs.
  $`\rho(E(b, a))` with sign $`+1` within a block ($`\varepsilon a = \varepsilon b`) and $`-1`
  across blocks ($`\varepsilon a \ne \varepsilon b`) on pairs satisfying $`r`.

## Main results

* {forward}`TauCeti.inner_glRelationCasimir`: inner-product formula for
  $`\operatorname{glRelationCasimir}(\rho, r)` under
  $`\operatorname{IsSignatureAdjointOn}(\rho, \varepsilon, r)`.
* {forward}`TauCeti.re_inner_glRelationCasimir_nonpos`: nonpositivity of
  $`\operatorname{re} \langle x, \operatorname{glRelationCasimir}(\rho, r)(x) \rangle_{\mathbb{k}}`
  under $`\operatorname{IsSignatureAdjointOn}(\rho, \varepsilon, r)` when $`r` is supported on
  noncompact pairs ($`\varepsilon a \ne \varepsilon b`).

## Provenance

Adapted from the source's inner-product formula for the Casimir operator of a unitary
representation, in the file src/Lib/DiscreteSeries/Rigidity/RepresentationsAndCasimirs.lean of the
grh-lean project
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to
{forward_lean}`[RCLike 𝕜]` and restricted to the pairs in the relation $`r`.
-/

public section

namespace TauCeti

open Finset Matrix
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Signed adjoint pairing for a representation
$`\rho : gl n \mathbb{k} \to \operatorname{End} \mathbb{k} H` with respect to a signature
{lean}`ε : n → Bool` on pairs $`(a, b)` satisfying $`r(a, b)`: $`\rho(E(a, b))` pairs with
$`\rho(E(b, a))` with sign $`+1` within a block ($`\varepsilon a = \varepsilon b`) and $`-1` across
blocks ($`\varepsilon a \ne \varepsilon b`). -/
def IsSignatureAdjointOn (ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H) (ε : n → Bool)
    (r : n → n → Prop) : Prop :=
  ∀ ⦃a b : n⦄, r a b → ∀ v w : H,
    ⟪ρ (single a b 1) v, w⟫_𝕜 =
      (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜

/-- Unfolding lemma for {name}`IsSignatureAdjointOn`. -/
theorem isSignatureAdjointOn_iff {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} :
    IsSignatureAdjointOn ρ ε r ↔
      ∀ ⦃a b : n⦄, r a b → ∀ v w : H,
        ⟪ρ (single a b 1) v, w⟫_𝕜 =
          (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜 :=
  Iff.rfl

/-- Applying {name}`IsSignatureAdjointOn` to a pair satisfying {lean}`r`. -/
theorem IsSignatureAdjointOn.inner_eq {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) {a b : n} (hab : r a b) (v w : H) :
    ⟪ρ (single a b 1) v, w⟫_𝕜 =
      (if ε a = ε b then (1 : 𝕜) else -1) * ⟪v, ρ (single b a 1) w⟫_𝕜 :=
  h hab v w

/-- {name}`IsSignatureAdjointOn` is antimonotone in the relation {lean}`r`. -/
theorem IsSignatureAdjointOn.mono {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r r' : n → n → Prop} (h : IsSignatureAdjointOn ρ ε r) (hrr' : ∀ a b, r' a b → r a b) :
    IsSignatureAdjointOn ρ ε r' :=
  fun _ _ hab ↦ h (hrr' _ _ hab)

/-- If {lean}`ρ` satisfies the signed adjoint pairing {lean}`IsSignatureAdjointOn ρ ε r` (so
$`\rho(E(a, b))` pairs with $`\rho(E(b, a))` with sign $`+1` when $`\varepsilon a = \varepsilon b`
and $`-1` when $`\varepsilon a \ne \varepsilon b`), then {lean}`⟪x, glRelationCasimir ρ r x⟫_𝕜` is
the signed sum of $`\|\rho (E b a) x\|^2` over pairs with $`r(a, b)`. -/
theorem inner_glRelationCasimir {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} [DecidableRel r] (hinner : IsSignatureAdjointOn ρ ε r) (x : H) :
    ⟪x, glRelationCasimir ρ r x⟫_𝕜 =
      RCLike.ofReal (∑ a : n, ∑ b ∈ Finset.univ.filter (r a),
        (if ε a = ε b then (1 : ℝ) else -1) * ‖ρ (single b a 1) x‖ ^ 2) := by
  simp only [glRelationCasimir_apply, inner_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hab : r a b := (Finset.mem_filter.mp hb).2
  rw [← inner_conj_symm, hinner.inner_eq hab, map_mul, inner_self_eq_norm_sq_to_K]
  split_ifs <;> simp

/-- Under the signed adjoint pairing {lean}`IsSignatureAdjointOn ρ ε r` ($`\rho(E(a, b))` pairing
with $`\rho(E(b, a))` with sign $`+1` within a block and $`-1` across blocks), if {lean}`r` is
supported strictly on noncompact pairs ($`\varepsilon a \ne \varepsilon b`), then
{lean}`RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜 ≤ 0`. -/
theorem re_inner_glRelationCasimir_nonpos {ρ : Matrix n n 𝕜 →ₗ⁅𝕜⁆ Module.End 𝕜 H} {ε : n → Bool}
    {r : n → n → Prop} [DecidableRel r] (hinner : IsSignatureAdjointOn ρ ε r)
    (hr : ∀ a b, r a b → ε a ≠ ε b) (x : H) :
    RCLike.re ⟪x, glRelationCasimir ρ r x⟫_𝕜 ≤ 0 := by
  rw [inner_glRelationCasimir hinner, RCLike.ofReal_re]
  refine Finset.sum_nonpos fun a _ ↦ Finset.sum_nonpos fun b hb ↦ ?_
  have hne : ε a ≠ ε b := hr a b (Finset.mem_filter.mp hb).2
  simp only [hne, ↓reduceIte, neg_one_mul, Left.neg_nonpos_iff]
  positivity

end TauCeti
