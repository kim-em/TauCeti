/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Data.Matrix.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix-weighted translation operators

Given translations $`tr : \alpha \to G \to G`, coefficient matrices
$`A : \alpha \to \operatorname{Matrix}(\iota, \iota, k)` and a finite set $`s` of indices, the
operator {forward}`TauCeti.matrixTranslateOp` applied to $`s`, $`tr` and $`A` on functions
$`G \times \iota \to k` sends $`\varphi` to
$`(g, i) \mapsto \sum_{u \in s} \sum_{b} A(u, i, b) \cdot \varphi(tr(u, g), b)`. This is the shape
of a Hecke operator acting on vector-valued functions, with $`A(u)` the coefficient matrix of the
coset representative $`u`.

## Main results

* {forward}`TauCeti.matrixTranslateOp`: the matrix-weighted translation endomorphism of
  $`G \times \iota \to k`.
* {forward}`TauCeti.matrixTranslateOp_eq_smul_of_intertwine`: if $`M` intertwines $`A` with $`\rho`
  and $`\sum_{u \in s} f(tr(u, g)) = \mu \cdot f(g)`, then
  $`(g, i) \mapsto (M \mathbin{*_v} (\rho(g) \mathbin{*_v} f(g)))_i` lies in the $`\mu`-eigenspace
  of {forward}`TauCeti.matrixTranslateOp` applied to $`s`, $`tr` and $`A`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), the source's lemma on the existence of a $`p`-adic model with a Hecke contraction in
[src/Lib/GaloisRep/WeightCongruence.lean][WeightCongruence]. Ports the approach of @weiwensangsang,
[Tau Ceti PR #54323](https://github.com/TauCetiProject/TauCeti/pull/54323).

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[WeightCongruence]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/WeightCongruence.lean
-/

public section

namespace TauCeti

open Matrix Finset

variable {k G ι α : Type*} [CommSemiring k] [Fintype ι]

/-- The {lean}`k`-linear endomorphism of $`G \times \iota \to k` summing matrix-weighted translates,
$`(g, i) \mapsto \sum_{u \in s} \sum_{b} A(u, i, b) \cdot \varphi(tr(u, g), b)`. -/
noncomputable def matrixTranslateOp (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k) :
    Module.End k (G × ι → k) :=
  ∑ u ∈ s, LinearMap.pi fun z : G × ι ↦ ∑ b : ι, A u z.2 b • LinearMap.proj (tr u z.1, b)

@[simp]
theorem matrixTranslateOp_apply (s : Finset α) (tr : α → G → G) (A : α → Matrix ι ι k)
    (φ : G × ι → k) (z : G × ι) :
    matrixTranslateOp s tr A φ z = ∑ u ∈ s, ∑ b : ι, A u z.2 b * φ (tr u z.1, b) := by
  simp [matrixTranslateOp]

/-- *Intertwining eigenspace identity.* If $`A(u) \cdot M \cdot \rho(tr(u, g)) = M \cdot \rho(g)`
for all $`u \in s` and $`g`, and $`\sum_{u \in s} f(tr(u, g)) = \mu \cdot f(g)`, then the twisted
function $`F : (g, i) \mapsto (M \mathbin{*_v} (\rho(g) \mathbin{*_v} f(g)))_i` satisfies the
eigenvector equation $`T F = \mu \cdot F` for $`T` = {lean}`matrixTranslateOp s tr A`: it lies in
the {lean}`μ`-eigenspace of $`T`, and may be zero. -/
theorem matrixTranslateOp_eq_smul_of_intertwine {ι' : Type*} [Fintype ι'] (s : Finset α)
    (tr : α → G → G) (A : α → Matrix ι ι k) (M : Matrix ι ι' k) (ρ : G → Matrix ι' ι' k)
    (f : G → ι' → k) (μ : k) (hM : ∀ u ∈ s, ∀ g, A u * M * ρ (tr u g) = M * ρ g)
    (hf : ∀ g, ∑ u ∈ s, f (tr u g) = μ • f g) :
    matrixTranslateOp s tr A (fun z : G × ι ↦ (M *ᵥ (ρ z.1 *ᵥ f z.1)) z.2) =
      μ • fun z : G × ι ↦ (M *ᵥ (ρ z.1 *ᵥ f z.1)) z.2 := by
  ext ⟨g, i⟩
  rw [matrixTranslateOp_apply]
  calc _ = ∑ u ∈ s, (M *ᵥ (ρ g *ᵥ f (tr u g))) i := sum_congr rfl fun u hu ↦ by
          rw [← mulVec_apply_eq_sum]
          simp only [mulVec_mulVec, ← Matrix.mul_assoc, hM u hu g]
    _ = _ := by
      rw [← Finset.sum_apply, ← mulVec_sum, ← mulVec_sum, hf g, mulVec_smul, mulVec_smul]
      rfl

end TauCeti
