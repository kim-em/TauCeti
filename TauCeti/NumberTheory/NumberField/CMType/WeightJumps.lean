/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.AlgebraicWeight.Embedding
public import TauCeti.NumberTheory.NumberField.CMType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Hodge–Tate jumps of unitary weights relative to a CM type

Let $`E` be a field equipped with a CM type $`\Phi` ({name}`TauCeti.CMType` $`E`) and let $`\kappa`
of type {name}`TauCeti.EmbeddingWeight` ({name}`NumberField.InfinitePlace` $`E`) $`N` assign a
dominant weight of $`\operatorname{GL} N` ({forward_lean}`TauCeti.DominantWeight N`) to each
infinite place of $`E`. At a complex embedding $`\sigma`, a ring homomorphism from $`E` to
$`\mathbb{C}` lying over the infinite place $`v` given by {name}`NumberField.InfinitePlace.mk`
applied to $`\sigma`, with dominant weight $`\lambda = \kappa(v)`, the *Hodge–Tate jumps* of
$`\kappa` relative to $`\Phi` ({forward}`TauCeti.CMType.weightJumps`) are defined in terms of
{name}`TauCeti.DominantWeight.hodgeMultiset`:

* the multiset {name}`TauCeti.DominantWeight.hodgeMultiset` of the dual
  {name}`TauCeti.DominantWeight.dual` of $`\lambda`
  ($`= \{ j - \lambda(j) : j \in \operatorname{Fin}(N) \}`) when $`\sigma \in \Phi`,
* the multiset {name}`TauCeti.DominantWeight.hodgeMultiset` of $`\lambda`
  ($`= \{ \lambda(j) + (N - 1 - j) : j \in \operatorname{Fin}(N) \}`) when $`\sigma \notin \Phi`.

Because {name (full := TauCeti.DominantWeight.hodgeMultiset)}`DominantWeight.hodgeMultiset` consists
of $`N` pairwise distinct integers, the $`N` jumps at every embedding are pairwise distinct
({forward}`TauCeti.CMType.nodup_weightJumps`). Replacing $`\sigma` by its complex conjugate
$`\operatorname{star}(\sigma)` — or equivalently passing to the complementary CM type
$`\operatorname{star}(\Phi)` or the contragredient weight the dual
{name}`TauCeti.EmbeddingWeight.dual` of $`\kappa` — sends each jump $`u` to $`N - 1 - u`
({forward}`TauCeti.CMType.weightJumps_star`, {forward}`TauCeti.CMType.weightJumps_dual`,
{forward}`TauCeti.CMType.weightJumps_apply_star`), reflecting conjugate self-duality of the Galois
representations attached to algebraic modular forms on definite unitary groups. Determinant twists
the twist {name}`TauCeti.EmbeddingWeight.twist` of $`\kappa` by $`e` shift the jumps by $`-e` on
$`\Phi` and $`+e` on $`\operatorname{star}(\Phi)`
({forward}`TauCeti.CMType.weightJumps_twist_of_mem`,
{forward}`TauCeti.CMType.weightJumps_twist_of_notMem`), and pulling back along a field embedding
$`f`, a ring homomorphism from $`E_0` to $`E` with the induced CM type
{name}`TauCeti.CMType.induced` of $`\Phi_0` along $`f` simply precomposes with $`\cdot \circ f`
({forward}`TauCeti.CMType.weightJumps_induced`).

## Main definitions

* {forward}`TauCeti.CMType.weightJumps` applied to Φ, κ and σ: the multiset of $`N` Hodge–Tate jumps
  of the weight family $`\kappa` of type {name}`TauCeti.EmbeddingWeight`
  ({name}`NumberField.InfinitePlace` $`E`) $`N` at $`\sigma`, a ring homomorphism from $`E` to
  $`\mathbb{C}` relative to the CM type $`\Phi`.

## Main results

* {forward}`TauCeti.CMType.weightJumps_of_mem`, {forward}`TauCeti.CMType.weightJumps_of_notMem`, and
  {forward}`TauCeti.CMType.mem_weightJumps_of_mem`: unfolding and membership criteria according to
  whether $`\sigma \in \Phi`.
* {forward}`TauCeti.CMType.card_weightJumps`: there are $`N` jumps at every embedding.
* {forward}`TauCeti.CMType.nodup_weightJumps`: the jumps of a dominant weight at every embedding are
  pairwise distinct.
* {forward}`TauCeti.CMType.weightJumps_star`, {forward}`TauCeti.CMType.weightJumps_dual`, and
  {forward}`TauCeti.CMType.weightJumps_apply_star`: conjugate self-duality under passing to
  $`\operatorname{star}(\Phi)`, contragredient duality the dual {name}`TauCeti.EmbeddingWeight.dual`
  of $`\kappa`, and $`\sigma \mapsto \operatorname{star}(\sigma)`.
* {forward}`TauCeti.CMType.weightJumps_twist_of_mem` and
  {forward}`TauCeti.CMType.weightJumps_twist_of_notMem`: effect of a determinant twist
  {name (full := TauCeti.EmbeddingWeight.twist)}`EmbeddingWeight.twist`.
* {forward}`TauCeti.CMType.weightJumps_induced`: compatibility with base change along $`f`, a ring
  homomorphism from $`E_0` to $`E` and the induced CM type {name}`TauCeti.CMType.induced` of
  $`\Phi_0` along $`f`.
* {forward}`TauCeti.CMType.weightJumps_zero`,
  {forward}`TauCeti.CMType.weightJumps_of_rank_one_of_mem`, and
  {forward}`TauCeti.CMType.weightJumps_of_rank_one_of_notMem`: explicit values for the trivial
  weight and in rank $`1`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC), file [src/Lib/GaloisRep/Main/Defs.lean][Defs] (the source's jumps definition, the source's
lemma that the jumps are pairwise distinct), reformulated in terms of {name}`TauCeti.CMType`,
{name}`TauCeti.EmbeddingWeight`, and {name}`TauCeti.DominantWeight.hodgeMultiset` and extended with
duality, determinant-twist, and base-change identities.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[Defs]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/Main/Defs.lean
-/

public section

open NumberField

namespace TauCeti.CMType

variable {E : Type*} [Field E]

open scoped Classical in
/-- The multiset of Hodge–Tate jumps of a dominant unitary weight {lean}`κ` of rank {lean}`N` at a
complex embedding {lean}`σ : E →+* ℂ` relative to a CM type {lean}`Φ`. For $`v` the place
{lean}`InfinitePlace.mk σ` and $`\lambda = \kappa(v)`, the jumps are the multiset
{name}`TauCeti.DominantWeight.hodgeMultiset` of the dual of $`\lambda`,
$`\{ j - \lambda(j) : j \in \operatorname{Fin}(N) \}` when $`\sigma \in \Phi` and the multiset
{name}`TauCeti.DominantWeight.hodgeMultiset` of $`\lambda`,
$`\{ \lambda(j) + (N - 1 - j) : j \in \operatorname{Fin}(N) \}` when $`\sigma \notin \Phi`. -/
noncomputable def weightJumps (Φ : CMType E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E) N) (σ : E →+* ℂ) : Multiset ℤ :=
  if σ ∈ Φ then (κ (InfinitePlace.mk σ)).dual.hodgeMultiset
  else (κ (InfinitePlace.mk σ)).hodgeMultiset

/-- At an embedding $`\sigma \in \Phi`, the jumps are
{lean}`(κ (InfinitePlace.mk σ)).dual.hodgeMultiset`. -/
theorem weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).dual.hodgeMultiset := by
  simp [weightJumps, hσ]

/-- At an embedding $`\sigma \notin \Phi`, the jumps are
{lean}`(κ (InfinitePlace.mk σ)).hodgeMultiset`. -/
theorem weightJumps_of_notMem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = (κ (InfinitePlace.mk σ)).hodgeMultiset := by
  simp [weightJumps, hσ]

/-- There are {lean}`N` Hodge–Tate jumps (counted with multiplicity) at every embedding. -/
@[simp]
theorem card_weightJumps (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).card = N := by
  unfold weightJumps
  split_ifs <;> simp

/-- *Distinctness of Hodge–Tate jumps.* The {lean}`N` jumps of any dominant weight {lean}`κ` at any
complex embedding {lean}`σ` are pairwise distinct. -/
theorem nodup_weightJumps (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (Φ.weightJumps κ σ).Nodup := by
  unfold weightJumps
  split_ifs <;> exact DominantWeight.nodup_hodgeMultiset _

/-- Explicit membership criterion for {lean}`Φ.weightJumps κ σ` when $`\sigma \in \Phi`. -/
theorem mem_weightJumps_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) {u : ℤ} :
    u ∈ Φ.weightJumps κ σ ↔ ∃ j : Fin N, (j : ℤ) - (κ (InfinitePlace.mk σ)).val j = u := by
  rw [Φ.weightJumps_of_mem κ hσ, DominantWeight.mem_hodgeMultiset]
  refine Fin.revPerm.exists_congr fun j ↦ ?_
  rw [Fin.revPerm_apply, DominantWeight.hodgeShift_dual_apply, DominantWeight.hodgeShift_apply]
  omega

/-- Passing to the complementary CM type {lean}`star Φ` has the same effect as conjugating
{lean}`σ`. -/
@[simp]
theorem weightJumps_star (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) : (star Φ).weightJumps κ σ = Φ.weightJumps κ (star σ) := by
  classical
  simp [weightJumps, mem_star, star_mem_iff, InfinitePlace.mk_conjugate_eq]

/-- Passing to the contragredient weight {lean}`κ.dual` swaps the jumps at {lean}`σ` and
{lean}`star σ`. -/
@[simp]
theorem weightJumps_dual (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) :
    Φ.weightJumps κ.dual σ = Φ.weightJumps κ (star σ) := by
  rw [← Φ.weightJumps_star]
  unfold weightJumps
  by_cases hσ : σ ∈ Φ <;> simp [mem_star, hσ]

/-- Conjugate self-duality of jumps: replacing {lean}`σ` by {lean}`star σ` sends every jump $`u` to
$`N - 1 - u`. -/
theorem weightJumps_apply_star (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (σ : E →+* ℂ) :
    Φ.weightJumps κ (star σ) = (Φ.weightJumps κ σ).map fun u ↦ (N : ℤ) - 1 - u := by
  rw [← Φ.weightJumps_dual]
  unfold weightJumps
  split_ifs <;> simp [DominantWeight.hodgeMultiset_dual]

/-- Determinant twist at an embedding $`\sigma \in \Phi`: twisting {lean}`κ` by {lean}`e` translates
every jump at {lean}`σ` by {lean}`-e (InfinitePlace.mk σ)`. -/
theorem weightJumps_twist_of_mem (Φ : CMType E) {N : ℕ} (κ : EmbeddingWeight (InfinitePlace E) N)
    (e : InfinitePlace E → ℤ) {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps (κ.twist e) σ =
      (Φ.weightJumps κ σ).map (· - e (InfinitePlace.mk σ)) := by
  simp [weightJumps_of_mem, hσ, sub_eq_add_neg]

/-- Determinant twist at an embedding $`\sigma \notin \Phi`: twisting {lean}`κ` by {lean}`e`
translates every jump at {lean}`σ` by +{lean}`e (InfinitePlace.mk σ)`. -/
theorem weightJumps_twist_of_notMem (Φ : CMType E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E) N) (e : InfinitePlace E → ℤ) {σ : E →+* ℂ}
    (hσ : σ ∉ Φ) :
    Φ.weightJumps (κ.twist e) σ =
      (Φ.weightJumps κ σ).map (· + e (InfinitePlace.mk σ)) := by
  simp [weightJumps_of_notMem, hσ]

/-- Base change along a field embedding {lean}`f : E₀ →+* E`: the jumps of the pulled-back weight
relative to the induced CM type {lean}`Φ₀.induced f` at {lean}`σ` are the jumps of {lean}`κ`
relative to {lean}`Φ₀` at {lean}`σ.comp f`. -/
@[simp]
theorem weightJumps_induced {E₀ : Type*} [Field E₀] (Φ₀ : CMType E₀) (f : E₀ →+* E) {N : ℕ}
    (κ : EmbeddingWeight (InfinitePlace E₀) N) (σ : E →+* ℂ) :
    (Φ₀.induced f).weightJumps (fun w ↦ κ (w.comap f)) σ = Φ₀.weightJumps κ (σ.comp f) := by
  classical
  simp [weightJumps, mem_induced, InfinitePlace.comap_mk]

/-- The trivial weight $`0` of rank {lean}`N` has jumps $`\{0, 1, \ldots, N - 1\}` at every
embedding. -/
@[simp]
theorem weightJumps_zero (Φ : CMType E) (N : ℕ) (σ : E →+* ℂ) :
    Φ.weightJumps (0 : EmbeddingWeight (InfinitePlace E) N) σ =
      (Multiset.range N).map (Nat.cast : ℕ → ℤ) := by
  simp [weightJumps]

/-- In rank $`1`, at an embedding $`\sigma \in \Phi` the jumps form the singleton
$`\{-\kappa(v)(0)\}`. -/
theorem weightJumps_of_rank_one_of_mem (Φ : CMType E) (κ : EmbeddingWeight (InfinitePlace E) 1)
    {σ : E →+* ℂ} (hσ : σ ∈ Φ) :
    Φ.weightJumps κ σ = {-(κ (InfinitePlace.mk σ)).val 0} := by
  simp [Φ.weightJumps_of_mem _ hσ, DominantWeight.hodgeMultiset_fin_one]

/-- In rank $`1`, at an embedding $`\sigma \notin \Phi` the jumps form the singleton
$`\{\kappa(v)(0)\}`. -/
theorem weightJumps_of_rank_one_of_notMem (Φ : CMType E) (κ : EmbeddingWeight (InfinitePlace E) 1)
    {σ : E →+* ℂ} (hσ : σ ∉ Φ) :
    Φ.weightJumps κ σ = {(κ (InfinitePlace.mk σ)).val 0} := by
  rw [Φ.weightJumps_of_notMem _ hσ, DominantWeight.hodgeMultiset_fin_one]

end TauCeti.CMType
