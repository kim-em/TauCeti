/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Ring.QPochhammer.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Submodule.Basic
import TauCeti.LinearAlgebra.Submodule.CardFinrank
import scripts.DocRoles

set_option doc.verso true

/-!
# The q-binomial theorem over the subspaces of a finite vector space

Let $`K` be a finite division ring with {forward_lean}`q = Nat.card K` elements and $`V` a
$`K`-vector space with finitely many subspaces. Grouping the subspaces $`U` of type
{name}`Submodule` $`K` $`V` by dimension $`d = \operatorname{finrank}_K(U)`, counting the
$`d`-dimensional subspaces by the Gaussian binomial coefficient
{name}`TauCeti.card_submodule_finrank_eq_gaussianBinomial`, and applying Cauchy's $`q`-binomial
theorem {name}`TauCeti.prod_one_add_pow_mul_eq_sum_gaussianBinomial` gives, over every commutative
semiring $`R`, $`\sum_{U \le V} q^{\binom{\dim U}{2}} z^{\dim U} = \prod_{i < \dim V} (1 + q^i z)`
({forward}`TauCeti.sum_submodule_pow_choose_mul_pow`).

Over any commutative ring $`R`, specializing $`z = -x` expresses the alternating sum over subspaces
as the finite $`q`-Pochhammer product
$`\operatorname{qPochhammer}(x, q, \operatorname{finrank}_K(V))`
({forward}`TauCeti.sum_submodule_neg_pow_mul_pow_choose`). Transporting along the order isomorphism
{name}`Submodule.mapIic` applied to $`W` yields the corresponding identities summed over the
subspaces $`U \le W` of any subspace $`W` with finitely many submodules
({forward}`TauCeti.sum_submodule_le_pow_choose_mul_pow` and
{forward}`TauCeti.sum_submodule_le_neg_pow_mul_pow_choose`).

## Main results

* {forward}`TauCeti.sum_submodule_pow_choose_mul_pow`: the $`q`-binomial identity summed over all
  subspaces of $`V`, over any commutative semiring $`R`.
* {forward}`TauCeti.sum_submodule_neg_pow_mul_pow_choose`: the alternating $`q`-Pochhammer form over
  any commutative ring $`R`.
* {forward}`TauCeti.sum_submodule_le_pow_choose_mul_pow` and
  {forward}`TauCeti.sum_submodule_le_neg_pow_mul_pow_choose`: the corresponding sums over
  $`\{U \mid U \le W\}` for any submodule $`W` with finitely many submodules.

## Provenance

Adapted and generalized (from $`\mathbb{C}`, {forward_lean}`[Field k]`, and $`n \to k` to arbitrary
{forward_lean}`[CommSemiring R]` / {forward_lean}`[CommRing R]`, {forward_lean}`[DivisionRing K]`
{forward_lean}`[Finite K]`, and arbitrary vector spaces $`V` or submodules $`W` with finitely many
submodules, using {name}`TauCeti.card_submodule_finrank_eq_gaussianBinomial` and Cauchy's
$`q`-binomial theorem) from the source's lemma on the $`q`-binomial identity over submodules in
[grh/src/Lib/General/Combinatorics.lean][Combinatorics] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026 Anthropic,
PBC).

[Combinatorics]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/Combinatorics.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Finset Module

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [Finite K] [AddCommGroup V] [Module K V]

/-- *The $`q`-binomial theorem over subspaces.* For a vector space {lean}`V` with finitely many
subspaces over a finite division ring {lean}`K` with {forward_lean}`q = Nat.card K` elements and any
element {lean}`z` of a commutative semiring {lean}`R`,
$`\sum_{U \le V} q^{\binom{\dim U}{2}} z^{\dim U} = \prod_{i < \dim V} (1 + q^i z)`. -/
theorem sum_submodule_pow_choose_mul_pow {R : Type*} [CommSemiring R]
    [Fintype (Submodule K V)] (z : R) :
    ∑ U : Submodule K V,
        (Nat.card K : R) ^ (finrank K U).choose 2 * z ^ finrank K U =
      ∏ i ∈ range (finrank K V), (1 + (Nat.card K : R) ^ i * z) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Finite V := finite_of_finite_submodule (K := K)
  have hmaps : ∀ U ∈ (univ : Finset (Submodule K V)), finrank K U ∈ range (finrank K V + 1) :=
    fun U _ ↦ mem_range.2 (Nat.lt_succ_of_le (Submodule.finrank_le U))
  rw [← sum_fiberwise_of_maps_to hmaps,
    prod_one_add_pow_mul_eq_sum_gaussianBinomial (Nat.card K : R) z (finrank K V)]
  refine sum_congr rfl fun k _ ↦ ?_
  have hsum :
      ∑ U ∈ univ.filter (fun U : Submodule K V ↦ finrank K U = k),
          ((Nat.card K : R) ^ (finrank K U).choose 2 * z ^ finrank K U) =
        #(univ.filter (fun U : Submodule K V ↦ finrank K U = k)) •
          ((Nat.card K : R) ^ k.choose 2 * z ^ k) :=
    sum_eq_card_nsmul fun U hU ↦ by rw [(mem_filter.1 hU).2]
  have hcard :
      (#(univ.filter (fun U : Submodule K V ↦ finrank K U = k)) : R) =
        gaussianBinomial (Nat.card K : R) (finrank K V) k := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_submodule_finrank_eq_gaussianBinomial k, ← Nat.card_eq_fintype_card]
    simpa only [eq_natCast] using
      map_gaussianBinomial (Nat.castRingHom R) (Nat.card K) (finrank K V) k
  rw [hsum, nsmul_eq_mul, hcard]
  ring

/-- *The $`q`-Pochhammer identity over subspaces.* For a vector space {lean}`V` with finitely many
subspaces over a finite division ring {lean}`K` with {forward_lean}`q = Nat.card K` elements and any
element {lean}`x` of a commutative ring {lean}`R`,
$`\sum_{U \le V} (-x)^{\dim U} q^{\binom{\dim U}{2}} = \operatorname{qPochhammer}(x, q, \dim V)`. -/
theorem sum_submodule_neg_pow_mul_pow_choose {R : Type*} [CommRing R]
    [Fintype (Submodule K V)] (x : R) :
    ∑ U : Submodule K V,
        (-x) ^ finrank K U * (Nat.card K : R) ^ (finrank K U).choose 2 =
      qPochhammer x (Nat.card K : R) (finrank K V) := by
  have h := sum_submodule_pow_choose_mul_pow (K := K) (V := V) (-x)
  rw [qPochhammer_def]
  refine (sum_congr rfl fun U _ ↦ mul_comm _ _).trans (h.trans (prod_congr rfl fun i _ ↦ ?_))
  ring

/-- Submodule-bounded version of {name}`TauCeti.sum_submodule_pow_choose_mul_pow` for any submodule
{lean}`W : Submodule K V` with finitely many submodules (without requiring the ambient space
{lean}`V` to be finite). -/
theorem sum_submodule_le_pow_choose_mul_pow {R : Type*} [CommSemiring R] {W : Submodule K V}
    [Fintype {U : Submodule K V // U ≤ W}] (z : R) :
    ∑ U : {U : Submodule K V // U ≤ W},
        (Nat.card K : R) ^ (finrank K U.val).choose 2 * z ^ finrank K U.val =
      ∏ i ∈ range (finrank K W), (1 + (Nat.card K : R) ^ i * z) := by
  let e : Submodule K W ≃ {U : Submodule K V // U ≤ W} :=
    (Submodule.mapIic W).toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ Set.mem_Iic)
  have : Fintype (Submodule K W) := Fintype.ofEquiv _ e.symm
  rw [← sum_submodule_pow_choose_mul_pow (K := K) (V := W) z]
  refine (Fintype.sum_equiv e _ _ fun U ↦ ?_).symm
  have hval : (e U).val = U.map W.subtype := by
    simp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv, Equiv.subtypeEquivRight_apply_coe,
      Submodule.coe_mapIic_apply]
  rw [hval, Submodule.finrank_map_subtype_eq]

/-- Submodule-bounded $`q`-Pochhammer identity: for any submodule {lean}`W : Submodule K V` with
finitely many submodules over a finite division ring {lean}`K` with {forward_lean}`q = Nat.card K`
elements and {lean}`x` in a commutative ring {lean}`R`,
$`\sum_{U \le W} (-x)^{\dim U} q^{\binom{\dim U}{2}} = \operatorname{qPochhammer}(x, q, \dim W)`.
-/
theorem sum_submodule_le_neg_pow_mul_pow_choose {R : Type*} [CommRing R] {W : Submodule K V}
    [Fintype {U : Submodule K V // U ≤ W}] (x : R) :
    ∑ U : {U : Submodule K V // U ≤ W},
        (-x) ^ finrank K U.val * (Nat.card K : R) ^ (finrank K U.val).choose 2 =
      qPochhammer x (Nat.card K : R) (finrank K W) := by
  have h := sum_submodule_le_pow_choose_mul_pow (K := K) (V := V) (W := W) (-x)
  rw [qPochhammer_def]
  refine (sum_congr rfl fun U _ ↦ mul_comm _ _).trans (h.trans (prod_congr rfl fun i _ ↦ ?_))
  ring

end TauCeti
