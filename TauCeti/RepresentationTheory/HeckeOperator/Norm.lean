/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.RepresentationTheory.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Norm of a double coset operator

Let $`\rho` be a representation of a group $`G` on a seminormed group $`W` and $`K` a subgroup of
$`G`. On a $`K`-invariant vector $`v`, the double coset operator $`[K g K]` is the sum of the
translates $`\rho(q g) v` over $`K / (K \cap g K g^{-1})`
({name}`Representation.doubleCosetOperator_apply_eq_finsum`). If no translate of $`v` is longer than
$`v`, its norm is therefore at most the number of these cosets times $`\|v\|`.

## Main results

* {forward}`Representation.norm_doubleCosetOperator_apply_le`: for $`v \in W^K` with
  $`\|\rho x v\| \le \|v\|` for all $`x`,
  $`\|[K g K] v\| \le \operatorname{card}(K / (K \cap g K g^{-1})) \|v\|`.

## References

* G. Shimura, _Introduction to the arithmetic theory of automorphic functions_, Princeton
  University Press, 1971, ch. 3.
-/

public section

open scoped Pointwise

namespace Representation

variable {A G W : Type*} [CommSemiring A] [Group G] [SeminormedAddCommGroup W] [Module A W]
  {ρ : Representation A G W} {K : Subgroup G} {v : W}

/-- *The norm of $`[K g K] v` is at most the number of cosets times $`\|v\|`.* If {lean}`v` is
{lean}`K`-invariant and $`\|\rho x v\| \le \|v\|` for every $`x`, then the double coset operator, a
sum of $`\operatorname{card}(K / (K \cap g K g^{-1}))` translates of {lean}`v`, satisfies
$`\|[K g K] v\| \le \operatorname{card}(K / (K \cap g K g^{-1})) \cdot \|v\|`. When that index is
infinite both sides are $`0`.
-/
theorem norm_doubleCosetOperator_apply_le (g : G) (hv : v ∈ weightSpace (ρ.comp K.subtype) 1)
    (hρv : ∀ x, ‖ρ x v‖ ≤ ‖v‖) :
    ‖ρ.doubleCosetOperator K g v‖ ≤
      Nat.card (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) * ‖v‖ := by
  rw [doubleCosetOperator_apply_eq_finsum g hv]
  cases finite_or_infinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K) with
  | inl hfin =>
    have := Fintype.ofFinite (K ⧸ (ConjAct.toConjAct g • K).subgroupOf K)
    rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
    calc _ ≤ ∑ _ : K ⧸ (ConjAct.toConjAct g • K).subgroupOf K, ‖v‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ hρv _)
      _ = _ := by simp
  | inr hinf =>
    -- for `v ≠ 0` every term is nonzero, so the sum has infinite support and is `0`
    rcases eq_or_ne v 0 with rfl | hv0
    · simp
    rw [finsum_of_infinite_support (Set.infinite_univ.mono fun q _ ↦ ρ.apply_ne_zero _ hv0),
      norm_zero]
    positivity

end Representation
