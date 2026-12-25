/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
import TauCeti.NumberTheory.NumberField.CMField.IntegralNormOne
import TauCeti.NumberTheory.NumberField.Cyclotomic.ConjugateQuotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Unit quotients and the labelled embeddings of the cyclotomic host

Every root of unity $`y` of the host $`E = K(\zeta)` is $`u / \operatorname{conj}(u)` for a unit
$`u` of $`\mathcal{O}_E` whose product over the labelled embeddings
{name}`TauCeti.OneSidedBound.Parameters.hostEmbedding` of $`P` at $`s` and $`v` is $`1`. This is the
unit condition on $`E` under which a splitting character with the prescribed archimedean phase
exists.

## Main results

* {forward}`TauCeti.OneSidedBound.Parameters.pow_q₁_eq_one_of_isOfFinOrder`: every root of unity of
  the host is a $`q_1`th root of unity.
* {forward}`TauCeti.OneSidedBound.Parameters.prod_hostEmbedding_eq_norm`: the product of the
  labelled embeddings of $`x` is the norm of $`x` to the imaginary quadratic base.
* {forward}`TauCeti.OneSidedBound.Parameters.exists_unit_prod_hostEmbedding_eq_one_and_div_complexConj_eq`:
  every root of unity $`y` of the host is $`u / \operatorname{conj}(u)` for a unit $`u` with
  $`\prod_v \operatorname{hostEmbedding}_P(s, v)(u) = 1`.

## Provenance

* The condition is that of the source's unit lemma for its parameters (a unit whose product over the
  embeddings $`\varphi` is $`1` and with prescribed $`u \cdot u^*`) in
  [New/Derivatives/Field/WeilData.lean][WeilData] of
  [lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit [72fead1][grhlean-72fead1]
  (Apache 2.0, Copyright 2026 Anthropic, PBC), restated for the labelled embeddings of the actual
  host.
* sqrt-of-2, [Tau Ceti PR #49070](https://github.com/TauCetiProject/TauCeti/pull/49070):
  earlier formalization of this unit-quotient condition, whose approach is followed here.

[WeilData]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Field/WeilData.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open IsCyclotomicExtension NumberField

namespace TauCeti.OneSidedBound.Parameters

variable (P : Parameters) (s : ℕ)

/-- Every root of unity of the host is a $`q_1(s)`th root of unity. -/
theorem pow_q₁_eq_one_of_isOfFinOrder {y : P.hostField s} (hy : IsOfFinOrder y) :
    y ^ P.q₁ s = 1 := by
  obtain ⟨hint, hc⟩ := IsCMField.isOfFinOrder_iff_isIntegral_and_mul_complexConj_eq_one.mp hy
  obtain ⟨k, -, rfl⟩ := P.exists_hostRoot_pow_eq_of_isIntegral_of_mul_complexConj_eq_one s hint hc
  rw [pow_right_comm, (P.isPrimitiveRoot_hostRoot s).pow_eq_one, one_pow]

/-- The product of the labelled embeddings $`\operatorname{hostEmbedding}_P(s, v)` of a host element
is its norm to the imaginary quadratic base. -/
theorem prod_hostEmbedding_eq_norm (x : P.hostField s) :
    ∏ v, P.hostEmbedding s v x = ((Algebra.norm P.baseField x : P.baseField) : ℂ) := by
  rw [Fintype.prod_bijective _ (P.hostEmbedding_bijective s) _ (fun σ ↦ σ x) fun _ ↦ rfl,
    ← Algebra.norm_eq_prod_embeddings]
  -- `algebraMap K ℂ` is the inclusion of the intermediate field `K ≤ ℂ`
  rfl

/-- $`q_1(s)` is not a prime power, since $`6` divides $`1680`, which divides it. -/
private theorem not_isPrimePow_q₁ : ¬ IsPrimePow (P.q₁ s) := fun h ↦
  (by decide : ¬ IsPrimePow 6)
    (h.dvd (((by decide : 6 ∣ 1680).trans P.dvd_q₀).trans (P.q₀_dvd_q₁ s)) (by decide))

/-- Every root of unity {lean}`y` of the host is $`u / \operatorname{conj}(u)` for a unit $`u` of
its ring of integers whose product over the labelled embeddings
{name}`TauCeti.OneSidedBound.Parameters.hostEmbedding` of $`P` at $`s` and $`v` is $`1`. -/
theorem exists_unit_prod_hostEmbedding_eq_one_and_div_complexConj_eq {y : P.hostField s}
    (hy : IsOfFinOrder y) :
    ∃ u : (𝓞 (P.hostField s))ˣ, ∏ v, P.hostEmbedding s v (u : P.hostField s) = 1 ∧
      (u : P.hostField s) / IsCMField.complexConj (P.hostField s) u = y := by
  obtain ⟨u, hu, hquot⟩ := IsCMField.exists_unit_norm_eq_one_and_div_complexConj_eq
    (P.irreducible_cyclotomic_baseField s) (P.four_dvd_q₀.trans (P.q₀_dvd_q₁ s))
    (P.not_isPrimePow_q₁ s) (P.pow_q₁_eq_one_of_isOfFinOrder s hy)
  refine ⟨u, ?_, hquot⟩
  rw [prod_hostEmbedding_eq_norm, hu, OneMemClass.coe_one]

end TauCeti.OneSidedBound.Parameters
