/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.ZMod.PrimitiveRoot
import scripts.DocRoles

set_option doc.verso true

/-!
# Primitive roots modulo $`p` congruent to $`1` modulo $`N` in $`\mathbb{Z}_p`-algebras

Given a prime $`p` and a natural number $`N` coprime to $`p`,
{name}`Nat.Coprime.exists_modEq_one_isPrimitiveRoot` lifts a primitive $`(p - 1)`-st root of unity
in {forward_lean}`ZMod p` to a natural number {forward_lean}`a ≡ 1 [MOD N]` coprime to $`p`.

Consequently, for any ring $`R` equipped with a $`\mathbb{Z}_p`-algebra structure, $`(a : R)^k - 1`
is a unit in $`R` for every $`k : \mathbb{N}` not divisible by $`p - 1`
({forward}`Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one`).

## Main results

* {forward}`Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one`: for a prime $`p` coprime to
  $`N` and any $`\mathbb{Z}_p`-algebra $`R`, there is $`a : \mathbb{N}` with
  {forward_lean}`a ≡ 1 [MOD N]`, {forward_lean}`Nat.Coprime p a`, and {name}`IsUnit`
  $`(a : R)^k - 1` for all $`k : \mathbb{N}` with $`\neg (p - 1) \mid k`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
src/Lib/Cyclotomic/Kolyvagin/ReciprocityComponentBounds.lean
({forward (full := Nat.Coprime.exists_modEq_one_forall_isUnit_pow_sub_one)}`exists_modEq_one_forall_isUnit_pow_sub_one`).
-/

public section

namespace Nat.Coprime

/-- For a prime {lean}`p` coprime to {lean}`N` and any $`\mathbb{Z}_p`-algebra {lean}`R`, there
exists $`a : \mathbb{N}` congruent to $`1` modulo {lean}`N` and coprime to {lean}`p` such that
$`(a : R)^k - 1` is a unit in {lean}`R` for every $`k : \mathbb{N}` not divisible by $`p - 1`. -/
theorem exists_modEq_one_forall_isUnit_pow_sub_one {p N : ℕ} [Fact p.Prime]
    {R : Type*} [Ring R] [Algebra ℤ_[p] R] (hN : p.Coprime N) :
    ∃ a : ℕ, a ≡ 1 [MOD N] ∧ p.Coprime a ∧
      ∀ k : ℕ, ¬ (p - 1) ∣ k → IsUnit ((a : R) ^ k - 1) := by
  obtain ⟨a, ha, hpa, hb⟩ := Nat.Coprime.exists_modEq_one_isPrimitiveRoot hN
  refine ⟨a, ha, hpa, fun k hk ↦ ?_⟩
  have h_unit : IsUnit ((a : ℤ_[p]) ^ k - 1) :=
    .of_map PadicInt.toZMod _ (by
      simpa [sub_eq_zero] using (hb.pow_eq_one_iff_dvd k).not.2 hk)
  simpa using h_unit.map (algebraMap ℤ_[p] R)

end Nat.Coprime
