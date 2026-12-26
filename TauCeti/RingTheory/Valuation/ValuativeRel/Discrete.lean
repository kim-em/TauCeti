/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic
import TauCeti.Algebra.Order.GroupWithZero.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility rigidity in discrete archimedean value groups

In a discrete valuative relation ({name}`ValuativeRel.IsDiscrete`), every value strictly below $`1`
lies at or below {name}`ValuativeRel.uniformizer` $`R`, which is $`< 1`. When the value group is
also archimedean ({name}`MulArchimedean`
({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R`), in particular when
{name}`ValuativeRel.IsRankLeOne` $`R` holds), high powers of $`\operatorname{uniformizer}(R)`
eventually drop below any given nonzero value. Consequently, by
{name}`TauCeti.eq_one_of_forall_exists_le_pow_eq`, no nonzero value other than $`1` can be a $`k`-th
power for arbitrarily large $`k : \mathbb{N}`.

In valuation theory this rules out nontrivial discrete archimedean valuations on elements admitting
roots of arbitrarily large degree: over a Henselian valued field $`K`, every element $`1 + m` with
$`m \in \mathcal{m}[K]` admits $`k`-th roots for all $`k` invertible in $`\mathcal{O}[K]`, in
particular for arbitrarily large primes $`k`.

## Main results

* {forward}`ValuativeRel.ValueGroupWithZero.eq_one_of_forall_exists_le_pow_eq`: in
  {name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R` with
  {name (full := ValuativeRel.IsDiscrete)}`IsDiscrete` $`R` and {name}`MulArchimedean`
  ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R`), a nonzero element
  that is a $`k`-th power for arbitrarily large $`k : \mathbb{N}` equals $`1`.
* {forward}`ValuativeRel.valuation_eq_one_of_forall_exists_le_pow_eq`: the corresponding statement
  for ring elements of nonzero valuation.
-/

public section

namespace ValuativeRel

namespace ValueGroupWithZero

variable {R : Type*} [Semiring R] [ValuativeRel R] [IsDiscrete R]
  [MulArchimedean (ValueGroupWithZero R)]

/-- *No nontrivial arbitrarily divisible values in a discrete archimedean value group.* In a
semiring {lean}`R` with {name (full := ValuativeRel.IsDiscrete)}`IsDiscrete` $`R` and
{name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R`),
if a nonzero {lean}`γ : ValueGroupWithZero R` is a $`k`-th power for arbitrarily large
$`k : \mathbb{N}`, then $`\gamma = 1`. -/
theorem eq_one_of_forall_exists_le_pow_eq {γ : ValueGroupWithZero R} (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ δ : ValueGroupWithZero R, δ ^ k = γ) :
    γ = 1 :=
  TauCeti.eq_one_of_forall_exists_le_pow_eq
    ⟨uniformizer R, uniformizer_lt_one, fun _ ↦ le_uniformizer_iff.mpr⟩ hγ h

end ValueGroupWithZero

section Ring

variable {R : Type*} [Ring R] [ValuativeRel R] [IsDiscrete R]
  [MulArchimedean (ValueGroupWithZero R)]

/-- In a ring {lean}`R` with {name (full := ValuativeRel.IsDiscrete)}`IsDiscrete` $`R` and
{name}`MulArchimedean` ({name (full := ValuativeRel.ValueGroupWithZero)}`ValueGroupWithZero` $`R`),
if $`x : R` has nonzero valuation and is a $`k`-th power in {lean}`R` for arbitrarily large
$`k : \mathbb{N}`, then {lean}`valuation R x = 1`. -/
theorem valuation_eq_one_of_forall_exists_le_pow_eq {x : R} (hx : valuation R x ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ y : R, y ^ k = x) :
    valuation R x = 1 :=
  ValueGroupWithZero.eq_one_of_forall_exists_le_pow_eq hx fun n ↦ by
    obtain ⟨k, hkn, y, hy⟩ := h n
    exact ⟨k, hkn, valuation R y, by rw [← map_pow, hy]⟩

end Ring

end ValuativeRel
