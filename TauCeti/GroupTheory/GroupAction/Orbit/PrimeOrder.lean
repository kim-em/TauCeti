/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import TauCeti.GroupTheory.OrderOfElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orbits of cyclic and prime-order group actions

Let a monoid $`G` act on a type $`X`. If $`\sigma : G` generates $`G` as a monoid
(its {name}`Submonoid.powers` submonoid is $`\top`), then the powers of $`\sigma` sweep out each
orbit: this gives an orbit induction principle along $`\sigma`, and $`\sigma` fixes $`x` exactly
when the orbit of $`x` is $`\{x\}`. For a group $`G` the exponent can be taken below
{forward_lean}`Nat.card G`. When {forward_lean}`Nat.card G` is prime, every $`\sigma \ne 1` is such
a generator ({name}`powers_eq_top_of_prime_card`), and every orbit has $`1` or
{forward_lean}`Nat.card G` elements; this is how a Galois group of prime degree acts on the primes
above a prime.

## Main results

* {forward}`MulAction.induction_on_orbit_of_powers_eq_top`: orbit induction along $`\sigma`.
* {forward}`MulAction.smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top`:
  $`\sigma \cdot x = x \iff \operatorname{orbit}(G, x) = \{x\}`.
* {forward}`MulAction.exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit`: in a group, powers
  $`\sigma^k` with {forward_lean}`k < Nat.card G` act transitively on each orbit.
* {forward}`MulAction.stabilizer_eq_bot_of_prime_card_of_smul_ne`: a prime-order group acts freely
  on the orbit of a moved point.
* {forward}`MulAction.natCard_orbit_eq_card_of_prime_card_of_smul_ne`,
  {forward}`MulAction.natCard_orbit_eq_one_or_eq_card_of_prime_card`: orbits of a prime-order group
  have $`1` or {forward_lean}`Nat.card G` elements.

## Attribution

Generalizes the group-theoretic part of the source's orbit induction lemma for finite places along
comap, adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean][PrimeDegreeTransfer]. Follows the earlier
Tau Ceti formalization of this orbit API by @weiwensangsang in Tau Ceti PR #53318.

[PrimeDegreeTransfer]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean
-/

public section

namespace MulAction

variable {G X : Type*}

section Monoid

variable [Monoid G] [MulAction G X]

/-- Orbit induction along a monoid generator {lean}`σ` of {lean}`G`: a property of {lean}`x` that
passes from each point $`u` of the orbit of {lean}`x` to $`\sigma \cdot u` holds on the whole orbit.
-/
@[elab_as_elim]
theorem induction_on_orbit_of_powers_eq_top {σ : G} (hσ : Submonoid.powers σ = ⊤)
    {motive : X → Prop} {x : X} (y : X) (hy : y ∈ orbit G x) (hx : motive x)
    (h_smul : ∀ u ∈ orbit G x, motive u → motive (σ • u)) : motive y := by
  obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ ▸ Submonoid.mem_top τ)
  clear hy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    simpa [pow_succ', mul_smul] using h_smul (σ ^ n • x) (mem_orbit x (σ ^ n)) ih

/-- A monoid generator {lean}`σ` of {lean}`G` fixes {lean}`x` exactly when the orbit of {lean}`x` is
$`\{x\}`. -/
theorem smul_eq_self_iff_orbit_eq_singleton_of_powers_eq_top {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x : X} :
    σ • x = x ↔ orbit G x = {x} := by
  refine ⟨fun h ↦ Set.eq_singleton_iff_unique_mem.2 ⟨mem_orbit_self x, fun y hy ↦ ?_⟩,
    fun h ↦ Set.mem_singleton_iff.1 (h ▸ mem_orbit x σ)⟩
  exact induction_on_orbit_of_powers_eq_top hσ (motive := (· = x)) y hy rfl fun _ _ hu ↦ hu ▸ h

end Monoid

variable [Group G] [MulAction G X]

/-- In a group {lean}`G` generated as a monoid by {lean}`σ` (hence finite), the powers $`\sigma^k`
with {forward_lean}`k < Nat.card G` carry {lean}`x` to every point of its orbit. -/
theorem exists_pow_smul_eq_of_powers_eq_top_of_mem_orbit {σ : G}
    (hσ : Submonoid.powers σ = ⊤) {x y : X} (hy : y ∈ orbit G x) :
    ∃ k < Nat.card G, σ ^ k • x = y := by
  have := TauCeti.finite_of_powers_eq_top hσ
  obtain ⟨τ, rfl⟩ := mem_orbit_iff.mp hy
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ ▸ Submonoid.mem_top τ)
  exact ⟨n % Nat.card G, Nat.mod_lt n Nat.card_pos, by rw [pow_mod_natCard]⟩

/-- In a group {lean}`G` of prime order, a point moved by some $`\sigma : G` has trivial stabilizer:
{lean}`G` acts freely on its orbit. -/
theorem stabilizer_eq_bot_of_prime_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G} {x : X}
    (hx : σ • x ≠ x) : stabilizer G x = ⊥ :=
  (Subgroup.eq_bot_or_eq_top_of_prime_card (hp := ⟨hprime⟩) _).resolve_right
    fun htop ↦ hx (mem_stabilizer_iff.mp (htop ▸ Subgroup.mem_top σ))

/-- In a group {lean}`G` of prime order, the orbit of a point moved by some $`\sigma : G` has
{lean}`Nat.card G` elements. -/
theorem natCard_orbit_eq_card_of_prime_card_of_smul_ne (hprime : (Nat.card G).Prime) {σ : G}
    {x : X} (hx : σ • x ≠ x) :
    Nat.card (orbit G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer,
    stabilizer_eq_bot_of_prime_card_of_smul_ne hprime hx, Subgroup.index_bot]

/-- In a group {lean}`G` of prime order, every orbit has $`1` or {lean}`Nat.card G` elements. -/
theorem natCard_orbit_eq_one_or_eq_card_of_prime_card (hprime : (Nat.card G).Prime) (x : X) :
    Nat.card (orbit G x) = 1 ∨ Nat.card (orbit G x) = Nat.card G := by
  rw [Nat.card_coe_set_eq, ← index_stabilizer]
  exact hprime.eq_one_or_self_of_dvd _ (stabilizer G x).index_dvd_card

end MulAction
