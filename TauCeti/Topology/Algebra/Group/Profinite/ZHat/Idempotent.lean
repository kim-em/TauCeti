/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.PrimeCounting
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.Decomposition
import scripts.DocRoles

set_option doc.verso true

/-!
# The idempotents of the profinite integers

Under the product decomposition
$`\hat{\mathbb{Z}} \simeq \prod_{\mathcal{l}} \mathbb{Z}_{\mathcal{l}}`
({name (full := TauCeti.zHat.ringEquivPiPadicInt)}`zHat.ringEquivPiPadicInt`), every factor
$`\mathbb{Z}_{\mathcal{l}}` is a domain, whose only idempotents are $`0` and $`1`. So the
idempotents of $`\hat{\mathbb{Z}}` are exactly the profinite integers whose components are all $`0`
or $`1`, and they are indexed by the sets of primes at which the component is $`1`. For a set $`S`
of primes, {forward_lean (ns := TauCeti.zHat)}`zHat.idemOfSet S`, written $`\omega_S` in prose, is
the profinite integer with component $`1` at the primes of $`S` and $`0` at the others. For
{forward_lean (ns := TauCeti.zHat)}`S = ({ℓ} : Set Nat.Primes)` it is the prime idempotent
$`\omega_{\ell}` $`=` {forward_lean (ns := TauCeti.zHat)}`zHat.idem ℓ`.

The map $`S \mapsto \omega_S` is injective, takes intersections to products and complements to
$`1 - \omega_S`, and its image is the set of all idempotents
({forward (full := TauCeti.zHat.isIdempotentElem_iff_exists_idemOfSet)}`zHat.isIdempotentElem_iff_exists_idemOfSet`).
An integer that is idempotent is $`0` or $`1`, so $`\omega_S` is an integer only for
$`S = \emptyset` and for the set of all primes
({forward (full := TauCeti.zHat.idemOfSet_mem_range_intCast_iff)}`zHat.idemOfSet_mem_range_intCast_iff`).

As an example, the profinite integer with components $`1, 0, 1, 0, \ldots` along the primes
$`2, 3, 5, 7, \ldots` is $`\omega_S` for the set $`S` of primes $`\mathcal{l}` with an even number
$`\pi'(\mathcal{l})` of primes below them, since the $`n`-th prime has exactly $`n` primes below it
({forward (full := TauCeti.zHat.component_nth_idemOfSet_even_primeCounting')}`zHat.component_nth_idemOfSet_even_primeCounting'`).
It has infinitely many components equal to $`1` and infinitely many equal to $`0`, and it is not an
integer
({forward (full := TauCeti.zHat.idemOfSet_even_primeCounting'_ne_intCast)}`zHat.idemOfSet_even_primeCounting'_ne_intCast`).

## Main definitions

* {forward}`TauCeti.zHat.idemOfSet`: the idempotent $`\omega_S` attached to a set $`S` of primes.

## Main results

* {forward}`TauCeti.zHat.ringEquivPiPadicInt_idemOfSet`,
  {forward}`TauCeti.zHat.component_idemOfSet`: the components of $`\omega_S`.
* {forward}`TauCeti.zHat.isIdempotentElem_iff_exists_idemOfSet`,
  {forward}`TauCeti.zHat.idemOfSet_injective`: $`S \mapsto \omega_S` is a bijection from the sets of
  primes onto the idempotents of $`\hat{\mathbb{Z}}`.
* {forward}`TauCeti.zHat.idemOfSet_inter`, {forward}`TauCeti.zHat.idemOfSet_compl`,
  {forward}`TauCeti.zHat.idemOfSet_union`: the Boolean operations on sets of primes become ring
  operations on idempotents.
* {forward}`TauCeti.zHat.idemOfSet_mem_range_intCast_iff`: $`\omega_S` is an integer exactly when
  $`S` is empty or contains every prime.
* {forward}`TauCeti.zHat.component_nth_idemOfSet_even_primeCounting'`,
  {forward}`TauCeti.zHat.idemOfSet_even_primeCounting'_ne_intCast`: the profinite integer with
  components $`1, 0, 1, 0, \ldots` is not an integer.

## References

* L. Ribes and P. Zalesskii, _Profinite Groups_, Section 2.3.
-/

public section

namespace TauCeti

namespace zHat

universe u

open scoped Classical in
/-- *The idempotent attached to a set of primes.* {lean}`zHat.idemOfSet S`, written $`\omega_S`, is
the profinite integer whose $`\mathcal{l}`-adic component is $`1` for $`\mathcal{l} \in S` and $`0`
for $`\mathcal{l} \notin S` ({forward}`zHat.component_idemOfSet`). -/
noncomputable def idemOfSet (S : Set Nat.Primes) : Additive zHat.{u} :=
  ringEquivPiPadicInt.symm fun ℓ ↦ if ℓ ∈ S then 1 else 0

variable {S T : Set Nat.Primes}

/-- Under the product decomposition, $`\omega_S` is the family with $`1` at the primes of {lean}`S`
and $`0` at the others. -/
@[simp]
theorem ringEquivPiPadicInt_idemOfSet (S : Set Nat.Primes) [DecidablePred (· ∈ S)] :
    ringEquivPiPadicInt (idemOfSet.{u} S) =
      (fun ℓ ↦ if ℓ ∈ S then 1 else 0 : ∀ ℓ : Nat.Primes, ℤ_[ℓ]) := by
  rw [idemOfSet, RingEquiv.apply_symm_apply]
  -- The two families differ only in the decidability instance of `ℓ ∈ S`.
  exact funext fun ℓ ↦ by congr

/-- *The components of $`\omega_S`*: $`1` at the primes of {lean}`S` and $`0` at the others. -/
@[simp]
theorem component_idemOfSet (S : Set Nat.Primes) (ℓ : Nat.Primes) [Decidable (ℓ ∈ S)] :
    component ℓ (idemOfSet.{u} S) = if ℓ ∈ S then 1 else 0 := by
  rw [idemOfSet, component_ringEquivPiPadicInt_symm]
  -- The two sides differ only in the decidability instance of `ℓ ∈ S`.
  congr

/-- The component of $`\omega_S` at a prime of {lean}`S` is $`1`. -/
theorem component_idemOfSet_of_mem {ℓ : Nat.Primes} (h : ℓ ∈ S) :
    component ℓ (idemOfSet.{u} S) = 1 := by
  classical
  simp [h]

/-- The component of $`\omega_S` at a prime outside {lean}`S` is $`0`. -/
theorem component_idemOfSet_of_notMem {ℓ : Nat.Primes} (h : ℓ ∉ S) :
    component ℓ (idemOfSet.{u} S) = 0 := by
  classical
  simp [h]

/-- $`\omega_S` is idempotent: each of its components is $`0` or $`1`. -/
theorem isIdempotentElem_idemOfSet (S : Set Nat.Primes) : IsIdempotentElem (idemOfSet.{u} S) := by
  classical
  refine (Pi.isIdempotentElem_iff.mpr fun ℓ ↦ ?_).map ringEquivPiPadicInt.symm
  split_ifs <;> simp

/-- $`\omega_S` squares to itself. -/
@[simp]
theorem idemOfSet_mul_self (S : Set Nat.Primes) : idemOfSet.{u} S * idemOfSet S = idemOfSet S :=
  (isIdempotentElem_idemOfSet S).eq

/-- The idempotent of the empty set of primes is $`0`. -/
@[simp]
theorem idemOfSet_empty : idemOfSet.{u} ∅ = 0 :=
  ringEquivPiPadicInt.injective (funext fun ℓ ↦ by
    rw [ringEquivPiPadicInt_apply, component_idemOfSet_of_notMem (Set.notMem_empty ℓ), map_zero,
      Pi.zero_apply])

/-- The idempotent of the set of all primes is $`1`. -/
@[simp]
theorem idemOfSet_univ : idemOfSet.{u} Set.univ = 1 :=
  ringEquivPiPadicInt.injective (funext fun ℓ ↦ by
    rw [ringEquivPiPadicInt_apply, component_idemOfSet_of_mem (Set.mem_univ ℓ), map_one,
      Pi.one_apply])

/-- The idempotent of a single prime {lean}`ℓ` is the prime idempotent $`\omega_{\mathcal{l}}`. -/
@[simp]
theorem idemOfSet_singleton (ℓ : Nat.Primes) : idemOfSet.{u} {ℓ} = idem ℓ := by
  classical
  refine ringEquivPiPadicInt.injective (funext fun q ↦ ?_)
  simp only [ringEquivPiPadicInt_apply, component_idemOfSet, component_idem, Set.mem_singleton_iff,
    Nat.Primes.coe_nat_inj]

/-- *Intersections of sets of primes become products of idempotents.* -/
theorem idemOfSet_inter (S T : Set Nat.Primes) :
    idemOfSet.{u} (S ∩ T) = idemOfSet S * idemOfSet T := by
  classical
  refine ringEquivPiPadicInt.injective (funext fun ℓ ↦ ?_)
  simp only [map_mul, ringEquivPiPadicInt_apply, component_idemOfSet, Set.mem_inter_iff]
  split_ifs <;> simp_all

/-- *Complements of sets of primes become complementary idempotents.* -/
theorem idemOfSet_compl (S : Set Nat.Primes) : idemOfSet.{u} Sᶜ = 1 - idemOfSet S := by
  classical
  refine ringEquivPiPadicInt.injective (funext fun ℓ ↦ ?_)
  simp only [map_sub, map_one, ringEquivPiPadicInt_apply, component_idemOfSet, Set.mem_compl_iff]
  split_ifs <;> simp_all

/-- *Unions of sets of primes*: $`\omega_{S \cup T} = \omega_S + \omega_T - \omega_S \omega_T`. -/
theorem idemOfSet_union (S T : Set Nat.Primes) :
    idemOfSet.{u} (S ∪ T) = idemOfSet S + idemOfSet T - idemOfSet S * idemOfSet T := by
  classical
  refine ringEquivPiPadicInt.injective (funext fun ℓ ↦ ?_)
  simp only [map_sub, map_add, map_mul, ringEquivPiPadicInt_apply, component_idemOfSet,
    Set.mem_union]
  split_ifs <;> simp_all

/-- *Distinct sets of primes have distinct idempotents*: a prime in one set and not the other
sees the components $`1` and $`0`. -/
theorem idemOfSet_injective : Function.Injective idemOfSet.{u} := fun S T h ↦ by
  classical
  ext ℓ
  have h' := congrArg (component ℓ) h
  simp only [component_idemOfSet] at h'
  split_ifs at h' <;> simp_all

/-- Two sets of primes have the same idempotent exactly when they are equal. -/
@[simp]
theorem idemOfSet_inj : idemOfSet.{u} S = idemOfSet T ↔ S = T :=
  idemOfSet_injective.eq_iff

/-- The idempotent of a set of primes is $`0` exactly when the set is empty. -/
@[simp]
theorem idemOfSet_eq_zero_iff : idemOfSet.{u} S = 0 ↔ S = ∅ := by
  rw [← idemOfSet_empty, idemOfSet_inj]

/-- The idempotent of a set of primes is $`1` exactly when the set contains every prime. -/
@[simp]
theorem idemOfSet_eq_one_iff : idemOfSet.{u} S = 1 ↔ S = Set.univ := by
  rw [← idemOfSet_univ, idemOfSet_inj]

/-- *The idempotents of $`\hat{\mathbb{Z}}` are the $`\omega_S`.* A profinite integer is idempotent
exactly when it is $`\omega_S` for some set $`S` of primes, necessarily the set of primes at which
its component is $`1`: under the product decomposition each component of an idempotent is an
idempotent of the domain $`\mathbb{Z}_{\mathcal{l}}` ({name}`Pi.isIdempotentElem_iff`), hence $`0`
or $`1`. -/
theorem isIdempotentElem_iff_exists_idemOfSet {a : Additive zHat.{u}} :
    IsIdempotentElem a ↔ ∃ S, idemOfSet S = a := by
  classical
  refine ⟨fun h ↦ ⟨{ℓ | component ℓ a = 1}, ?_⟩, fun ⟨S, hS⟩ ↦ hS ▸ isIdempotentElem_idemOfSet S⟩
  have h' := Pi.isIdempotentElem_iff.mp (h.map ringEquivPiPadicInt)
  refine ringEquivPiPadicInt.injective (funext fun ℓ ↦ ?_)
  simp only [ringEquivPiPadicInt_apply, component_idemOfSet, Set.mem_ofPred_eq] at h' ⊢
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp (h' ℓ) with h0 | h1 <;> simp [*]

/-- *$`\omega_S` is an integer exactly when {lean}`S` is empty or contains every prime*, that is,
when $`\omega_S` is $`0` or $`1`: an idempotent integer is $`0` or $`1`. -/
theorem idemOfSet_mem_range_intCast_iff :
    idemOfSet.{u} S ∈ Set.range (Int.cast : ℤ → Additive zHat.{u}) ↔ S = ∅ ∨ S = Set.univ := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, ?_⟩
  · rcases isIdempotentElem_intCast_iff.mp (hn ▸ isIdempotentElem_idemOfSet S) with rfl | rfl
    · exact Or.inl (idemOfSet_eq_zero_iff.mp (by rw [← hn, Int.cast_zero]))
    · exact Or.inr (idemOfSet_eq_one_iff.mp (by rw [← hn, Int.cast_one]))
  · rintro (rfl | rfl)
    · exact ⟨0, by rw [Int.cast_zero, idemOfSet_empty]⟩
    · exact ⟨1, by rw [Int.cast_one, idemOfSet_univ]⟩

/-- $`\omega_S` is not an integer when {lean}`S` contains some, but not every, prime. -/
theorem idemOfSet_ne_intCast (h₀ : S.Nonempty) (h₁ : S ≠ Set.univ) (n : ℤ) :
    idemOfSet.{u} S ≠ n := fun h ↦
  (idemOfSet_mem_range_intCast_iff.mp ⟨n, h.symm⟩).elim h₀.ne_empty h₁

section Alternating

open Nat (nth primeCounting')

/-- The {lean}`k`-th prime has an even number of primes below it exactly when {lean}`k` is even. -/
private theorem nth_mem_setOf_even_primeCounting'_iff (k : ℕ) :
    (⟨nth Nat.Prime k, Nat.prime_nth_prime k⟩ : Nat.Primes) ∈
        {ℓ : Nat.Primes | Even (primeCounting' ℓ)} ↔ Even k :=
  Iff.of_eq (congrArg Even (Nat.primeCounting'_nth_eq k))

/-- *The profinite integer with components $`1, 0, 1, 0, \ldots`.* Let $`S` be the set of primes
$`\mathcal{l}` with an even number $`\pi'(\mathcal{l})` of primes below $`\mathcal{l}`. Since the
{lean}`n`-th prime has exactly {lean}`n` primes below it, the component of $`\omega_S` at the
{lean}`n`-th prime, counting from {lean}`nth Nat.Prime 0 = 2`, is $`1` for even {lean}`n` and $`0`
for odd {lean}`n`. -/
theorem component_nth_idemOfSet_even_primeCounting' (n : ℕ) [Decidable (Even n)] :
    haveI := Fact.mk (Nat.prime_nth_prime n)
    component (nth Nat.Prime n) (idemOfSet.{u} {ℓ : Nat.Primes | Even (primeCounting' ℓ)}) =
      if Even n then 1 else 0 := by
  classical
  exact (component_idemOfSet _ ⟨nth Nat.Prime n, Nat.prime_nth_prime n⟩).trans
    (if_congr (nth_mem_setOf_even_primeCounting'_iff n) rfl rfl)

/-- *The profinite integer with components $`1, 0, 1, 0, \ldots` is not an integer*: it is
$`\omega_S` for a set $`S` of primes containing the prime {lean}`nth Nat.Prime 0 = 2` but not the
prime {lean}`nth Nat.Prime 1 = 3`. -/
theorem idemOfSet_even_primeCounting'_ne_intCast (n : ℤ) :
    idemOfSet.{u} {ℓ : Nat.Primes | Even (primeCounting' ℓ)} ≠ n := by
  have hmem (k : ℕ) := nth_mem_setOf_even_primeCounting'_iff k
  refine idemOfSet_ne_intCast ⟨_, (hmem 0).mpr .zero⟩ (fun h ↦ ?_) n
  exact Nat.not_even_one ((hmem 1).mp (h ▸ Set.mem_univ _))

end Alternating

end zHat

end TauCeti
