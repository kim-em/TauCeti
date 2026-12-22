/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Data.Finset.Card
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite $`q`-th-power orbits in a monoid

For a natural number $`q`, a length $`d`, and an element $`a` of a monoid $`M`, this file defines
the finite set {forward}`TauCeti.frobeniusOrbit` $`(q, d, a) = \{a^{q^i} \mid 0 \le i < d\}` of the
first $`d` iterated $`q`-th powers of $`a`, together with its basic membership, cardinality,
stability, and functoriality lemmas.

## Main declarations

* {forward}`TauCeti.frobeniusOrbit`: $`\{a^{q^i} \mid 0 \le i < d\}` as a {forward_lean}`Finset M`.
* {forward}`TauCeti.frobeniusOrbit_zero`, {forward}`TauCeti.frobeniusOrbit_one`,
  {forward}`TauCeti.mem_frobeniusOrbit`, {forward}`TauCeti.mem_frobeniusOrbit_self`,
  {forward}`TauCeti.frobeniusOrbit_nonempty`, {forward}`TauCeti.card_frobeniusOrbit_le`,
  {forward}`TauCeti.card_frobeniusOrbit_of_injOn`,
  {forward}`TauCeti.card_frobeniusOrbit_eq_iff_injOn`: basic membership, nonemptiness, and
  cardinality lemmas.
* {forward}`TauCeti.pow_mem_frobeniusOrbit`, {forward}`TauCeti.pow_pow_mem_frobeniusOrbit`,
  {forward}`TauCeti.frobeniusOrbit_eq_of_mem`: stability under $`x \mapsto x^q`, iterated powers,
  and orbit partition when $`a^{q^d} = a`.
* {forward}`MonoidHom.image_frobeniusOrbit`, {forward}`TauCeti.image_val_frobeniusOrbit`:
  compatibility with monoid homomorphisms $`f` from $`M` to $`N` and unit coercion
  {name}`Units.val` from $`M^\times` to $`M`.

## References

* Adapted from src/Lib/LocalGL/Green/TauFunctions.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).
-/

public section

open Finset

namespace TauCeti

variable {M : Type*} [Monoid M]

/-- The {lean}`d`-step {lean}`q`-th-power orbit $`\{a^{q^i} \mid 0 \le i < d\}` of an element
{lean}`a` in a monoid. -/
noncomputable def frobeniusOrbit (q d : ℕ) (a : M) : Finset M :=
  open scoped Classical in
  (Finset.range d).image fun i : ℕ ↦ a ^ (q ^ i)

/-- The Frobenius orbit of length $`0` is empty. -/
@[simp]
theorem frobeniusOrbit_zero (q : ℕ) (a : M) : frobeniusOrbit q 0 a = ∅ := by
  classical
  simp [frobeniusOrbit]

/-- The Frobenius orbit of length $`1` is the singleton {lean}`({a} : Finset M)`. -/
@[simp]
theorem frobeniusOrbit_one (q : ℕ) (a : M) : frobeniusOrbit q 1 a = {a} := by
  classical
  simp [frobeniusOrbit]

/-- Membership in {lean}`TauCeti.frobeniusOrbit q d a`. -/
@[simp]
theorem mem_frobeniusOrbit {q d : ℕ} {a b : M} :
    b ∈ frobeniusOrbit q d a ↔ ∃ i < d, a ^ (q ^ i) = b := by
  classical
  simp [frobeniusOrbit]

/-- Every element {lean}`a` belongs to its Frobenius orbit of positive length {lean}`d`. -/
theorem mem_frobeniusOrbit_self {q d : ℕ} (hd : 0 < d) (a : M) :
    a ∈ frobeniusOrbit q d a :=
  mem_frobeniusOrbit.mpr ⟨0, hd, by simp⟩

/-- A Frobenius orbit of positive length {lean}`d` is nonempty. -/
theorem frobeniusOrbit_nonempty {q d : ℕ} (hd : 0 < d) (a : M) :
    (frobeniusOrbit q d a).Nonempty :=
  ⟨a, mem_frobeniusOrbit_self hd a⟩

/-- A Frobenius orbit of length {lean}`d` has cardinality at most {lean}`d`. -/
theorem card_frobeniusOrbit_le (q d : ℕ) (a : M) :
    (frobeniusOrbit q d a).card ≤ d := by
  classical
  simpa [frobeniusOrbit] using Finset.card_image_le (f := fun i : ℕ ↦ a ^ (q ^ i))
    (s := Finset.range d)

/-- If the first {lean}`d` iterated {lean}`q`-th powers of {lean}`a` are pairwise distinct, then
{lean}`TauCeti.frobeniusOrbit q d a` has cardinality {lean}`d`. -/
theorem card_frobeniusOrbit_of_injOn {q d : ℕ} {a : M}
    (hinj : Set.InjOn (fun i : ℕ ↦ a ^ (q ^ i)) (Finset.range d : Set ℕ)) :
    (frobeniusOrbit q d a).card = d := by
  classical
  rw [frobeniusOrbit, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- The {lean}`d`-step Frobenius orbit of {lean}`a` has cardinality {lean}`d` if and only if the
first {lean}`d` iterated {lean}`q`-th powers of {lean}`a` are pairwise distinct. -/
theorem card_frobeniusOrbit_eq_iff_injOn {q d : ℕ} {a : M} :
    (frobeniusOrbit q d a).card = d ↔
      Set.InjOn (fun i : ℕ ↦ a ^ (q ^ i)) (Finset.range d : Set ℕ) := by
  classical
  simpa [frobeniusOrbit] using
    Finset.card_image_iff (f := fun i : ℕ ↦ a ^ (q ^ i)) (s := Finset.range d)

/-- If {lean}`a` is fixed by the $`q^d`-th power map, then {lean}`TauCeti.frobeniusOrbit q d a` is
closed under raising to the {lean}`q`-th power. -/
theorem pow_mem_frobeniusOrbit {q d : ℕ} {a b : M} (hb : b ∈ frobeniusOrbit q d a)
    (hfix : a ^ (q ^ d) = a) : b ^ q ∈ frobeniusOrbit q d a := by
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusOrbit.mp hb
  rw [← pow_mul, ← Nat.pow_add_one]
  by_cases h : i + 1 < d
  · exact mem_frobeniusOrbit.mpr ⟨i + 1, h, rfl⟩
  · have hid : i + 1 = d := by omega
    rw [hid, hfix]
    exact mem_frobeniusOrbit_self (by omega) a

/-- If {lean}`a` is fixed by the $`q^d`-th power map ($`0 < d`), then every iterated {lean}`q`-th
power $`a^{q^m}` lies in {lean}`TauCeti.frobeniusOrbit q d a`. -/
theorem pow_pow_mem_frobeniusOrbit {q d : ℕ} {a : M} (hd : 0 < d) (hfix : a ^ (q ^ d) = a)
    (m : ℕ) : a ^ (q ^ m) ∈ frobeniusOrbit q d a := by
  induction m with
  | zero => simpa using mem_frobeniusOrbit_self hd a
  | succ m ih =>
    rw [Nat.pow_add_one, pow_mul]
    exact pow_mem_frobeniusOrbit ih hfix

/-- If {lean}`a` is fixed by the $`q^d`-th power map ($`0 < d`) and {lean}`b` lies in the
{lean}`d`-step Frobenius orbit of {lean}`a`, then {lean}`b` and {lean}`a` have the same
{lean}`d`-step Frobenius orbit. -/
theorem frobeniusOrbit_eq_of_mem {q d : ℕ} {a b : M} (hd : 0 < d) (hfix : a ^ (q ^ d) = a)
    (hb : b ∈ frobeniusOrbit q d a) : frobeniusOrbit q d b = frobeniusOrbit q d a := by
  obtain ⟨i, hi, rfl⟩ := mem_frobeniusOrbit.mp hb
  have hfix' : (a ^ q ^ i) ^ (q ^ d) = a ^ q ^ i := by
    rw [pow_right_comm, hfix]
  ext c
  simp only [mem_frobeniusOrbit]
  constructor
  · rintro ⟨j, -, rfl⟩
    rw [← pow_mul, ← Nat.pow_add]
    exact mem_frobeniusOrbit.mp (pow_pow_mem_frobeniusOrbit hd hfix (i + j))
  · rintro ⟨j, -, rfl⟩
    have hshift : (a ^ q ^ i) ^ q ^ (d - i + j) = a ^ q ^ j := by
      have hexp : i + (d - i + j) = d + j := by omega
      rw [← pow_mul, ← Nat.pow_add, hexp, Nat.pow_add, pow_mul, hfix]
    rw [← hshift]
    exact mem_frobeniusOrbit.mp (pow_pow_mem_frobeniusOrbit hd hfix' (d - i + j))

end TauCeti

namespace MonoidHom

/-- A monoid homomorphism maps Frobenius orbits to Frobenius orbits. -/
@[simp]
theorem image_frobeniusOrbit {M N : Type*} [Monoid M] [Monoid N] [DecidableEq N]
    (f : M →* N) (q d : ℕ) (a : M) :
    (TauCeti.frobeniusOrbit q d a).image f = TauCeti.frobeniusOrbit q d (f a) := by
  classical
  ext b
  simp only [Finset.mem_image, TauCeti.mem_frobeniusOrbit]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, (map_pow f a (q ^ i)).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a ^ (q ^ i), ⟨i, hi, rfl⟩, map_pow f a (q ^ i)⟩

end MonoidHom

namespace TauCeti

/-- Coercing units maps a Frobenius orbit in $`M^x` to the corresponding Frobenius orbit in
{lean}`M`. -/
@[simp]
theorem image_val_frobeniusOrbit {M : Type*} [Monoid M] [DecidableEq M] (q d : ℕ) (x : Mˣ) :
    (frobeniusOrbit q d x).image (Units.val : Mˣ → M) = frobeniusOrbit q d (x : M) :=
  (Units.coeHom M).image_frobeniusOrbit q d x

end TauCeti
