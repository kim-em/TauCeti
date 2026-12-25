/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# Orders of roots of unity in cyclotomic extensions of number fields

Over $`\mathbb{Q}`, a cyclotomic field of even positive level contains a root of unity exactly when
its order divides the level ({forward}`IsPrimitiveRoot.mem_iff_dvd_of_isCyclotomicExtension_even`).
If the order is $`np` for a prime $`p`, a proper subfield containing a primitive $`n`-th root
has no roots of unity of order not dividing $`n`.

Over a number field $`K`, the degree $`[K : \mathbb{Q}]` bounds the new roots of unity in an $`n`-th
cyclotomic extension $`F / K`: a primitive $`m`-th root in $`F` forces
$`\varphi(\operatorname{lcm}(n, m)) \le \varphi(n) [K : \mathbb{Q}]`
({forward}`IsPrimitiveRoot.totient_lcm_le_totient_mul_finrank`), so
$`\varphi(m) \le [K : \mathbb{Q}]` when $`m` and $`n` are coprime
({forward}`IsPrimitiveRoot.totient_le_finrank_of_coprime`). For instance, adjoining to a quadratic
field the roots of unity of an order prime to $`5` never produces a primitive fifth root, as
$`\varphi(5) = 4 > 2`.

See Washington, _Introduction to Cyclotomic Fields_, Chapter 2.
-/

public section

open Module Polynomial

namespace IsPrimitiveRoot

/-- In an even {lean}`n`-th cyclotomic extension of $`\mathbb{Q}`, the positive order of a root of
unity divides {lean}`n`. -/
theorem dvd_of_isCyclotomicExtension_even {F : Type*} [Field F] [CharZero F]
    {n m : ℕ} [IsCyclotomicExtension {n} ℚ F] {z : F}
    (hz : IsPrimitiveRoot z m) (hm : m ≠ 0) (hn : Even n) : m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero m
  have : NeZero n := ⟨hn0⟩
  have : NeZero m := ⟨hm⟩
  have : NumberField F := IsCyclotomicExtension.numberField {n} ℚ F
  have h := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hz
  rwa [IsCyclotomicExtension.Rat.torsionOrder_eq (n := n), ite_eq_left hn] at h

/-- A primitive {lean}`n`-th root in an ambient field lies in its rational cyclotomic subfield of
even positive level {lean}`m` exactly when $`n \mid m`. -/
theorem mem_iff_dvd_of_isCyclotomicExtension_even {L : Type*} [Field L] [CharZero L]
    {ζ : L} {n m : ℕ} [NeZero n] [NeZero m] (hζ : IsPrimitiveRoot ζ n)
    (F : IntermediateField ℚ L) [IsCyclotomicExtension {m} ℚ F] (hm : Even m) :
    ζ ∈ F ↔ n ∣ m := by
  constructor
  · intro hz
    have h : IsPrimitiveRoot (⟨ζ, hz⟩ : F) n := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
    exact h.dvd_of_isCyclotomicExtension_even (NeZero.ne n) hm
  · intro hnm
    have hζm : ζ ^ m = 1 := (hζ.pow_eq_one_iff_dvd _).mpr hnm
    exact IsCyclotomicExtension.mem_of_pow_eq_one {m} F.toSubalgebra (Set.mem_singleton m)
      (NeZero.ne m) hζm

/-- Let {lean}`p` be prime with $`np` even. If a field embeds in the $`np`-th rational cyclotomic
extension but has degree less than $`\varphi(np)`, then every root of unity in it has order dividing
{lean}`n`, provided it contains a primitive {lean}`n`-th root. -/
theorem dvd_of_finrank_lt_totient_mul_prime {E F : Type*} [Field E] [CharZero E] [Field F]
    [CharZero F] {n p m : ℕ} [IsCyclotomicExtension {n * p} ℚ F]
    {z ζ : E} (hz : IsPrimitiveRoot z m) (hm : m ≠ 0) (hζ : IsPrimitiveRoot ζ n)
    (f : E →ₐ[ℚ] F) (heven : Even (n * p)) (hp : p.Prime)
    (hdeg : finrank ℚ E < (n * p).totient) : m ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact dvd_zero m
  have : NumberField F := IsCyclotomicExtension.numberField {n * p} ℚ F
  have : FiniteDimensional ℚ E := FiniteDimensional.of_injective f.toLinearMap f.injective
  have hdiv : m ∣ n * p :=
    (hz.map_of_injective f.injective).dvd_of_isCyclotomicExtension_even hm heven
  -- The only divisors of `np` that are multiples of `n` are `n` and `np`.
  obtain ⟨k, hk⟩ := dvd_lcm_left n m
  have hkdiv : k ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hn0)
    rw [← hk]
    exact Nat.lcm_dvd (dvd_mul_right n p) hdiv
  rcases (Nat.dvd_prime hp).mp hkdiv with rfl | rfl
  · exact (dvd_lcm_right n m).trans (by simp [hk])
  · have hle := hζ.lcm_totient_le_finrank hz
      (cyclotomic.irreducible_rat (Nat.lcm_pos (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hm)))
    exact False.elim (hdeg.not_ge (hk ▸ hle))

/-- Let $`F / K` be an {lean}`n`-th cyclotomic extension of a number field. If {lean}`F` contains a
primitive {lean}`m`-th root of unity, then
$`\varphi(\operatorname{lcm}(n, m)) \le \varphi(n) [K : \mathbb{Q}]`. -/
theorem totient_lcm_le_totient_mul_finrank {K F : Type*} [Field K] [NumberField K] [Field F]
    [Algebra K F] {n m : ℕ} [IsCyclotomicExtension {n} K F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) : (n.lcm m).totient ≤ n.totient * finrank ℚ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have : NeZero n := ⟨hn⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : FiniteDimensional K F := IsCyclotomicExtension.finiteDimensional {n} K F
  have : FiniteDimensional ℚ F := FiniteDimensional.trans ℚ K F
  -- `F` contains a primitive `lcm(n, m)`-th root of unity, and `[F : K] ≤ φ(n)`.
  calc (n.lcm m).totient ≤ finrank ℚ F :=
        (IsCyclotomicExtension.zeta_spec n K F).lcm_totient_le_finrank hζ
          (cyclotomic.irreducible_rat (Nat.lcm_pos (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hm)))
    _ = finrank ℚ K * finrank K F := (finrank_mul_finrank ℚ K F).symm
    _ ≤ finrank ℚ K * n.totient :=
        Nat.mul_le_mul_left _ (IsCyclotomicExtension.finrank_le_totient K F)
    _ = n.totient * finrank ℚ K := mul_comm _ _

/-- Let $`F / K` be an {lean}`n`-th cyclotomic extension of a number field. If {lean}`F` contains a
primitive {lean}`m`-th root of unity with {lean}`m` prime to {lean}`n`, then
$`\varphi(m) \le [K : \mathbb{Q}]`. In particular {lean}`F` contains no primitive {lean}`m`-th root
of unity once $`[K : \mathbb{Q}] < \varphi(m)`. -/
theorem totient_le_finrank_of_coprime {K F : Type*} [Field K] [NumberField K] [Field F]
    [Algebra K F] {n m : ℕ} [IsCyclotomicExtension {n} K F] {ζ : F}
    (hζ : IsPrimitiveRoot ζ m) (hmn : m.Coprime n) : m.totient ≤ finrank ℚ K := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [(Nat.coprime_zero_right m).mp hmn, Nat.totient_one]
    exact finrank_pos
  have h := hζ.totient_lcm_le_totient_mul_finrank (K := K) (n := n)
  rw [hmn.symm.lcm_eq_mul, Nat.totient_mul hmn.symm] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))

end IsPrimitiveRoot
