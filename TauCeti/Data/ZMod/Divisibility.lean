/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.QuotientRing
import scripts.DocRoles

set_option doc.verso true

/-!
# Divisibility read off congruences modulo $`n`

Facts about integers read off congruences in {forward_lean}`ZMod n`, the Chinese remainder theorem
for {forward_lean}`ZMod n` and {forward_lean}`(ZMod n)ˣ`, and divisibility inside the ring
{forward_lean}`ZMod n` itself.

A linear congruence with unit coefficient is solvable: if $`b` is a unit modulo $`n`, then some
residue {forward_lean}`(j : ZMod n)` satisfies $`n \mid a - \operatorname{val}(j) \cdot b` over
$`\mathbb{Z}`. The solution is $`j = a b^{-1}`, and it is returned as a residue class together with
its canonical representative {forward_lean}`(j : ZMod n).val`, which is the form a coset
representative indexed by {forward_lean}`Fin n` needs.

{forward}`ZMod.exists_dvd_sub_val_mul` is adapted from the AINTLIB LeanModularForms project
([LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean][CongruenceIndex], Chris Birkbeck,
Apache-2.0). {forward}`ZMod.natCast_dvd_val_sub_of_unitsMap_eq` is adapted from the same project
(Chris Birkbeck, [github.com/CBirkbeck/AINTLIB][AINTLIB], Apache-2.0) at commit
[2baa76f74][AINTLIB-2baa76f], file
[projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean][ConductorTheorem],
declaration [natCast_val_sub_dvd_of_unitsMap_eq][ConductorTheorem-665], generalized to an arbitrary
divisor $`d \mid N` without a {forward_lean}`NeZero N` instance.

## Main definitions

* {forward}`ZMod.unitsEquivPi`: the Chinese remainder isomorphism for units,
  $`(\mathbb{Z}/n)^\times \simeq_{*} \prod_{p \mid n} (\mathbb{Z}/p^{v_p(n)})^\times`.

## Main results

* {forward}`ZMod.natCast_eq_neg_iff_dvd_add`: {forward_lean}`(a : ZMod n) = -b` if and only if
  $`n \mid a + b`.
* {forward}`ZMod.dvd_val_intCast_iff`: divisibility of an integer by a divisor of the modulus can be
  read off the representative of its residue.
* {forward}`ZMod.natCast_dvd_iff_dvd_val`: for a divisor $`d` of the modulus, divisibility by $`d`
  in {forward_lean}`ZMod n` can be read off the canonical representative.
* {forward}`ZMod.natCast_dvd_intCast_iff`: for a divisor $`d` of the modulus, the residue of an
  integer is divisible by $`d` in {forward_lean}`ZMod n` exactly when the integer is.
* {forward}`ZMod.natCast_val_div_eq_intCast_div`: division of a residue representative agrees with
  division of the original integer modulo the corresponding divisor of the residue modulus.
* {forward}`ZMod.exists_dvd_sub_val_mul`: the congruence $`j(b) \equiv a(\operatorname{mod}(n))` has
  a solution {forward_lean}`(j : ZMod n)` whenever $`b` is a unit modulo $`n`.
* {forward}`ZMod.natCast_dvd_val_sub_of_unitsMap_eq`: two units with the same image under
  {name}`ZMod.unitsMap` along $`d \mid N` have {name}`ZMod.val`s congruent modulo $`d`, as integers.
* {forward}`ZMod.intCast_eq_intCast_lcm_iff`: two integers agree modulo {forward_lean}`Nat.lcm a b`
  if and only if they agree modulo both $`a` and $`b`.
* {forward}`ZMod.eq_of_castHom_eq_of_castHom_eq`: a residue modulo {forward_lean}`Nat.lcm a b` is
  determined by its reductions modulo $`a` and $`b`.
* {forward}`ZMod.eq_of_forall_cast_eq_of_prime_pow_dvd`: a residue modulo $`n` is determined by its
  reductions modulo the prime powers dividing $`n`.
* {forward}`ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd`: the same for units, through
  {name}`ZMod.unitsMap`.
* {forward}`ZMod.equivPi_apply`: the components of Mathlib's Chinese remainder isomorphism
  {name}`ZMod.equivPi` are the reductions modulo the prime powers exactly dividing $`n`.
* {forward}`ZMod.unitsEquivPi_apply`, {forward}`ZMod.unitsMap_unitsEquivPi_symm`: the same for
  {forward}`ZMod.unitsEquivPi`.
* {forward}`ZMod.dvd_iff_forall_mul_eq_zero`: divisibility inside {forward_lean}`ZMod n`
  ($`n \ne 0`) from annihilators: $`d \mid x` if and only if every $`r` with
  {forward_lean}`r * d = 0` has {forward_lean}`r * x = 0`.

[CongruenceIndex]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/CongruenceIndex.lean
[AINTLIB]: https://github.com/CBirkbeck/AINTLIB
[AINTLIB-2baa76f]: https://github.com/CBirkbeck/AINTLIB/tree/2baa76f742bdb4fb8ee323fabba41203bd390e08
[ConductorTheorem]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean
[ConductorTheorem-665]: https://github.com/CBirkbeck/AINTLIB/blob/2baa76f742bdb4fb8ee323fabba41203bd390e08/projects/LeanModularForms/LeanModularForms/Eigenforms/ConductorTheorem.lean#L665
-/

public section

namespace ZMod

/-! ### Divisibility and linear congruences -/

/-- Two natural numbers cast to opposites in {lean}`ZMod n` if and only if {lean}`n` divides their
sum. -/
theorem natCast_eq_neg_iff_dvd_add {n a b : ℕ} : (a : ZMod n) = -b ↔ n ∣ a + b := by
  rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, natCast_eq_zero_iff]

/-- Divisibility of an integer {lean}`x` by a divisor {lean}`d` of the modulus {lean}`N` can be read
off the representative of its residue modulo {lean}`N`. -/
theorem dvd_val_intCast_iff {N d : ℕ} (hd : d ∣ N) (x : ℤ) :
    d ∣ (x : ZMod N).val ↔ (d : ℤ) ∣ x := by
  rcases eq_or_ne N 0 with rfl | hN
  · exact Int.natCast_dvd.symm
  · have : NeZero N := ⟨hN⟩
    rw [← Int.natCast_dvd_natCast, ZMod.val_intCast, Int.emod_def,
      dvd_sub_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)]

/-- For a divisor {lean}`d` of the modulus {lean}`n`, a residue is divisible by {lean}`d` in
{lean}`ZMod n` exactly when its canonical representative {name}`ZMod.val` is divisible by {lean}`d`.
-/
theorem natCast_dvd_iff_dvd_val {n d : ℕ} (hd : d ∣ n) (x : ZMod n) :
    (d : ZMod n) ∣ x ↔ d ∣ x.val := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- `ZMod 0` is `ℤ` by definition, with its ring structure and casts, and `ZMod.val` at
    -- modulus `0` is `Int.natAbs`; Mathlib states no lemma for this case, so `change` exposes it.
    change (d : ℤ) ∣ (show ℤ from x) ↔ d ∣ (show ℤ from x).natAbs
    exact Int.natCast_dvd
  have : NeZero n := ⟨hn⟩
  constructor
  · rintro ⟨y, rfl⟩
    rw [val_mul, val_natCast, Nat.dvd_mod_iff hd]
    exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff hd).mpr dvd_rfl) _
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← natCast_zmod_val x, hk, Nat.cast_mul]⟩

/-- For a divisor {lean}`d` of the modulus {lean}`n`, the residue of an integer {lean}`z` is
divisible by {lean}`d` in {lean}`ZMod n` exactly when {lean}`d` divides {lean}`z`. -/
theorem natCast_dvd_intCast_iff {n d : ℕ} (hd : d ∣ n) (z : ℤ) :
    (d : ZMod n) ∣ (z : ZMod n) ↔ (d : ℤ) ∣ z := by
  rw [natCast_dvd_iff_dvd_val hd, dvd_val_intCast_iff hd]

/-- Dividing a residue representative by {lean}`d` agrees modulo {lean}`m` with dividing the
original integer, when $`m \cdot d` divides the residue modulus. -/
theorem natCast_val_div_eq_intCast_div {N m d : ℕ} [NeZero N] (hmd : m * d ∣ N) (x : ℤ) :
    (((x : ZMod N).val / d : ℕ) : ZMod m) = ((x / d : ℤ) : ZMod m) := by
  have hd0 : (d : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (right_ne_zero_of_mul (ne_zero_of_dvd_ne_zero (NeZero.ne N) hmd))
  obtain ⟨k, hk⟩ : (m : ℤ) * d ∣ ((x : ZMod N).val : ℤ) - x :=
    dvd_trans (by exact_mod_cast hmd) ((intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simp))
  have hval : ((x : ZMod N).val : ℤ) = x + d * (m * k) := by linarith
  rw [← Int.cast_natCast, Int.natCast_div, hval, Int.add_mul_ediv_left _ _ hd0,
    intCast_eq_intCast_iff_dvd_sub]
  exact ⟨-k, by ring⟩

/-- *A linear congruence with unit coefficient is solvable.* If {lean}`b` is a unit modulo
{lean}`n`, then $`n \mid a - \operatorname{val}(j) \cdot b` for some {forward_lean}`(j : ZMod n)`,
namely $`j = a b^{-1}`. -/
theorem exists_dvd_sub_val_mul (n : ℕ) [NeZero n] (a b : ℤ) (hb : IsUnit (b : ZMod n)) :
    ∃ j : ZMod n, (n : ℤ) ∣ a - (j.val : ℤ) * b := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨a * ↑u⁻¹, ?_⟩
  rw [← intCast_zmod_eq_zero_iff_dvd]
  simp [← hu, mul_assoc]

/-- *From equal reductions to an integer congruence.* Two units with the same image under the
reduction {lean}`(ZMod N)ˣ → (ZMod d)ˣ` along $`d \mid N` have {name}`ZMod.val`s congruent modulo
{lean}`d`, as integers (canonical representatives when $`N \ne 0`, absolute values when $`N = 0`).
-/
theorem natCast_dvd_val_sub_of_unitsMap_eq {N d : ℕ} {hd : d ∣ N}
    {u u' : (ZMod N)ˣ} (h_eq : unitsMap hd u = unitsMap hd u') :
    (d : ℤ) ∣ (((u : ZMod N).val : ℤ) - ((u' : ZMod N).val : ℤ)) := by
  rcases eq_or_ne N 0 with rfl | hN
  · -- `ZMod 0 = ℤ`, where `val` is `Int.natAbs`: both units have `val = 1`
    simp [val_unit'.mp u.isUnit, val_unit'.mp u'.isUnit]
  have : NeZero N := ⟨hN⟩
  have h_cast : ((u : ZMod N).val : ZMod d) = ((u' : ZMod N).val : ZMod d) := by
    simpa only [unitsMap_val, cast_eq_val] using congr_arg Units.val h_eq
  rw [← intCast_eq_intCast_iff_dvd_sub]
  exact_mod_cast h_cast.symm

/-! ### Chinese remainder theorem -/

/-- Two integers agree modulo {lean}`lcm a b` if and only if they agree modulo both {lean}`a` and
{lean}`b`: {name}`Int.modEq_and_modEq_iff_modEq_lcm` read in {name}`ZMod`. -/
theorem intCast_eq_intCast_lcm_iff {a b : ℕ} {x y : ℤ} :
    (x : ZMod (Nat.lcm a b)) = y ↔ (x : ZMod a) = y ∧ (x : ZMod b) = y := by
  rw [intCast_eq_intCast_iff, intCast_eq_intCast_iff, intCast_eq_intCast_iff,
    Int.modEq_and_modEq_iff_modEq_lcm]
  simp [Int.lcm]

/-- *A residue modulo {lean}`lcm a b` is determined by its reductions modulo {lean}`a` and
{lean}`b`.* Two residues modulo {lean}`N = lcm a b` that agree modulo {lean}`a` and modulo {lean}`b`
are equal. The modulus is any {lean}`N` with $`a \mid N`, $`b \mid N` and {lean}`N ∣ lcm a b`, so it
need not be syntactically {lean}`Nat.lcm a b`. -/
theorem eq_of_castHom_eq_of_castHom_eq {N a b : ℕ} (ha : a ∣ N) (hb : b ∣ N)
    (hN : N ∣ Nat.lcm a b) {x y : ZMod N} (hxa : castHom ha (ZMod a) x = castHom ha (ZMod a) y)
    (hxb : castHom hb (ZMod b) x = castHom hb (ZMod b) y) : x = y := by
  obtain ⟨x, rfl⟩ := intCast_surjective x
  obtain ⟨y, rfl⟩ := intCast_surjective y
  rw [map_intCast, map_intCast] at hxa hxb
  have h := congrArg (castHom hN (ZMod N)) (intCast_eq_intCast_lcm_iff.mpr ⟨hxa, hxb⟩)
  rwa [map_intCast, map_intCast] at h

/-- *A residue is determined by its reductions modulo prime powers.* Two residues modulo {lean}`n`
whose reductions modulo every prime power $`p^k` dividing {lean}`n` agree are equal: the Chinese
remainder theorem in its uniqueness form, along the prime factorization of {lean}`n`, when
$`n \ne 0`. For $`n = 0`, it says that an integer is determined by its reductions modulo all prime
powers. -/
theorem eq_of_forall_cast_eq_of_prime_pow_dvd {n : ℕ} {x y : ZMod n}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → p ^ k ∣ n → (cast x : ZMod (p ^ k)) = cast y) : x = y := by
  rcases eq_or_ne n 0 with rfl | hn
  · -- over `ℤ`, a difference divisible by arbitrarily large powers of `2` vanishes
    obtain ⟨x, rfl⟩ := intCast_surjective x
    obtain ⟨y, rfl⟩ := intCast_surjective y
    have h2 : ∀ k : ℕ, k ≠ 0 → (x : ZMod (2 ^ k)) = y := fun k hk ↦
      h 2 k Nat.prime_two hk (dvd_zero _)
    suffices x = y by rw [this]
    refine sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (m := (2 : ℤ) ^ ((x - y).natAbs + 1)) ?_ ?_)
    · exact (intCast_eq_intCast_iff_dvd_sub _ _ _).mp (by simpa using (h2 _ (by omega)).symm)
    · rw [Int.abs_eq_natAbs, pow_succ]
      have : ((x - y).natAbs : ℤ) < 2 ^ (x - y).natAbs := by exact_mod_cast Nat.lt_two_pow_self
      omega
  have : NeZero n := ⟨hn⟩
  -- The difference is the cast of its value, which `n` divides because every prime power
  -- dividing `n` does.
  rw [← sub_eq_zero, ← natCast_zmod_val (x - y), natCast_eq_zero_iff]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hpk ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  rw [← natCast_eq_zero_iff, natCast_val, cast_sub hpk, h p k hp hk hpk, sub_self]

/-- *A unit is determined by its reductions modulo prime powers.* Two units modulo {lean}`n` whose
images under {name}`ZMod.unitsMap` agree for every prime power $`p^k` dividing {lean}`n` are equal.
-/
theorem units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd {n : ℕ} {u v : (ZMod n)ˣ}
    (h : ∀ p k : ℕ, p.Prime → k ≠ 0 → (hpk : p ^ k ∣ n) → unitsMap hpk u = unitsMap hpk v) :
    u = v :=
  Units.ext <| eq_of_forall_cast_eq_of_prime_pow_dvd fun p k hp hk hpk ↦
    congr_arg Units.val (h p k hp hk hpk)

/-- The component at {lean}`p` of the Chinese remainder isomorphism {name}`ZMod.equivPi` is
reduction modulo {lean}`(p : ℕ) ^ n.factorization p`. -/
@[simp]
theorem equivPi_apply (n : ℕ) (hn : n ≠ 0) (x : ZMod n) (p : n.primeFactors) :
    equivPi n hn x p = castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) x :=
  RingHom.congr_fun
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (equivPi n hn).toRingHom)
      (castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))) x

/-- *The Chinese remainder theorem for units*: $`(\mathbb{Z}/n)^x` is the product of the unit groups
modulo the prime powers exactly dividing {lean}`n`. -/
noncomputable def unitsEquivPi {n : ℕ} (hn : n ≠ 0) :
    (ZMod n)ˣ ≃* Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ :=
  (Units.mapEquiv (equivPi n hn).toMulEquiv).trans MulEquiv.piUnits

/-- The component at {lean}`p` of {name}`ZMod.unitsEquivPi` is reduction modulo $`p^v_p(n)`. -/
@[simp]
theorem unitsEquivPi_apply {n : ℕ} (hn : n ≠ 0) (u : (ZMod n)ˣ) (p : n.primeFactors) :
    unitsEquivPi hn u p = unitsMap (Nat.ordProj_dvd n p) u := by
  ext
  simp [unitsEquivPi, MulEquiv.piUnits, unitsMap_def]

/-- The unit of $`\mathbb{Z}/n` with components {lean}`v` reduces to {lean}`v p` modulo $`p^v_p(n)`.
-/
@[simp]
theorem unitsMap_unitsEquivPi_symm {n : ℕ} (hn : n ≠ 0)
    (v : Π p : n.primeFactors, (ZMod (p ^ n.factorization p))ˣ) (p : n.primeFactors) :
    unitsMap (Nat.ordProj_dvd n p) ((unitsEquivPi hn).symm v) = v p := by
  rw [← unitsEquivPi_apply hn, MulEquiv.apply_symm_apply]

/-! ### Divisibility inside {forward_lean}`ZMod n` -/

/-- *Divisibility in $`\mathbb{Z}/n\mathbb{Z}` from annihilators.* For $`n \ne 0`, $`d \mid x` in
{lean}`ZMod n` if and only if every annihilator of {lean}`d` also annihilates {lean}`x`. -/
theorem dvd_iff_forall_mul_eq_zero {n : ℕ} [NeZero n] {d x : ZMod n} :
    d ∣ x ↔ ∀ r : ZMod n, r * d = 0 → r * x = 0 := by
  refine ⟨by rintro ⟨c, rfl⟩ r hr; rw [← mul_assoc, hr, zero_mul], fun h ↦ ?_⟩
  set g := Nat.gcd d.val n
  obtain ⟨m, hm⟩ : g ∣ n := Nat.gcd_dvd_right _ _
  have hmpos : 0 < m := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [hm, h0, mul_zero])
  -- `m = n / g` kills `d`
  have hmd : (m : ZMod n) * d = 0 := by
    obtain ⟨k, hk⟩ : g ∣ d.val := Nat.gcd_dvd_left _ _
    rw [← natCast_zmod_val d, ← Nat.cast_mul, natCast_eq_zero_iff, hk]
    exact ⟨k, by rw [← mul_assoc, mul_comm m g, ← hm]⟩
  -- hence `m` kills `x`, so `g ∣ x.val`
  have hgx : g ∣ x.val := by
    have hmx := h _ hmd
    rw [← natCast_zmod_val x, ← Nat.cast_mul, natCast_eq_zero_iff] at hmx
    refine (Nat.mul_dvd_mul_iff_left hmpos).1 ?_
    rwa [mul_comm m g, ← hm]
  calc d ∣ (g : ZMod n) := ⟨d⁻¹, (mul_inv_eq_gcd d).symm⟩
    _ ∣ (x.val : ZMod n) := Nat.cast_dvd_cast hgx
    _ = x := natCast_zmod_val x

end ZMod
