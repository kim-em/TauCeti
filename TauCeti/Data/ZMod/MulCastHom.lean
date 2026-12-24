/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.SetTheory.Cardinal.Finite
import scripts.DocRoles

set_option doc.verso true

/-!
# Multiplication by $`k` from {forward_lean}`ZMod m` to {forward_lean}`ZMod (m * k)`

For natural numbers $`m`, $`k` and $`n = m \cdot k`, multiplication by $`k` is a well-defined
additive homomorphism {forward_lean}`ZMod m →+ ZMod n`: the class of an integer $`a` modulo $`m`
goes to the class of $`a \cdot k` modulo $`n`. Together with the reduction {name}`ZMod.castHom`, a
ring homomorphism {forward_lean}`ZMod n →+* ZMod k` it forms, for $`k \ne 0`, the short exact
sequence of cyclic groups

$$`0 \to \operatorname{ZMod} m \to \operatorname{ZMod} n \to \operatorname{ZMod} k \to 0`

since multiplication by $`k \ne 0` is injective, the reduction is surjective, and the classes killed
by the reduction are exactly the multiples of $`k` (for $`k = 0` the multiplication is the zero map,
and only the exactness at {forward_lean}`ZMod n` and the surjectivity survive). The multiplications
compose, and they commute with the reductions. The instance of interest is $`m = p^i`, $`k = p^j`,
$`n = p^{i+j}`, which gives the sequences
$`0 \to \mathbb{Z}/p^i \to \mathbb{Z}/p^{i+j} \to \mathbb{Z}/p^j \to 0` of the coefficient systems
of $`p`-adic characters.

## Main definitions

* {forward_lean}`ZMod.mulCastHom k h`: multiplication by $`k`, {forward_lean}`ZMod m →+ ZMod n`, for
  $`h : m \cdot k = n`.

## Main results

* {forward}`ZMod.mulCastHom_injective`: multiplication by $`k \ne 0` is injective.
* {forward}`ZMod.val_natCast_mul_val`: the residue $`k x` modulo $`m \cdot k` of a residue $`x`
  modulo $`m` has value {forward_lean}`k * (x : ZMod m).val`.
* {forward}`ZMod.exact_mulCastHom_castHom`: exactness of {forward_lean}`ZMod m → ZMod n → ZMod k`.
* {forward}`ZMod.mulCastHom_mulCastHom`: two successive multiplications compose to one.
* {forward}`ZMod.castHom_mulCastHom_eq_mulCastHom_castHom`: the reductions commute with the
  multiplications.
* {forward}`ZMod.natCard_ker_castHom`: for $`k \ne 0` the kernel of the reduction
  {forward_lean}`ZMod n → ZMod k` has {name}`Nat.card` equal to $`m`; for $`m \ne 0` it has $`m`
  elements.
* {forward}`ZMod.natCard_ker_compLeft_castHom`: the kernel of the coordinatewise reduction
  {forward_lean}`(σ → ZMod n) → (σ → ZMod k)` has {name}`Nat.card` equal to $`m^{|\sigma|}`.
* {forward}`ZMod.castHom_eq_zero_iff_natCast_dvd`: that kernel consists of the multiples of $`k`.
* {forward}`ZMod.natCast_mul_eq_zero_iff`: for $`m \ne 0` that kernel is the annihilator of $`m`, so
  that multiplying by $`m` and reducing modulo $`k` detect the same classes.
* {forward}`ZMod.ker_castHom_sq_eq_bot`: for $`m \mid k` that kernel is a square-zero ideal, so that
  {forward_lean}`ZMod n → ZMod k` is a square-zero extension; for $`p^{r+1} \to p^r` with $`r \ge 1`
  this is the step in which Hensel-type lifting arguments over $`\mathbb{Z}/p^r` take place.
* {forward}`ZMod.mul_eq_zero_of_castHom_eq_zero`: for $`m \mid k`, two residues modulo $`n` that
  vanish modulo $`k` have product zero.
* {forward}`ZMod.filter_castHom_eq_and_not_isUnit`: for a prime $`k` not dividing $`m`, the only
  non-unit modulo $`n` reducing to a unit $`t` modulo $`m` is $`k (k^{-1} t)`.
-/

public section

namespace ZMod

variable {m n : ℕ} (k : ℕ) (h : m * k = n)

/-- *Multiplication by {lean}`k`, {lean}`ZMod m →+ ZMod n`* for $`n = m \cdot k`: the class of an
integer $`a` modulo {lean}`m` goes to the class of $`a \cdot k` modulo {lean}`n`. -/
def mulCastHom : ZMod m →+ ZMod n :=
  ZMod.lift m ⟨zmultiplesHom (ZMod n) (k : ZMod n), by
    rw [zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, h, natCast_self]⟩

/-- Multiplication by {lean}`k` on the class of an integer {lean}`a` is the class of $`a \cdot k`.
-/
@[simp]
theorem mulCastHom_intCast (a : ℤ) : mulCastHom k h (a : ZMod m) = (a : ZMod n) * k := by
  rw [mulCastHom, lift_coe, zmultiplesHom_apply, zsmul_eq_mul]

/-- Multiplication by {lean}`k` sends a class to {lean}`k` times its cast, for any representative.
-/
theorem mulCastHom_apply (a : ZMod m) : mulCastHom k h a = (a.cast : ZMod n) * k := by
  conv_lhs => rw [← intCast_zmod_cast a]
  rw [mulCastHom_intCast, intCast_cast]

/-- Multiplication by $`k \ne 0` is injective on {lean}`ZMod m`: if $`m \cdot k \mid a \cdot k` then
$`m \mid a`. -/
theorem mulCastHom_injective (hk : k ≠ 0) : Function.Injective (mulCastHom k h) := by
  rw [mulCastHom, lift_injective]
  intro a ha
  have ha' : ((a * k : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast]
    simpa only [zmultiplesHom_apply, zsmul_eq_mul] using ha
  rw [intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_right (by exact_mod_cast hk)] at ha'
  exact (intCast_zmod_eq_zero_iff_dvd a m).2 ha'

/-- The residue $`k x` modulo $`n = m \cdot k` of a residue {lean}`x` modulo {lean}`m` has value
{lean}`k * x.val`. -/
theorem val_natCast_mul_val {k : ℕ} (hn : n = m * k) (x : ZMod m) :
    ((k * x.val : ℕ) : ZMod n).val = k * x.val := by
  rcases n.eq_zero_or_pos with rfl | hpos
  · simp [ZMod.val_natCast]
  · have hm : 0 < m := Nat.pos_of_mul_pos_right (hn ▸ hpos)
    have hk : 0 < k := Nat.pos_of_mul_pos_left (hn ▸ hpos)
    have : NeZero m := ⟨hm.ne'⟩
    exact ZMod.val_natCast_of_lt (by
      rw [hn, mul_comm m]
      exact Nat.mul_lt_mul_of_pos_left x.val_lt hk)

/-- Multiplication by $`1` is the identity. -/
@[simp]
theorem mulCastHom_one : mulCastHom 1 (mul_one m) = AddMonoidHom.id (ZMod m) :=
  AddMonoidHom.ext fun a ↦ by
    obtain ⟨a, rfl⟩ := intCast_surjective a
    rw [mulCastHom_intCast, Nat.cast_one, mul_one, AddMonoidHom.id_apply]

/-- Two successive multiplications, by {lean}`k` and then by {lean}`k₂`, compose to the
multiplication by $`k \cdot k_2`. The index equation of the composite is taken as a hypothesis, so
that any proof of it may be used. -/
theorem mulCastHom_mulCastHom {n₂ : ℕ} (k₂ : ℕ) (h₂ : n * k₂ = n₂) (h₁₂ : m * (k * k₂) = n₂)
    (a : ZMod m) : mulCastHom k₂ h₂ (mulCastHom k h a) = mulCastHom (k * k₂) h₁₂ a := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, ← Int.cast_natCast k, ← Int.cast_mul, mulCastHom_intCast,
    mulCastHom_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_assoc]

/-- Multiplication by {lean}`k` is semilinear for the reduction {lean}`ZMod n → ZMod m`: scaling a
class of {lean}`ZMod m` by the reduction of {lean}`b : ZMod n` and then multiplying by {lean}`k` is
scaling the result by {lean}`b`. -/
theorem mulCastHom_castHom_mul (b : ZMod n) (a : ZMod m) :
    mulCastHom k h (castHom (Dvd.intro k h) (ZMod m) b * a) = b * mulCastHom k h a := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  obtain ⟨b, rfl⟩ := intCast_surjective b
  rw [map_intCast, ← Int.cast_mul, mulCastHom_intCast, mulCastHom_intCast, Int.cast_mul,
    mul_assoc]

-- Not `@[simp]`: Mathlib's simp lemma `ZMod.castHom_apply` rewrites the left-hand side to
-- `(mulCastHom k h a).cast` first, so the tagged lemma fails the `simpNF` linter; the simp normal
-- form is `cast_mulCastHom` below.
/-- The reduction modulo {lean}`k` kills the multiples of {lean}`k`. -/
theorem castHom_mulCastHom (a : ZMod m) :
    castHom (Dvd.intro_left m h) (ZMod k) (mulCastHom k h a) = 0 := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, map_mul, map_natCast, natCast_self, mul_zero]

/-- The cast of a multiple of {lean}`k` to {lean}`ZMod k` vanishes: the simp normal form of
{name}`castHom_mulCastHom`. -/
@[simp]
theorem cast_mulCastHom (a : ZMod m) : ((mulCastHom k h a).cast : ZMod k) = 0 := by
  rw [← castHom_apply (h := Dvd.intro_left m h), castHom_mulCastHom]

/-- *Exactness of {lean}`ZMod m → ZMod n → ZMod k`*: the classes modulo $`n = m \cdot k` killed by
the reduction modulo {lean}`k` are exactly the multiples of {lean}`k`. -/
theorem exact_mulCastHom_castHom :
    Function.Exact (mulCastHom k h) (castHom (Dvd.intro_left m h) (ZMod k)) := by
  intro y
  obtain ⟨b, rfl⟩ := intCast_surjective y
  rw [map_intCast, intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, by rw [mulCastHom_intCast, Int.cast_mul, Int.cast_natCast, mul_comm]⟩
  · rintro ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := intCast_surjective x
    have hx' : ((a * k : ℤ) : ZMod n) = b := by
      rw [Int.cast_mul, Int.cast_natCast, ← mulCastHom_intCast k h]
      exact hx
    rw [intCast_eq_intCast_iff_dvd_sub] at hx'
    have hk : (k : ℤ) ∣ n := by exact_mod_cast Dvd.intro_left m h
    simpa using (hk.trans hx').add (dvd_mul_left (k : ℤ) a)

/-- The reductions commute with the multiplications: reducing $`k \cdot a` modulo {lean}`n'` is
{lean}`k` times the reduction of {lean}`a` modulo {lean}`m'`, for $`m' \cdot k = n'`. Both
divisibilities are hypotheses, so that any proofs of them may be used. -/
theorem castHom_mulCastHom_eq_mulCastHom_castHom {m' n' : ℕ} (h' : m' * k = n') (hm : m' ∣ m)
    (hn : n' ∣ n) (a : ZMod m) :
    castHom hn (ZMod n') (mulCastHom k h a) = mulCastHom k h' (castHom hm (ZMod m') a) := by
  obtain ⟨a, rfl⟩ := intCast_surjective a
  rw [mulCastHom_intCast, map_mul, map_intCast, map_natCast, map_intCast, mulCastHom_intCast]

/-- *The kernel of the reduction {lean}`ZMod n → ZMod k` has {name}`Nat.card` equal to {lean}`m`*
for $`n = m \cdot k` and $`k \ne 0`: by exactness it is the image of the injective multiplication by
{lean}`k` on {lean}`ZMod m`. For $`m \ne 0` the kernel therefore has exactly {lean}`m` elements; for
$`m = 0` it is infinite and both sides are $`0`. -/
theorem natCard_ker_castHom (hk : k ≠ 0) :
    Nat.card (RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k))) = m := by
  refine (Nat.card_congr ((Equiv.ofInjective _ (mulCastHom_injective k h hk)).trans
    (Equiv.subtypeEquivRight fun y => ?_))).symm.trans (Nat.card_zmod m)
  rw [RingHom.mem_ker]
  exact ((exact_mulCastHom_castHom k h) y).symm

/-- *The coordinatewise reduction {forward_lean}`(σ → ZMod n) → (σ → ZMod k)` has $`m^{|\sigma|}`
elements in its kernel* for $`n = m \cdot k` and $`k \ne 0`: its kernel is the product of
$`|\sigma|` copies of the kernel of the reduction {lean}`ZMod n → ZMod k`. -/
theorem natCard_ker_compLeft_castHom (σ : Type*) [Fintype σ] (hk : k ≠ 0) :
    Nat.card ((castHom (Dvd.intro_left m h) (ZMod k)).toAddMonoidHom.compLeft σ).ker =
      m ^ Fintype.card σ := by
  have e : ((castHom (Dvd.intro_left m h) (ZMod k)).toAddMonoidHom.compLeft σ).ker ≃
      (σ → RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k))) :=
    (Equiv.subtypeEquivRight fun v ↦ by
      simp only [AddMonoidHom.mem_ker, funext_iff, AddMonoidHom.compLeft_apply,
        Function.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Pi.zero_apply,
        RingHom.mem_ker]).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_eq_fintype_card (α := σ),
    natCard_ker_castHom k h hk]

/-- *The kernel of the reduction {lean}`ZMod n → ZMod k` consists of the multiples of {lean}`k`* for
$`n = m \cdot k`: a class reduces to zero modulo {lean}`k` exactly when {lean}`k` divides it in
{lean}`ZMod n`. -/
theorem castHom_eq_zero_iff_natCast_dvd (z : ZMod n) :
    castHom (Dvd.intro_left m h) (ZMod k) z = 0 ↔ (k : ZMod n) ∣ z := by
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := ((exact_mulCastHom_castHom k h) z).mp hz
    exact ⟨a.cast, by rw [mulCastHom_apply, mul_comm]⟩
  · rintro ⟨c, rfl⟩
    rw [map_mul, map_natCast, natCast_self, zero_mul]

/-- *The kernel of the reduction {lean}`ZMod n → ZMod k` is the annihilator of {lean}`m`* for
$`n = m \cdot k` and $`m \ne 0`: $`m \cdot z` vanishes modulo $`m \cdot k` exactly when {lean}`z`
vanishes modulo {lean}`k`. -/
theorem natCast_mul_eq_zero_iff (hm : m ≠ 0) (z : ZMod n) :
    (m : ZMod n) * z = 0 ↔ castHom (Dvd.intro_left m h) (ZMod k) z = 0 := by
  obtain ⟨a, rfl⟩ := intCast_surjective z
  rw [map_intCast, ← Int.cast_natCast, ← Int.cast_mul, intCast_zmod_eq_zero_iff_dvd,
    intCast_zmod_eq_zero_iff_dvd, ← h, Nat.cast_mul,
    mul_dvd_mul_iff_left (Int.natCast_ne_zero.mpr hm)]

/-- *The kernel of the reduction {lean}`ZMod n → ZMod k` squares to zero* for $`n = m \cdot k` with
$`m \mid k`: the product of two multiples of {lean}`k` is a multiple of $`k \cdot k`, which
{lean}`n` divides. -/
theorem ker_castHom_sq_eq_bot (hmk : m ∣ k) :
    RingHom.ker (castHom (Dvd.intro_left m h) (ZMod k)) ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro x hx y hy
  obtain ⟨a, rfl⟩ := ((exact_mulCastHom_castHom k h) x).mp hx
  obtain ⟨b, rfl⟩ := ((exact_mulCastHom_castHom k h) y).mp hy
  have hkk : ((k * k : ℕ) : ZMod n) = 0 := by
    rw [natCast_eq_zero_iff, ← h]
    exact mul_dvd_mul_right hmk k
  rw [Ideal.mem_bot, mulCastHom_apply, mulCastHom_apply, mul_mul_mul_comm, ← Nat.cast_mul, hkk,
    mul_zero]

/-- Two residues modulo $`n = m \cdot k` with $`m \mid k` that both reduce to zero modulo {lean}`k`
have product zero. -/
theorem mul_eq_zero_of_castHom_eq_zero (hmk : m ∣ k) {x y : ZMod n}
    (hx : castHom (Dvd.intro_left m h) (ZMod k) x = 0)
    (hy : castHom (Dvd.intro_left m h) (ZMod k) y = 0) : x * y = 0 := by
  rw [← Ideal.mem_bot, ← ker_castHom_sq_eq_bot k h hmk, pow_two]
  exact Ideal.mul_mem_mul (RingHom.mem_ker.2 hx) (RingHom.mem_ker.2 hy)

/-- *The non-unit in a fibre over a unit.* For a prime {lean}`k` not dividing {lean}`m`,
$`n = m \cdot k` and a unit {lean}`t` modulo {lean}`m`, exactly one residue modulo {lean}`n`
reducing to {lean}`t` modulo {lean}`m` is not a unit: the multiple
{lean}`mulCastHom k h ((k : ZMod m)⁻¹ * (t : ZMod m))` of {lean}`k`, where $`k^{-1}` is the inverse
of {lean}`k` in {lean}`ZMod m`. -/
theorem filter_castHom_eq_and_not_isUnit [Fact k.Prime] [NeZero m] [NeZero n]
    (hkm : k.Coprime m) (t : (ZMod m)ˣ) :
    ({y : ZMod n | castHom (Dvd.intro k h) (ZMod m) y = t ∧ ¬IsUnit y} : Finset _) =
      {mulCastHom k h ((k : ZMod m)⁻¹ * (t : ZMod m))} := by
  subst h
  have hk : k.Prime := Fact.out
  have hcm (a : ZMod m) :
      castHom (Dvd.intro k rfl) (ZMod m) (mulCastHom k rfl a) = a * k := by
    rw [mulCastHom_apply, map_mul, map_natCast, castHom_apply,
      cast_cast_zmod_of_le (Nat.le_mul_of_pos_right m hk.pos)]
  have hinv : (k : ZMod m) * (k : ZMod m)⁻¹ = 1 := coe_mul_inv_eq_one k hkm
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy ↦ ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun hu ↦ ?_⟩
    · rw [hcm, mul_comm, ← mul_assoc, hinv, one_mul]
    · have h0 := castHom_mulCastHom k rfl ((k : ZMod m)⁻¹ * (t : ZMod m))
      exact not_isUnit_zero (h0 ▸ hu.map (castHom (Dvd.intro_left m rfl) (ZMod k)))
  obtain ⟨-, hyt, hyu⟩ := Finset.mem_filter.1 hy
  -- The representative of `y` is prime to `m`, so it is divisible by `k`.
  have hym : y.val.Coprime m := by
    rw [← isUnit_iff_coprime, ← cast_eq_val, ← castHom_apply (h := Dvd.intro k rfl), hyt]
    exact t.isUnit
  have hky : castHom (Dvd.intro_left m rfl) (ZMod k) y = 0 := by
    rw [castHom_apply, cast_eq_val, natCast_eq_zero_iff]
    by_contra hnd
    refine hyu ?_
    rw [← natCast_zmod_val y, isUnit_iff_coprime]
    exact Nat.Coprime.mul_right hym (hk.coprime_iff_not_dvd.2 hnd).symm
  obtain ⟨a, rfl⟩ := (exact_mulCastHom_castHom k rfl y).1 hky
  rw [hcm] at hyt
  rw [← hyt, mul_comm (k : ZMod m)⁻¹, mul_assoc, hinv, mul_one]

end ZMod
