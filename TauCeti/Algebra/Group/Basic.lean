/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Set.Function
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Group
import scripts.DocRoles

set_option doc.verso true

/-!
# Basic identities in groups

## Main results

* {forward}`TauCeti.inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv`: in a group,
  $`b^{-1} \cdot a = d^{-1} \cdot c` if and only if $`a \cdot c^{-1} = b \cdot d^{-1}`. In a
  commutative group, Mathlib's {name}`inv_mul_eq_inv_mul_iff_mul_eq_mul` gives the equivalent
  $`a \cdot d = c \cdot b`.
* {forward}`TauCeti.apply_iterate_eq_pow_mul`: a monoid-valued function that scales by $`a` along a
  self-map $`\varphi` scales by $`a^n` along $`\varphi^n`.
* {forward}`TauCeti.ite_inv_of_mul_self` and {forward}`TauCeti.ite_neg_of_add_self`: inverting
  $`(\text{if } p \text{ then } t \text{ else } 1)` leaves it unchanged when $`t \cdot t = 1`.
* {forward}`TauCeti.ite_mul_ite_of_mul_self` and {forward}`TauCeti.ite_add_ite_of_add_self`:
  multiplying two $`\{1, t\}` indicators produces
  $`(\text{if } \operatorname{Xor}(p, q) \text{ then } t \text{ else } 1)`.
* {forward}`TauCeti.ite_mul_ite_mul_ite_of_mul_self` and
  {forward}`TauCeti.ite_add_ite_add_ite_of_add_self`: multiplying three $`\{1, t\}` indicators
  produces
  $`(\text{if } \operatorname{Xor}(p, \operatorname{Xor}(q, r)) \text{ then } t \text{ else } 1)`.
* {forward}`TauCeti.eq_of_eq_neg_of_ne_of_eq_one_or_neg_one`: if $`a` and $`c` are distinct elements
  of $`\{1, -1\}` and $`b = -a`, then $`b = c`.
* {forward}`TauCeti.conj_mul_eq_inv_of_mul_self_eq_one` and
  {forward}`TauCeti.semiconjBy_mul_inv_of_mul_self_eq_one`: the first of two involutions inverts
  their product by conjugation.
* {forward}`TauCeti.semiconjBy_mul_zpow_neg_of_mul_self_eq_one`: the same involution semiconjugates
  every integer power of the product to its negative power.
* {forward}`TauCeti.mul_zpow_conj_of_mul_self_eq_one`: conjugating the first involution by the
  negative $`j`-th power of the product multiplies it on the right by the $`(2 \cdot j)`-th power.
* {forward}`TauCeti.div_mem_iff_symm` and {forward}`TauCeti.sub_mem_iff_symm`: if $`x \mapsto g / x`
  (or the point reflection $`x \mapsto g - x`) maps $`t` onto $`s`, then it maps $`s` onto $`t`.
* {forward}`TauCeti.zpow_conj_of_conj`: conjugating a $`\mathbb{Z}`-indexed family shifted by $`h`
  by $`h^n` shifts its index by $`n`.
* {forward}`TauCeti.comm_of_abs_le`: in a shifted family, pairwise commutation for $`|i - j| \le N`
  follows from commutation of $`a(0)` with $`a(d)` for $`1 \le d \le N`.
* {forward}`Commute.apply_right_of_conj`: if $`g` commutes with $`h` and a map $`T` takes
  $`g \cdot h \cdot g^{-1}` to $`g \cdot T(h) \cdot g^{-1}`, then $`g` commutes with $`T(h)`. So a
  map that commutes with conjugation maps every centralizer to itself.
* {forward}`Set.MapsTo.mul_pow` and {forward}`Set.MapsTo.add_nsmul`: a set stable under right
  multiplication by $`g` (under adding $`g`) is stable under right multiplication by $`g^n` (under
  adding $`n \cdot g`).
-/

public section

namespace TauCeti

section

variable {G : Type*} [Group G] {a b c d : G}

/-- Two left quotients $`b^{-1} \cdot a` and $`d^{-1} \cdot c` are equal exactly when the right
quotients $`a \cdot c^{-1}` and $`b \cdot d^{-1}` are. -/
@[to_additive /-- Two left differences $`-b + a` and $`-d + c` are equal exactly when the right
differences $`a + -c` and $`b + -d` are. -/]
theorem inv_mul_eq_inv_mul_iff_mul_inv_eq_mul_inv : b⁻¹ * a = d⁻¹ * c ↔ a * c⁻¹ = b * d⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]

end

/-- A function that scales by {lean}`a` along {lean}`φ` scales by $`a^n` along $`\varphi^n`. -/
@[to_additive /-- A function that shifts by {lean}`a` along {lean}`φ` shifts by $`n \cdot a` along
$`\varphi^n`. -/]
theorem apply_iterate_eq_pow_mul {S M : Type*} [Monoid M] {φ : S → S} {a : M} {h : S → M}
    (hh : ∀ s, h (φ s) = a * h s) (n : ℕ) (s : S) : h (φ^[n] s) = a ^ n * h s :=
  (Function.Semiconj.iterate_right (gb := (a * ·)) hh n s).trans (mul_left_iterate_apply a _)

/-- When $`t \cdot t = 1` in a group, inverting {lean}`if p then t else 1` returns
{lean}`if p then t else 1`. -/
@[to_additive (attr := simp) /-- When $`t + t = 0` in an additive group, negating
{lean}`if p then t else 0` returns {lean}`if p then t else 0`. -/]
theorem ite_inv_of_mul_self {G : Type*} [Group G] {t : G} (ht : t * t = 1) (p : Prop)
    [Decidable p] : (if p then t else 1)⁻¹ = if p then t else 1 := by
  split_ifs
  · exact inv_eq_of_mul_eq_one_right ht
  · exact inv_one

/-- If $`a \cdot a = 1` and $`b \cdot b = 1`, conjugating $`a \cdot b` by the self-inverse {lean}`a`
gives $`(a \cdot b)^{-1}`. -/
theorem conj_mul_eq_inv_of_mul_self_eq_one {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) :
    a * (a * b) * a = (a * b)⁻¹ := by
  simp only [mul_inv_rev, inv_eq_of_mul_eq_one_right hb, inv_eq_of_mul_eq_one_right ha,
    ← mul_assoc, ha, one_mul]

/-- The first of two involutions semiconjugates their product to its inverse. -/
theorem semiconjBy_mul_inv_of_mul_self_eq_one {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) :
    SemiconjBy a (a * b) (a * b)⁻¹ := by
  calc
    a * (a * b) = a * (a * b) * a * a := by rw [mul_assoc (a * (a * b)), ha, mul_one]
    _ = (a * b)⁻¹ * a := by rw [conj_mul_eq_inv_of_mul_self_eq_one ha hb]

/-- The first of two involutions semiconjugates each integer power of their product
to the corresponding negative power. -/
theorem semiconjBy_mul_zpow_neg_of_mul_self_eq_one {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) (j : ℤ) :
    SemiconjBy a ((a * b) ^ j) ((a * b) ^ (-j)) := by
  rw [← inv_zpow']
  cases j with
  | ofNat n =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast] using
      (semiconjBy_mul_inv_of_mul_self_eq_one ha hb).pow_right n
  | negSucc n =>
    have hinv : SemiconjBy a (a * b)⁻¹ (a * b) := by
      rw [SemiconjBy, mul_inv_rev, inv_eq_of_mul_eq_one_right ha, inv_eq_of_mul_eq_one_right hb,
        mul_assoc]
    simpa only [zpow_negSucc, inv_pow, inv_inv] using hinv.pow_right (n + 1)

/-- For two involutions {lean}`a` and {lean}`b`, conjugating {lean}`a` by $`(a \cdot b)^{-j}` gives
$`a \cdot (a \cdot b)^{2 \cdot j}`. -/
theorem mul_zpow_conj_of_mul_self_eq_one {M : Type*} [DivisionMonoid M] {a b : M}
    (ha : a * a = 1) (hb : b * b = 1) (j : ℤ) :
    (a * b) ^ (-j) * a * (a * b) ^ j = a * (a * b) ^ (2 * j) := by
  rw [(semiconjBy_mul_zpow_neg_of_mul_self_eq_one ha hb j).eq.symm, mul_assoc,
    zpow_mul', zpow_two]

/-- When $`t \cdot t = 1`, the product of {lean}`if p then t else 1` and {lean}`if q then t else 1`
is {lean}`if Xor p q then t else 1`. -/
@[to_additive /-- When $`t + t = 0`, the sum of {lean}`if p then t else 0` and
{lean}`if q then t else 0` is {lean}`if Xor p q then t else 0`. -/]
theorem ite_mul_ite_of_mul_self {M : Type*} [MulOneClass M] {t : M} (ht : t * t = 1) (p q : Prop)
    [Decidable p] [Decidable q] :
    (if p then t else 1) * (if q then t else 1) = if Xor p q then t else 1 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, Xor, ht]

/-- When $`t \cdot t = 1`, the product of three $`\{1, t\}` indicators is {lean}`t` when an odd
number of the conditions hold ({lean}`Xor p (Xor q r)`), and $`1` otherwise. -/
@[to_additive /-- When $`t + t = 0`, the sum of three $`\{0, t\}` indicators is {lean}`t` when an
odd number of the conditions hold ({lean}`Xor p (Xor q r)`), and $`0` otherwise. -/]
theorem ite_mul_ite_mul_ite_of_mul_self {M : Type*} [MulOneClass M] {t : M} (ht : t * t = 1)
    (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (if p then t else 1) * (if q then t else 1) * (if r then t else 1) =
      if Xor p (Xor q r) then t else 1 := by
  rw [ite_mul_ite_of_mul_self ht, ite_mul_ite_of_mul_self ht]
  congr 1
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> simp [hp, hq, hr, Xor]

/-- If {lean}`a` and {lean}`c` are distinct elements of $`\{1, -1\}` and $`b = -a`, then $`b = c`.
-/
theorem eq_of_eq_neg_of_ne_of_eq_one_or_neg_one {α : Type*} [One α] [InvolutiveNeg α]
    {a b c : α} (ha : a = 1 ∨ a = -1) (hc : c = 1 ∨ c = -1) (hba : b = -a) (hac : a ≠ c) :
    b = c := by
  rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
  · exact absurd rfl hac
  · exact hba
  · exact hba.trans (neg_neg 1)
  · exact absurd rfl hac

/-- If $`x \mapsto g / x` maps {lean}`t` onto {lean}`s`, then it maps {lean}`s` onto {lean}`t`,
since it is an involution. -/
@[to_additive /-- If the point reflection $`x \mapsto g - x` maps {lean}`t` onto {lean}`s`, then it
maps {lean}`s` onto {lean}`t`, since it is an involution. -/]
theorem div_mem_iff_symm {G : Type*} [CommGroup G] {g : G} {s t : Set G}
    (hs : ∀ x, g / x ∈ s ↔ x ∈ t) (x : G) : g / x ∈ t ↔ x ∈ s := by
  rw [← hs, div_div_cancel]

/-- Conjugating a shifted family $`a : \mathbb{Z} \to G` (satisfying
{lean}`h * a k * h⁻¹ = a (k + 1)`) by $`h^n` shifts the index by {lean}`n`. -/
theorem zpow_conj_of_conj {G : Type*} [Group G] {a : ℤ → G} {h : G}
    (h_conj : ∀ k : ℤ, h * a k * h⁻¹ = a (k + 1)) (n k : ℤ) :
    h ^ n * a k * (h ^ n)⁻¹ = a (k + n) := by
  have h_inv : ∀ j : ℤ, h⁻¹ * a j * h = a (j - 1) := fun j => by
    have := h_conj (j - 1)
    rw [sub_add_cancel] at this
    calc h⁻¹ * a j * h = h⁻¹ * (h * a (j - 1) * h⁻¹) * h := by rw [this]
      _ = a (j - 1) := by group
  induction n using Int.induction_on generalizing k with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one, mul_inv_rev]
    calc h ^ (n : ℤ) * h * a k * (h⁻¹ * (h ^ (n : ℤ))⁻¹)
        = h ^ (n : ℤ) * (h * a k * h⁻¹) * (h ^ (n : ℤ))⁻¹ := by group
      _ = h ^ (n : ℤ) * a (k + 1) * (h ^ (n : ℤ))⁻¹ := by rw [h_conj]
      _ = a (k + 1 + n) := by rw [ih]
      _ = a (k + ((n : ℤ) + 1)) := by rw [add_assoc, add_comm (1 : ℤ)]
  | pred n ih =>
    rw [zpow_sub, zpow_one, mul_inv_rev, inv_inv]
    calc h ^ (-(n : ℤ)) * h⁻¹ * a k * (h * (h ^ (-(n : ℤ)))⁻¹)
        = h ^ (-(n : ℤ)) * (h⁻¹ * a k * h) * (h ^ (-(n : ℤ)))⁻¹ := by group
      _ = h ^ (-(n : ℤ)) * a (k - 1) * (h ^ (-(n : ℤ)))⁻¹ := by rw [h_inv]
      _ = a (k - 1 + -(n : ℤ)) := by rw [ih]
      _ = a (k + (-(n : ℤ) - 1)) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-1 : ℤ)]

/-- If $`a : \mathbb{Z} \to G` is shifted by conjugation by {lean}`h` and {lean}`a 0` commutes with
$`a(d)` for all $`1 \le d \le N`, then {lean}`a i` and {lean}`a j` commute whenever
$`|i - j| \le N`.
-/
theorem comm_of_abs_le {G : Type*} [Group G] {a : ℤ → G} {h : G}
    (h_conj : ∀ k : ℤ, h * a k * h⁻¹ = a (k + 1)) {N : ℕ}
    (h0 : ∀ d : ℕ, 1 ≤ d → d ≤ N → a 0 * a d = a d * a 0)
    {i j : ℤ} (hij : |i - j| ≤ N) : a i * a j = a j * a i := by
  have aux : ∀ x y : ℤ, x ≤ y → y - x ≤ N → a x * a y = a y * a x := fun x y hle hsub => by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · set d : ℕ := (y - x).toNat
      have hd_eq : (d : ℤ) = y - x := by omega
      have hconj := congrArg (fun g => h ^ x * g * (h ^ x)⁻¹) (h0 d (by omega) (by omega))
      have h1 := zpow_conj_of_conj h_conj x 0
      have h2 := zpow_conj_of_conj h_conj x d
      simp only [zero_add, show (d : ℤ) + x = y by omega] at h1 h2
      set g := h ^ x
      calc a x * a y = (g * a 0 * g⁻¹) * (g * a d * g⁻¹) := by rw [h1, h2]
        _ = g * (a 0 * a d) * g⁻¹ := by group
        _ = g * (a d * a 0) * g⁻¹ := hconj
        _ = a y * a x := by rw [← h1, ← h2]; group
  rcases le_total i j with hle | hle
  · exact aux i j hle (by rw [abs_le] at hij; omega)
  · exact (aux j i hle (by rw [abs_le] at hij; omega)).symm

end TauCeti

namespace Commute

variable {G : Type*} [Group G] {g h : G}

/-- If {lean}`g` commutes with {lean}`h` and a map {lean}`T` takes $`g \cdot h \cdot g^{-1}` to
{lean}`g * T h * g⁻¹`, then {lean}`g` commutes with {lean}`T h`. -/
@[to_additive /-- If {lean}`g` commutes with {lean}`h` and a map {lean}`T` takes $`g + h + -g` to
{lean}`g + T h + -g`, then {lean}`g` commutes with {lean}`T h`. -/]
theorem apply_right_of_conj {T : G → G} (hc : Commute g h)
    (hT : T (g * h * g⁻¹) = g * T h * g⁻¹) : Commute g (T h) := by
  rw [hc.mul_inv_cancel, eq_mul_inv_iff_mul_eq] at hT
  exact (commute_iff_eq _ _).2 hT.symm

end Commute

namespace Set

/-- A set stable under right multiplication by {lean}`g` is stable under right multiplication by
every power $`g^n`. -/
@[to_additive /-- A set stable under adding {lean}`g` is stable under adding every multiple
$`n \cdot g`. -/]
theorem MapsTo.mul_pow {M : Type*} [Monoid M] {s : Set M} {g : M} (hs : MapsTo (· * g) s s)
    (n : ℕ) : MapsTo (· * g ^ n) s s := by
  simpa only [mul_right_iterate] using hs.iterate n

end Set
