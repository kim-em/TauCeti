/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Tactic.FieldSimp
import scripts.DocRoles

set_option doc.verso true

/-!
# Power comparisons in ordered monoids with zero

This file collects power-comparison lemmas for nonnegative elements of a linearly ordered monoid
with zero and divisibility rigidity in discrete archimedean ordered groups with zero:

* a comparison $`x^m \le y^n` depends only on the ratio $`m : n`
  ({forward}`TauCeti.pow_le_pow_iff_of_mul_eq`);
* replacing the base $`c \ge 0` by $`\max 1 c \ge 1` allows raising the exponent
  ($`c^m \le \max 1 c^n` for $`m \le n`) and re-basing shifted or rescaled geometric bounds
  ($`c^m \le (\max 1 c^k)^n` for $`m \le k \cdot n`);
* trading one factor $`c` for two factors $`b \ge 0` with $`c \le b^2` does not decrease
  $`c^s \cdot b^{L - 2 \cdot s}`; this needs only a preorder. In a linearly ordered semifield, this
  bounds the weight of a trace word in the Füredi–Komlós enumeration;
* a strict comparison $`c \cdot a^k < d \cdot b^k` with $`0 \le a \le b` and $`0 < b` persists for
  all larger exponents, which propagates an explicit base case to all large $`n`;
* in a {name}`MulArchimedean` {name}`LinearOrderedCommGroupWithZero` admitting a largest element
  strictly below $`1`, no nonzero element other than $`1` is a $`k`-th power for arbitrarily large
  $`k : \mathbb{N}` ({forward}`TauCeti.eq_one_of_forall_exists_le_pow_eq`).

## Main results

* {forward}`TauCeti.pow_le_pow_iff_of_mul_eq`: $`x^m \le y^n \iff x^{m'} \le y^{n'}` when the
  exponent pairs $`(m, n)` and $`(m', n')` are proportional.
* {forward}`TauCeti.pow_le_max_one_pow`: $`c^m \le \max 1 c^n` for $`0 \le c` and $`m \le n`.
* {forward}`TauCeti.pow_le_max_one_pow_pow`: $`c^m \le (\max 1 c^k)^n` for $`0 \le c` and
  $`m \le k \cdot n`.
* {forward}`TauCeti.zpow_le_max_endpoints`: on a positive interval, an integer power is bounded
  above by the larger of its endpoint values.
* {forward}`TauCeti.mul_mul_pow_le_sq_mul_pow`: $`a \cdot (r \cdot b)^n \le (r^2 \cdot b)^n` when
  $`a \le r^n` and $`0 \le r \cdot b`.
* {forward}`TauCeti.le_one_sup_of_pow_le_pow_mul`: if $`n < m` and $`x^m \le x^n \cdot K`, then
  $`x \le 1 \sqcup K`.
* {forward}`TauCeti.pow_mul_pow_sub_two_mul_le`: for $`0 \le c \le b^2` and $`0 \le b`, the product
  $`c^s \cdot b^{L - 2 \cdot s}` does not increase with $`s` while $`2 \cdot s \le L`.
* {forward}`TauCeti.mul_pow_lt_mul_pow_of_le`: $`c \cdot a^k < d \cdot b^k` implies
  $`c \cdot a^m < d \cdot b^m` for $`k \le m`, $`0 \le c`, $`0 \le a \le b` and $`0 < b`.
* {forward}`TauCeti.pow_mul_pow_sub_le_mul_pow_div_pow`: for $`0 \le c \le b^2`, $`c \le A^2 / m`,
  $`0 \le b \le A \cdot \gamma^2` and $`m > 0`, a word of length $`L` with $`e` distinct edges,
  $`2 \cdot e \le L`, and $`1 \le t \le e + 1` vertices has weight $`c^e \cdot b^{L - 2 \cdot e}` at
  most $`m \cdot A^L \cdot (\gamma^{2 \cdot (L + 2 - 2 \cdot t)} / m^t)`.
* {forward}`TauCeti.eq_one_of_forall_exists_le_pow_eq`: in a {name}`MulArchimedean`
  {forward_lean}`LinearOrderedCommGroupWithZero Γ` admitting a largest element strictly below $`1`,
  a nonzero element that is a $`k`-th power for arbitrarily large $`k : \mathbb{N}` equals $`1`.
-/

public section

namespace TauCeti

/-- In a linearly ordered monoid with zero, raising both sides of $`x^m \le y^n` to a nonzero power
does not change it, so for nonnegative {lean}`x` and {lean}`y` the comparison depends only on the
ratio of the exponents: if $`(m, n)` and $`(m', n')` are proportional, with
$`m \cdot c = m' \cdot c'` and $`n \cdot c = n' \cdot c'` for nonzero {lean}`c` and {lean}`c'`, then
{lean}`x ^ m ≤ y ^ n ↔ x ^ m' ≤ y ^ n'`. -/
theorem pow_le_pow_iff_of_mul_eq {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulStrictMono M₀] [MulPosMono M₀] {x y : M₀} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {m n m' n' c c' : ℕ} (hc : c ≠ 0) (hc' : c' ≠ 0) (hm : m * c = m' * c')
    (hn : n * c = n' * c') : x ^ m ≤ y ^ n ↔ x ^ m' ≤ y ^ n' := by
  calc x ^ m ≤ y ^ n ↔ (x ^ m) ^ c ≤ (y ^ n) ^ c :=
        (pow_le_pow_iff_left₀ (pow_nonneg hx _) (pow_nonneg hy _) hc).symm
    _ ↔ (x ^ m') ^ c' ≤ (y ^ n') ^ c' := by simp only [← pow_mul, hm, hn]
    _ ↔ x ^ m' ≤ y ^ n' := pow_le_pow_iff_left₀ (pow_nonneg hx _) (pow_nonneg hy _) hc'

/-- For a nonnegative element {lean}`c` of a linearly ordered monoid with zero and exponents
$`m \le n`, {lean}`c ^ m ≤ max 1 c ^ n`. -/
theorem pow_le_max_one_pow {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀]
    {c : M₀} (hc : 0 ≤ c) {m n : ℕ} (hmn : m ≤ n) :
    c ^ m ≤ max 1 c ^ n :=
  (pow_le_pow_left₀ hc (le_max_right 1 c) m).trans (pow_le_pow_right₀ (le_max_left 1 c) hmn)

/-- For a nonnegative element {lean}`c` of a linearly ordered monoid with zero and
$`m \le k \cdot n`, {lean}`c ^ m ≤ (max 1 c ^ k) ^ n`. This re-bases shifted or rescaled geometric
bounds such as {lean}`c ^ (n + 2) ≤ (max 1 c ^ 2) ^ (n + 1)` back to exponent {lean}`n`. -/
theorem pow_le_max_one_pow_pow {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀]
    {c : M₀} (hc : 0 ≤ c) {k m n : ℕ} (h : m ≤ k * n) :
    c ^ m ≤ (max 1 c ^ k) ^ n := by
  rw [← pow_mul]
  exact pow_le_max_one_pow hc h

/-- On a positive interval, every integer power is bounded by the larger endpoint power. -/
theorem zpow_le_max_endpoints {G₀ : Type*} [GroupWithZero G₀] [LinearOrder G₀]
    [PosMulMono G₀] [MulPosMono G₀] {r ρ s : G₀} (hr : 0 < r) (hrρ : r ≤ ρ) (hρs : ρ ≤ s)
    (n : ℤ) : ρ ^ n ≤ max (r ^ n) (s ^ n) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact le_max_of_le_right (pow_le_pow_left₀ (hr.le.trans hrρ) hρs k)
  | negSucc k =>
    have := PosMulMono.toPosMulReflectLT (α := G₀)
    have := MulPosMono.toMulPosReflectLT (α := G₀)
    simp only [zpow_negSucc, ← inv_pow]
    exact le_max_of_le_left
      (pow_le_pow_left₀ (inv_nonneg.2 (hr.le.trans hrρ)) (inv_anti₀ hr hrρ) _)

/-- In a preordered commutative monoid with zero, if $`a \le r^n` and $`0 \le r \cdot b`, then
$`a \cdot (r \cdot b)^n \le (r^2 \cdot b)^n`. -/
theorem mul_mul_pow_le_sq_mul_pow {M₀ : Type*} [CommMonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] {a r b : M₀} {n : ℕ}
    (ha : a ≤ r ^ n) (hb : 0 ≤ r * b) :
    a * (r * b) ^ n ≤ (r ^ 2 * b) ^ n := by
  have := PosMulMono.toMulPosMono (α := M₀)
  calc a * (r * b) ^ n
      ≤ r ^ n * (r * b) ^ n := mul_le_mul_of_nonneg_right ha (pow_nonneg hb _)
    _ = (r ^ 2 * b) ^ n := by rw [← mul_pow, sq, mul_assoc]

/-- If $`n < m` and $`x^m \le x^n \cdot K` in a linearly ordered monoid with zero with strict left
multiplication by positive elements, then $`x \le 1 \sqcup K`. -/
theorem le_one_sup_of_pow_le_pow_mul {M₀ : Type*} [MonoidWithZero M₀] [LinearOrder M₀]
    [ZeroLEOneClass M₀] [PosMulStrictMono M₀]
    {x K : M₀} {n m : ℕ} (hnm : n < m) (h : x ^ m ≤ x ^ n * K) : x ≤ 1 ⊔ K := by
  obtain hx | hx := le_or_gt x 1
  · exact le_sup_of_le_left hx
  · refine le_sup_of_le_right (le_of_mul_le_mul_left ?_ (pow_pos (zero_le_one.trans_lt hx) n))
    calc x ^ n * x = x ^ (n + 1) := (pow_succ x n).symm
      _ ≤ x ^ m := pow_le_pow_right₀ hx.le hnm
      _ ≤ x ^ n * K := h

/-- Trading one factor {lean}`c` for two factors {lean}`b`: in an ordered monoid with zero, if
$`0 \le c \le b^2` and $`0 \le b`, then
$`c^s \cdot b^{L - 2 \cdot s} \le c^r \cdot b^{L - 2 \cdot r}` for $`r \le s` and
$`2 \cdot s \le L`. -/
theorem pow_mul_pow_sub_two_mul_le {M₀ : Type*} [MonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosMono M₀] {b c : M₀} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hcb : c ≤ b ^ 2) {r s L : ℕ} (hrs : r ≤ s) (hs : 2 * s ≤ L) :
    c ^ s * b ^ (L - 2 * s) ≤ c ^ r * b ^ (L - 2 * r) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs
  calc c ^ (r + d) * b ^ (L - 2 * (r + d)) = c ^ r * (c ^ d * b ^ (L - 2 * (r + d))) := by
        rw [pow_add, mul_assoc]
    _ ≤ c ^ r * ((b ^ 2) ^ d * b ^ (L - 2 * (r + d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc hcb d)
          (pow_nonneg hb _)) (pow_nonneg hc r)
    _ = c ^ r * b ^ (L - 2 * r) := by
        rw [← pow_mul, ← pow_add]
        congr 2
        omega

/-- A strict comparison $`c \cdot a^k < d \cdot b^k` persists for all larger exponents when
$`0 \le a \le b`, $`0 < b` and $`0 \le c`: in an ordered monoid with zero, each further factor
{lean}`a` on the left is at most the factor {lean}`b` on the right. -/
theorem mul_pow_lt_mul_pow_of_le {M₀ : Type*} [MonoidWithZero M₀] [Preorder M₀]
    [ZeroLEOneClass M₀] [PosMulMono M₀] [MulPosStrictMono M₀] {a b c d : M₀} {k m : ℕ}
    (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) (hk : k ≤ m)
    (h : c * a ^ k < d * b ^ k) : c * a ^ m < d * b ^ m := by
  induction m, hk using Nat.le_induction with
  | base => exact h
  | succ m _ ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hab (mul_nonneg hc (pow_nonneg ha _))).trans_lt
      (mul_lt_mul_of_pos_right ih hb)

/-- *Weight of a trace word.* In a linearly ordered semifield, let $`0 \le c \le b^2`,
$`c \le A^2 / m` and $`0 \le b \le A \cdot \gamma^2` with $`m > 0`. Then a word of length {lean}`L`
with {lean}`e` distinct edges, $`2 \cdot e \le L`, and {lean}`t` vertices, $`1 \le t \le e + 1`,
whose entries contribute $`c^e \cdot b^{L - 2 \cdot e}`, has weight at most
$`m \cdot A^L \cdot (\gamma^{2 \cdot (L + 2 - 2 \cdot t)} / m^t)`. This is the form counted by the
weighted Füredi–Komlós enumeration. -/
theorem pow_mul_pow_sub_le_mul_pow_div_pow {K : Type*} [Semifield K] [LinearOrder K]
    [IsStrictOrderedRing K] {b c A γ m : K} (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b ^ 2)
    (hcA : c ≤ A ^ 2 / m) (hbA : b ≤ A * γ ^ 2) (hm : 0 < m) {e t L : ℕ} (ht : 1 ≤ t)
    (hte : t ≤ e + 1) (heL : 2 * e ≤ L) :
    c ^ e * b ^ (L - 2 * e) ≤ m * A ^ L * (γ ^ (2 * (L + 2 - 2 * t)) / m ^ t) := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hexp : L + 2 - 2 * (t' + 1) = L - 2 * t' := by omega
  have hAL : A ^ L = (A ^ 2) ^ t' * A ^ (L - 2 * t') := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  calc _ ≤ c ^ t' * b ^ (L - 2 * t') := pow_mul_pow_sub_two_mul_le hb hc hcb (by omega) heL
    _ ≤ (A ^ 2 / m) ^ t' * (A * γ ^ 2) ^ (L - 2 * t') :=
        mul_le_mul (pow_le_pow_left₀ hc hcA _) (pow_le_pow_left₀ hb hbA _) (pow_nonneg hb _)
          (pow_nonneg (hc.trans hcA) _)
    _ = _ := by
        rw [hexp, hAL, div_pow, mul_pow, ← pow_mul γ 2]
        field_simp
        ring

/-- A nonzero element of a discrete archimedean ordered group with zero that admits $`k`-th roots
for arbitrarily large $`k : \mathbb{N}` is at least $`1`. -/
private theorem one_le_of_forall_exists_le_pow_eq {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    (hu : ∃ u : Γ, u < 1 ∧ ∀ δ < 1, δ ≤ u) {γ : Γ} (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ δ : Γ, δ ^ k = γ) :
    1 ≤ γ := by
  obtain ⟨u, hu1, hle⟩ := hu
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hu1 (Units.mk0 γ hγ)
  simp only [Units.val_mk0] at hn
  obtain ⟨k, hkn, δ, hδ⟩ := h n
  have hδ1 : δ < 1 := by
    by_contra! h1
    exact hlt.not_ge ((one_le_pow₀ h1).trans_eq hδ)
  have hpow : δ ^ k ≤ u ^ n :=
    (pow_le_pow_left (hle δ hδ1) k).trans (pow_le_pow_of_le_one zero_le hu1.le hkn)
  exact hn.not_ge (hδ ▸ hpow)

/-- *No nontrivial arbitrarily divisible values in a discrete archimedean ordered group with zero.*
In a {name}`MulArchimedean` {lean}`LinearOrderedCommGroupWithZero Γ` admitting a largest element
strictly below $`1`, if a nonzero $`\gamma : \Gamma` is a $`k`-th power for arbitrarily large
$`k : \mathbb{N}`, then $`\gamma = 1`. -/
theorem eq_one_of_forall_exists_le_pow_eq {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ]
    (hu : ∃ u : Γ, u < 1 ∧ ∀ δ < 1, δ ≤ u) {γ : Γ} (hγ : γ ≠ 0)
    (h : ∀ n : ℕ, ∃ k ≥ n, ∃ δ : Γ, δ ^ k = γ) :
    γ = 1 := by
  have hge := one_le_of_forall_exists_le_pow_eq hu hγ h
  have hge_inv : 1 ≤ γ⁻¹ :=
    one_le_of_forall_exists_le_pow_eq hu (inv_ne_zero hγ) fun n ↦ by
      obtain ⟨k, hkn, δ, hδ⟩ := h n
      exact ⟨k, hkn, δ⁻¹, by rw [inv_pow, hδ]⟩
  exact le_antisymm ((one_le_inv₀ (pos_iff_ne_zero.mpr hγ)).mp hge_inv) hge

end TauCeti
