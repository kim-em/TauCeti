/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TauCeti.GroupTheory.OrderOfElement.NegOne
import TauCeti.NumberTheory.Multiplicity
import scripts.DocRoles

set_option doc.verso true

/-!
# Orders of residues

Let $`\mathcal{l}` and $`a \ne 1` be natural numbers. For every $`j`, the power $`\mathcal{l}^j`
divides the multiplicative order of $`a` modulo $`\mathcal{l}^r` for all large $`r`
({forward}`ZMod.eventually_pow_dvd_orderOf_natCast`). For a prime $`\mathcal{l}` not dividing $`a`,
this order is positive, so its $`\mathcal{l}`-adic valuation is unbounded as $`r` grows; for a prime
$`\mathcal{l}` dividing $`a`, the order is instead eventually $`0`.

When $`a` and $`\mathcal{l}` are not coprime, the residue of $`a` is not a unit and its order is
$`0` from $`r = 1` on. Otherwise it suffices to treat the prime factors of $`\mathcal{l}`, so let
$`\mathcal{l}` be a prime not dividing $`a`. Then $`a > 1`, and the order divides
$`\varphi(\mathcal{l}^r) = \mathcal{l}^{r - 1} (\mathcal{l} - 1)`, so if $`\mathcal{l}^j` did not
divide it, it would divide the number $`\mathcal{l}^{j - 1} (\mathcal{l} - 1)`, which does not
depend on $`r`; then $`\mathcal{l}^r` would divide the positive number
$`a^{\mathcal{l}^{j - 1} (\mathcal{l} - 1)} - 1` for every $`r`, which is absurd.

For the residue $`a = \mathfrak{N}\mathfrak{p}` of a prime $`\mathfrak{p} \nmid \mathcal{l}` of a
number field, this order is the residue degree of $`\mathfrak{p}` in the cyclotomic extension of
level $`\mathcal{l}^r`, so the statement says that these residue degrees become divisible by any
given power of $`\mathcal{l}` along the cyclotomic tower.

Unless $`n` is $`1` or $`2`, the residue $`-1` has order $`2`, so $`2` divides the exponent of
$`(\mathbb{Z}/n)^x`.

For $`n \ne 0`, a residue whose order is $`\varphi(n)` is a primitive root modulo $`n`. A primitive
root modulo $`n` is one modulo every divisor of $`n`, and for an odd prime $`p` a primitive root
modulo $`p^2` is one modulo every power of $`p`.

The order of $`q` modulo $`n` decides which of the numbers $`q^k - 1` are divisible by $`n`: those
with $`k` a multiple of the order. In particular $`p > 1` has order $`f` modulo $`p^f - 1`. Modulo a
prime $`p`, an element of even order $`2 \cdot m` has $`m`-th power $`-1`, so if $`a / b` has order
$`2 \cdot m` then $`p` divides $`a^k + b^k` exactly for the odd multiples $`k` of $`m`; for $`b = 1`
this decides which $`q^k + 1` are divisible by $`p`.

## Main results

* {forward}`ZMod.orderOf_one_add_natCast_mul_two_pow`: the order of $`1 + m` modulo $`m \cdot 2^s`
  is $`2^s` if $`m` is a nonzero multiple of $`4`.
* {forward}`ZMod.orderOf_natCast_pos_iff`, {forward}`ZMod.orderOf_natCast_pos_of_not_dvd`:
  {forward_lean}`(a : ZMod n)` has positive multiplicative order iff $`\gcd(a, n) = 1`, and in
  particular whenever $`a` is a prime not dividing $`n`.
* {forward}`ZMod.orderOf_natCast_dvd_orderOf_natCast`: for $`m \mid n`, the order of $`a` modulo
  $`m` divides its order modulo $`n`.
* {forward}`ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd`: for $`q > 0`, $`n \mid q^k - 1` iff the
  order of $`q` modulo $`n` divides $`k`.
* {forward}`ZMod.eventually_pow_dvd_orderOf_natCast`: for $`a \ne 1` and every $`j`,
  $`\mathcal{l}^j` divides the order of $`a` modulo $`\mathcal{l}^r` for all large $`r`.
* {forward}`ZMod.two_pow_le_mul_succ_of_pow_eq_one`: if $`a > 1` and $`a^n \equiv 1` modulo
  $`2^{s + 1}` for $`n > 0`, then $`2^s \le n \cdot (a + 1)`.
* {forward}`ZMod.orderOf_natCast_two_pow_of_mod_four_eq_three`: for $`q \equiv 3 \pmod 4` and
  $`m \ge 2`, the order of $`q` modulo $`2^m` is $`2^{\max(1, m - v_2(q + 1))}`.
* {forward}`ZMod.two_dvd_exponent_units`: for $`n \ne 1, 2`, $`2` divides the exponent of
  $`(\mathbb{Z}/n)^x`.
* {forward}`ZMod.isUnit_of_orderOf_eq_totient`,
  {forward}`ZMod.zpowers_eq_top_of_orderOf_eq_totient`: a residue of order $`\varphi(n)` is a unit,
  and generates $`(\mathbb{Z}/n)^x`.
* {forward}`TauCeti.sum_eq_add_sum_units_pow_val`: a sum over {forward_lean}`ZMod p` is the term at
  zero plus a sum over powers of a unit of order $`p - 1`, indexed by {forward_lean}`ZMod (p - 1)`.
* {forward}`ZMod.exists_orderOf_natCast_eq_totient`: if $`(\mathbb{Z}/n)^x` is cyclic, some natural
  number has order $`\varphi(n)` modulo $`n`, that is, is a primitive root modulo $`n` when
  $`n \ne 0`; for $`n = 0` the witness is the junk value $`0`.
* {forward}`ZMod.orderOf_natCast_eq_totient_of_dvd`: a primitive root modulo $`n` is a primitive
  root modulo every divisor of $`n`.
* {forward}`ZMod.orderOf_natCast_prime_pow_eq_totient`: for odd $`p`, a primitive root modulo $`p^2`
  is a primitive root modulo every $`p^e`.
* {forward}`ZMod.natCast_pow_eq_one`: for $`0 < n`, the residue of $`n` modulo $`n^k - 1` is a
  $`k`-th root of unity, a specialisation of {name}`ZMod.natCast_self` to the modulus $`n^k - 1`.
* {forward}`ZMod.addOrderOf_natCast_mul`: cancelling a common factor $`n` from the residue and the
  modulus, $`c \cdot n` has additive order $`m / \gcd (m, c)` modulo $`m \cdot n`.
* {forward}`TauCeti.ZMod.orderOf_natCast_pow_sub_one`: for $`p > 1`, the order of $`p` modulo
  $`p^f - 1` is $`f`.
* {forward}`Nat.Prime.dvd_pow_add_pow_iff_of_orderOf_eq_two_mul`: if $`a / b` has order
  $`2 \cdot m \ne 0` modulo a prime $`p`, then $`p \mid a^k + b^k` iff $`m \mid k` and
  $`\neg 2 \cdot m \mid k`.
* {forward}`Nat.Prime.dvd_pow_add_one_iff_of_orderOf_natCast_eq_two_mul`: if $`q` has order
  $`2 \cdot m \ne 0` modulo a prime $`p`, then $`p \mid q^k + 1` iff $`m \mid k` and
  $`\neg 2 \cdot m \mid k`.

## References

* K. Ireland and M. Rosen, _A Classical Introduction to Modern Number Theory_, Chapter 4, §1,
  Theorem 2.
-/

public section

namespace ZMod

/-- If {lean}`m` is a nonzero multiple of $`4`, then the order of $`1 + m` modulo $`m \cdot 2^s` is
$`2^s`. The odd factor of the modulus does not contribute to the order. -/
theorem orderOf_one_add_natCast_mul_two_pow {m : ℕ} (hm : m ≠ 0) (h₄ : 4 ∣ m) (s : ℕ) :
    orderOf (1 + (m : ZMod (m * 2 ^ s))) = 2 ^ s := by
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hcop : (2 ^ 2).Coprime u := hu.coprime_two_left.pow_left 2
  have hv : 2 ≤ v := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
    (hcop.dvd_of_dvd_mul_right (by simpa using h₄ : 2 ^ 2 ∣ 2 ^ v * u))
  have hmod : 2 ^ v * u * 2 ^ s = 2 ^ (s + v) * u := by rw [pow_add]; ac_rfl
  have hodd : ((2 ^ v * u : ℕ) : ZMod u) = 0 :=
    (natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
  rw [hmod]
  let e := chineseRemainder (hu.coprime_two_left.pow_left (s + v))
  have he : orderOf (e (1 + (2 ^ v * u : ℕ))) = orderOf (1 + (2 ^ v * u : ℕ) :
      ZMod (2 ^ (s + v) * u)) := orderOf_injective e.toMonoidHom e.injective _
  rw [← he]
  simp only [map_add, map_one, map_natCast, Prod.orderOf, Prod.fst_add, Prod.snd_add,
    Prod.fst_one, Prod.snd_one, Prod.fst_natCast, Prod.snd_natCast, hodd, add_zero, orderOf_one,
    Nat.lcm_one_right]
  have hu' : ¬ (2 : ℤ) ∣ (u : ℤ) := by
    rw [← even_iff_two_dvd, Int.not_even_iff_odd]
    exact_mod_cast hu
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.cast_natCast] using
    orderOf_one_add_mul_prime_pow Nat.prime_two v (by omega) (u : ℤ) hu' s

/-- For any natural numbers {lean}`a` and {lean}`n` (including $`n = 0`), the residue of {lean}`a`
modulo {lean}`n` has positive multiplicative order if and only if {lean}`a` and {lean}`n` are
coprime. -/
theorem orderOf_natCast_pos_iff {n a : ℕ} :
    0 < orderOf (a : ZMod n) ↔ a.Coprime n := by
  have : Finite (ZMod n)ˣ := by
    obtain rfl | _ := eq_zero_or_neZero n
    · exact inferInstanceAs (Finite ℤˣ)
    · infer_instance
  rw [orderOf_pos_iff, isOfFinOrder_iff_isUnit, isUnit_iff_coprime]

/-- If a prime {lean}`p` does not divide {lean}`m`, then the residue of {lean}`p` modulo {lean}`m`
has positive multiplicative order. -/
theorem orderOf_natCast_pos_of_not_dvd {m p : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) :
    0 < orderOf (p : ZMod m) :=
  orderOf_natCast_pos_iff.mpr (hp.coprime_iff_not_dvd.mpr hm)

/-- For $`m \mid n`, the order of a natural number {lean}`a` modulo {lean}`m` divides its order
modulo {lean}`n`, since reduction modulo {lean}`m` is a ring homomorphism {lean}`ZMod n →+* ZMod m`.
-/
theorem orderOf_natCast_dvd_orderOf_natCast {m n : ℕ} (h : m ∣ n) (a : ℕ) :
    orderOf (a : ZMod m) ∣ orderOf (a : ZMod n) := by
  simpa using orderOf_map_dvd (ZMod.castHom h (ZMod m)).toMonoidHom (a : ZMod n)

/-- For a positive natural number {lean}`q` and any modulus {lean}`n`, {lean}`n` divides $`q^k - 1`
if and only if the order of {lean}`q` modulo {lean}`n` divides {lean}`k`. -/
theorem dvd_pow_sub_one_iff_orderOf_natCast_dvd {n q : ℕ} (hq : 0 < q) (k : ℕ) :
    n ∣ q ^ k - 1 ↔ orderOf (q : ZMod n) ∣ k := by
  rw [orderOf_dvd_iff_pow_eq_one, ← natCast_eq_zero_iff]
  simp [Nat.cast_sub (Nat.one_le_pow _ _ hq), sub_eq_zero]

/-- If a positive power of an integer $`a > 1` is one modulo $`2^{s+1}`, then the exponent
times $`a + 1` is at least $`2^s`. -/
theorem two_pow_le_mul_succ_of_pow_eq_one {a n s : ℕ} (ha : 1 < a) (hn : 0 < n)
    (h : (a : ZMod (2 ^ (s + 1))) ^ n = 1) : 2 ^ s ≤ n * (a + 1) := by
  have hd : 2 ^ (s + 1) ∣ a ^ n - 1 :=
    (dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega) n).2 (orderOf_dvd_of_pow_eq_one h)
  have hpow : 1 < a ^ n := Nat.one_lt_pow hn.ne' ha
  have hao : Odd a := by
    refine Nat.not_even_iff_odd.mp fun he => ?_
    have h₁ := (dvd_pow_self 2 (by omega : s + 1 ≠ 0)).trans hd
    have h₂ := dvd_pow (even_iff_two_dvd.1 he) hn.ne'
    omega
  have hle := (Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
    (Nat.sub_ne_zero_of_lt hpow)).1 hd
  have hminus : 2 ^ multiplicity 2 (a - 1) ≤ a - 1 :=
    Nat.le_of_dvd (by omega) (pow_multiplicity_dvd _ _)
  by_cases hne : Even n
  swap
  · have hv := Nat.multiplicity_pow_two_sub_pow_of_odd hao odd_one (Nat.not_even_iff_odd.mp hne)
    rw [one_pow] at hv
    rw [hv] at hle
    calc
      2 ^ s ≤ 2 ^ multiplicity 2 (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ a + 1 := hminus.trans (by omega)
      _ ≤ n * (a + 1) := Nat.le_mul_of_pos_left _ hn
  have hv := Nat.multiplicity_pow_two_sub_one ha hao.not_two_dvd_nat hn.ne' hne
  have hlow : multiplicity 2 (a + 1) ≤ 1 ∨ multiplicity 2 (a - 1) ≤ 1 := by
    have hcases : ¬4 ∣ a + 1 ∨ ¬4 ∣ a - 1 := by omega
    have hval (b : ℕ) (hb : b ≠ 0) (h4 : ¬4 ∣ b) : multiplicity 2 b ≤ 1 := by
      have hnot : ¬2 ≤ multiplicity 2 b := fun hh =>
        h4 ((Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1) hb).2 hh)
      omega
    exact hcases.imp (hval _ (by omega)) (hval _ (by omega))
  have hn' : 2 ^ multiplicity 2 n ≤ n := Nat.le_of_dvd hn (pow_multiplicity_dvd _ _)
  rcases hlow with hl | hl
  · calc
      2 ^ s ≤ 2 ^ (multiplicity 2 n + multiplicity 2 (a - 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n * (a + 1) := by rw [pow_add]; gcongr; omega
  · have hplus : 2 ^ multiplicity 2 (a + 1) ≤ a + 1 :=
      Nat.le_of_dvd (by omega) (pow_multiplicity_dvd _ _)
    calc
      2 ^ s ≤ 2 ^ (multiplicity 2 n + multiplicity 2 (a + 1)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n * (a + 1) := by rw [pow_add]; gcongr

/-- The case of {forward}`eventually_pow_dvd_orderOf_natCast` where {lean}`ℓ` is a prime not
dividing {lean}`a`. -/
private theorem eventually_pow_dvd_orderOf_natCast_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) {a : ℕ}
    (ha : a ≠ 1) (hdvd : ¬ ℓ ∣ a) (j : ℕ) :
    ∀ᶠ r in Filter.atTop, ℓ ^ j ∣ orderOf (a : ZMod (ℓ ^ r)) := by
  -- The order modulo `ℓ ^ r` divides the order modulo `ℓ ^ r'` for `r ≤ r'`, so one level
  -- suffices.
  suffices h : ∃ R, ℓ ^ j ∣ orderOf (a : ZMod (ℓ ^ R)) by
    obtain ⟨R, hR⟩ := h
    exact Filter.eventually_atTop.2 ⟨R, fun r hr =>
      hR.trans (orderOf_natCast_dvd_orderOf_natCast (pow_dvd_pow ℓ hr) a)⟩
  -- Here `a > 1` (as `ℓ ∣ 0`), and the order modulo `ℓ ^ r` divides `φ (ℓ ^ r)`; the level
  -- `r = a ^ B`, with `B = ℓ ^ (j - 1) * (ℓ - 1)`, is too large for `a ^ B ≡ 1 (mod ℓ ^ r)`.
  have ha : 1 < a := Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨fun h ↦ hdvd (h ▸ dvd_zero ℓ), ha⟩
  set B := ℓ ^ (j - 1) * (ℓ - 1)
  have hB : 0 < B := Nat.mul_pos (pow_pos hℓ.pos _) (Nat.sub_pos_of_lt hℓ.one_lt)
  have haB : 0 < a ^ B - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hB.ne' ha)
  set r := a ^ B
  have hr : 0 < r := pow_pos (by omega) B
  refine ⟨r, ?_⟩
  by_contra hnot
  have : NeZero (ℓ ^ r) := ⟨pow_ne_zero r hℓ.ne_zero⟩
  have hcop : a.Coprime (ℓ ^ r) :=
    Nat.Coprime.pow_right r (Nat.Coprime.symm ((hℓ.coprime_iff_not_dvd).2 hdvd))
  have hoφ : orderOf (a : ZMod (ℓ ^ r)) ∣ ℓ ^ (r - 1) * (ℓ - 1) := by
    rw [← ZMod.coe_unitOfCoprime a hcop, orderOf_units, ← Nat.totient_prime_pow hℓ hr,
      ← ZMod.card_units_eq_totient]
    exact orderOf_dvd_card
  -- Write the order as `ℓ ^ e * t` with `t ∣ ℓ - 1`; then `e < j`, so the order divides `B`.
  obtain ⟨_, t, hd, ht, ho⟩ := dvd_mul.1 hoφ
  obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow hℓ).1 hd
  have he : e < j := by
    by_contra! hje
    exact hnot (ho ▸ (pow_dvd_pow ℓ hje).trans (dvd_mul_right _ _))
  have hoB : orderOf (a : ZMod (ℓ ^ r)) ∣ B := by
    rw [ho]
    exact mul_dvd_mul (pow_dvd_pow ℓ (by omega)) ht
  -- Hence `ℓ ^ r ∣ a ^ B - 1`, which is positive and smaller than `r < ℓ ^ r`.
  have := Nat.le_of_dvd haB ((dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega) B).2 hoB)
  have hlt : r < ℓ ^ r := Nat.lt_pow_self hℓ.one_lt
  omega

/-- For $`q \equiv 3 \pmod 4` and $`m \ge 2`, the order of {lean}`q` modulo $`2^m` is two until
{lean}`m` reaches $`v_2(q+1)+1`, and then doubles at each step. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_three {q m : ℕ} (hq : q % 4 = 3) (hm : 2 ≤ m) :
    orderOf (q : ZMod (2 ^ m)) = 2 ^ max 1 (m - multiplicity 2 (q + 1)) := by
  let v := multiplicity 2 (q + 1)
  have hq₁ : 1 < q := by omega
  -- The order is never odd at these levels, so it is the least `2 ^ (k + 1)` with
  -- `m ≤ v₂(q ^ 2 ^ (k + 1) - 1) = v + k + 1`.
  have hcriterion (k : ℕ) :
      orderOf (q : ZMod (2 ^ m)) ∣ 2 ^ (k + 1) ↔ m ≤ v + (k + 1) := by
    have hn : (2 ^ (k + 1) : ℕ) ≠ 0 := by positivity
    rw [← dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega : 0 < q),
      Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hq₁)),
      Nat.multiplicity_two_pow_two_pow_sub_one_of_mod_four_eq_three hq k]
  have hne : orderOf (q : ZMod (2 ^ m)) ≠ 1 := by
    intro h
    have h4 : 4 ∣ (2 : ℕ) ^ m := Nat.pow_dvd_pow 2 hm
    have hdiv : 2 ^ m ∣ q - 1 := by
      simpa only [pow_one] using
        (dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega : 0 < q) 1).2 (by simp [h])
    have := h4.trans hdiv
    omega
  let k := m - (v + 1)
  have hdiv := (hcriterion k).mpr (by dsimp [k]; omega)
  obtain ⟨j, hj, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hj₀ : j ≠ 0 := fun hj₀ ↦ hne (by simp [hord, hj₀])
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hi := (hcriterion i).mp (by rw [hord, Nat.succ_eq_add_one])
  have heq : i + 1 = max 1 (m - v) := by dsimp [k] at hj; omega
  rw [hord, Nat.succ_eq_add_one, heq]

/-- For natural numbers {lean}`ℓ` and $`a \ne 1`, every power $`\mathcal{l}^j` divides the
multiplicative order of {lean}`a` modulo $`\mathcal{l}^r` for all large $`r`. For a prime {lean}`ℓ`
not dividing {lean}`a`, this order is positive, so its {lean}`ℓ`-adic valuation is unbounded as $`r`
grows. When {lean}`a` and {lean}`ℓ` are not coprime (for a prime {lean}`ℓ`: when
$`\mathcal{l} \mid a`), the order is instead $`0` from $`r = 1` on. The hypothesis $`a \ne 1` is
needed, since $`1` has order $`1`. -/
theorem eventually_pow_dvd_orderOf_natCast (ℓ : ℕ) {a : ℕ} (ha : a ≠ 1) (j : ℕ) :
    ∀ᶠ r in Filter.atTop, ℓ ^ j ∣ orderOf (a : ZMod (ℓ ^ r)) := by
  by_cases hcop : a.Coprime ℓ
  swap
  · -- From `r = 1` on, the residue of `a` is not a unit, so its order is `0`.
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    have h0 : orderOf (a : ZMod (ℓ ^ r)) = 0 := Nat.eq_zero_of_not_pos <| by
      rwa [orderOf_natCast_pos_iff, Nat.coprime_pow_right_iff hr]
    exact h0 ▸ dvd_zero _
  -- Otherwise `ℓ ≠ 0`, and it suffices that for each prime `p ∣ ℓ` the part
  -- `p ^ (ℓ ^ j).factorization p` of `ℓ ^ j` divides the order modulo `p ^ r`, which divides
  -- the order modulo `ℓ ^ r`.
  have hℓ : ℓ ≠ 0 := by
    rintro rfl
    exact ha (Nat.coprime_zero_right _ |>.1 hcop)
  have hfac (p : ℕ) (hp : p ∈ ℓ.primeFactors) : ∀ᶠ r in Filter.atTop,
      p ^ (ℓ ^ j).factorization p ∣ orderOf (a : ZMod (ℓ ^ r)) := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpℓ := Nat.dvd_of_mem_primeFactors hp
    have hpa : ¬ p ∣ a := hpp.coprime_iff_not_dvd.1 (hcop.coprime_dvd_right hpℓ).symm
    filter_upwards [eventually_pow_dvd_orderOf_natCast_of_prime hpp ha hpa _] with r hr
    exact hr.trans (orderOf_natCast_dvd_orderOf_natCast (pow_dvd_pow_of_dvd hpℓ r) a)
  filter_upwards [(Filter.eventually_all_finset _).2 hfac] with r hr
  have ho : orderOf (a : ZMod (ℓ ^ r)) ≠ 0 := (orderOf_natCast_pos_iff.2 (hcop.pow_right r)).ne'
  rw [← Nat.factorization_prime_le_iff_dvd (pow_ne_zero j hℓ) ho]
  intro p hpp
  by_cases hpℓ : p ∣ ℓ
  · exact (hpp.pow_dvd_iff_le_factorization ho).1 (hr p (Nat.mem_primeFactors.2 ⟨hpp, hpℓ, hℓ⟩))
  · -- A prime not dividing `ℓ` does not occur in `ℓ ^ j`.
    simp [Nat.factorization_eq_zero_of_not_dvd hpℓ]

/-- Unless {lean}`n` is $`1` or $`2`, the residue $`-1` has order $`2` in $`(\mathbb{Z}/n)^x` (for
$`n = 0` this is $`\mathbb{Z}^\times = \{\pm 1\}`), so $`2` divides the exponent of the unit group.
-/
theorem two_dvd_exponent_units {n : ℕ} (h1 : n ≠ 1) (h2 : n ≠ 2) :
    2 ∣ Monoid.exponent (ZMod n)ˣ := by
  have : Nontrivial (ZMod n) := nontrivial_iff.2 h1
  simpa [ringChar_zmod_n, h2] using Monoid.order_dvd_exponent (-1 : (ZMod n)ˣ)

/-! ### Primitive roots -/

/-- A residue modulo {lean}`n` whose order is $`\varphi(n)` is a unit. -/
theorem isUnit_of_orderOf_eq_totient {n : ℕ} [NeZero n] {x : ZMod n}
    (h : orderOf x = n.totient) : IsUnit x :=
  (orderOf_pos_iff.mp (h ▸ Nat.totient_pos.mpr (NeZero.pos n))).isUnit

/-- A unit modulo {lean}`n` whose order is $`\varphi(n)` generates $`(\mathbb{Z}/n)^x`. -/
theorem zpowers_eq_top_of_orderOf_eq_totient {n : ℕ} {u : (ZMod n)ˣ}
    (h : orderOf u = n.totient) : Subgroup.zpowers u = ⊤ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- `ℤˣ` is finite, so the order of `u` is positive, while `φ 0 = 0`.
    have : Finite (ZMod 0)ˣ := inferInstanceAs (Finite ℤˣ)
    exact absurd (h.trans Nat.totient_zero) (orderOf_pos u).ne'
  · have : NeZero n := ⟨hn.ne'⟩
    exact (Subgroup.card_eq_iff_eq_top _).mp <| by
      rw [Nat.card_zpowers, h, Nat.card_eq_fintype_card, card_units_eq_totient]

end ZMod

namespace TauCeti

/-- For a unit {lean}`g` of {lean}`ZMod p` of order $`p - 1`, with $`p \ne 0` and $`p \ne 1`, a sum
over {lean}`ZMod p` is the term at $`0` plus the sum over the powers $`g^u`, with $`u` modulo
$`p - 1`: these powers run once through the nonzero residues modulo {lean}`p` (and {lean}`p` is then
prime). -/
theorem sum_eq_add_sum_units_pow_val {p : ℕ} [NeZero p] [NeZero (p - 1)]
    {M : Type*} [AddCommMonoid M] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (f : ZMod p → M) :
    ∑ j, f j = f 0 + ∑ u : ZMod (p - 1), f ((g ^ u.val : (ZMod p)ˣ) : ZMod p) := by
  have hp : 1 < p := by
    have := NeZero.ne (p - 1)
    omega
  have : Fact (1 < p) := ⟨hp⟩
  -- The powers `g ^ u` are pairwise distinct for `u < p - 1`.
  have hinj : Function.Injective fun u : ZMod (p - 1) ↦ ((g ^ u.val : (ZMod p)ˣ) : ZMod p) :=
    fun u v huv ↦ ZMod.val_injective _ <| pow_injOn_Iio_orderOf
      (Set.mem_Iio.mpr ((ZMod.val_lt u).trans_eq hg.symm))
      (Set.mem_Iio.mpr ((ZMod.val_lt v).trans_eq hg.symm)) (Units.ext huv)
  -- They are nonzero, and there are `p - 1` of them, so they are all the nonzero residues.
  have himage : (Finset.univ.image fun u : ZMod (p - 1) ↦ ((g ^ u.val : (ZMod p)ˣ) : ZMod p)) =
      Finset.univ.erase 0 := by
    refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
    · obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_erase.mpr ⟨Units.ne_zero _, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Finset.card_univ, ZMod.card, ZMod.card]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ 0), ← himage,
    Finset.sum_image fun u _ v _ huv ↦ hinj huv]

end TauCeti

namespace ZMod

/-- If $`(\mathbb{Z}/n)^x` is cyclic, some natural number has order $`\varphi(n)` modulo {lean}`n`,
that is, is a primitive root modulo {lean}`n` when $`n \ne 0`. For $`n = 0` the statement holds with
the junk witness $`g = 0`, since $`\varphi 0 = 0`; it says nothing about generators of
$`\mathbb{Z}^x`. -/
theorem exists_orderOf_natCast_eq_totient {n : ℕ} [IsCyclic (ZMod n)ˣ] :
    ∃ g : ℕ, orderOf (g : ZMod n) = n.totient := by
  rcases n.eq_zero_or_pos with rfl | hn
  · -- `φ 0 = 0` and `0 : ℤ` has order `0`.
    exact ⟨0, by simp [Nat.totient_zero]⟩
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨u, hu⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic (ZMod n)ˣ›
  refine ⟨(u : ZMod n).val, ?_⟩
  rw [natCast_zmod_val, orderOf_units, hu, Nat.card_eq_fintype_card, card_units_eq_totient]

/-- A primitive root modulo {lean}`n` is a primitive root modulo every divisor {lean}`d` of
{lean}`n`. -/
theorem orderOf_natCast_eq_totient_of_dvd {d n g : ℕ} [NeZero n] (hdn : d ∣ n)
    (hg : orderOf (g : ZMod n) = n.totient) : orderOf (g : ZMod d) = d.totient := by
  have : NeZero d := ⟨fun hd ↦ NeZero.ne n (Nat.eq_zero_of_zero_dvd (hd ▸ hdn))⟩
  -- Reduction `(ℤ/n)ˣ → (ℤ/d)ˣ` is surjective, so it carries a generator to a generator.
  have hu := isUnit_of_orderOf_eq_totient hg
  have htop : Subgroup.zpowers hu.unit = ⊤ :=
    zpowers_eq_top_of_orderOf_eq_totient (by rw [← orderOf_units, hu.unit_spec, hg])
  have htop' : Subgroup.zpowers (unitsMap hdn hu.unit) = ⊤ := by
    rw [← MonoidHom.map_zpowers, htop, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr (unitsMap_surjective hdn)]
  have hcoe : ((unitsMap hdn hu.unit : (ZMod d)ˣ) : ZMod d) = g := by
    simp [unitsMap_def]
  rw [← hcoe, orderOf_units, orderOf_eq_card_of_zpowers_eq_top htop', Nat.card_eq_fintype_card,
    card_units_eq_totient]

/-- *A primitive root modulo $`p^2` is a primitive root modulo every power of {lean}`p`*, for an odd
prime {lean}`p`. -/
theorem orderOf_natCast_prime_pow_eq_totient {p g : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : orderOf (g : ZMod (p ^ 2)) = (p ^ 2).totient) (e : ℕ) :
    orderOf (g : ZMod (p ^ e)) = (p ^ e).totient := by
  -- Writing `g ^ (p - 1) = 1 + p a`, the integer `a` is prime to `p` because `g` has order
  -- `p (p - 1)` modulo `p ²`; so `g ^ (p - 1)` has order `p ^ (e - 1)` modulo `p ^ e`, while the
  -- order of `g` is a multiple of its order `p (p - 1)` modulo `p ²`.
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain he | ⟨n, rfl⟩ : e ≤ 2 ∨ ∃ n, e = n + 2 :=
    (le_or_gt e 2).imp_right fun h ↦ ⟨e - 2, by omega⟩
  · exact orderOf_natCast_eq_totient_of_dvd (pow_dvd_pow p he) hg
  have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp two_pos]
    simp
  -- `g` is prime to `p`, so Fermat's little theorem writes `g ^ (p - 1) = 1 + p a`.
  have hcop : IsCoprime (g : ℤ) p := Nat.isCoprime_iff_coprime.mpr <|
    Nat.Coprime.coprime_dvd_right (dvd_pow_self p two_ne_zero)
      ((isUnit_iff_coprime g (p ^ 2)).mp (isUnit_of_orderOf_eq_totient hg))
  obtain ⟨a, ha⟩ := (Int.ModEq.pow_card_sub_one_eq_one hp hcop).symm.dvd
  have hga : ((g ^ (p - 1) : ℕ) : ℤ) = 1 + p * a := by push_cast; linarith
  -- The integer `a` is prime to `p`, since otherwise `g ^ (p - 1) ≡ 1` modulo `p ²`.
  have hpa : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, rfl⟩
    have h1 : (g : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      have := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ 2))) hga
      push_cast at this
      rw [this, ← mul_assoc, ← pow_two, ← Nat.cast_pow, natCast_self, zero_mul, add_zero]
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hp1) (orderOf_dvd_of_pow_eq_one h1)
    rw [hg, htot] at this
    have := Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hp1)
    omega
  have hpow : orderOf ((g : ZMod (p ^ (n + 2))) ^ (p - 1)) = p ^ (n + 1) := by
    have := orderOf_one_add_mul_prime hp hp2 a hpa (n + 1)
    have hcast := congrArg (fun z : ℤ ↦ (z : ZMod (p ^ (n + 1 + 1)))) hga
    push_cast at hcast
    rwa [← hcast] at this
  have hdvd : p - 1 ∣ orderOf (g : ZMod (p ^ (n + 2))) :=
    (Dvd.intro_left p (htot ▸ hg).symm).trans
      (orderOf_natCast_dvd_orderOf_natCast (pow_dvd_pow p (by omega)) g)
  rw [orderOf_pow_of_dvd hp1 hdvd] at hpow
  rw [Nat.totient_prime_pow_succ hp, ← hpow, Nat.div_mul_cancel hdvd]

/-- For $`0 < n`, the residue of {lean}`n` modulo $`n^k - 1` satisfies $`n^k = 1`. For $`1 < n`,
{forward}`TauCeti.ZMod.orderOf_natCast_pow_sub_one` computes the exact order {lean}`k`. -/
theorem natCast_pow_eq_one {n : ℕ} (hn : 0 < n) (k : ℕ) : (n : ZMod (n ^ k - 1)) ^ k = 1 := by
  have h := natCast_self (n ^ k - 1)
  rwa [Nat.cast_sub (Nat.one_le_pow k n hn), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h

/-- Cancelling a common factor {lean}`n` from the residue and the modulus in
{name}`ZMod.addOrderOf_coe`, the residue of $`c \cdot n` modulo $`m \cdot n` has additive order
$`m / \gcd (m, c)`. -/
theorem addOrderOf_natCast_mul (c : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    addOrderOf ((c * n : ℕ) : ZMod (m * n)) = m / m.gcd c := by
  rw [addOrderOf_coe _ (mul_ne_zero hm hn), Nat.gcd_mul_right,
    Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hn)]

end ZMod

namespace TauCeti.ZMod

/-- For $`1 < p`, the order of {lean}`p` modulo $`p^f - 1` is {lean}`f`. At $`f = 0` the modulus is
$`0`, and the order $`0` in {lean}`ZMod 0 = ℤ` means that {lean}`p` has infinite multiplicative
order. -/
@[simp]
theorem orderOf_natCast_pow_sub_one {p : ℕ} (hp : 1 < p) (f : ℕ) :
    orderOf (p : ZMod (p ^ f - 1)) = f := by
  have hdvd := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (n := p ^ f - 1) (by omega) f).1
    dvd_rfl
  have ho := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd (n := p ^ f - 1) (q := p) (by omega)
    (orderOf (p : ZMod (p ^ f - 1)))).2 dvd_rfl
  exact Nat.dvd_antisymm hdvd ((Nat.pow_sub_one_dvd_pow_sub_one_iff hp).mp ho)

end TauCeti.ZMod

/-! ### Divisibility of $`a^k + b^k` -/

namespace Nat.Prime

/-- Suppose that $`a / b` has order $`2 \cdot m` modulo a prime {lean}`p`, with $`m \ne 0`. Then
{lean}`p` divides $`a^k + b^k` exactly for the odd multiples {lean}`k` of {lean}`m`. The inverse is
that of {lean}`ZMod p`, which is the field inverse since {lean}`p` is prime; the hypothesis on the
order forces $`p \nmid b`. -/
theorem dvd_pow_add_pow_iff_of_orderOf_eq_two_mul {p a b m : ℕ} (hp : p.Prime)
    (h : orderOf ((a : ZMod p) * (b : ZMod p)⁻¹) = 2 * m) (hm : m ≠ 0) (k : ℕ) :
    p ∣ a ^ k + b ^ k ↔ m ∣ k ∧ ¬ 2 * m ∣ k := by
  have := Fact.mk hp
  -- If `b` vanished modulo `p`, the residue `a / b` would be `0`, which has order `0`.
  have hb : (b : ZMod p) ≠ 0 := by
    rintro hb
    rw [hb, inv_zero, mul_zero, orderOf_zero] at h
    omega
  -- Both sides say that `a ^ k = -b ^ k` modulo `p`.
  rw [← TauCeti.pow_eq_neg_one_iff_of_orderOf_eq_two_mul h hm, ← ZMod.natCast_eq_zero_iff,
    ← div_eq_mul_inv, div_pow, div_eq_iff (pow_ne_zero k hb)]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- If {lean}`q` has order $`2 \cdot m` modulo a prime {lean}`p`, with $`m \ne 0`, then {lean}`p`
divides $`q^k + 1` exactly for the odd multiples {lean}`k` of {lean}`m`. -/
theorem dvd_pow_add_one_iff_of_orderOf_natCast_eq_two_mul {p q m : ℕ} (hp : p.Prime)
    (h : orderOf (q : ZMod p) = 2 * m) (hm : m ≠ 0) (k : ℕ) :
    p ∣ q ^ k + 1 ↔ m ∣ k ∧ ¬ 2 * m ∣ k := by
  have := Fact.mk hp
  simpa using hp.dvd_pow_add_pow_iff_of_orderOf_eq_two_mul (b := 1) (by simpa using h) hm k

end Nat.Prime
