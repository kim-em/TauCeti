/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# The two string bases of a primitive vector agree modulo the maximal ideal

Let `M` be a `TauCeti.BosonBimodule` with parameter `p ≠ 0` on a `K`-vector space `V`, and let `c`
be a primitive vector of weight `m` with `κ_(m+1) = 0`. The vectors `l^(n-s) κ_s` for `s ≤ min n m`
are the *left strings* of `c` in degree `n`. Exchanging the two sides gives the *right strings*
`r^(n-t) κ*_t`. This file compares the two families when `p` lies in the maximal ideal of a local
ring `A` mapping to `K`: the coordinates of `r^(b) κ*_t` in the left strings lie in the image of
`A`, and modulo the maximal ideal `r^(b) κ*_t` is the single left string with `s = min b (m - t)`.

The coordinates satisfy two recursions, obtained by applying the two removal operators, and these
determine them modulo the maximal ideal by induction on the degree. No bilinear form is used, and
`m` is arbitrary.

This is the rank-one part of a construction of the crystal basis of Lusztig's half algebra. It takes
the place of the rank-one computation with tensor products in Kashiwara's argument.

## Main definitions

* `TauCeti.BosonBimodule.maximalImage`: the image in `K` of the maximal ideal of `A`.
* `TauCeti.BosonBimodule.IsCoord`: a function lists the coordinates of a vector in the left strings.

## Main results

* `TauCeti.BosonBimodule.eq_zero_of_sum_stringVec_eq_zero`: the left strings are independent.
* `TauCeti.BosonBimodule.flip_adString_eq_zero`: `κ_(m+1) = 0` implies `κ*_(m+1) = 0`.
* `TauCeti.BosonBimodule.exists_isCoord_sub_mem_maximalImage`: the comparison of the two families.

## References

* M. Kashiwara, *On crystal bases of the q-analogue of universal enveloping algebras*, Duke
  Math. J. 63 (1991), §§3-4.
-/

public section

noncomputable section

namespace TauCeti

namespace BosonBimodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-! ### Scalars in the maximal ideal -/

section Scalars

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]

/-- The image in `K` of the maximal ideal of `A`. -/
@[expose] def maximalImage : Submodule A K :=
  Submodule.map (Algebra.linearMap A K) (IsLocalRing.maximalIdeal A)

variable {A}

theorem mem_maximalImage {x : K} :
    x ∈ maximalImage (K := K) A ↔ ∃ a ∈ IsLocalRing.maximalIdeal A, algebraMap A K a = x := by
  simp [maximalImage]

local notation "𝔪" => maximalImage (K := K) A

theorem mul_mem_maximalImage {x y : K} (hx : x ∈ 𝔪) (hy : y ∈ 𝔪) : x * y ∈ 𝔪 := by
  obtain ⟨a, ha, rfl⟩ := mem_maximalImage.1 hx
  obtain ⟨b, -, rfl⟩ := mem_maximalImage.1 hy
  exact mem_maximalImage.2 ⟨a * b, Ideal.mul_mem_right _ _ ha, map_mul _ _ _⟩

theorem zpow_mem_maximalImage (hp : p ∈ 𝔪) {n : ℤ} (hn : 0 < n) : p ^ n ∈ 𝔪 := by
  obtain ⟨a, ha, rfl⟩ := mem_maximalImage.1 hp
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k + 1 : ℕ) := ⟨(n - 1).toNat, by omega⟩
  exact mem_maximalImage.2 ⟨a ^ (k + 1), Ideal.pow_mem_of_mem _ ha _ k.succ_pos,
    by rw [map_pow, zpow_natCast]⟩

/-- `x * y ∈ 𝔪` when `x ∈ 𝔪` and `y` is congruent to `1`. -/
theorem mul_mem_maximalImage_of_sub_one {x y : K} (hx : x ∈ 𝔪) (hy : y - 1 ∈ 𝔪) : x * y ∈ 𝔪 := by
  have := add_mem (mul_mem_maximalImage hx hy) hx
  rwa [mul_sub, mul_one, sub_add_cancel] at this

theorem mul_sub_one_mem_maximalImage {x y : K} (hx : x - 1 ∈ 𝔪) (hy : y - 1 ∈ 𝔪) :
    x * y - 1 ∈ 𝔪 := by
  have := add_mem (mul_mem_maximalImage_of_sub_one hx hy) hy
  rwa [show (x - 1) * y + (y - 1) = x * y - 1 by ring] at this

/-- `1 + a` is a unit when `a` lies in the maximal ideal. -/
theorem isUnit_one_add {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) : IsUnit (1 + a) := by
  simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (-a)
    ((IsLocalRing.mem_maximalIdeal _).1 (neg_mem ha))

theorem inv_sub_one_mem_maximalImage {x : K} (hx : x - 1 ∈ 𝔪) : x⁻¹ - 1 ∈ 𝔪 := by
  obtain ⟨a, ha, h⟩ := mem_maximalImage.1 hx
  obtain ⟨u, hu⟩ := isUnit_one_add ha
  have hx' : x = algebraMap A K u := by rw [hu, map_add, map_one, h]; ring
  have hinv : x⁻¹ = algebraMap A K ↑u⁻¹ := by
    rw [hx']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul]; simp)
  refine mem_maximalImage.2 ⟨-(↑u⁻¹ * a), neg_mem (Ideal.mul_mem_left _ _ ha), ?_⟩
  have : (↑u⁻¹ : A) * (1 + a) = 1 := by rw [← hu]; simp
  rw [hinv, show -((↑u⁻¹ : A) * a) = ↑u⁻¹ - 1 by linear_combination -this, map_sub, map_one]

theorem one_notMem_maximalImage : (1 : K) ∉ 𝔪 := by
  intro h
  obtain ⟨a, ha, h⟩ := mem_maximalImage.1 h
  have h2 : algebraMap A K (1 + -a) = 0 := by rw [map_add, map_neg, map_one, h, add_neg_cancel]
  exact ((isUnit_one_add (neg_mem ha)).map (algebraMap A K)).ne_zero h2

theorem ne_zero_of_sub_one_mem_maximalImage {x : K} (hx : x - 1 ∈ 𝔪) : x ≠ 0 := by
  rintro rfl
  exact one_notMem_maximalImage (A := A) (by simpa using neg_mem hx)

theorem one_sub_zpow_mem (hp : p ∈ 𝔪) {n : ℤ} (hn : 0 < n) : (1 - p ^ n) - 1 ∈ 𝔪 := by
  simpa using neg_mem (zpow_mem_maximalImage hp hn)

/-- A nonzero element of the maximal ideal is a generic parameter. -/
theorem isGenericQuantumParameter_of_mem (h0 : p ≠ 0) (hp : p ∈ 𝔪) :
    IsGenericQuantumParameter p := by
  rw [isGenericQuantumParameter_iff]
  refine ⟨h0, fun n hn h => ?_⟩
  have := zpow_mem_maximalImage hp (n := n) (by exact_mod_cast hn)
  rw [zpow_natCast, h] at this
  exact one_notMem_maximalImage this

/-- `x ≡ δ` modulo the maximal ideal, times `y ≡ 1`. -/
private theorem mul_sub_ite {P : Prop} [Decidable P] {x y : K} (hx : x - (if P then 1 else 0) ∈ 𝔪)
    (hy : y - 1 ∈ 𝔪) : x * y - (if P then 1 else 0) ∈ 𝔪 := by
  split_ifs at hx ⊢
  · exact mul_sub_one_mem_maximalImage hx hy
  · simpa using mul_mem_maximalImage_of_sub_one (by simpa using hx) hy

private theorem zpow_mul_mem {P : Prop} [Decidable P] (hp : p ∈ 𝔪) {n : ℤ} (hn : 0 < n) {x : K}
    (hx : x - (if P then 1 else 0) ∈ 𝔪) : p ^ n * x ∈ 𝔪 := by
  have := zpow_mem_maximalImage hp hn
  split_ifs at hx
  · exact mul_mem_maximalImage_of_sub_one this hx
  · exact mul_mem_maximalImage this (by simpa using hx)

/-- The recursion satisfied by the coefficients `G b t s` of `l^(b) κ'_t` in the vectors
`l^(b+t-s) κ_s`, where `κ'` are the strings for the other side. -/
private structure IsTransition (p : K) (m : ℕ) (G : ℕ → ℕ → ℕ → K) : Prop where
  one : G 0 0 0 = 1
  eq_zero_of_lt : ∀ b t s, t ≤ m → b + t < s → G b t s = 0
  eq_zero_of_weight_lt : ∀ b t s, t ≤ m → m < s → G b t s = 0
  left : ∀ b t s k, t ≤ m → b + t = k + 1 → s ≤ k → s ≤ m →
    G b t s = p ^ ((b : ℤ) - s) * (1 - p ^ (2 * ((m : ℤ) - t + 1))) *
        (if t = 0 then 0 else G b (t - 1) s) +
      p ^ ((m : ℤ) - t - s) * (if b = 0 then 0 else G (b - 1) t s)
  right : ∀ b t s k, t ≤ m → b + t = k + 1 → s ≤ k → s ≤ m →
    (1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) =
      p ^ ((s : ℤ) + 1 - b) * (if b = 0 then 0 else G (b - 1) t s) -
        p ^ ((m : ℤ) - k) * G b t s

section Recursion

variable {m k : ℕ} {G : ℕ → ℕ → ℕ → K}

/-- The coefficients before the diagonal, and the coefficient `(0, 0)` when `b = 0`. -/
private theorem transition_mem_of_lt (hG : IsTransition p m G) (hp : p ∈ 𝔪)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    {b t : ℕ} (ht : t ≤ m) (hn : b + t = k + 1)
    {s : ℕ} (hs : s ≤ k) (hlt : s < min b (m - t)) :
    G b t s ∈ 𝔪 := by
  rw [hG.left b t s k ht hn hs (by omega)]
  refine add_mem ?_ ?_
  · split_ifs with h
    · simp
    · rw [mul_assoc, mul_comm (1 - _ : K)]
      exact zpow_mul_mem (P := s = min b (m - (t - 1))) hp (by omega)
        (mul_sub_ite (ih b (t - 1) s (by omega) (by omega)) (one_sub_zpow_mem hp (by omega)))
  · split_ifs with h
    · simp
    · exact zpow_mul_mem hp (by omega) (ih (b - 1) t s ht (by omega))

/-- The diagonal coefficient in total degree at most `m`. -/
private theorem transition_diag_sub_one_mem (hG : IsTransition p m G) (hp : p ∈ 𝔪)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    {b t : ℕ} (ht : t ≤ m) (hn : b + t = k + 1)
    (hkm : k < m) : G b t b - 1 ∈ 𝔪 := by
  have hmin : min b (m - t) = b := by omega
  have low : ∀ s, s ≤ k → s < b → G b t s ∈ 𝔪 := fun s h1 h2 =>
    transition_mem_of_lt hG hp ih ht hn h1 (by omega)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [hG.left 0 t 0 k ht hn (by omega) (by omega)]
    have h := ih 0 (t - 1) 0 (by omega) (by omega)
    rw [ite_eq_left (by omega)] at h
    rw [ite_eq_right (by omega : t ≠ 0)]
    simpa using mul_sub_one_mem_maximalImage (one_sub_zpow_mem hp (by omega)) h
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    have hu := one_sub_zpow_mem hp (n := 2 * ((m : ℤ) - b)) (by omega)
    have h := hG.right (b + 1) t b k ht hn (by omega) (by omega)
    have h1 := ih b t b ht (by omega)
    rw [ite_eq_left (by omega)] at h1
    have h2 := mul_mem_maximalImage (zpow_mem_maximalImage hp (n := (m : ℤ) - k) (by omega))
      (low b (by omega) (by omega))
    rw [ite_eq_right (by omega), Nat.add_sub_cancel,
      show (b : ℤ) + 1 - ((b + 1 : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, one_mul] at h
    have h3 : (1 - p ^ (2 * ((m : ℤ) - b))) * G (b + 1) t (b + 1) - 1 ∈ 𝔪 := by
      rw [h, sub_right_comm]; exact sub_mem h1 h2
    have := mul_sub_one_mem_maximalImage (inv_sub_one_mem_maximalImage hu) h3
    rwa [inv_mul_cancel_left₀ (ne_zero_of_sub_one_mem_maximalImage hu)] at this

/-- The coefficients from the diagonal on, in total degree at most `m`. -/
private theorem transition_add_sub_mem (hG : IsTransition p m G) (hp : p ∈ 𝔪)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    {b t : ℕ} (ht : t ≤ m) (hn : b + t = k + 1)
    (hkm : k < m) (j : ℕ) (h1 : b + j ≤ k + 1) (h2 : b + j ≤ m) :
    G b t (b + j) - (if j = 0 then 1 else 0) ∈ 𝔪 := by
  induction j with
  | zero => simpa using transition_diag_sub_one_mem hG hp ih ht hn hkm
  | succ j ihj =>
    have hu := one_sub_zpow_mem hp (n := 2 * ((m : ℤ) - (b + j : ℕ))) (by omega)
    have h := hG.right b t (b + j) k ht hn (by omega) (by omega)
    have h3 : (1 - p ^ (2 * ((m : ℤ) - (b + j : ℕ)))) * G b t (b + j + 1) ∈ 𝔪 := by
      rw [h]
      refine sub_mem ?_ (zpow_mul_mem hp (by omega) (ihj (by omega) (by omega)))
      split_ifs with hb
      · simp
      · exact zpow_mul_mem hp (by omega) (ih (b - 1) t (b + j) ht (by omega))
    have := mul_mem_maximalImage_of_sub_one h3 (inv_sub_one_mem_maximalImage hu)
    rw [mul_comm, inv_mul_cancel_left₀ (ne_zero_of_sub_one_mem_maximalImage hu)] at this
    simpa [add_assoc] using this

/-- The last coefficient in total degree above `m`. -/
private theorem transition_last_sub_mem (hG : IsTransition p m G) (h0 : p ≠ 0) (hp : p ∈ 𝔪)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    {b t : ℕ} (ht : t ≤ m) (hn : b + t = k + 1)
    (hkm : m ≤ k) :
    G b t m - (if m = m - t then 1 else 0) ∈ 𝔪 := by
  have h := hG.right b t m k ht hn hkm le_rfl
  rw [hG.eq_zero_of_weight_lt b t (m + 1) ht (by omega), mul_zero,
    ite_eq_right (by omega : b ≠ 0)] at h
  have h1 := ih (b - 1) t m ht (by omega)
  rw [show min (b - 1) (m - t) = m - t by omega] at h1
  have e : G b t m = p ^ ((t : ℤ)) * G (b - 1) t m := by
    have h4 : p ^ ((m : ℤ) - k) ≠ 0 := zpow_ne_zero _ h0
    apply mul_left_cancel₀ h4
    rw [← mul_assoc, ← zpow_add₀ h0, ← sub_eq_zero.1 h.symm]
    congr 2; omega
  rw [e]
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simpa using h1
  · rw [ite_eq_right (by omega), sub_zero]
    exact zpow_mul_mem hp (by omega) h1

/-- The step from the coefficient `s + 1` to the coefficient `s` in total degree above `m`. -/
private theorem transition_sub_mem_of_succ (hG : IsTransition p m G) (h0 : p ≠ 0) (hp : p ∈ 𝔪)
    (ih : ∀ b t s, t ≤ m → b + t = k → G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪)
    {b t : ℕ} (ht : t ≤ m) (hn : b + t = k + 1)
    (hkm : m ≤ k) {s : ℕ} (hsm : s < m) (hle : m - t ≤ s)
    (h5 : G b t (s + 1) ∈ 𝔪) : G b t s - (if s = m - t then 1 else 0) ∈ 𝔪 := by
  have h := hG.right b t s k ht hn (by omega) (by omega)
  rw [ite_eq_right (by omega : b ≠ 0)] at h
  have h1 := ih (b - 1) t s ht (by omega)
  rw [show min (b - 1) (m - t) = m - t by omega] at h1
  have e : G b t s = p ^ ((s : ℤ) - (m - t : ℕ)) * G (b - 1) t s -
      p ^ ((k : ℤ) - m) * ((1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1)) := by
    have h4 : p ^ ((m : ℤ) - k) ≠ 0 := zpow_ne_zero _ h0
    apply mul_left_cancel₀ h4
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← zpow_add₀ h0, ← zpow_add₀ h0, h,
      show (m : ℤ) - k + (k - m) = 0 by ring, zpow_zero, one_mul,
      show (m : ℤ) - k + (s - (m - t : ℕ)) = s + 1 - b by omega]
    ring
  rw [e, sub_right_comm]
  refine sub_mem ?_ ?_
  · split_ifs with hs'
    · rw [← hs', sub_self, zpow_zero, one_mul]
      simpa [hs'] using h1
    · rw [sub_zero]
      exact zpow_mul_mem hp (by omega) h1
  · have h6 := mul_mem_maximalImage_of_sub_one h5
      (one_sub_zpow_mem hp (n := 2 * ((m : ℤ) - s)) (by omega))
    rw [mul_comm] at h6
    rcases hkm.eq_or_lt with rfl | hlt
    · simpa using h6
    · exact mul_mem_maximalImage (zpow_mem_maximalImage hp (by omega)) h6

end Recursion

/-- **The recursion for the transition coefficients** determines them modulo the maximal ideal:
`G b t s ≡ δ_(s, min(b, m - t))`. -/
private theorem IsTransition.sub_mem {m : ℕ} {G : ℕ → ℕ → ℕ → K} (hG : IsTransition p m G)
    (h0 : p ≠ 0) (hp : p ∈ 𝔪) (b t s : ℕ) (ht : t ≤ m) :
    G b t s - (if s = min b (m - t) then 1 else 0) ∈ 𝔪 := by
  obtain ⟨n, hn⟩ : ∃ n, b + t = n := ⟨_, rfl⟩
  induction n generalizing b t s with
  | zero =>
    obtain ⟨rfl, rfl⟩ : b = 0 ∧ t = 0 := by omega
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [hG.one]
    · rw [hG.eq_zero_of_lt 0 0 s ht (by omega)]
      simp [hs.ne']
  | succ k ih =>
    rcases lt_or_ge m s with hs | hsm
    · rw [hG.eq_zero_of_weight_lt b t s ht hs, ite_eq_right (by omega), sub_zero]
      exact zero_mem _
    rcases lt_or_ge (k + 1) s with hs | hsk
    · rw [hG.eq_zero_of_lt b t s ht (by omega), ite_eq_right (by omega), sub_zero]
      exact zero_mem _
    rcases lt_or_ge s (min b (m - t)) with h | h
    · rw [ite_eq_right h.ne, sub_zero]
      exact transition_mem_of_lt hG hp ih ht hn (by omega) h
    rcases lt_or_ge k m with hkm | hkm
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ s by omega)
      rw [show min b (m - t) = b by omega]
      simpa using transition_add_sub_mem hG hp ih ht hn hkm j hsk hsm
    · rw [show min b (m - t) = m - t by omega] at h ⊢
      induction hsm using Nat.decreasingInduction with
      | self => exact transition_last_sub_mem hG h0 hp ih ht hn hkm
      | of_succ s hs ihs =>
        have h5 := ihs (by omega) (by omega)
        rw [ite_eq_right (by omega), sub_zero] at h5
        exact transition_sub_mem_of_succ hG h0 hp ih ht hn hkm hs h h5

end Scalars

/-! ### Coordinates -/

section Coordinates

variable {M : BosonBimodule p V} {m : ℕ} {c : V}
open Finset

/-- The left divided power is the usual divided power of left multiplication. -/
theorem dividedLeft_eq (hp : IsGenericQuantumParameter p) (n : ℕ) (x : V) :
    M.dividedLeft n x = (quantumFactorial p n)⁻¹ • (M.mulLeft ^ n) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [M.dividedLeft_succ hp, ih, map_smul, smul_smul, quantumFactorial_succ, mul_inv, mul_comm,
      pow_succ', mul_apply_eq_comp]

/-- `g` lists the coordinates of `x` in the vectors `M.stringVec c n s`, `s ≤ min n m`. -/
structure IsCoord (M : BosonBimodule p V) (m : ℕ) (c : V) (n : ℕ) (g : ℕ → K) (x : V) : Prop where
  eq_zero_of_lt : ∀ s, n < s → g s = 0
  eq_zero_of_weight_lt : ∀ s, m < s → g s = 0
  eq_sum : x = ∑ s ∈ range (m + 1), g s • M.stringVec c n s

private theorem exists_isCoord_of_mem_span {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    ∃ g, IsCoord M m c n g x := by
  classical
  obtain ⟨g, rfl⟩ := Submodule.mem_span_image_finset_iff_exists_fun K |>.1 hx
  refine ⟨fun s => if h : s ≤ n ∧ s ∈ range (m + 1) then g ⟨s, h.2⟩ else 0,
    fun s hs => dite_eq_right (by omega), fun s hs => dite_eq_right (by simp; omega), ?_⟩
  rw [← sum_coe_sort (range (m + 1))]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : (s : ℕ) ≤ n
  · rw [dite_eq_left ⟨h, s.property⟩]
  · rw [stringVec_of_lt (by omega), smul_zero, smul_zero]

variable (hc : M.IsPrimitive m c) (hp : IsGenericQuantumParameter p)
include hc hp

omit hc in
private theorem mulLeft_mem_span {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulLeft x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rcases le_or_gt s n with h | h
    · rw [mulLeft_stringVec hp h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)
    · rw [stringVec_of_lt h, map_zero]; exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem mulRight_mem_span (hm : M.adString c (m + 1) = 0) {n : ℕ} {x : V}
    (hx : x ∈ Submodule.span K (M.stringVec c n '' (range (m + 1) : Set ℕ))) :
    M.mulRight x ∈ Submodule.span K (M.stringVec c (n + 1) '' (range (m + 1) : Set ℕ)) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rcases le_or_gt s n with h | h
    · rw [mulRight_stringVec hp hc.scale_eq h]
      refine add_mem (Submodule.smul_mem _ _ ?_)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩))
      rcases (by simpa [Nat.lt_succ_iff] using hs : s ≤ m).eq_or_lt with rfl | hlt
      · rw [stringVec_of_le (by omega), hm, map_zero]; exact zero_mem _
      · exact Submodule.subset_span ⟨s + 1, by simpa using hlt, rfl⟩
    · rw [stringVec_of_lt h, map_zero]; exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

private theorem flip_mem_span (hm : M.adString c (m + 1) = 0) (b t : ℕ) :
    M.flip.dividedLeft b (M.flip.adString c t) ∈
      Submodule.span K (M.stringVec c (b + t) '' (range (m + 1) : Set ℕ)) := by
  induction b with
  | zero =>
    simp only [dividedLeft_zero, zero_add]
    induction t with
    | zero =>
      exact Submodule.subset_span ⟨0, by simp, by simp [stringVec_of_le]⟩
    | succ t ih =>
      rw [adString_succ]
      refine Submodule.smul_mem _ _ (sub_mem (mulLeft_mem_span hp ih) ?_)
      rw [scale_adString hp hc.flip.scale_eq, map_smul]
      exact Submodule.smul_mem _ _ (mulRight_mem_span hc hp hm ih)
  | succ b ih =>
    rw [dividedLeft_succ _ hp, add_right_comm]
    exact Submodule.smul_mem _ _ (mulRight_mem_span hc hp hm ih)

/-- For `c ≠ 0` and `s ≤ m`, the vector `κ_s` is nonzero. -/
theorem adString_ne_zero (hc0 : c ≠ 0) {s : ℕ} (hs : s ≤ m) : M.adString c s ≠ 0 := by
  induction s with
  | zero => simpa
  | succ s ih =>
    intro h
    have h1 := removeRight_adString_succ hc hp s
    rw [h, map_zero, eq_comm, smul_eq_zero] at h1
    refine h1.elim (fun h2 => ?_) (ih (by omega))
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact zpow_ne_zero _ hp.ne_zero h2
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, 2 * ((m : ℤ) - s) = j := ⟨(2 * ((m : ℤ) - s)).toNat, by omega⟩
      rw [hj, zpow_natCast, sub_eq_zero] at h2
      exact hp.pow_ne_one (by omega) h2.symm

/-- The vectors `M.stringVec c n s` with `s ≤ min n m` are linearly independent. -/
theorem eq_zero_of_sum_stringVec_eq_zero (hc0 : c ≠ 0) {n : ℕ} {g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), g s • M.stringVec c n s = 0) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    g s = 0 := by
  induction n generalizing g s with
  | zero =>
    obtain rfl : s = 0 := by omega
    rw [sum_eq_single 0 (fun s _ hs => by rw [stringVec_of_lt (by omega), smul_zero])
      (by simp)] at h
    simpa [stringVec_of_le, hc0] using h
  | succ n ih =>
    have low : ∀ s, s ≤ m → s ≤ n → g s = 0 := by
      intro s h1 h2
      have h3 := congrArg M.removeLeft h
      simp only [map_sum, map_smul, removeLeft_stringVec_succ hp hc.removeLeft_eq_zero,
        smul_smul, map_zero] at h3
      exact (mul_eq_zero.1 (ih h3 h1 h2)).resolve_right (zpow_ne_zero _ hp.ne_zero)
    rcases hsn.eq_or_lt with rfl | hlt
    · rw [sum_eq_single (n + 1)] at h
      · rw [stringVec_of_le le_rfl, Nat.sub_self, dividedLeft_zero] at h
        exact (smul_eq_zero.1 h).resolve_right (adString_ne_zero hc hp hc0 hsm)
      · intro j hj hne
        rcases lt_or_ge (n + 1) j with h' | h'
        · rw [stringVec_of_lt h', smul_zero]
        · rw [low j (by simpa [Nat.lt_succ_iff] using hj) (by omega), zero_smul]
      · intro h'; exact absurd (mem_range.2 (by omega)) h'
    · exact low s hsm (by omega)

private theorem coord_eq (hc0 : c ≠ 0) {n : ℕ} {f g : ℕ → K}
    (h : ∑ s ∈ range (m + 1), f s • M.stringVec c n s =
      ∑ s ∈ range (m + 1), g s • M.stringVec c n s) {s : ℕ} (hsm : s ≤ m) (hsn : s ≤ n) :
    f s = g s := by
  rw [← sub_eq_zero, ← sum_sub_distrib] at h
  simp only [← sub_smul] at h
  exact sub_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hp hc0 h hsm hsn)

omit hc in
private theorem removeRight_flip (hc : M.IsPrimitive m c) (b t : ℕ) :
    M.removeRight (M.flip.dividedLeft b (M.flip.adString c t)) =
      if b = 0 then 0 else
        p ^ (1 - b : ℤ) • M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  rcases b with _ | b
  · simpa using removeLeft_adString hc.flip.removeLeft_eq_zero t
  · have h := M.flip.removeLeft_dividedLeft_succ hp b (M.flip.adString c t)
    rw [removeLeft_adString hc.flip.removeLeft_eq_zero, map_zero, smul_zero, add_zero] at h
    rw [ite_eq_right b.succ_ne_zero, Nat.add_sub_cancel]
    refine h.trans ?_
    congr 2; push_cast; ring

omit hc in
private theorem removeLeft_flip (hc : M.IsPrimitive m c) (b t : ℕ) :
    M.removeLeft (M.flip.dividedLeft b (M.flip.adString c t)) =
      (if t = 0 then 0 else (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) •
          M.flip.dividedLeft b (M.flip.adString c (t - 1))) +
        if b = 0 then 0 else p ^ ((m : ℤ) - 2 * t + 1 - b) •
          M.flip.dividedLeft (b - 1) (M.flip.adString c t) := by
  have ht : M.removeLeft (M.flip.adString c t) = if t = 0 then 0 else
      (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) • M.flip.adString c (t - 1) := by
    rcases t with _ | t
    · simpa using hc.removeLeft_eq_zero
    · rw [ite_eq_right t.succ_ne_zero, Nat.add_sub_cancel]
      refine (removeRight_adString_succ hc.flip hp t).trans ?_
      congr 3
      · push_cast; ring
      · congr 2; push_cast; ring
  rcases b with _ | b
  · simpa using ht
  · refine (M.flip.removeRight_dividedLeft_succ hp b (M.flip.adString c t)).trans ?_
    rw [scale_adString hp hc.flip.scale_eq, flip_removeRight, ht, ite_eq_right b.succ_ne_zero,
      Nat.add_sub_cancel, map_smul, smul_smul, ← zpow_add₀ hp.ne_zero]
    congr 1
    · split_ifs <;> simp
    · congr 2; push_cast; ring

/-- If `κ_(m+1) = 0` for the left strings, then also for the right strings. -/
theorem flip_adString_eq_zero (hm : M.adString c (m + 1) = 0) :
    M.flip.adString c (m + 1) = 0 := by
  by_cases hc0 : c = 0
  · rw [hc0, adString_zero_right]
  have hmem := flip_mem_span hc hp hm 0 (m + 1)
  rw [dividedLeft_zero, zero_add] at hmem
  obtain ⟨g, hg⟩ := exists_isCoord_of_mem_span hmem
  have h : M.removeLeft (M.flip.adString c (m + 1)) = 0 := by
    refine (removeRight_adString_succ hc.flip hp m).trans ?_
    simp
  rw [hg.eq_sum] at h ⊢
  simp only [map_sum, map_smul, removeLeft_stringVec_succ hp hc.removeLeft_eq_zero, smul_smul] at h
  refine sum_eq_zero fun s hs => ?_
  have hs' : s ≤ m := by simpa [Nat.lt_succ_iff] using hs
  rw [(mul_eq_zero.1 (eq_zero_of_sum_stringVec_eq_zero hc hp hc0 h hs' hs')).resolve_right
    (zpow_ne_zero _ hp.ne_zero), zero_smul]

end Coordinates

/-! ### The theorem -/

section Main

open Finset

variable {M : BosonBimodule p V} {m : ℕ} {c : V}

section Recursion

variable (hc : M.IsPrimitive m c) (hp : IsGenericQuantumParameter p) (hc0 : c ≠ 0)
  {G : ℕ → ℕ → ℕ → K}
  (hG : ∀ b t, IsCoord M m c (b + t) (G b t) (M.flip.dividedLeft b (M.flip.adString c t)))
  {b t s k : ℕ} (hk : b + t = k + 1) (hs : s ≤ k) (hsm : s ≤ m)
include hc hp hc0 hG hk hs hsm

/-- The recursion for the coordinates that comes from the left removal operator. -/
private theorem isCoord_left : G b t s = p ^ ((b : ℤ) - s) * (1 - p ^ (2 * ((m : ℤ) - t + 1))) *
      (if t = 0 then 0 else G b (t - 1) s) +
    p ^ ((m : ℤ) - t - s) * (if b = 0 then 0 else G (b - 1) t s) := by
  have h0 := hp.ne_zero
  have h := removeLeft_flip hp hc b t
  rw [(hG b t).eq_sum, hk] at h
  simp only [map_sum, map_smul, removeLeft_stringVec_succ hp hc.removeLeft_eq_zero,
    smul_smul] at h
  have h2 := coord_eq hc hp hc0 (n := k) (f := fun s => G b t s * p ^ ((s : ℤ) - k))
    (g := fun s => (p ^ (1 - t : ℤ) * (1 - p ^ (2 * ((m : ℤ) - t + 1)))) *
        (if t = 0 then 0 else G b (t - 1) s) +
      p ^ ((m : ℤ) - 2 * t + 1 - b) * (if b = 0 then 0 else G (b - 1) t s))
    (h.trans ?_) hsm hs
  · have h3 : G b t s = p ^ ((k : ℤ) - s) * (G b t s * p ^ ((s : ℤ) - k)) := by
      rw [mul_left_comm, ← zpow_add₀ h0]; simp
    rw [h3, h2, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← zpow_add₀ h0,
      ← zpow_add₀ h0, show (k : ℤ) - s + (1 - t) = b - s by omega,
      show (k : ℤ) - s + (m - 2 * t + 1 - b) = m - t - s by omega]
  · simp only [add_smul, sum_add_distrib, mul_smul, ← smul_sum]
    congr 1
    · split_ifs with h4
      · simp
      · have := (hG b (t - 1)).eq_sum
        rw [show b + (t - 1) = k by omega] at this
        rw [this]
    · split_ifs with h4
      · simp
      · have := (hG (b - 1) t).eq_sum
        rw [show b - 1 + t = k by omega] at this
        rw [this]

/-- The recursion for the coordinates that comes from the right removal operator. -/
private theorem isCoord_right : (1 - p ^ (2 * ((m : ℤ) - s))) * G b t (s + 1) =
    p ^ ((s : ℤ) + 1 - b) * (if b = 0 then 0 else G (b - 1) t s) -
      p ^ ((m : ℤ) - k) * G b t s := by
  have h0 := hp.ne_zero
  have h := removeRight_flip hp hc b t
  rw [(hG b t).eq_sum, hk, sum_range_succ'] at h
  simp only [map_add, map_sum, map_smul, removeRight_stringVec_succ hc hp,
    removeRight_stringVec_zero hc hp, smul_add, smul_smul, sum_add_distrib] at h
  have h2 := coord_eq hc hp hc0 (n := k)
    (f := fun s => G b t (s + 1) * (p ^ (-s : ℤ) * (1 - p ^ (2 * ((m : ℤ) - s)))) +
      G b t s * p ^ ((m : ℤ) - s - k))
    (g := fun s => p ^ (1 - b : ℤ) * (if b = 0 then 0 else G (b - 1) t s)) ?_ hsm hs
  · have e1 : p ^ (s : ℤ) * p ^ (-s : ℤ) = 1 := by rw [← zpow_add₀ h0]; simp
    have e2 : p ^ (s : ℤ) * p ^ ((m : ℤ) - s - k) = p ^ ((m : ℤ) - k) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    have e3 : p ^ (s : ℤ) * p ^ (1 - b : ℤ) = p ^ ((s : ℤ) + 1 - b) := by
      rw [← zpow_add₀ h0]; congr 1; ring
    rw [← e2, ← e3]
    linear_combination (p ^ (s : ℤ)) * h2 - (G b t (s + 1) * (1 - p ^ (2 * ((m : ℤ) - s)))) * e1
  · refine Eq.trans ?_ (h.trans ?_)
    · simp only [add_smul, sum_add_distrib]
      rw [sum_range_succ (fun s => (G b t (s + 1) * _) • _),
        (hG b t).eq_zero_of_weight_lt (m + 1) (by omega), zero_mul, zero_smul, add_zero,
        sum_range_succ' (fun s => (G b t s * _) • _), add_assoc]
      simp
    · simp only [mul_smul, ← smul_sum]
      split_ifs with h4
      · simp
      · have := (hG (b - 1) t).eq_sum
        rw [show b - 1 + t = k by omega] at this
        rw [this]

end Recursion

variable (A : Type*) [CommRing A] [IsLocalRing A] [Algebra A K]

/-- **The two families of strings through a primitive vector agree modulo the maximal ideal.** -/
theorem exists_isCoord_sub_mem_maximalImage (h0 : p ≠ 0) (hpA : p ∈ maximalImage (K := K) A)
    (hc : M.IsPrimitive m c) (hm : M.adString c (m + 1) = 0) {b t : ℕ} (ht : t ≤ m) :
    ∃ g : ℕ → K, IsCoord M m c (b + t) g (M.flip.dividedLeft b (M.flip.adString c t)) ∧
      ∀ s, g s - (if s = min b (m - t) then 1 else 0) ∈ maximalImage (K := K) A := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  choose G hG using fun b t => exists_isCoord_of_mem_span (flip_mem_span hc hp hm b t)
  by_cases hc0 : c = 0
  · have h : M.flip.dividedLeft b (M.flip.adString c t) = 0 := by
      rw [hc0, adString_zero_right, map_zero]
    refine ⟨fun s => if s = min b (m - t) then 1 else 0, ⟨fun s hs => ite_eq_right (by omega),
      fun s hs => ite_eq_right (by omega), ?_⟩, fun s => by simp⟩
    rw [h]
    refine (sum_eq_zero fun s _ => ?_).symm
    simp [stringVec, hc0]
  refine ⟨G b t, hG b t, fun s => IsTransition.sub_mem ⟨?_, ?_, ?_, ?_, ?_⟩ h0 hpA b t s ht⟩
  · have h := (hG 0 0).eq_sum
    refine coord_eq hc hp hc0 (n := 0) (f := G 0 0) (g := fun s => if s = 0 then 1 else 0)
      (h.symm.trans ?_) (Nat.zero_le m) le_rfl
    simp [stringVec_of_le]
  · exact fun b t s _ => (hG b t).eq_zero_of_lt s
  · exact fun b t s _ => (hG b t).eq_zero_of_weight_lt s
  · exact fun b t s k _ hk hs hsm => isCoord_left hc hp hc0 hG hk hs hsm
  · exact fun b t s k _ hk hs hsm => isCoord_right hc hp hc0 hG hk hs hsm

end Main

end BosonBimodule

end TauCeti
