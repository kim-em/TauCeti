/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.BosonBimodule.Transition

/-!
# Highest weight components of the vectors `κ_s`

Let `c` be a primitive vector of weight `m` in the half algebra `f`, for a simple root `αᵢ`, and let
`u` be the highest weight vector of `V(λ)`, with `l = ⟨λ, hᵢ⟩ ≥ 0`. The vectors `w_s = κ_s(c) u` of
`V(λ)` have weight `m + l - 2s`, and `Eᵢ w_(s+1)` is an explicit multiple of `w_s`. This file
computes the component of `w_s` killed by `Eᵢ`,
`y_s = ∑_j C_j Fᵢ^(j) w_(s-j)` with `C_0 = 1`,
and shows that for `s ≤ m`, `s ≤ l` and `n ≤ m + l - 2s` the vectors `Fᵢ^(n) y_s` and `Fᵢ^(n) w_s`
differ by a combination of the vectors `Fᵢ^(n+j) w_(s-j)`, `j > 0`, with coefficients in the maximal
ideal of a local ring, if this ideal contains the parameter `p = qᵢ⁻¹ ≠ 0`.

The statements are about two operators `E`, `F` and a sequence of vectors with these relations. That
the vectors `κ_s(c) u` of `V(λ)` satisfy the relations is not proved in this file.

## Main results

* `TauCeti.IsLoweringSequence.apply_highestComponent`: `y_s` is killed by `E`.
* `TauCeti.IsLoweringSequence.dividedPower_highestComponent`: the comparison of
  `F^(n) y_s` with `F^(n) w_s`.
-/

public section

noncomputable section

namespace TauCeti

open Finset

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {p : K}

/-- The factor in `E w_t = β_t w_(t-1)`. -/
@[expose] def highestFactor (p : K) (l m t : ℤ) : K :=
  -(p ^ (l + 2 - t) * (1 - p ^ (2 * (m - t + 1))) / (1 - p ^ 2))

/-- Two operators `E`, `F` and vectors `w_0, …, w_s`, where `w_t` has weight `m + l - 2t`, with the
relations of `κ_t(c) u` in a module with highest weight `l`. -/
structure IsLoweringSequence (p : K) (E F : Module.End K V) (l m s : ℕ) (w : ℕ → V) : Prop where
  apply_zero : E (w 0) = 0
  apply_succ : ∀ t < s, E (w (t + 1)) = highestFactor p l m (t + 1) • w t
  apply_dividedPower : ∀ t ≤ s, ∀ j : ℕ, E (quantumDividedPower p F (j + 1) (w t)) =
    quantumDividedPower p F (j + 1) (E (w t)) +
      quantumInteger p ((m : ℤ) + l - 2 * t - j) • quantumDividedPower p F j (w t)

/-- The coefficients `C_j` of the component of `w_s` killed by `E`. -/
@[expose] def highestCoeff (p : K) (l m s : ℕ) : ℕ → K
  | 0 => 1
  | j + 1 => -(highestCoeff p l m s j * highestFactor p l m ((s : ℤ) - j) /
      quantumInteger p ((m : ℤ) + l - 2 * s + j + 2))

/-- The component `y_s` of `w_s` killed by `E`. -/
@[expose] def highestComponent (p : K) (F : Module.End K V) (l m s : ℕ) (w : ℕ → V) : V :=
  ∑ j ∈ range (s + 1), highestCoeff p l m s j • quantumDividedPower p F j (w (s - j))

namespace IsLoweringSequence

variable {E F : Module.End K V} {l m s : ℕ} {w : ℕ → V}

/-- **The vector `y_s` is killed by `E`.** -/
theorem apply_highestComponent (h : IsLoweringSequence p E F l m s w)
    (hp : IsGenericQuantumParameter p) (hsl : s ≤ l) (hsm : s ≤ m) :
    E (highestComponent p F l m s w) = 0 := by
  have key (J : ℕ) (hJ : J ≤ s) : E (∑ j ∈ range (J + 1), highestCoeff p l m s j •
      quantumDividedPower p F j (w (s - j))) =
        highestCoeff p l m s J • quantumDividedPower p F J (E (w (s - J))) := by
    induction J with
    | zero => simp [highestCoeff]
    | succ J ih =>
      obtain ⟨t, ht⟩ : ∃ t, s = J + 1 + t := Nat.exists_eq_add_of_le hJ
      have h1 : s - J = t + 1 := by omega
      have h2 : s - (J + 1) = t := by omega
      have h3 : quantumInteger p ((m : ℤ) + l - 2 * s + J + 2) ≠ 0 :=
        quantumInteger_ne_zero hp (by omega)
      rw [sum_range_succ, map_add, ih (by omega), map_smul, h1, h2, h.apply_succ t (by omega),
        h.apply_dividedPower t (by omega) J, map_smul, smul_add, smul_smul, smul_smul,
        show (m : ℤ) + l - 2 * t - J = m + l - 2 * s + J + 2 by omega,
        show ((t : ℤ) + 1) = s - J by omega, ← add_assoc, add_right_comm, ← add_smul,
        show highestCoeff p l m s J * highestFactor p l m (s - J) +
          highestCoeff p l m s (J + 1) * quantumInteger p ((m : ℤ) + l - 2 * s + J + 2) = 0 by
            rw [highestCoeff, neg_mul, div_mul_cancel₀ _ h3, add_neg_cancel],
        zero_smul, zero_add]
  rw [highestComponent, key s le_rfl, Nat.sub_self, h.apply_zero, map_zero, smul_zero]

end IsLoweringSequence

section Coefficients

open BosonBimodule

/-- The coefficient of `F^(n+j) w_(s-j)` in `F^(n) y_s`. -/
def highestTransition (p : K) (l m s n j : ℕ) : K :=
  highestCoeff p l m s j *
    (quantumFactorial p (n + j) * ((quantumFactorial p n)⁻¹ * (quantumFactorial p j)⁻¹))

theorem highestTransition_zero (hp : IsGenericQuantumParameter p) (l m s n : ℕ) :
    highestTransition p l m s n 0 = 1 := by
  simp [highestTransition, highestCoeff, quantumFactorial_ne_zero hp]

/-- `[N] = p^(1-N) (1 - p^(2N)) / (1 - p²)`. -/
private theorem quantumInteger_eq_zpow_mul (hp : IsGenericQuantumParameter p) (N : ℤ) :
    quantumInteger p N = p ^ (1 - N) * (1 - p ^ (2 * N)) / (1 - p ^ 2) := by
  have h0 := hp.ne_zero
  have h1 : 1 - p ^ 2 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos).symm
  have h2 := hp.sub_inv_ne_zero
  rw [quantumInteger_def, div_eq_div_iff h2 h1, zpow_sub₀ h0, zpow_neg, zpow_mul', zpow_one,
    zpow_ofNat]
  have h3 : p ^ N ≠ 0 := zpow_ne_zero _ h0
  field_simp
  ring

/-- The quotient of two consecutive coefficients. -/
private theorem highestTransition_succ (hp : IsGenericQuantumParameter p) {l m s n j : ℕ}
    (hsl : s ≤ l) (hsm : s ≤ m) : highestTransition p l m s n (j + 1) =
      highestTransition p l m s n j * (p ^ ((l : ℤ) - s + (m + l - 2 * s - n) + 2 * j + 3) *
        ((1 - p ^ (2 * ((m : ℤ) - s + j + 1))) * (1 - p ^ (2 * ((n : ℤ) + j + 1))) *
          ((1 - p ^ (2 * ((m : ℤ) + l - 2 * s + j + 2)))⁻¹ *
            (1 - p ^ (2 * ((j : ℤ) + 1)))⁻¹))) := by
  have h0 := hp.ne_zero
  have h1 : 1 - p ^ 2 ≠ 0 := sub_ne_zero.2 (hp.pow_ne_one two_pos).symm
  have hq (N : ℤ) (hN : N ≠ 0) : 1 - p ^ (2 * N) ≠ 0 := by
    have h := quantumInteger_ne_zero hp hN
    rw [quantumInteger_eq_zpow_mul hp] at h
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [div_eq_mul_inv] at h))
  have hA := hq ((m : ℤ) + l - 2 * s + j + 2) (by omega)
  have hB := hq ((j : ℤ) + 1) (by omega)
  have hfn := quantumFactorial_ne_zero hp n
  have hfj := quantumFactorial_ne_zero hp j
  have e : p ^ ((l : ℤ) - s + (m + l - 2 * s - n) + 2 * j + 3) =
      p ^ ((l : ℤ) + 2 - (s - j)) * p ^ (1 - ((n : ℤ) + j + 1)) *
        ((p ^ (1 - ((m : ℤ) + l - 2 * s + j + 2)))⁻¹ * (p ^ (1 - ((j : ℤ) + 1)))⁻¹) := by
    rw [← zpow_neg, ← zpow_neg, ← zpow_add₀ h0, ← zpow_add₀ h0, ← zpow_add₀ h0]
    congr 1; ring
  rw [highestTransition, highestTransition, highestCoeff, highestFactor, ← add_assoc,
    quantumFactorial_succ, quantumFactorial_succ, e,
    show (m : ℤ) - (s - j) + 1 = m - s + j + 1 by ring, Nat.cast_add,
    quantumInteger_eq_zpow_mul hp ((m : ℤ) + l - 2 * s + j + 2),
    quantumInteger_eq_zpow_mul hp ((n : ℤ) + j + 1), quantumInteger_eq_zpow_mul hp ((j : ℤ) + 1)]
  have z1 := zpow_ne_zero (1 - ((m : ℤ) + l - 2 * s + j + 2)) h0
  have z2 := zpow_ne_zero (1 - ((j : ℤ) + 1)) h0
  generalize p ^ (1 - ((m : ℤ) + l - 2 * s + j + 2)) = a at z1 ⊢
  generalize p ^ (1 - ((j : ℤ) + 1)) = b at z2 ⊢
  generalize 1 - p ^ (2 * ((m : ℤ) + l - 2 * s + j + 2)) = c at hA ⊢
  generalize 1 - p ^ (2 * ((j : ℤ) + 1)) = d at hB ⊢
  generalize 1 - p ^ 2 = e at h1 ⊢
  field_simp

variable {A : Type*} [CommRing A] [IsLocalRing A] [Algebra A K]

/-- **The order count**: the coefficients with `j > 0` lie in the maximal ideal. -/
theorem highestTransition_mem_maximalImage (h0 : p ≠ 0) (hpA : p ∈ maximalImage (K := K) A)
    {l m s n : ℕ} (hsl : s ≤ l) (hsm : s ≤ m) (hn : (n : ℤ) ≤ m + l - 2 * s) (j : ℕ) :
    highestTransition p l m s n (j + 1) ∈ maximalImage (K := K) A := by
  have hp := isGenericQuantumParameter_of_mem h0 hpA
  have key (j : ℕ) : p ^ ((l : ℤ) - s + (m + l - 2 * s - n) + 2 * j + 3) *
      ((1 - p ^ (2 * ((m : ℤ) - s + j + 1))) * (1 - p ^ (2 * ((n : ℤ) + j + 1))) *
        ((1 - p ^ (2 * ((m : ℤ) + l - 2 * s + j + 2)))⁻¹ * (1 - p ^ (2 * ((j : ℤ) + 1)))⁻¹)) ∈
          maximalImage (K := K) A := by
    have hu (N : ℤ) (hN : 0 < N) : (1 - p ^ (2 * N)) - 1 ∈ maximalImage (K := K) A :=
      one_sub_zpow_mem hpA (by omega)
    exact mul_mem_maximalImage_of_sub_one (zpow_mem_maximalImage hpA (by omega))
      (mul_sub_one_mem_maximalImage
        (mul_sub_one_mem_maximalImage (hu _ (by omega)) (hu _ (by omega)))
        (mul_sub_one_mem_maximalImage (inv_sub_one_mem_maximalImage (hu _ (by omega)))
          (inv_sub_one_mem_maximalImage (hu _ (by omega)))))
  induction j with
  | zero => rw [highestTransition_succ hp hsl hsm, highestTransition_zero hp, one_mul]; exact key 0
  | succ j ih =>
    rw [highestTransition_succ hp hsl hsm]
    exact mul_mem_maximalImage ih (key (j + 1))

end Coefficients

/-- **The comparison of `F^(n) y_s` with `F^(n) w_s`**: all other terms have the coefficients
`highestTransition`. -/
theorem dividedPower_highestComponent (hp : IsGenericQuantumParameter p) (F : Module.End K V)
    (l m s n : ℕ) (w : ℕ → V) : quantumDividedPower p F n (highestComponent p F l m s w) =
      quantumDividedPower p F n (w s) + ∑ j ∈ range s,
        highestTransition p l m s n (j + 1) •
          quantumDividedPower p F (n + (j + 1)) (w (s - (j + 1))) := by
  have key (j : ℕ) (x : V) : quantumDividedPower p F n
      (highestCoeff p l m s j • quantumDividedPower p F j x) =
        highestTransition p l m s n j • quantumDividedPower p F (n + j) x := by
    have h := quantumFactorial_ne_zero hp (n + j)
    simp only [quantumDividedPower_def, LinearMap.smul_apply, map_smul, smul_smul, pow_add,
      mul_apply_eq_comp, highestTransition]
    congr 1
    field_simp
  rw [highestComponent, map_sum, sum_range_succ', add_comm]
  simp only [key, highestTransition_zero hp, one_smul, add_zero, Nat.sub_zero]

end TauCeti
