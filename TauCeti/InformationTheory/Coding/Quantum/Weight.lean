/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Quantum.Pauli
import TauCeti.InformationTheory.Hamming
import scripts.DocRoles

set_option doc.verso true

/-!
# The weight of a Pauli operator

The weight of the Pauli operator $`X(a) Z(b)` on qubits indexed by $`\iota` is the number of qubits
$`i` with $`a i \ne 0` or $`b i \ne 0`, the qubits on which it does not act as the identity. It is
the Hamming weight of the word $`i \mapsto (a i, b i)` over the alphabet {lean}`ZMod 2 × ZMod 2`,
not the sum of the Hamming weights of $`a` and $`b`: on one qubit, $`X(1) Z(1)` has weight $`1`.

## Main definitions

* {forward}`TauCeti.pauliWeight` applied to $`a` and $`b`: the weight of $`X(a) Z(b)`.

## Main statements

* {forward}`TauCeti.pauliWeight_eq_hammingNorm`: the weight is the Hamming weight of
  $`i \mapsto (a i, b i)`.
* {forward}`TauCeti.pauliWeight_eq_zero_iff`, {forward}`TauCeti.pauliWeight_le_card`: the weight is
  zero exactly for the identity, and is at most the number of qubits.
* {forward}`TauCeti.pauliWeight_add_le`: the weight of $`X(a + a') Z(b + b')`, which is the product
  of $`X(a) Z(b)` and $`X(a') Z(b')` up to a sign, is at most the sum of their weights.
* {forward}`TauCeti.exists_pauliOp_eq_smul_mul_of_pauliWeight_le_add`: a Pauli operator of weight at
  most $`t_1 + t_2` is, up to a sign, the product of one of weight at most $`t_1` and one of weight
  at most $`t_2`.

## References

* Daniel Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010); arXiv:0904.2557v1.
-/

public section

open Matrix

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The weight of the Pauli operator $`X(a) Z(b)`: the number of qubits $`i` with $`a i \ne 0` or
$`b i \ne 0`. -/
def pauliWeight (a b : ι → ZMod 2) : ℕ :=
  (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card

/-- The defining formula of {name}`TauCeti.pauliWeight`. -/
theorem pauliWeight_def (a b : ι → ZMod 2) :
    pauliWeight a b = (Finset.univ.filter fun i ↦ a i ≠ 0 ∨ b i ≠ 0).card := by
  rw [pauliWeight]

/-- The weight of $`X(a) Z(b)` is the Hamming weight of the word $`i \mapsto (a i, b i)`. -/
theorem pauliWeight_eq_hammingNorm (a b : ι → ZMod 2) :
    pauliWeight a b = hammingNorm fun i ↦ (a i, b i) := by
  simp only [pauliWeight_def, hammingNorm, ne_eq, Prod.mk_eq_zero, not_and_or]

/-- The weight of $`X(a) Z(b)` is zero exactly when $`a = 0` and $`b = 0`. -/
@[simp]
theorem pauliWeight_eq_zero_iff {a b : ι → ZMod 2} : pauliWeight a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [pauliWeight_eq_hammingNorm, hammingNorm_eq_zero]
  simp [funext_iff, forall_and]

/-- The identity $`X(0) Z(0)` has weight zero. -/
theorem pauliWeight_zero_zero : pauliWeight (0 : ι → ZMod 2) 0 = 0 :=
  pauliWeight_eq_zero_iff.2 ⟨rfl, rfl⟩

/-- The weight of a Pauli operator is at most the number of qubits. -/
theorem pauliWeight_le_card (a b : ι → ZMod 2) : pauliWeight a b ≤ Fintype.card ι := by
  rw [pauliWeight_eq_hammingNorm]
  exact hammingNorm_le_card_fintype

/-- The weight of the pure X operator $`X(a) Z(0)` is the Hamming weight of {lean}`a`. -/
@[simp]
theorem pauliWeight_zero_right (a : ι → ZMod 2) : pauliWeight a 0 = hammingNorm a := by
  simp [pauliWeight_def, hammingNorm]

/-- The weight of the pure Z operator $`X(0) Z(b)` is the Hamming weight of {lean}`b`. -/
@[simp]
theorem pauliWeight_zero_left (b : ι → ZMod 2) : pauliWeight 0 b = hammingNorm b := by
  simp [pauliWeight_def, hammingNorm]

/-- The Hamming weight of {lean}`a` is at most the weight of $`X(a) Z(b)`. -/
theorem hammingNorm_le_pauliWeight_left (a b : ι → ZMod 2) :
    hammingNorm a ≤ pauliWeight a b := by
  rw [pauliWeight_def, hammingNorm]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ↦ Or.inl)

/-- The Hamming weight of {lean}`b` is at most the weight of $`X(a) Z(b)`. -/
theorem hammingNorm_le_pauliWeight_right (a b : ι → ZMod 2) :
    hammingNorm b ≤ pauliWeight a b := by
  rw [pauliWeight_def, hammingNorm]
  exact Finset.card_le_card (Finset.monotone_filter_right _ fun _ _ ↦ Or.inr)

/-- The weight of $`X(a + a') Z(b + b')` is at most the sum of the weights of $`X(a) Z(b)` and
$`X(a') Z(b')`. By {name}`TauCeti.pauliOp_mul_pauliOp`, $`X(a + a') Z(b + b')` is the product of
these two operators up to a sign, so this bounds the weight of the product. -/
theorem pauliWeight_add_le (a b a' b' : ι → ZMod 2) :
    pauliWeight (a + a') (b + b') ≤ pauliWeight a b + pauliWeight a' b' := by
  simpa only [pauliWeight_eq_hammingNorm, Pi.add_def, Prod.mk_add_mk] using
    hammingNorm_add_le (fun i ↦ (a i, b i)) fun i ↦ (a' i, b' i)

/-- If the weight of $`X(a) Z(b)` is at most $`t_1 + t_2`, then $`a = a_1 + a_2` and
$`b = b_1 + b_2` with $`X(a_1) Z(b_1)` of weight at most {lean}`t₁` and $`X(a_2) Z(b_2)` of weight
at most {lean}`t₂`. -/
theorem exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add {a b : ι → ZMod 2} {t₁ t₂ : ℕ}
    (h : pauliWeight a b ≤ t₁ + t₂) :
    ∃ a₁ b₁ a₂ b₂ : ι → ZMod 2, a₁ + a₂ = a ∧ b₁ + b₂ = b ∧
      pauliWeight a₁ b₁ ≤ t₁ ∧ pauliWeight a₂ b₂ ≤ t₂ := by
  rw [pauliWeight_eq_hammingNorm] at h
  obtain ⟨y, z, hyz, hy, hz⟩ := exists_add_eq_and_hammingNorm_le_of_hammingNorm_le_add h
  refine ⟨fun i ↦ (y i).1, fun i ↦ (y i).2, fun i ↦ (z i).1, fun i ↦ (z i).2,
    funext fun i ↦ ?_, funext fun i ↦ ?_, ?_, ?_⟩
  · simpa using congr_arg Prod.fst (congr_fun hyz i)
  · simpa using congr_arg Prod.snd (congr_fun hyz i)
  · simpa only [pauliWeight_eq_hammingNorm, Prod.mk.eta] using hy
  · simpa only [pauliWeight_eq_hammingNorm, Prod.mk.eta] using hz

/-- A Pauli operator of weight at most $`t_1 + t_2` is, up to a sign, the product of a Pauli
operator of weight at most {lean}`t₁` and a Pauli operator of weight at most {lean}`t₂`. -/
theorem exists_pauliOp_eq_smul_mul_of_pauliWeight_le_add [DecidableEq ι] {a b : ι → ZMod 2}
    {t₁ t₂ : ℕ} (h : pauliWeight a b ≤ t₁ + t₂) :
    ∃ a₁ b₁ a₂ b₂ : ι → ZMod 2, pauliWeight a₁ b₁ ≤ t₁ ∧ pauliWeight a₂ b₂ ≤ t₂ ∧
      pauliOp a b = (-1 : ℂ) ^ (b₁ ⬝ᵥ a₂).val • (pauliOp a₁ b₁ * pauliOp a₂ b₂) := by
  obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, h₁, h₂⟩ :=
    exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add h
  refine ⟨a₁, b₁, a₂, b₂, h₁, h₂, ?_⟩
  rw [pauliOp_mul_pauliOp, smul_smul, ← mul_pow]
  simp

end TauCeti
