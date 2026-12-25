/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Group
import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hamiltonian cycle sum of a square matrix

For a square matrix $`M` indexed by a finite type with $`n` elements, {forward}`Matrix.hamCycleSum`
of $`M` is the sum of $`\prod_i M(i, \sigma(i))` over the permutations $`\sigma` of cycle type
$`\{n\}`: the cycles whose support is every index. When $`M` is the weight matrix of a complete
digraph with loops, this is the sum of the weights of its directed Hamiltonian cycles. Mathlib's
cycle type omits fixed points, and a cycle moves at least two points, so the sum is $`0` when
$`n \le 1` ({forward}`Matrix.hamCycleSum_eq_zero_of_card_le_one`).

For the generic matrix these sums form the Hamiltonian cycle polynomials of Valiant's algebraic
complexity theory. To compute them, {forward}`Matrix.hamCycleSum_eq_sum_finRotate` lists each
Hamiltonian cycle on {forward_lean}`Fin (k + 2)` as the sequence of its vertices starting at $`0`:
the cycles of cycle type $`\{k + 2\}` are exactly the conjugates
$`\tau \cdot \operatorname{finRotate}(k + 2) \cdot \tau^{-1}` by the permutations $`\tau` fixing
$`0`, each obtained once.

## Main declarations

* {forward}`Matrix.hamCycleSum`: the Hamiltonian cycle sum of a square matrix.
* {forward}`Matrix.hamCycleSum_eq_sum_finRotate`: the sum over the vertex sequences
  $`\tau 0 = 0, \tau 1, \ldots`.

## References

* P. Bürgisser, _Completeness classes in algebraic complexity theory_, arXiv:2406.06217v1
  (2024), §2.8, pp. 15–16, defines the Hamilton cycle polynomials as sums over the cyclic
  permutations.
-/

public section

namespace Matrix

open Equiv Finset

variable {n R S : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [CommSemiring S]

/-- The Hamiltonian cycle sum of a square matrix {lean}`M` indexed by a type with
$`\operatorname{card} n` elements: the sum of $`\prod_i M(i, \sigma(i))` over the permutations
$`\sigma` of cycle type $`\{\operatorname{card} n\}`, the cycles moving every index. It is $`0` when
$`\operatorname{card} n \le 1`. -/
def hamCycleSum (M : Matrix n n R) : R :=
  ∑ σ : Perm n with σ.cycleType = {Fintype.card n}, ∏ i, M i (σ i)

theorem hamCycleSum_apply (M : Matrix n n R) :
    M.hamCycleSum = ∑ σ : Perm n with σ.cycleType = {Fintype.card n}, ∏ i, M i (σ i) :=
  (rfl)

/-- A Hamiltonian cycle needs two vertices: with at most one index the sum is empty. -/
theorem hamCycleSum_eq_zero_of_card_le_one (M : Matrix n n R) (h : Fintype.card n ≤ 1) :
    M.hamCycleSum = 0 := by
  refine Finset.sum_eq_zero fun σ hσ ↦ absurd h ?_
  rw [mem_filter] at hσ
  have := Perm.two_le_of_mem_cycleType (hσ.2 ▸ Multiset.mem_singleton_self _ : _ ∈ σ.cycleType)
  omega

/-- A ring homomorphism commutes with the Hamiltonian cycle sum. -/
theorem _root_.RingHom.map_hamCycleSum (f : R →+* S) (M : Matrix n n R) :
    f M.hamCycleSum = (f.mapMatrix M).hamCycleSum := by
  simp [hamCycleSum_apply, map_sum, map_prod]

/-- The Hamiltonian cycle sum over {lean}`Fin (k + 2)` as a sum over the vertex sequences of the
cycles: each cycle of cycle type $`\{k + 2\}` is
$`\tau \cdot \operatorname{finRotate}(k + 2) \cdot \tau^{-1}` for exactly one permutation $`\tau`
with $`\tau 0 = 0`, namely $`\tau t = \sigma^t 0`, and it visits $`\tau 0, \tau 1, \ldots` in order.
-/
theorem hamCycleSum_eq_sum_finRotate {k : ℕ} (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    M.hamCycleSum =
      ∑ τ : Perm (Fin (k + 2)) with τ 0 = 0, ∏ t, M (τ t) (τ (finRotate (k + 2) t)) := by
  set c := finRotate (k + 2)
  -- A permutation fixing `0` is recovered from its conjugate of `c` as `t ↦ σ ^ t 0`.
  have hrec : ∀ τ : Perm (Fin (k + 2)), τ 0 = 0 → ∀ t, τ t = ((τ * c * τ⁻¹) ^ (t : ℕ)) 0 := by
    intro τ h0 t
    have h0' : τ⁻¹ 0 = 0 := by rw [Perm.inv_eq_iff_eq, h0]
    rw [conj_pow, Perm.mul_apply, Perm.mul_apply, h0', Fin.finRotate_pow_apply_zero]
  rw [hamCycleSum_apply, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun τ _ ↦ τ * c * τ⁻¹) (fun τ _ ↦ ?_) (fun τ₁ h₁ τ₂ h₂ h ↦ ?_)
    (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
  · simp [c, Perm.cycleType_conj, cycleType_finRotate]
  · rw [mem_filter] at h₁ h₂
    ext t
    rw [hrec τ₁ h₁.2, hrec τ₂ h₂.2, h]
  · rw [mem_filter] at hσ
    obtain ⟨κ, hκ⟩ := isConj_iff.1 (Perm.isConj_iff_cycleType_eq.2
      (by rw [cycleType_finRotate, hσ.2] : c.cycleType = σ.cycleType))
    refine ⟨κ * c ^ ((κ⁻¹ 0 : Fin (k + 2)) : ℕ), ?_, ?_⟩
    · rw [mem_filter, Perm.mul_apply, Fin.finRotate_pow_apply_zero]
      simp
    · rw [← hκ]
      group
  · rw [← Equiv.prod_comp τ fun i ↦ M i ((τ * c * τ⁻¹) i)]
    simp [Perm.mul_apply]

/-- On two vertices the only Hamiltonian cycle is the transposition, with weight
{lean}`M 0 1 * M 1 0`. -/
theorem hamCycleSum_fin_two (M : Matrix (Fin 2) (Fin 2) R) : M.hamCycleSum = M 0 1 * M 1 0 := by
  have h : ({τ : Perm (Fin 2) | τ 0 = 0} : Finset (Perm (Fin 2))) = {1} := by decide
  rw [hamCycleSum_eq_sum_finRotate (k := 0), h, sum_singleton, Fin.prod_univ_two]
  simp

end Matrix
