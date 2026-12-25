/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A congruence of diagonal forms from a Gram identity

Let $`N` be an $`n \times n` matrix over a field with $`N N^T = m I + \mathcal{l} J`, where $`J` is
the all-ones matrix, $`m \ne 0`, $`n \ne 0` and $`m + n \mathcal{l}` is a nonzero square $`k^2`.
Then the diagonal forms $`\langle1, \ldots, 1, m n\rangle` and $`\langle m, \ldots, m, n\rangle` of
rank $`n + 1` are equivalent ({forward}`TauCeti.equivalent_weightedSumSquares_of_mul_transpose_eq`).
The incidence matrix of a symmetric design is the motivating example: there this is the rational
congruence behind the odd case of the Bruck–Ryser–Chowla theorem.

Writing a vector of $`K^{n+1}` as $`(x, t)` with $`x \in K^n` and $`\sigma = \sum_i x_i`, both forms
pull back to $`m |x|^2 + \ell \sigma^2 + m n t^2`: the first along $`(x, t) \mapsto (N^T x, t)`, by
the Gram identity, the second along $`(x, t) \mapsto (x - (\sigma / n) 𝟙 + t 𝟙, k \sigma / n)`, by
$`m + n \mathcal{l} = k^2`. Both maps are injective, the first because $`(\det N)^2 = m^{n - 1} k^2`
({name}`Matrix.det_sq_of_mul_transpose_eq`), hence invertible.

## Main results

* {forward}`TauCeti.equivalent_weightedSumSquares_of_mul_transpose_eq`: if
  $`N N^T = m I + \mathcal{l} J` and $`m + n \mathcal{l} = k^2`, then
  $`\langle1, \ldots, 1, m n\rangle \cong \langle m, \ldots, m, n\rangle`.

## References

* A. E. Brouwer and H. Van Maldeghem, _Strongly Regular Graphs_, Encyclopedia of Mathematics and
  its Applications 182, Cambridge University Press, 2022, §8.3.1, p. 201.
-/

public section

open Matrix QuadraticMap

namespace TauCeti

variable {K : Type*} [Field K] {n : ℕ}

/-- The map $`(x, t) \mapsto (N^T x, t)` on $`K^n \times K = K^{n+1}`. -/
private def gramMap (N : Matrix (Fin n) (Fin n) K) : (Fin (n + 1) → K) →ₗ[K] Fin (n + 1) → K :=
  LinearMap.pi <| Fin.lastCases (LinearMap.proj (Fin.last n))
    fun j ↦ LinearMap.proj j ∘ₗ (Nᵀ).mulVecLin ∘ₗ LinearMap.funLeft K K Fin.castSucc

/-- The map $`(x, t) \mapsto (x - (\sigma / n) 𝟙 + t 𝟙, k \sigma / n)` on $`K^n \times K = K^{n+1}`,
where $`\sigma` is the sum of the entries of $`x`. -/
private def shiftMap (k : K) : (Fin (n + 1) → K) →ₗ[K] Fin (n + 1) → K where
  toFun z := Fin.snoc (α := fun _ ↦ K)
    (fun j ↦ Fin.init z j - (∑ i, Fin.init z i) / n + z (Fin.last n))
    (k * (∑ i, Fin.init z i) / n)
  map_add' z w := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.init, Finset.sum_add_distrib] <;> ring
  map_smul' c z := by
    ext i
    induction i using Fin.lastCases <;> simp [Fin.init, ← Finset.mul_sum] <;> ring

/-- The first {lean}`n` coordinates of {lean}`gramMap N z` are $`N^T x`. -/
@[simp]
private theorem gramMap_apply_castSucc (N : Matrix (Fin n) (Fin n) K) (z : Fin (n + 1) → K)
    (j : Fin n) : gramMap N z j.castSucc = (Nᵀ *ᵥ Fin.init z) j := by
  have hinit : LinearMap.funLeft K K Fin.castSucc z = Fin.init z := by
    ext i
    rw [LinearMap.funLeft_apply, Fin.init_def]
  simp [gramMap, mulVec_transpose, hinit]

/-- The last coordinate of {lean}`gramMap N z` is $`t`. -/
@[simp]
private theorem gramMap_apply_last (N : Matrix (Fin n) (Fin n) K) (z : Fin (n + 1) → K) :
    gramMap N z (Fin.last n) = z (Fin.last n) := by
  simp [gramMap]

/-- The first {lean}`n` coordinates of {lean}`shiftMap k z` are $`x - (\sigma / n) 𝟙 + t 𝟙`. -/
@[simp]
private theorem shiftMap_apply_castSucc (k : K) (z : Fin (n + 1) → K) (j : Fin n) :
    shiftMap k z j.castSucc = Fin.init z j - (∑ i, Fin.init z i) / n + z (Fin.last n) := by
  simp [shiftMap]

/-- The last coordinate of {lean}`shiftMap k z` is $`k \sigma / n`. -/
@[simp]
private theorem shiftMap_apply_last (k : K) (z : Fin (n + 1) → K) :
    shiftMap k z (Fin.last n) = k * (∑ i, Fin.init z i) / n := by
  simp [shiftMap]

/-- The value of $`\langle1, \ldots, 1, m n\rangle` at $`(N^T x, t)`. -/
private theorem weightedSumSquares_gramMap {N : Matrix (Fin n) (Fin n) K} {m ℓ : K}
    (hN : N * Nᵀ = m • 1 + ℓ • Matrix.of fun _ _ ↦ 1) (z : Fin (n + 1) → K) :
    weightedSumSquares K (fun i : Fin (n + 1) ↦ if (i : ℕ) < n then 1 else m * n) (gramMap N z) =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 + m * n * z (Fin.last n) ^ 2 := by
  have hgram : ∑ j, (Nᵀ *ᵥ Fin.init z) j ^ 2 =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 := by
    have : ∑ j, (Nᵀ *ᵥ Fin.init z) j ^ 2 = Fin.init z ⬝ᵥ ((N * Nᵀ) *ᵥ Fin.init z) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
      simp [dotProduct, pow_two]
    have hJ : (Matrix.of fun (_ _ : Fin n) ↦ (1 : K)) *ᵥ Fin.init z =
        fun _ ↦ ∑ j, Fin.init z j := by
      ext; simp [mulVec, dotProduct]
    rw [this, hN]
    simp only [add_mulVec, smul_mulVec, one_mulVec, hJ, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    simp [dotProduct, pow_two, Finset.sum_mul]
  simp only [weightedSumSquares_fin_succ_ite_apply, gramMap_apply_castSucc, gramMap_apply_last,
    hgram, one_mul]

/-- The value of $`\langle m, \ldots, m, n\rangle` at $`(x - (\sigma / n) 𝟙 + t 𝟙, k \sigma / n)`,
when $`m + n \mathcal{l} = k^2`. -/
private theorem weightedSumSquares_shiftMap {m ℓ k : K} (hn : (n : K) ≠ 0)
    (hrel : m + n * ℓ = k ^ 2) (z : Fin (n + 1) → K) :
    weightedSumSquares K (fun i : Fin (n + 1) ↦ if (i : ℕ) < n then m else (n : K))
        (shiftMap k z) =
      m * (∑ j, Fin.init z j ^ 2) + ℓ * (∑ j, Fin.init z j) ^ 2 + m * n * z (Fin.last n) ^ 2 := by
  simp only [weightedSumSquares_fin_succ_ite_apply, shiftMap_apply_castSucc, shiftMap_apply_last]
  set σ := ∑ j, Fin.init z j
  set t := z (Fin.last n)
  have hsum : ∑ j, (Fin.init z j - σ / n + t) ^ 2 =
      (∑ j, Fin.init z j ^ 2) + 2 * (t - σ / n) * σ + n * (t - σ / n) ^ 2 := by
    have hj (j : Fin n) : (Fin.init z j - σ / n + t) ^ 2 =
        Fin.init z j ^ 2 + 2 * (t - σ / n) * Fin.init z j + (t - σ / n) ^ 2 := by
      ring
    simp [hj, Finset.sum_add_distrib, ← Finset.mul_sum, σ]
  rw [hsum]
  field_simp
  linear_combination (-σ ^ 2) * hrel

/-- $`(x, t) \mapsto (N^T x, t)` is injective when {lean}`N` is invertible. -/
private theorem gramMap_injective {N : Matrix (Fin n) (Fin n) K} (hN : IsUnit N.det) :
    Function.Injective (gramMap N) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hT : Function.Injective (Nᵀ).mulVec :=
    mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (by rwa [det_transpose]))
  have hinit : Fin.init z = 0 := hT <| by
    ext j
    simpa using congrFun hz j.castSucc
  ext i
  induction i using Fin.lastCases with
  | last => simpa using congrFun hz (Fin.last n)
  | cast j => exact congrFun hinit j

/-- $`(x, t) \mapsto (x - (\sigma / n) 𝟙 + t 𝟙, k \sigma / n)` is injective when $`k \ne 0` and
$`n \ne 0`. -/
private theorem shiftMap_injective {k : K} (hk : k ≠ 0) (hn : (n : K) ≠ 0) :
    Function.Injective (shiftMap (n := n) k) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  have hσ : ∑ i, Fin.init z i = 0 := by
    simpa [hk, hn] using congrFun hz (Fin.last n)
  have hj (j : Fin n) : Fin.init z j = -z (Fin.last n) := by
    have := congrFun hz j.castSucc
    simp only [shiftMap_apply_castSucc, hσ, zero_div, sub_zero, Pi.zero_apply] at this
    linear_combination this
  have ht : z (Fin.last n) = 0 := by
    have : (n : K) * z (Fin.last n) = 0 := by
      simpa [hj] using hσ
    simpa [hn] using this
  ext i
  induction i using Fin.lastCases with
  | last => exact ht
  | cast j => simpa [Fin.init, ht] using hj j

/-- *A rational congruence from a Gram identity.* Let {lean}`N` be an $`n \times n` matrix over a
field with $`N N^T = m I + \mathcal{l} J`, where $`m \ne 0`, $`n \ne 0` and
$`m + n \mathcal{l} = k^2` for some $`k \ne 0`. Then the diagonal forms
$`\langle1, \ldots, 1, m n\rangle` and $`\langle m, \ldots, m, n\rangle` of rank $`n + 1` are
equivalent. -/
theorem equivalent_weightedSumSquares_of_mul_transpose_eq {N : Matrix (Fin n) (Fin n) K}
    {m ℓ k : K} (hN : N * Nᵀ = m • 1 + ℓ • Matrix.of fun _ _ ↦ 1) (hm : m ≠ 0) (hk : k ≠ 0)
    (hn : (n : K) ≠ 0) (hrel : m + n * ℓ = k ^ 2) :
    (weightedSumSquares K fun i : Fin (n + 1) ↦ if (i : ℕ) < n then 1 else m * n).Equivalent
      (weightedSumSquares K fun i : Fin (n + 1) ↦ if (i : ℕ) < n then m else (n : K)) := by
  -- `N` is invertible, since `(det N)² = m ^ (n - 1) (m + n ℓ) = m ^ (n - 1) k²`.
  have hdet : IsUnit N.det := by
    obtain ⟨w, rfl⟩ : ∃ w, n = w + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hn)
    have hsq := det_sq_of_mul_transpose_eq hN
    rw [Fintype.card_fin, add_tsub_cancel_right] at hsq
    refine isUnit_iff_ne_zero.2 fun h0 ↦ mul_ne_zero (pow_ne_zero w hm) (pow_ne_zero 2 hk) ?_
    linear_combination -m ^ w * hrel - hsq + N.det * h0
  -- Both forms pull back to the same form along the two injective endomorphisms.
  let E₁ := LinearEquiv.ofInjectiveEndo _ (gramMap_injective hdet)
  let E₂ := LinearEquiv.ofInjectiveEndo _ (shiftMap_injective (n := n) hk hn)
  have h₁ : ⇑E₁ = gramMap N := LinearEquiv.coe_ofInjectiveEndo _ _
  have h₂ : ⇑E₂ = shiftMap k := LinearEquiv.coe_ofInjectiveEndo _ _
  refine ⟨{ E₁.symm.trans E₂ with map_app' := fun y ↦ ?_ }⟩
  obtain ⟨z, rfl⟩ := E₁.surjective y
  simp only [LinearEquiv.toFun_eq_coe, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [h₁, h₂, weightedSumSquares_shiftMap hn hrel, weightedSumSquares_gramMap hN]

end TauCeti
