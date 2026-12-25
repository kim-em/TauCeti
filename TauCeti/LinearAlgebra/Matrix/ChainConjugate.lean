/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.Data.Fin.SuccAbove
import TauCeti.LinearAlgebra.Matrix.CornerMinor
import TauCeti.LinearAlgebra.Matrix.Divisibility
import TauCeti.LinearAlgebra.Unimodular
import scripts.DocRoles

set_option doc.verso true

/-!
# Diagonal conjugates in products of two divisibility chains

Let $`a` and $`b` be divisibility chains in a domain $`R` ($`a i \mid a j` and $`b i \mid b j` for
$`i \le j`) with nonzero entries, write $`A = \operatorname{diagonal}(a)` and
$`B = \operatorname{diagonal}(b)`, and let $`\sigma` and $`\tau` be invertible matrices. If every
entry in row $`i` of $`\sigma A \tau B` is divisible by $`a(i) b(i)`, that is
$`\sigma A \tau B = A B \gamma` for an integral $`\gamma`, then $`A^{-1} \sigma A` is integral:
$`a(i) \mid \sigma(i, j) \cdot a(j)` for all $`i` and $`j`.

Over a principal ideal domain this says, in terms of lattices, that among the lattices $`L` with
$`A B R^n \subseteq L \subseteq R^n`, $`R^n / L` of type $`a` and $`L / A B R^n` of type $`b`, the
only one is $`A R^n` (the left coset $`\sigma A` determines $`L = \sigma A R^n`). Over $`\mathbb{Z}`
it says that in the Hecke ring of $`(\operatorname{SL}_n(\mathbb{Z}), \Delta)` the double coset
$`T(a b)` occurs in $`T(a) \cdot T(b)` with multiplicity one: the leading term of the triangular
expansion of a product of diagonal double cosets, on which Shimura's polynomial presentation of the
$`p`-local Hecke ring rests.

The proof is first given over a local domain, by induction on the size of the matrices. The last row
of $`\sigma` is primitive, so it has a unit entry, and the bottom row of $`\sigma A \tau B` shows
that $`a_{\mathrm{last}} \mid \sigma_{\mathrm{last}, k} a_k` for every $`k`. These two facts
complete the last row of $`\sigma` to an invertible matrix $`v` with $`A^{-1} v A` integral, and
replacing $`\sigma` by $`\sigma v^{-1}` (and $`\tau` by $`A^{-1} v A \tau`) makes the last row of
$`\sigma` that of the identity. The same move on $`\tau`, with $`b` in place of $`a`, does the same
to $`\tau`, and the upper-left blocks then satisfy the hypothesis one size down. The general domain
follows by localizing at every maximal ideal.

## Main results

* {forward}`Matrix.dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply`: if $`a`, $`b` are
  divisibility chains of nonzero elements of a domain, $`\sigma`, $`\tau` are invertible and
  $`a(i) \cdot b(i)` divides every entry in row $`i` of
  $`\sigma \cdot \operatorname{diagonal}(a) \cdot \tau \cdot \operatorname{diagonal}(b)`, then
  $`a(i) \mid \sigma(i, j) \cdot a(j)`.

## References

* {cite "shimura1971"}[G. Shimura, _Introduction to the arithmetic theory of automorphic
  functions_], §3.2, Theorem 3.20, whose triangular expansion this leading term enters.
-/

public section

open Finset

namespace Matrix

variable {R : Type*} [CommRing R]

/-- *Completing a row with a unit entry.* Let {lean}`a` be a divisibility chain and let {lean}`s`
have a unit entry and satisfy $`a(\operatorname{last}(n)) \mid s(k) \cdot a(k)` for all $`k`. Then
{lean}`s` is the last row of an invertible matrix $`v` with $`a(i) \mid v(i, j) \cdot a(j)` for all
$`i`, $`j`: the other rows are the standard basis vectors at the positions other than that of the
unit entry. -/
private lemma exists_isUnit_det_apply_last_eq {n : ℕ} {a : Fin (n + 1) → R}
    (ha : ∀ i j, i ≤ j → a i ∣ a j) {s : Fin (n + 1) → R} {k₀ : Fin (n + 1)}
    (hk₀ : IsUnit (s k₀)) (hs : ∀ k, a (Fin.last n) ∣ s k * a k) :
    ∃ v : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit v.det ∧ v (Fin.last n) = s ∧
      ∀ i j, a i ∣ v i j * a j := by
  classical
  let v : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of (Fin.lastCases s fun j ↦ Pi.single (k₀.succAbove j) 1)
  have hv_last : v (Fin.last n) = s := funext fun _ ↦ by simp [v]
  have hv_castSucc (j : Fin n) : v j.castSucc = Pi.single (k₀.succAbove j) 1 :=
    funext fun _ ↦ by simp [v]
  have hne (j : Fin n) : (k₀ = k₀.succAbove j) = False := eq_false (Fin.succAbove_ne k₀ j).symm
  refine ⟨v, ?_, hv_last, fun i j ↦ ?_⟩
  · -- expand along column `k₀`, which vanishes off the last row
    have hsub : v.submatrix Fin.castSucc k₀.succAbove = 1 := by
      ext i j
      simp [hv_castSucc, Pi.single_apply, Matrix.one_apply, eq_comm]
    rw [det_succ_column v k₀, Fin.sum_univ_castSucc]
    simp only [hv_castSucc, Pi.single_apply, hne, ite_false, mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, hv_last, Fin.succAbove_last, hsub, det_one,
      mul_one]
    exact ((isUnit_neg_one (α := R)).pow _).mul hk₀
  · induction i using Fin.lastCases with
    | last => simpa [hv_last] using hs j
    | cast i =>
      rw [hv_castSucc, Pi.single_apply]
      split_ifs with hj
      · subst hj
        exact (ha _ _ (Fin.castSucc_le_succAbove k₀ i)).trans (by rw [one_mul])
      · simp

/-- *The block step.* If the last rows of {lean}`σ` and {lean}`τ` are those of the identity, the
hypothesis restricts to the upper-left blocks. -/
private lemma submatrix_castSucc_hyp {n : ℕ} {a b : Fin (n + 1) → R}
    {σ τ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hτl : τ (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n))
    (h : ∀ i j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j) (i j : Fin n) :
    a i.castSucc * b i.castSucc ∣
      (σ.submatrix Fin.castSucc Fin.castSucc * diagonal (fun k : Fin n ↦ a k.castSucc) *
        τ.submatrix Fin.castSucc Fin.castSucc * diagonal (fun k : Fin n ↦ b k.castSucc)) i j := by
  have hblock : (σ.submatrix Fin.castSucc Fin.castSucc * diagonal (fun k : Fin n ↦ a k.castSucc) *
      τ.submatrix Fin.castSucc Fin.castSucc * diagonal (fun k : Fin n ↦ b k.castSucc)) i j =
      (σ * diagonal a * τ * diagonal b) i.castSucc j.castSucc := by
    have hne : (Fin.last n = j.castSucc) = False := eq_false (Fin.castSucc_lt_last j).ne'
    rw [mul_diagonal, mul_diagonal, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp [mul_diagonal, hτl, hne]
  rw [hblock]
  exact h _ _

variable [IsDomain R]

/-- *Clearing the last row of {lean}`σ`.* Over a local domain, the pair $`(\sigma, \tau)` can be
replaced by a pair $`(\sigma', \tau')` with the same product {lean}`σ * diagonal a * τ`, still
invertible, in which the last row of $`\sigma'` is that of the identity, and such that the
conclusion for $`\sigma'` implies it for {lean}`σ`. -/
private lemma exists_apply_last_eq_one_apply_last [IsLocalRing R] {n : ℕ}
    {a b : Fin (n + 1) → R} (ha : ∀ i j, i ≤ j → a i ∣ a j) (hb : ∀ i j, i ≤ j → b i ∣ b j)
    (ha₀ : ∀ i, a i ≠ 0) (hb₀ : ∀ i, b i ≠ 0) {σ τ : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (hσ : IsUnit σ.det) (hτ : IsUnit τ.det)
    (h : ∀ i j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j) :
    ∃ σ' τ' : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit σ'.det ∧ IsUnit τ'.det ∧
      σ' (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) ∧
      σ' * diagonal a * τ' = σ * diagonal a * τ ∧
      ((∀ i j, a i ∣ σ' i j * a j) → ∀ i j, a i ∣ σ i j * a j) := by
  obtain ⟨k₀, hk₀⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.1
    (isUnimodular_apply_of_isUnit_det hσ (Fin.last n))
  have hrow := dvd_apply_mul_of_dvd_row hτ hb₀ (fun j ↦ hb _ _ (Fin.le_last j))
    (h (Fin.last n))
  obtain ⟨v, hv, hvl, hva⟩ := exists_isUnit_det_apply_last_eq ha hk₀ hrow
  obtain ⟨W, hW⟩ := exists_diagonal_mul_eq_mul_diagonal_iff.2 hva
  have hvv : v⁻¹ * v = 1 := nonsing_inv_mul v hv
  refine ⟨σ * v⁻¹, W * τ, ?_, ?_, ?_, ?_, fun h' ↦ ?_⟩
  · rw [det_mul]
    exact hσ.mul (isUnit_nonsing_inv_det v hv)
  · rw [det_mul]
    exact (isUnit_det_of_diagonal_mul_eq_mul_diagonal ha₀ hv hW).mul hτ
  · rw [mul_apply_eq_vecMul, (hvl.symm ▸ rfl : σ (Fin.last n) = v (Fin.last n)),
      ← mul_apply_eq_vecMul, mul_nonsing_inv v hv]
  · calc σ * v⁻¹ * diagonal a * (W * τ) = σ * v⁻¹ * (diagonal a * W) * τ := by
          simp only [Matrix.mul_assoc]
      _ = σ * (v⁻¹ * v) * diagonal a * τ := by rw [hW]; simp only [Matrix.mul_assoc]
      _ = σ * diagonal a * τ := by rw [hvv, Matrix.mul_one]
  · obtain ⟨W', hW'⟩ := exists_diagonal_mul_eq_mul_diagonal_iff.2 h'
    refine exists_diagonal_mul_eq_mul_diagonal_iff.1 ⟨W' * W, ?_⟩
    calc diagonal a * (W' * W) = σ * v⁻¹ * (diagonal a * W) := by
          rw [← Matrix.mul_assoc, hW', Matrix.mul_assoc]
      _ = σ * diagonal a := by rw [hW, ← Matrix.mul_assoc, Matrix.mul_assoc σ, hvv,
          Matrix.mul_one]

/-- *Clearing the last row of {lean}`τ`.* Over a local domain, once the last row of {lean}`σ` is
that of the identity, {lean}`τ` can be replaced by an invertible $`\tau'` whose last row is that of
the identity, keeping the divisibility hypothesis. -/
private lemma exists_apply_last_eq_one_apply_last_right [IsLocalRing R] {n : ℕ}
    {a b : Fin (n + 1) → R} (hb : ∀ i j, i ≤ j → b i ∣ b j) (ha₀ : ∀ i, a i ≠ 0)
    (hb₀ : ∀ i, b i ≠ 0) {σ τ : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (hτ : IsUnit τ.det)
    (hσl : σ (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n))
    (h : ∀ i j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j) :
    ∃ τ' : Matrix (Fin (n + 1)) (Fin (n + 1)) R, IsUnit τ'.det ∧
      τ' (Fin.last n) = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (Fin.last n) ∧
      ∀ i j, a i * b i ∣ (σ * diagonal a * τ' * diagonal b) i j := by
  -- the bottom row of `σ A τ B` is `a_last` times that of `τ B`
  have hrow (j : Fin (n + 1)) : b (Fin.last n) ∣ τ (Fin.last n) j * b j := by
    have hj := h (Fin.last n) j
    have hlast : (σ * diagonal a * τ * diagonal b) (Fin.last n) j =
        a (Fin.last n) * (τ (Fin.last n) j * b j) := by
      rw [mul_diagonal, Matrix.mul_apply]
      simp [mul_diagonal, hσl, Matrix.one_apply, mul_assoc]
    rwa [hlast, mul_dvd_mul_iff_left (ha₀ _)] at hj
  obtain ⟨k₀, hk₀⟩ := TauCeti.Module.isUnimodular_iff_exists_isUnit.1
    (isUnimodular_apply_of_isUnit_det hτ (Fin.last n))
  obtain ⟨v, hv, hvl, hvb⟩ := exists_isUnit_det_apply_last_eq hb hk₀ hrow
  obtain ⟨W, hW⟩ := exists_diagonal_mul_eq_mul_diagonal_iff.2 hvb
  have hWu := isUnit_det_of_diagonal_mul_eq_mul_diagonal hb₀ hv hW
  -- `v⁻¹ B = B W⁻¹`
  have hinv : v⁻¹ * diagonal b = diagonal b * W⁻¹ := by
    calc v⁻¹ * diagonal b = v⁻¹ * (diagonal b * W) * W⁻¹ := by
          rw [Matrix.mul_assoc v⁻¹, Matrix.mul_assoc, mul_nonsing_inv W hWu, Matrix.mul_one]
      _ = diagonal b * W⁻¹ := by
          rw [hW, ← Matrix.mul_assoc, nonsing_inv_mul v hv, Matrix.one_mul]
  refine ⟨τ * v⁻¹, ?_, ?_, fun i j ↦ ?_⟩
  · rw [det_mul]
    exact hτ.mul (isUnit_nonsing_inv_det v hv)
  · rw [mul_apply_eq_vecMul, (hvl.symm ▸ rfl : τ (Fin.last n) = v (Fin.last n)),
      ← mul_apply_eq_vecMul, mul_nonsing_inv v hv]
  · have hprod : σ * diagonal a * (τ * v⁻¹) * diagonal b =
        σ * diagonal a * τ * diagonal b * W⁻¹ := by
      simp only [Matrix.mul_assoc, hinv]
    rw [hprod, Matrix.mul_apply]
    exact Finset.dvd_sum fun k _ ↦ (h i k).mul_right _

/-- The theorem over a local domain, by induction on the size of the matrices. -/
private theorem dvd_apply_mul_of_isLocalRing [IsLocalRing R] :
    ∀ {m : ℕ} {a b : Fin m → R}, (∀ i j, i ≤ j → a i ∣ a j) → (∀ i j, i ≤ j → b i ∣ b j) →
      (∀ i, a i ≠ 0) → (∀ i, b i ≠ 0) → ∀ {σ τ : Matrix (Fin m) (Fin m) R},
      IsUnit σ.det → IsUnit τ.det →
      (∀ i j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j) →
      ∀ i j, a i ∣ σ i j * a j
  | 0, _, _, _, _, _, _, _, _, _, _, _, i, _ => i.elim0
  | n + 1, a, b, ha, hb, ha₀, hb₀, σ, τ, hσ, hτ, h, i, j => by
    obtain ⟨σ', τ', hσ', hτ', hσ'l, hprod, himp⟩ :=
      exists_apply_last_eq_one_apply_last ha hb ha₀ hb₀ hσ hτ h
    rw [← hprod] at h
    obtain ⟨τ'', hτ'', hτ''l, h''⟩ :=
      exists_apply_last_eq_one_apply_last_right hb ha₀ hb₀ hτ' hσ'l h
    refine himp (fun i j ↦ ?_) i j
    -- the upper-left blocks satisfy the hypothesis one size down
    have hind := dvd_apply_mul_of_isLocalRing (a := fun k : Fin n ↦ a k.castSucc)
      (b := fun k : Fin n ↦ b k.castSucc)
      (fun i j hij ↦ ha _ _ (Fin.castSucc_le_castSucc_iff.2 hij))
      (fun i j hij ↦ hb _ _ (Fin.castSucc_le_castSucc_iff.2 hij)) (fun i ↦ ha₀ _)
      (fun i ↦ hb₀ _) (det_eq_det_submatrix_castSucc_of_apply_last hσ'l ▸ hσ')
      (det_eq_det_submatrix_castSucc_of_apply_last hτ''l ▸ hτ'') (submatrix_castSucc_hyp hτ''l h'')
    induction i using Fin.lastCases with
    | last =>
      rw [hσ'l, Matrix.one_apply]
      split_ifs with hj
      · rw [← hj, one_mul]
      · rw [zero_mul]
        exact dvd_zero _
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact dvd_mul_of_dvd_right (ha _ _ (Fin.le_last _)) _
      | cast j => exact hind i j

/-- *Diagonal conjugates in a product of two divisibility chains.* Let {lean}`a` and {lean}`b` be
divisibility chains of nonzero elements of a domain {lean}`R`, and let {lean}`σ` and {lean}`τ` be
invertible matrices. If {lean}`a i * b i` divides every entry in row {lean}`i` of
{lean}`σ * diagonal a * τ * diagonal b` — that is, $`\sigma A \tau B = A B \gamma` for some matrix
$`\gamma` — then {lean}`a i ∣ σ i j * a j` for all {lean}`i` and {lean}`j`, that is,
$`\operatorname{diagonal}(a^{-1}) \cdot \sigma \cdot \operatorname{diagonal}(a)` is integral.

Over $`\mathbb{Z}` this is the statement that the double coset $`T(a b)` occurs in
$`T(a) \cdot T(b)` with multiplicity one. -/
theorem dvd_apply_mul_of_dvd_mul_diagonal_mul_diagonal_apply {m : ℕ} {a b : Fin m → R}
    (ha : ∀ i j, i ≤ j → a i ∣ a j) (hb : ∀ i j, i ≤ j → b i ∣ b j) (ha₀ : ∀ i, a i ≠ 0)
    (hb₀ : ∀ i, b i ≠ 0) {σ τ : Matrix (Fin m) (Fin m) R} (hσ : IsUnit σ.det)
    (hτ : IsUnit τ.det) (h : ∀ i j, a i * b i ∣ (σ * diagonal a * τ * diagonal b) i j)
    (i j : Fin m) : a i ∣ σ i j * a j := by
  rw [← Ideal.mem_span_singleton]
  refine Ideal.mem_of_localization_maximal fun P hP ↦ ?_
  let S := Localization.AtPrime P
  let f := algebraMap R S
  have hf : Function.Injective f := IsLocalization.injective S P.primeCompl_le_nonZeroDivisors
  have hmap : σ.map f * diagonal (fun k ↦ f (a k)) * τ.map f * diagonal (fun k ↦ f (b k)) =
      (σ * diagonal a * τ * diagonal b).map f := by
    simp [Matrix.map_mul, diagonal_map]
  have hdet {M : Matrix (Fin m) (Fin m) R} (hM : IsUnit M.det) : IsUnit (M.map f).det := by
    simpa [RingHom.map_det] using hM.map f
  have key := dvd_apply_mul_of_isLocalRing (R := S) (a := fun k ↦ f (a k))
    (b := fun k ↦ f (b k)) (fun i j hij ↦ map_dvd f (ha i j hij))
    (fun i j hij ↦ map_dvd f (hb i j hij)) (fun i ↦ (map_ne_zero_iff f hf).2 (ha₀ i))
    (fun i ↦ (map_ne_zero_iff f hf).2 (hb₀ i)) (hdet hσ) (hdet hτ)
    (fun i j ↦ by rw [hmap, map_apply, ← map_mul]; exact map_dvd f (h i j)) i j
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  simpa using key

end Matrix
