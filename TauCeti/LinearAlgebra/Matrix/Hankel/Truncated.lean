/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Hankel.Atomic
import Mathlib.Algebra.Order.Star.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The truncated Hamburger moment problem

Given $`m_0, \ldots, m_{2k}`, when is there a measure $`\mu` on $`\mathbb{R}` with
$`\int x^j \, d\mu = m_j` for $`j \le 2k`? The answer is in terms of the Hankel section
$`H = \operatorname{hankelMatrix}(m, k + 1)` and its leading section
{forward_lean (ns := TauCeti.RepresentsUpTo)}`hankelMatrix m k`: such a measure exists if and only
if $`H` is positive semidefinite and either positive definite or _flat_, of the same rank as its
leading section. In that case one such measure has exactly $`\operatorname{rank} H` atoms.

Necessity follows from the rank formula for a moment section: a singular section of size $`k + 1`
forces the support to have some $`s \le k` points, and then both sections have rank $`s`.
Sufficiency goes through recursively generated sequences. A flat section has a kernel vector whose
last coordinate is nonzero, so $`m (a + k) = \sum_{i<k} \varphi_i m (a + i)` for $`a \le k`; a
positive definite section is invertible, so $`m (a + k + 1) = \sum_{i \le k} \varphi_i m (a + i)`
for $`a \le k` for some $`\varphi`. Either recurrence extends $`m` to a full sequence solving it.
That sequence has a positive semidefinite infinite Hankel matrix and a singular section, so it is
the moment sequence of finitely many atoms, at most as many as the order of the recurrence.

## Main results

* {forward}`TauCeti.RepresentsUpTo.posDef_or_rank_hankelMatrix_eq`: the section of size $`k + 1` of
  a sequence represented up to degree $`2k` is positive definite or flat.
* {forward}`TauCeti.exists_atomic_of_posDef_or_rank_hankelMatrix_eq`: a positive semidefinite
  section of size $`k + 1` that is positive definite or flat is represented up to degree $`2k` by
  $`\operatorname{rank} H` atoms.
* {forward}`TauCeti.exists_representsUpTo_iff`: the solution of the truncated Hamburger moment
  problem.
* {forward}`TauCeti.RepresentsUpTo.exists_atomic`: a sequence represented up to degree $`2k` is
  represented up to degree $`2k` by $`\operatorname{rank} H` atoms.

## References

* A. Zalar, _The strong truncated Hamburger moment problem with and without gaps_,
  arXiv:2101.00486, Proposition 2.1 and Theorem 2.4, pp. 5–7.
* R. E. Curto and L. A. Fialkow, _Recursiveness, positivity, and truncated moment problems_,
  Houston J. Math. 17 (1991), Theorems 3.9 and 3.10.
-/

public section

open MeasureTheory Matrix

namespace TauCeti

variable {m : ℕ → ℝ} {k : ℕ}

/-- If {lean}`m` satisfies a linear recurrence $`m (a + n) = \sum_{i<n} \varphi_i m (a + i)` for
$`a + n \le d`, with $`2 n \le d + 2` and a positive semidefinite section of size {lean}`n`, then
{lean}`m` agrees up to index {lean}`d` with the moments of at most {lean}`n` positive atoms, and its
sections of size $`N \le d / 2 + 1` have rank $`\min(N, |s|)`. -/
private theorem exists_atomic_of_recurrence {n d : ℕ} (φ : Fin n → ℝ) (hnd : 2 * n ≤ d + 2)
    (hm : (hankelMatrix m n).PosSemidef)
    (hrec : ∀ a, a + n ≤ d → m (a + n) = ∑ i, φ i * m (a + i)) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card ≤ n ∧ (∀ x ∈ s, 0 < w x) ∧
      (∀ j ≤ d, m j = ∑ x ∈ s, w x * x ^ j) ∧
      ∀ N, 2 * N ≤ d + 2 → (hankelMatrix m N).rank = min N s.card := by
  -- extend `m` beyond `d` by the recurrence
  let E : LinearRecurrence ℝ := ⟨n, φ⟩
  have hEn : E.order = n := rfl
  have hE : E.IsSolution (E.mkSol fun i => m i) := E.is_sol_mkSol _
  have hagree : ∀ j ≤ d, E.mkSol (fun i => m i) j = m j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjn : j < n
      · exact E.mkSol_eq_init _ ⟨j, hjn⟩
      · obtain ⟨a, rfl⟩ : ∃ a, j = a + n := ⟨j - n, by omega⟩
        rw [hE a, hrec a hj]
        exact Finset.sum_congr rfl fun i _ => by rw [ih _ (by omega) (by have := i.isLt; omega)]
  have hH (N : ℕ) (hN : 2 * N ≤ d + 2) :
      hankelMatrix (E.mkSol fun i => m i) N = hankelMatrix m N := by
    ext i j
    simp only [hankelMatrix_apply]
    exact hagree _ (by omega)
  obtain ⟨s, w, hs, hw, hmk, hrank⟩ :=
    exists_atomic_of_isSolution hE (by rw [hH E.order (by omega), hEn]; exact hm)
  exact ⟨s, w, hEn ▸ hs, hw, fun j hj => (hagree j hj).symm.trans (hmk j),
    fun N hN => hH N hN ▸ hrank N⟩

/-- *Sufficiency in the truncated Hamburger moment problem.* If the Hankel section of size $`k + 1`
is positive semidefinite, and either positive definite or of the same rank as its leading section of
size {lean}`k`, then there are a finite set $`s` with exactly {lean}`rank (hankelMatrix m (k + 1))`
points and weights $`w` positive on $`s` with $`m(j) = \sum_{x \in s} w(x) x^j` for every
$`j \le 2 k`. See Zalar, Proposition 2.1 and Theorem 2.4. -/
theorem exists_atomic_of_posDef_or_rank_hankelMatrix_eq
    (hpsd : (hankelMatrix m (k + 1)).PosSemidef) (h : (hankelMatrix m (k + 1)).PosDef ∨
      (hankelMatrix m (k + 1)).rank = (hankelMatrix m k).rank) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card = (hankelMatrix m (k + 1)).rank ∧ (∀ x ∈ s, 0 < w x) ∧
      ∀ j ≤ 2 * k, m j = ∑ x ∈ s, w x * x ^ j := by
  -- a recurrence of order `n ≤ k + 1` valid up to an index `d ≥ 2 k`, with `2 n ≤ d + 2`
  obtain ⟨n, d, hnk, hkd, hnd, φ, hm, hrec⟩ : ∃ n d, n ≤ k + 1 ∧ 2 * k ≤ d ∧ 2 * n ≤ d + 2 ∧
      ∃ φ : Fin n → ℝ, (hankelMatrix m n).PosSemidef ∧
        ∀ a, a + n ≤ d → m (a + n) = ∑ i, φ i * m (a + i) := by
    rcases h with hpd | hflat
    · -- an invertible section: solve `H φ = (m (a + k + 1))_{a ≤ k}`
      obtain ⟨φ, hφ⟩ := mulVec_surjective_iff_isUnit.mpr hpd.isUnit
        fun a : Fin (k + 1) => m (a + (k + 1))
      refine ⟨k + 1, 2 * k + 1, le_rfl, by omega, by omega, φ, hpsd, fun a ha => ?_⟩
      have := congrFun hφ ⟨a, by omega⟩
      simp only [mulVec, dotProduct, hankelMatrix_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · obtain ⟨φ, hφ⟩ := exists_recurrence_of_rank_hankelMatrix_eq hflat
      refine ⟨k, 2 * k, by omega, le_rfl, by omega, φ, ?_, fun a ha => hφ a (by omega)⟩
      have hA :
          (hankelMatrix m (k + 1)).submatrix Fin.castSucc Fin.castSucc = hankelMatrix m k := by
        ext i j
        simp [hankelMatrix_apply]
      exact hA ▸ hpsd.submatrix Fin.castSucc
  obtain ⟨s, w, hs, hw, hmk, hrank⟩ := exists_atomic_of_recurrence φ hnd hm hrec
  refine ⟨s, w, ?_, hw, fun j hj => hmk j (hj.trans hkd)⟩
  rw [hrank (k + 1) (by omega)]
  omega

/-- *Necessity in the truncated Hamburger moment problem.* If {lean}`μ` represents {lean}`m` up to
degree $`2k`, the Hankel section of size $`k + 1` is positive definite or of the same rank as its
leading section of size {lean}`k`. See Zalar, Theorem 2.4. -/
theorem RepresentsUpTo.posDef_or_rank_hankelMatrix_eq {μ : Measure ℝ}
    (h : RepresentsUpTo μ m (2 * k)) :
    (hankelMatrix m (k + 1)).PosDef ∨ (hankelMatrix m (k + 1)).rank = (hankelMatrix m k).rank := by
  classical
  refine or_iff_not_imp_left.mpr fun hpd => ?_
  -- a singular section of size `k + 1` has rank `|supp μ| ≤ k`
  have hlt : (hankelMatrix m (k + 1)).rank < k + 1 := by
    refine lt_of_le_of_ne ((rank_le_card_width _).trans_eq (Fintype.card_fin _)) fun heq => hpd ?_
    rw [h.posSemidef_hankelMatrix.posDef_iff_isUnit, ← mulVec_surjective_iff_isUnit,
      mulVec_surjective_iff_rank_eq_card, heq, Fintype.card_fin]
  have h₁ := h.rank_hankelMatrix_eq_min
  have hs : μ.support.encard ≤ k := by
    by_contra! hs
    rw [min_eq_left (Order.add_one_le_of_lt hs)] at h₁
    exact hlt.ne (by exact_mod_cast h₁)
  rw [min_eq_right (hs.trans le_self_add)] at h₁
  cases k with
  | zero =>
    rw [show (hankelMatrix m 0).rank = 0 by
      simpa using rank_le_card_width (hankelMatrix m 0)]
    omega
  | succ k =>
    have h₀ := (h.mono (by omega : 2 * k ≤ 2 * (k + 1))).rank_hankelMatrix_eq_min
    rw [min_eq_right (by exact_mod_cast hs)] at h₀
    exact_mod_cast h₁.trans h₀.symm

/-- *The truncated Hamburger moment problem.* Some measure on $`\mathbb{R}` represents {lean}`m` up
to degree $`2k` if and only if the Hankel section of size $`k + 1` is positive semidefinite and
either positive definite or of the same rank as its leading section of size {lean}`k`. See Zalar,
Theorem 2.4, (1) ⇔ (5), restating Curto and Fialkow, Theorems 3.9 and 3.10. -/
theorem exists_representsUpTo_iff :
    (∃ μ : Measure ℝ, RepresentsUpTo μ m (2 * k)) ↔
      (hankelMatrix m (k + 1)).PosSemidef ∧ ((hankelMatrix m (k + 1)).PosDef ∨
        (hankelMatrix m (k + 1)).rank = (hankelMatrix m k).rank) := by
  refine ⟨fun ⟨μ, h⟩ => ⟨h.posSemidef_hankelMatrix, h.posDef_or_rank_hankelMatrix_eq⟩,
    fun ⟨hpsd, h⟩ => ?_⟩
  obtain ⟨s, w, -, hw, hmk⟩ := exists_atomic_of_posDef_or_rank_hankelMatrix_eq hpsd h
  exact ⟨_, representsUpTo_iff.mpr fun j hj => by
    rw [hmk j hj]
    exact represents_iff.mp (represents_sum_smul_dirac s fun x hx => (hw x hx).le) j⟩

/-- *Minimal representing measures.* If some measure represents {lean}`m` up to degree $`2k`, then
so does an atomic one with exactly {lean}`rank (hankelMatrix m (k + 1))` atoms: there are a finite
set $`s` of that size and weights $`w` positive on $`s` with $`m(j) = \sum_{x \in s} w(x) x^j` for
every $`j \le 2 k`. See Zalar, Theorem 2.4, (1) ⇔ (2). -/
theorem RepresentsUpTo.exists_atomic {μ : Measure ℝ} (h : RepresentsUpTo μ m (2 * k)) :
    ∃ (s : Finset ℝ) (w : ℝ → ℝ), s.card = (hankelMatrix m (k + 1)).rank ∧ (∀ x ∈ s, 0 < w x) ∧
      ∀ j ≤ 2 * k, m j = ∑ x ∈ s, w x * x ^ j :=
  exists_atomic_of_posDef_or_rank_hankelMatrix_eq h.posSemidef_hankelMatrix
    h.posDef_or_rank_hankelMatrix_eq

/-! ### Checks -/

/-- Flatness is needed: for `m = 1, 0, 0, 0, 1` the section of size `3` is `diag(1, 0, 1)`,
positive semidefinite of rank `2`, but its leading section `diag(1, 0)` has rank `1`, and no
measure represents `m` up to degree `4`. -/
example :
    (hankelMatrix (fun j => if j = 0 ∨ j = 4 then (1 : ℝ) else 0) 3).PosSemidef ∧
      ¬ ∃ μ : Measure ℝ, RepresentsUpTo μ (fun j => if j = 0 ∨ j = 4 then (1 : ℝ) else 0) 4 := by
  have h3 : hankelMatrix (fun j => if j = 0 ∨ j = 4 then (1 : ℝ) else 0) 3 =
      diagonal ![1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hankelMatrix_apply]
  have h2 : hankelMatrix (fun j => if j = 0 ∨ j = 4 then (1 : ℝ) else 0) 2 =
      diagonal ![1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hankelMatrix_apply]
  have hpsd : (hankelMatrix (fun j => if j = 0 ∨ j = 4 then (1 : ℝ) else 0) 3).PosSemidef := by
    rw [h3, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  refine ⟨hpsd, fun h => ?_⟩
  obtain ⟨-, hpd | hrank⟩ := (exists_representsUpTo_iff (k := 2)).mp h
  · have := hpd.diag_pos (i := 1)
    simp at this
  · rw [h3, h2, rank_diagonal, rank_diagonal] at hrank
    simp [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ] at hrank

end TauCeti
