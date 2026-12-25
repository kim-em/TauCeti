/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import TauCeti.Data.Int.CardIntervalMod
import scripts.DocRoles

set_option doc.verso true

/-!
# Integer points of a dilated bounded region in prescribed residue classes

Let $`B \subseteq \mathbb{R}^{\iota}` be bounded, with $`\iota` finite of cardinality $`n`. For
$`r \ge q \ge 1` the dilate $`r \cdot B` lies in a cube of side $`O(r)`, which is covered by
$`O((r / q)^n)` cubes of side $`q`, and each of these contains one integer point of every residue
class modulo $`q`. So the integer points $`a \in r \cdot B` whose reduction modulo $`q` lies in a
set $`S \subseteq (\mathbb{Z}/q\mathbb{Z})^{\iota}` number at most $`C \cdot \#S \cdot (r / q)^n`,
with $`C` depending only on $`B`.

This is the counting step of the small-prime half of the geometric sieve: with $`q = p` prime and
$`S = Y(\mathbb{F}_p)` of size $`O(p^{n - k})`, the prime $`p` contributes $`O(r^n / p^k)` points.

## Main results

* {forward}`TauCeti.mem_Ico_floor_of_intCast_mem_smul`: the integer points of $`r \cdot B` lie in
  the box $`[-\lfloor r R\rfloor, \lfloor r R\rfloor]^{\iota}` when the points of $`B` have
  coordinates at most $`R` in absolute value.
* {forward}`TauCeti.card_Ico_floor_filter_modEq_le`,
  {forward}`TauCeti.card_Ico_floor_filter_modEq_le_of_lt`: a residue class modulo $`q` meets
  $`[-\lfloor r R\rfloor, \lfloor r R\rfloor]` in $`O(r / q)` integers when $`q \le r`, and in
  $`O(1)` integers when $`q > r`.
* {forward}`Matrix.mulVec_mem_smul_image`: an integral matrix $`A` carries the integer points of
  $`r \cdot B` to integer points of $`r \cdot A(B)`.
* {forward}`Bornology.IsBounded.finite_setOf_intCast_mem`: a bounded subset of $`\mathbb{R}^{\iota}`
  contains only finitely many integer points.
* {forward}`Bornology.IsBounded.exists_ncard_reduction_mem_le`: the residue-class count above.
* {forward}`Bornology.IsBounded.exists_ncard_intCast_mem_smul_le`: the unrestricted count is bounded
  by $`C \cdot r^n` for $`r \ge 1`.

## References

* M. Bhargava, *The geometric sieve and the density of squarefree values of invariant
  polynomials*, arXiv:1402.0031, proof of Theorem 3.3, display (16).
-/

public section

open Finset
open scoped Matrix Pointwise

namespace TauCeti

variable {ι : Type*} {B : Set (ι → ℝ)}

/-- An integer of absolute value at most {lean}`R` lies in $`[-\lfloor R\rfloor, \lfloor R\rfloor]`.
-/
private theorem mem_Ico_floor {R : ℝ} {a : ℤ} (ha : |(a : ℝ)| ≤ R) :
    a ∈ Ico (-⌊R⌋) (⌊R⌋ + 1) := by
  have h := abs_le.mp ha
  rw [mem_Ico, Int.lt_add_one_iff, neg_le, Int.le_floor, Int.le_floor]
  push_cast
  exact ⟨by linarith, h.2⟩

/-- If the points of {lean}`B` have coordinates at most {lean}`R` in absolute value, then for
$`r \ge 0` the coordinates of an integer point of $`r \cdot B` are at most {lean}`r * R` in absolute
value.
-/
theorem abs_intCast_le_of_mem_smul {R r : ℝ} (hR : ∀ x ∈ B, ∀ i, |x i| ≤ R) (hr : 0 ≤ r)
    {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) (i : ι) : |(a i : ℝ)| ≤ r * R := by
  obtain ⟨x, hx, hxa⟩ := Set.mem_smul_set.mp ha
  rw [← congrFun hxa i, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left (hR x hx i) hr

/-- If the points of {lean}`B` have coordinates at most {lean}`R` in absolute value, then for
$`r \ge 0` the integer points of $`r \cdot B` lie in the box
$`[-\lfloor r R\rfloor, \lfloor r R\rfloor]^{\iota}`. -/
theorem mem_Ico_floor_of_intCast_mem_smul {R r : ℝ} (hR : ∀ x ∈ B, ∀ i, |x i| ≤ R) (hr : 0 ≤ r)
    {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) (i : ι) :
    a i ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) :=
  mem_Ico_floor (abs_intCast_le_of_mem_smul hR hr ha i)

/-- For $`1 \le q \le r` and $`R \ge 0`, each residue class modulo {lean}`q` meets
$`[-\lfloor r R\rfloor, \lfloor r R\rfloor]` in at most $`(2 R + 2) \cdot (r / q)` integers. -/
theorem card_Ico_floor_filter_modEq_le {R r : ℝ} (hR : 0 ≤ R) {q : ℕ} (hq : 0 < q)
    (hqr : (q : ℝ) ≤ r) (v : ℤ) :
    (#{x ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) | x ≡ v [ZMOD q]} : ℝ) ≤ (2 * R + 2) * (r / q) := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hr : 0 ≤ r := by linarith
  have hL0 : (0 : ℤ) ≤ ⌊r * R⌋ := Int.floor_nonneg.mpr (mul_nonneg hr hR)
  have hLr : (⌊r * R⌋ : ℝ) ≤ r * R := Int.floor_le _
  have hrq : 1 ≤ r / q := (one_le_div (by positivity)).mpr hqr
  have h₁ : ((#{x ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) | x ≡ v [ZMOD q]} : ℚ) : ℝ) ≤
      ((((⌊r * R⌋ + 1 - -⌊r * R⌋ : ℤ) : ℚ) / ((q : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by
    exact_mod_cast Int.card_Ico_filter_modEq_le (by exact_mod_cast hq) (by omega) _
  push_cast at h₁
  calc _ ≤ ((⌊r * R⌋ : ℝ) + 1 - -⌊r * R⌋) / q + 1 := h₁
    _ = 2 * ⌊r * R⌋ / q + 1 / q + 1 := by ring
    _ ≤ 2 * (r * R) / q + 1 + r / q := by
      gcongr
      exact div_le_one_of_le₀ hq' (by positivity)
    _ = 2 * R * (r / q) + 1 + r / q := by ring
    _ ≤ (2 * R + 2) * (r / q) := by nlinarith

/-- For $`q > r` and $`R \ge 0`, each residue class modulo {lean}`q` meets
$`[-\lfloor r R\rfloor, \lfloor r R\rfloor]` in at most $`\lfloor2 R\rfloor + 2` integers. -/
theorem card_Ico_floor_filter_modEq_le_of_lt {R r : ℝ} (hR : 0 ≤ R) {q : ℕ} (hrq : r < q)
    (v : ℤ) : #{x ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) | x ≡ v [ZMOD q]} ≤ ⌊2 * R⌋₊ + 2 := by
  rcases lt_or_ge ⌊r * R⌋ 0 with hL0 | hL0
  · -- The interval is empty.
    simp [Ico_eq_empty_of_le (show ⌊r * R⌋ + 1 ≤ -⌊r * R⌋ by omega)]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · -- Modulo `0`, a residue class has at most one element.
    refine (card_le_one.mpr fun x hx y hy ↦ ?_).trans (by omega)
    simp only [mem_filter, Nat.cast_zero, Int.modEq_zero_iff] at hx hy
    exact hx.2.trans hy.2.symm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hLr : (⌊r * R⌋ : ℝ) ≤ r * R := Int.floor_le _
  have h₁ : ((#{x ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) | x ≡ v [ZMOD q]} : ℚ) : ℝ) ≤
      ((((⌊r * R⌋ + 1 - -⌊r * R⌋ : ℤ) : ℚ) / ((q : ℤ) : ℚ) + 1 : ℚ) : ℝ) := by
    exact_mod_cast Int.card_Ico_filter_modEq_le (by exact_mod_cast hq) (by omega) _
  push_cast at h₁
  -- `(2 ⌊r R⌋ + 1) / q ≤ (2 q R + q) / q = 2 R + 1`, and `2 R + 2 < ⌊2 R⌋ + 3`.
  have h₂ : ((⌊r * R⌋ : ℝ) + 1 - -⌊r * R⌋) / q ≤ 2 * R + 1 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hrq.le hR]
  have h₃ := Nat.lt_floor_add_one (2 * R)
  have h₄ : (#{x ∈ Ico (-⌊r * R⌋) (⌊r * R⌋ + 1) | x ≡ v [ZMOD q]} : ℝ) < ⌊2 * R⌋₊ + 2 + 1 := by
    linarith
  exact Nat.lt_add_one_iff.mp (by exact_mod_cast h₄)

end TauCeti

/-- An integral matrix {lean}`A` carries an integer point of $`r \cdot B` to an integer point of
$`r \cdot A(B)`. -/
theorem Matrix.mulVec_mem_smul_image {ι κ : Type*} [Fintype ι] (A : Matrix κ ι ℤ)
    {B : Set (ι → ℝ)} {r : ℝ} {a : ι → ℤ} (ha : (fun i ↦ (a i : ℝ)) ∈ r • B) :
    (fun k ↦ ((A *ᵥ a) k : ℝ)) ∈ r • ((A.map (Int.castRingHom ℝ)).mulVecLin '' B) := by
  obtain ⟨x, hx, hxa⟩ := Set.mem_smul_set.mp ha
  have hL : (fun k ↦ ((A *ᵥ a) k : ℝ)) = (A.map (Int.castRingHom ℝ)).mulVecLin
      (fun i ↦ (a i : ℝ)) := by
    funext k
    exact (Int.castRingHom ℝ).map_mulVec A a k
  rw [hL, ← hxa, map_smul]
  exact Set.smul_mem_smul_set (Set.mem_image_of_mem _ hx)

namespace Bornology.IsBounded

variable {ι : Type*} {B : Set (ι → ℝ)}

/-- A bounded subset of $`\mathbb{R}^{\iota}` lies in a cube $`[-R, R]^{\iota}`. -/
theorem exists_abs_le [Finite ι] (hB : IsBounded B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ B, ∀ i, |x i| ≤ R := by
  have := Fintype.ofFinite ι
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hB
  exact ⟨max C 0, le_max_right _ _, fun x hx i ↦
    (Real.norm_eq_abs (x i) ▸ norm_le_pi_norm x i).trans ((hC x hx).trans (le_max_left _ _))⟩

/-- A bounded subset of $`\mathbb{R}^{\iota}` contains only finitely many integer points. -/
theorem finite_setOf_intCast_mem [Finite ι] (hB : IsBounded B) :
    {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ B}.Finite := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨R, -, hRB⟩ := hB.exists_abs_le
  exact (Fintype.piFinset fun _ : ι ↦ Ico (-⌊R⌋) (⌊R⌋ + 1)).finite_toSet.subset
    fun a ha ↦ Fintype.mem_piFinset.mpr fun i ↦ TauCeti.mem_Ico_floor (hRB _ ha i)

/-- For a bounded $`B \subseteq \mathbb{R}^{\iota}` there is a constant $`C` such that, whenever
$`1 \le q \le r`, the integer points of $`r \cdot B` whose reduction modulo $`q` lies in
$`S \subseteq (\mathbb{Z}/q\mathbb{Z})^{\iota}` number at most $`C \cdot \#S \cdot (r / q)^n`, where
$`n` is the cardinality of {lean}`ι`. -/
theorem exists_ncard_reduction_mem_le [Fintype ι] (hB : IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (q : ℕ) (S : Set (ι → ZMod q)), 0 < q → (q : ℝ) ≤ r →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧ (fun i ↦ (a i : ZMod q)) ∈ S}.ncard : ℝ) ≤
        C * S.ncard * (r / q) ^ Fintype.card ι := by
  classical
  obtain ⟨R, hR, hRB⟩ := hB.exists_abs_le
  refine ⟨(2 * R + 2) ^ Fintype.card ι, by positivity, fun r q S hq hqr ↦ ?_⟩
  have : NeZero q := ⟨hq.ne'⟩
  have hr : 0 ≤ r := (Nat.cast_nonneg q).trans hqr
  -- Every integer point of `r • B` lies in the box `[-L, L]^ι` with `L = ⌊r R⌋`.
  set L : ℤ := ⌊r * R⌋
  have hL : ∀ a : ι → ℤ, (fun i ↦ (a i : ℝ)) ∈ r • B → ∀ i, a i ∈ Ico (-L) (L + 1) :=
    fun _ ha i ↦ TauCeti.mem_Ico_floor_of_intCast_mem_smul hRB hr ha i
  -- Group the points by their residue `s ∈ S`; each class meets the box in a product of
  -- one-dimensional residue classes.
  set box : (ι → ZMod q) → Finset (ι → ℤ) := fun s ↦
    Fintype.piFinset fun i ↦ {x ∈ Ico (-L) (L + 1) | x ≡ ((s i).val : ℤ) [ZMOD q]}
  have hsub : {a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B ∧ (fun i ↦ (a i : ZMod q)) ∈ S} ⊆
      ↑(S.toFinset.biUnion box) := by
    rintro a ⟨ha, haS⟩
    rw [coe_biUnion, Set.mem_iUnion₂]
    refine ⟨_, Set.mem_toFinset.mpr haS, Fintype.mem_piFinset.mpr fun i ↦
      mem_filter.mpr ⟨hL a ha i, ?_⟩⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hbox : ∀ s, ((box s).card : ℝ) ≤ ((2 * R + 2) * (r / q)) ^ Fintype.card ι := by
    intro s
    rw [Fintype.card_piFinset, Nat.cast_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
      TauCeti.card_Ico_floor_filter_modEq_le hR hq hqr _).trans_eq (Finset.prod_const _)
  calc ((Set.ncard _ : ℕ) : ℝ) ≤ (S.toFinset.biUnion box).card := by
        exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans
          (Set.ncard_coe_finset _).le
    _ ≤ ∑ s ∈ S.toFinset, ((box s).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ s ∈ S.toFinset, ((2 * R + 2) * (r / q)) ^ Fintype.card ι :=
        Finset.sum_le_sum fun s _ ↦ hbox s
    _ = (2 * R + 2) ^ Fintype.card ι * S.ncard * (r / q) ^ Fintype.card ι := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card', mul_pow]
        ring

/-- The integer points in a dilate $`r \cdot B` of a bounded region in $`\mathbb{R}^{\iota}` number
at most $`C \cdot r^n` for $`r \ge 1`, where $`n` is the cardinality of {lean}`ι` and $`C` depends
only on {lean}`B`. -/
theorem exists_ncard_intCast_mem_smul_le [Fintype ι] (hB : IsBounded B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r →
      ({a : ι → ℤ | (fun i ↦ (a i : ℝ)) ∈ r • B}.ncard : ℝ) ≤ C * r ^ Fintype.card ι := by
  obtain ⟨C, hC, hcount⟩ := hB.exists_ncard_reduction_mem_le
  refine ⟨C, hC, fun r hr ↦ ?_⟩
  simpa [Nat.card_unique (α := ι → ZMod 1)] using
    hcount r 1 Set.univ Nat.one_pos (by simpa using hr)

end Bornology.IsBounded
