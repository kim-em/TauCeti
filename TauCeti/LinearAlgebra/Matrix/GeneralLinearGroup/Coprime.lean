/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.LinearCombination
import scripts.DocRoles

set_option doc.verso true

/-!
# Rows and columns of invertible $`2 \times 2` matrices are coprime

The determinant $`a d - b c` of an invertible $`2 \times 2` matrix {forward_lean}`!![a, b; c, d]`
over a commutative ring is a unit, so each row and each column of the matrix generates the unit
ideal. These are the $`\operatorname{GL}_2` versions of Mathlib's
{name}`Matrix.SpecialLinearGroup.isCoprime_row` and {name}`Matrix.SpecialLinearGroup.isCoprime_col`,
where the determinant is $`1`; the proofs follow those.

Over $`\mathbb{Z}` this says that the image of a primitive vector under {lean}`GL (Fin 2) ℤ` is
again primitive, for instance that an integral change of basis of the first homology of a torus
carries the coordinate curves to simple closed curves.

## Main results

* {forward}`Matrix.GeneralLinearGroup.isUnit_mul_sub_mul`: the determinant $`a d - b c` is a unit.
* {forward}`Matrix.GeneralLinearGroup.isCoprime_row`: the two entries of a row are coprime.
* {forward}`Matrix.GeneralLinearGroup.isCoprime_col`: the two entries of a column are coprime.
* {forward}`Matrix.GeneralLinearGroup.exists_dvd_mul_sub_row_zero`: conversely, over a Bézout ring a
  vector nonzero modulo an irreducible $`p` is, up to a scalar, congruent modulo $`p` to the first
  row of an invertible matrix.
* {forward}`Matrix.GeneralLinearGroup.intCast_comp_row_ne_zero`: a row of
  $`g \in \operatorname{GL}_2(\mathbb{Z})` is nonzero modulo every $`p \ne 1`.
* {forward}`Matrix.GeneralLinearGroup.exists_mk_row_eq`: every point of
  $`\mathbb{P}^1(\mathbb{F}_p)` is the reduction of the first row of some
  $`g \in \operatorname{GL}_2(\mathbb{Z})`.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {R : Type*} [CommRing R]

/-- The determinant $`a d - b c` of an invertible $`2 \times 2` matrix
{forward_lean}`!![a, b; c, d]` is a unit. -/
theorem isUnit_mul_sub_mul (A : GL (Fin 2) R) : IsUnit (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  rw [← det_fin_two]
  exact isUnits_det_units A

/-- The two entries of a row of an invertible $`2 \times 2` matrix are coprime. -/
theorem isCoprime_row (A : GL (Fin 2) R) (i : Fin 2) : IsCoprime (A i 0) (A i 1) := by
  obtain ⟨u, hu⟩ := isUnit_mul_sub_mul A
  have hdet : ((u⁻¹ : Rˣ) : R) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 1 := by
    rw [← hu, Units.inv_mul]
  refine match i with
  | 0 => ⟨u⁻¹ * A 1 1, -(u⁻¹ * A 1 0), ?_⟩
  | 1 => ⟨-(u⁻¹ * A 0 1), u⁻¹ * A 0 0, ?_⟩ <;>
  · linear_combination hdet

/-- The two entries of a column of an invertible $`2 \times 2` matrix are coprime. -/
theorem isCoprime_col (A : GL (Fin 2) R) (j : Fin 2) : IsCoprime (A 0 j) (A 1 j) := by
  obtain ⟨u, hu⟩ := isUnit_mul_sub_mul A
  have hdet : ((u⁻¹ : Rˣ) : R) * (A 0 0 * A 1 1 - A 0 1 * A 1 0) = 1 := by
    rw [← hu, Units.inv_mul]
  refine match j with
  | 0 => ⟨u⁻¹ * A 1 1, -(u⁻¹ * A 0 1), ?_⟩
  | 1 => ⟨-(u⁻¹ * A 1 0), u⁻¹ * A 0 0, ?_⟩ <;>
  · linear_combination hdet

/-- *A converse modulo an irreducible.* Over a Bézout ring, a vector $`(z_1, z_2)` that is nonzero
modulo an irreducible {lean}`p` becomes, after scaling by some $`\alpha`, congruent modulo {lean}`p`
to the first row of an invertible $`2 \times 2` matrix. -/
theorem exists_dvd_mul_sub_row_zero [IsBezout R] {p : R} (hp : Irreducible p) {z₁ z₂ : R}
    (h : ¬(p ∣ z₁ ∧ p ∣ z₂)) :
    ∃ (g : GL (Fin 2) R) (α : R), p ∣ α * z₁ - g 0 0 ∧ p ∣ α * z₂ - g 0 1 := by
  by_cases h₁ : p ∣ z₁
  · -- `u p + v z₂ = 1`: scale by `v` and use the row `(0, 1)`
    obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.2 fun h₂ ↦ h ⟨h₁, h₂⟩
    have h₂ : p ∣ v * z₂ - 1 := ⟨-u, by linear_combination huv⟩
    refine ⟨mk'' !![0, 1; 1, 0] (by simp [det_fin_two]), v, ?_, ?_⟩
    · simpa using h₁.mul_left v
    · simpa using h₂
  · -- `u p + v z₁ = 1`: scale by `v` and use the row `(1, v z₂)`
    obtain ⟨u, v, huv⟩ := hp.coprime_iff_not_dvd.2 h₁
    have h₁' : p ∣ v * z₁ - 1 := ⟨-u, by linear_combination huv⟩
    refine ⟨mk'' !![1, v * z₂; 0, 1] (by simp [det_fin_two]), v, ?_, ?_⟩
    · simpa using h₁'
    · simp

open scoped LinearAlgebra.Projectivization in
/-- The reduction modulo $`p \ne 1` of a row of $`g \in \operatorname{GL}_2(\mathbb{Z})` is nonzero,
as the row is primitive. -/
theorem intCast_comp_row_ne_zero {p : ℕ} [Nontrivial (ZMod p)] (g : GL (Fin 2) ℤ) (i : Fin 2) :
    (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) i : Fin 2 → ZMod p) ≠ 0 := by
  intro h
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  simp only [Function.comp_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 h1
  have hp : p = 1 := by
    simpa using Int.isUnit_iff_natAbs_eq.1 ((isCoprime_row g i).isUnit_of_dvd' h0 h1)
  subst hp
  exact not_subsingleton (ZMod 1) inferInstance

open scoped LinearAlgebra.Projectivization in
/-- Every point of $`\mathbb{P}^1(\mathbb{F}_p)` is the reduction of the first row of some
$`g \in \operatorname{GL}_2(\mathbb{Z})`. -/
theorem exists_mk_row_eq {p : ℕ} [Fact p.Prime] (x : ℙ (ZMod p) (Fin 2 → ZMod p)) :
    ∃ (g : GL (Fin 2) ℤ) (hg : (Int.cast ∘ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 : Fin 2 → ZMod p) ≠ 0),
      Projectivization.mk (ZMod p) _ hg = x := by
  induction x using Projectivization.ind with | h u hu => ?_
  obtain ⟨z, rfl⟩ : ∃ z : Fin 2 → ℤ, Int.cast ∘ z = u := ZMod.intCast_surjective.comp_left u
  have hnot : ¬ ((p : ℤ) ∣ z 0 ∧ (p : ℤ) ∣ z 1) := by
    rintro ⟨h0, h1⟩
    refine hu (funext fun j ↦ ?_)
    rw [Function.comp_apply, Pi.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]
    fin_cases j
    exacts [h0, h1]
  obtain ⟨g, α, h0, h1⟩ := exists_dvd_mul_sub_row_zero
    (Nat.prime_iff_prime_int.1 Fact.out).irreducible hnot
  refine ⟨g, intCast_comp_row_ne_zero g 0, (Projectivization.mk_eq_mk_iff' _ _ _ _ hu).2
    ⟨(α : ZMod p), funext fun j ↦ ?_⟩⟩
  have hj : (p : ℤ) ∣ α * z j - (g : Matrix (Fin 2) (Fin 2) ℤ) 0 j := by
    fin_cases j
    exacts [h0, h1]
  rw [← ZMod.intCast_eq_intCast_iff_dvd_sub] at hj
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  rw [hj, Int.cast_mul]

end Matrix.GeneralLinearGroup
