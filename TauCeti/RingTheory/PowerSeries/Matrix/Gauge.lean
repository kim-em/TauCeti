/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.Derivation.Matrix
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.RingTheory.PowerSeries.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Regular formal connections are determined by their fibre at the origin

Write $`t` for the variable $`X` of $`R[\![X]\!]`. A connection $`d + A\,dt` on the trivial
rank-$`n` bundle over the formal disc $`\operatorname{Spf} R[\![t]\!]` is given by a matrix
$`A \in \operatorname{Matrix}(n, n, R[\![X]\!])`. A gauge transformation
$`g \in \operatorname{GL}(n, R[\![X]\!])` acts on it by {name}`Derivation.matrixGauge` along the
formal derivative, $`g \cdot A = g A g^{-1} - (dg/dt) g^{-1}`. By
{name}`Derivation.matrixGauge_eq_iff`, $`g` carries $`A` to $`B` exactly when $`g` solves the linear
differential equation $`g' = g A - B g`.

Over a $`\mathbb{Q}`-algebra $`R`, possibly nonreduced, such equations are solved uniquely by
coefficient recursion: writing $`Y = \sum_k Y_k t^k`, the equation $`Y' = Y A - B Y` reads

```
(k + 1) Yₖ₊₁ = ∑_{i + j = k} (Yᵢ Aⱼ - Bⱼ Yᵢ),
```

which determines every coefficient from $`Y_0` after dividing by $`k + 1`. Hence taking the constant
term is a bijection from the gauge transformations carrying $`A` to $`B` onto
$`\operatorname{GL}(n, R)` ({forward}`PowerSeries.matrixGauge_constantCoeff_bijective`): a
connection without poles is determined, up to unique isomorphism, by its fibre at $`t = 0`. For
$`B = 0` this is the existence and uniqueness of a horizontal frame with a prescribed value at the
origin.

Some division is needed: over {forward_lean}`ZMod p` both $`1 + t^p` and $`1` solve $`g' = 0` with
constant term $`1`. Uniqueness only needs $`R` to have unique division by positive integers
({name}`HasUniqueDiv` $`R`); existence needs the division by $`k + 1`, so a $`\mathbb{Q}`-algebra
structure.

## Main results

* {forward}`PowerSeries.map_coeff_map_derivative`: the coefficients of the entrywise derivative.
* {forward}`PowerSeries.eq_of_map_derivative_eq_mul_sub_mul`: two solutions of $`Y' = Y A - B Y`
  with the same constant term are equal, if $`R` has unique division by positive integers.
* {forward}`PowerSeries.exists_map_derivative_eq_mul_sub_mul`: over a $`\mathbb{Q}`-algebra,
  $`Y' = Y A - B Y` has a solution with any prescribed constant term.
* {forward}`PowerSeries.matrixGauge_constantCoeff_bijective`: over a $`\mathbb{Q}`-algebra, taking
  the constant term is a bijection from the gauge transformations carrying $`A` to $`B` onto
  $`\operatorname{GL}(n, R)`.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, Lemma 4.4.2, in the form stated at the start of its proof, for $`G`-bundles over
  $`\mathbb{C}`-algebras; the coefficient recursion is the same over every $`\mathbb{Q}`-algebra.
-/

public section

namespace PowerSeries

open Finset Matrix

variable {R : Type*} {m n : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The {lean}`k`-th coefficient matrix of the entrywise derivative of {lean}`M` is
$`(k + 1) M_{k+1}`. -/
theorem map_coeff_map_derivative (M : Matrix m n R⟦X⟧) (k : ℕ) :
    (M.map d⁄dX).map (coeff k) = (k + 1) • M.map (coeff (k + 1)) := by
  ext i j
  simp [coeff_derivative, nsmul_eq_mul, mul_comm]

end CommSemiring

section CommRing

variable [CommRing R] [Fintype m] [Fintype n]

/-- The {lean}`k`-th coefficient matrix of {lean}`Y * A - B * Y` is
$`\sum_{i + j = k} (Y_i A_j - B_j Y_i)`.
-/
private theorem map_coeff_mul_sub_mul (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y : Matrix n m R⟦X⟧) (k : ℕ) :
    (Y * A - B * Y).map (coeff k) = ∑ p ∈ antidiagonal k,
      (Y.map (coeff p.1) * A.map (coeff p.2) - B.map (coeff p.2) * Y.map (coeff p.1)) := by
  rw [Matrix.map_sub _ (map_sub _), map_coeff_matrix_mul, map_coeff_matrix_mul,
    ← Nat.sum_antidiagonal_swap (f := fun p ↦ B.map (coeff p.1) * Y.map (coeff p.2)),
    ← sum_sub_distrib]
  simp only [Prod.fst_swap, Prod.snd_swap]

/-- The coefficient form of $`Y' = Y A - B Y`:
$`(k + 1) Y_{k+1} = \sum_{i + j = k} (Y_i A_j - B_j Y_i)`. -/
private theorem nsmul_map_coeff_succ_eq_sum {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧}
    {Y : Matrix n m R⟦X⟧} (hY : Y.map d⁄dX = Y * A - B * Y) (k : ℕ) :
    (k + 1) • Y.map (coeff (k + 1)) = ∑ p ∈ antidiagonal k,
      (Y.map (coeff p.1) * A.map (coeff p.2) - B.map (coeff p.2) * Y.map (coeff p.1)) := by
  rw [← map_coeff_map_derivative, hY, map_coeff_mul_sub_mul]

/-- A solution of $`Y' = Y A - B Y` with vanishing constant term vanishes, if {lean}`R` has unique
division by positive integers. -/
private theorem eq_zero_of_map_derivative_eq_mul_sub_mul [HasUniqueDiv R]
    {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧} {Y : Matrix n m R⟦X⟧}
    (hY : Y.map d⁄dX = Y * A - B * Y) (h0 : Y.map constantCoeff = 0) : Y = 0 := by
  suffices h : ∀ k, Y.map (coeff k) = 0 from matrix_ext fun k ↦ by rw [h k]; ext; simp
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases k with _ | k
    · rwa [coeff_zero_eq_constantCoeff]
    · have h := nsmul_map_coeff_succ_eq_sum hY k
      rw [sum_eq_zero fun p hp ↦ by
        rw [ih p.1 (by grind [mem_antidiagonal]), Matrix.zero_mul, Matrix.mul_zero, sub_zero]] at h
      ext i j
      exact nsmul_right_injective k.succ_ne_zero (by simpa using congrFun (congrFun h i) j)

/-- *Uniqueness for $`Y' = Y A - B Y`.* Two solutions of the linear differential equation
$`Y' = Y A - B Y` for matrices of power series with the same constant term are equal, provided
{lean}`R` has unique division by positive integers. -/
theorem eq_of_map_derivative_eq_mul_sub_mul [HasUniqueDiv R]
    {A : Matrix m m R⟦X⟧} {B : Matrix n n R⟦X⟧} {Y Z : Matrix n m R⟦X⟧}
    (hY : Y.map d⁄dX = Y * A - B * Y) (hZ : Z.map d⁄dX = Z * A - B * Z)
    (h0 : Y.map constantCoeff = Z.map constantCoeff) : Y = Z := by
  refine sub_eq_zero.mp (eq_zero_of_map_derivative_eq_mul_sub_mul (A := A) (B := B) ?_ ?_)
  · rw [Matrix.map_sub _ (map_sub _), hY, hZ, Matrix.sub_mul, Matrix.mul_sub]
    abel
  · rw [Matrix.map_sub _ (map_sub _), h0, sub_self]

variable [Algebra ℚ R]

/-- The coefficient matrices of the solution of $`Y' = Y A - B Y` with constant term {lean}`Y₀`, by
the recursion $`Y_{k+1} = (k + 1)^{-1} \sum_{i \le k} (Y_i A_{k-i} - B_{k-i} Y_i)`. -/
private noncomputable def solutionCoeff (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y₀ : Matrix n m R) : ℕ → Matrix n m R
  | 0 => Y₀
  | k + 1 => ((k + 1 : ℕ) : ℚ)⁻¹ • ∑ i : Fin (k + 1),
      (solutionCoeff A B Y₀ i * A.map (coeff (k - i)) -
        B.map (coeff (k - i)) * solutionCoeff A B Y₀ i)

private theorem nsmul_solutionCoeff_succ (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y₀ : Matrix n m R) (k : ℕ) :
    (k + 1) • solutionCoeff A B Y₀ (k + 1) = ∑ p ∈ antidiagonal k,
      (solutionCoeff A B Y₀ p.1 * A.map (coeff p.2) -
        B.map (coeff p.2) * solutionCoeff A B Y₀ p.1) := by
  rw [solutionCoeff, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range]

/-- *Existence for $`Y' = Y A - B Y`.* Over a $`\mathbb{Q}`-algebra, the linear differential
equation $`Y' = Y A - B Y` for matrices of power series has a solution with any prescribed constant
term. -/
theorem exists_map_derivative_eq_mul_sub_mul (A : Matrix m m R⟦X⟧) (B : Matrix n n R⟦X⟧)
    (Y₀ : Matrix n m R) :
    ∃ Y : Matrix n m R⟦X⟧, Y.map d⁄dX = Y * A - B * Y ∧ Y.map constantCoeff = Y₀ := by
  set Y : Matrix n m R⟦X⟧ := of fun i j ↦ mk fun k ↦ solutionCoeff A B Y₀ k i j
  have hY (k : ℕ) : Y.map (coeff k) = solutionCoeff A B Y₀ k := by
    ext i j
    simp [Y]
  refine ⟨Y, matrix_ext fun k ↦ ?_, by rw [← coeff_zero_eq_constantCoeff, hY 0, solutionCoeff]⟩
  rw [map_coeff_map_derivative, map_coeff_mul_sub_mul, hY, nsmul_solutionCoeff_succ]
  simp only [hY]

/-- *Regular formal connections are determined by their fibre at the origin.* Over a
$`\mathbb{Q}`-algebra {lean}`R`, possibly nonreduced, let {lean}`A` and {lean}`B` be connection
matrices over {lean}`R⟦X⟧`. Taking the constant term is a bijection from the gauge transformations
$`g \in \operatorname{GL}(n, R[\![X]\!])` carrying $`d + A\,dt` to $`d + B\,dt` onto {lean}`GL n R`.
For $`B = 0` this says that $`d + A\,dt` has a unique horizontal frame with any prescribed
invertible value at $`t = 0`. -/
theorem matrixGauge_constantCoeff_bijective [DecidableEq n] (A B : Matrix n n R⟦X⟧) :
    Function.Bijective fun g : {g : GL n R⟦X⟧ // (d⁄dX).matrixGauge g A = B} ↦
      GeneralLinearGroup.map constantCoeff g.val := by
  have := HasUniqueDiv.of_module_rat R
  refine ⟨fun ⟨g, hg⟩ ⟨h, hh⟩ hgh ↦ Subtype.ext (Units.ext ?_), fun g₀ ↦ ?_⟩
  · refine eq_of_map_derivative_eq_mul_sub_mul (Derivation.matrixGauge_eq_iff _ |>.mp hg)
      (Derivation.matrixGauge_eq_iff _ |>.mp hh) ?_
    simpa [GeneralLinearGroup.val_map_apply] using congrArg Units.val hgh
  · obtain ⟨Y, hY, hY₀⟩ := exists_map_derivative_eq_mul_sub_mul A B (g₀ : Matrix n n R)
    refine ⟨⟨glOfMapConstantCoeff Y (hY₀ ▸ g₀.isUnit),
      Derivation.matrixGauge_eq_iff _ |>.mpr (by simpa using hY)⟩, Units.ext ?_⟩
    simpa [GeneralLinearGroup.val_map_apply] using hY₀

end CommRing

end PowerSeries
