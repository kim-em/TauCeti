/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.IsAlgClosed.FrobeniusFixedPoints
public import TauCeti.RingTheory.PowerSeries.Matrix.Basic
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.PowerSeries.Inverse
import scripts.DocRoles

set_option doc.verso true

/-!
# Lang's theorem over formal power series

Let $`k` be an algebraically closed field of characteristic $`p > 0`, let $`q = p^f` with $`f > 0`,
and let $`\sigma` be the $`q`-power Frobenius of $`k`, acting on $`k[\![X]\!]` coefficientwise. This
file proves that every invertible matrix $`A` over $`k[\![X]\!]` is $`B \sigma(B)^{-1}` for an
invertible matrix $`B` over $`k[\![X]\!]`, where $`\sigma` acts entrywise: $`A \sigma(B) = B`.

In module terms: a free $`k[\![X]\!]`-module of finite rank with a $`\sigma`-semilinear map whose
matrix in some basis is invertible has a basis of fixed vectors, the columns of $`B` in that basis.
With $`X` playing the uniformizer $`\pi` of $`k((\pi))`, a Frobenius module over $`k((\pi))` with a
lattice that the Frobenius maps onto itself is therefore a direct sum of copies of the unit object:
unit-root Frobenius modules are trivial. This is the slope-zero input of the equal-characteristic
Dieudonné–Manin classification.

The proof solves $`A \sigma(B) = B` coefficient by coefficient. Writing $`A = \sum A_i X^i` and
$`B = \sum B_j X^j`, the equation in degree $`m` reads $`\sum_{i + j = m} A_i \sigma(B_j) = B_m`. In
degree $`0` it is $`A_0 \sigma(B_0) = B_0` over $`k`, which Lang's theorem for
$`\operatorname{GL}_n(k)`, {name}`Matrix.exists_isUnit_mul_map_iterateFrobenius_eq`, solves with
$`B_0` invertible. In degree $`m + 1` the substitution $`B_{m+1} = B_0 Y` turns it into
$`B_0 (\sigma(Y) - Y) = -\sum_{j \le m} A_{m+1-j} \sigma(B_j)`, that is, into one Artin–Schreier
equation $`y^q - y = c` for each entry of $`Y`, solvable since $`k` is algebraically closed.

## Main results

* {forward}`PowerSeries.exists_isUnit_mul_map_iterateFrobenius_eq`: every invertible matrix $`A`
  over $`k[\![X]\!]` has an invertible $`B` over $`k[\![X]\!]` with $`A \sigma(B) = B`.

## References

* N. M. Katz, _p-adic properties of modular schemes and modular forms_, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §4.1, for fixed vectors of
  unit-root Frobenius modules.
* K. S. Kedlaya, _A p-adic local monodromy theorem_, Ann. of Math. 160 (2004), §4.5, for the
  Dieudonné–Manin classification over a coefficient field with algebraically closed residue
  field.
-/

public section

namespace PowerSeries

open Finset Matrix

variable {k n : Type*} [Field k] [Fintype n] [DecidableEq n]

/-- A solution of $`x^q - x = c`, when one exists. -/
private noncomputable def artinSchreierRoot (q : ℕ) (c : k) : k :=
  open Classical in if h : ∃ x : k, x ^ q - x = c then h.choose else 0

private theorem artinSchreierRoot_spec [IsAlgClosed k] (p : ℕ) [CharP k p] {q : ℕ} (hpq : p ∣ q)
    (hq : 2 ≤ q) (c : k) : artinSchreierRoot q c ^ q - artinSchreierRoot q c = c := by
  obtain ⟨x, hx⟩ :=
    IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p q 1 (-1) (-c) hpq hq (by simp)
  have h : ∃ x : k, x ^ q - x = c := ⟨x, by linear_combination hx⟩
  rw [artinSchreierRoot, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

section Recursion

variable (p f : ℕ) [ExpChar k p]

/-- The coefficient matrices of a solution of $`A \sigma(B) = B` with constant term {lean}`B₀`, by
the recursion $`B_{m+1} = B_0 Y`, where $`Y` solves
$`\sigma(Y) - Y = -B_0^{-1} \sum_{i \le m} A_{i+1} \sigma(B_{m-i})` entrywise. -/
private noncomputable def langCoeff (A : Matrix n n k⟦X⟧) (B₀ : Matrix n n k) :
    ℕ → Matrix n n k
  | 0 => B₀
  | m + 1 => B₀ * (-(B₀⁻¹ * ∑ i : Fin (m + 1),
      A.map (coeff (i + 1)) * (langCoeff A B₀ (m - i)).map (iterateFrobenius k p f))).map
        (artinSchreierRoot (p ^ f))

variable {p f}

/-- If $`A_0 \sigma(B_0) = B_0` with {lean}`B₀` invertible, the recursion {name}`langCoeff` solves
the equation $`\sum_{i + j = m + 1} A_i \sigma(B_j) = B_{m+1}` in every positive degree $`m + 1`. -/
private theorem langCoeff_succ [IsAlgClosed k] [CharP k p] (hf : f ≠ 0) (hq : 1 < p ^ f)
    {A : Matrix n n k⟦X⟧} {B₀ : Matrix n n k}
    (hAB₀ : A.map constantCoeff * B₀.map (iterateFrobenius k p f) = B₀)
    (hdet : IsUnit B₀.det) (m : ℕ) :
    A.map constantCoeff * (langCoeff p f A B₀ (m + 1)).map (iterateFrobenius k p f) +
      ∑ x ∈ antidiagonal m,
        A.map (coeff (x.1 + 1)) * (langCoeff p f A B₀ x.2).map (iterateFrobenius k p f) =
      langCoeff p f A B₀ (m + 1) := by
  set σ := iterateFrobenius k p f
  -- the terms of degree `m + 1` other than `A₀ σ(Bₘ₊₁)`
  set S := ∑ i : Fin (m + 1),
    A.map (coeff (i + 1)) * (langCoeff p f A B₀ (m - i)).map σ with hS_def
  have hS : ∑ x ∈ antidiagonal m,
      A.map (coeff (x.1 + 1)) * (langCoeff p f A B₀ x.2).map σ = S := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ A.map (coeff (a + 1)) * (langCoeff p f A B₀ b).map σ),
      hS_def, Fin.sum_univ_eq_sum_range (fun i ↦ A.map (coeff (i + 1)) *
        (langCoeff p f A B₀ (m - i)).map σ)]
  set Y := (-(B₀⁻¹ * S)).map (artinSchreierRoot (p ^ f)) with hY_def
  have hY : Y.map σ = Y - B₀⁻¹ * S := by
    ext i j
    simp only [hY_def, Matrix.map_apply, Matrix.sub_apply, Matrix.neg_apply]
    rw [show σ _ = _ ^ p ^ f from iterateFrobenius_def p f _]
    linear_combination artinSchreierRoot_spec p (dvd_pow_self p hf) hq (-((B₀⁻¹ * S) i j))
  have hlang : langCoeff p f A B₀ (m + 1) = B₀ * Y := by rw [langCoeff]
  rw [hS, hlang]
  -- `A₀ σ(B₀ Y) + S = B₀ σ(Y) + S = B₀ (Y - B₀⁻¹ S) + S = B₀ Y`
  calc A.map constantCoeff * (B₀ * Y).map σ + S = B₀ * Y.map σ + S := by
        rw [Matrix.map_mul, ← Matrix.mul_assoc, hAB₀]
    _ = B₀ * (Y - B₀⁻¹ * S) + S := by rw [hY]
    _ = B₀ * Y := by simp [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet]

end Recursion

variable {p f : ℕ} [Fact p.Prime] [CharP k p] [IsAlgClosed k]

/-- *Lang's theorem over {lean}`k⟦X⟧`.* Over an algebraically closed field {lean}`k` of
characteristic {lean}`p`, let $`\sigma x = x^{p^f}` with $`f \ne 0` be the Frobenius, acting on
{lean}`k⟦X⟧` coefficientwise and on matrices entrywise. Then every invertible matrix {lean}`A` over
{lean}`k⟦X⟧` is $`B \sigma(B)^{-1}` for an invertible matrix $`B` over {lean}`k⟦X⟧`:
$`A \sigma(B) = B`. -/
theorem exists_isUnit_mul_map_iterateFrobenius_eq (hf : f ≠ 0) {A : Matrix n n k⟦X⟧}
    (hA : IsUnit A) :
    ∃ B : Matrix n n k⟦X⟧, IsUnit B ∧ A * B.map (map (iterateFrobenius k p f)) = B := by
  set σ := iterateFrobenius k p f
  have hq : 1 < p ^ f := Nat.one_lt_pow hf (Fact.out : p.Prime).one_lt
  -- the constant term `B₀`, from Lang's theorem over `k`
  obtain ⟨B₀, hB₀, hAB₀⟩ := Matrix.exists_isUnit_mul_map_iterateFrobenius_eq hf
    (hA.map (constantCoeff (R := k)).mapMatrix)
  rw [RingHom.mapMatrix_apply] at hAB₀
  have hdet : IsUnit B₀.det := (Matrix.isUnit_iff_isUnit_det B₀).1 hB₀
  set B : Matrix n n k⟦X⟧ := of fun i j ↦ mk fun m ↦ langCoeff p f A B₀ m i j
  have hB (m : ℕ) : B.map (coeff m) = langCoeff p f A B₀ m := by
    ext i j
    simp [B]
  have hB0 : B.map constantCoeff = B₀ := by
    rw [← coeff_zero_eq_constantCoeff, hB 0, langCoeff]
  refine ⟨B, ?_, matrix_ext fun m ↦ ?_⟩
  · exact isUnit_matrix_iff_isUnit_map_constantCoeff.2 (hB0 ▸ hB₀)
  have hσB (j : ℕ) : (B.map (map σ)).map (coeff j) = (langCoeff p f A B₀ j).map σ := by
    rw [← hB]
    ext
    simp
  rw [map_coeff_matrix_mul]
  simp only [hσB]
  rcases m with _ | m
  · rw [Finset.Nat.antidiagonal_zero, sum_singleton, hB 0, coeff_zero_eq_constantCoeff]
    simpa only [langCoeff] using hAB₀
  · rw [Finset.Nat.sum_antidiagonal_succ, hB, coeff_zero_eq_constantCoeff]
    exact langCoeff_succ hf hq hAB₀ hdet m

end PowerSeries
