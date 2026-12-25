/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.LinearAlgebra.Matrix.Reflection
import TauCeti.LinearAlgebra.Matrix.Charpoly.Separable
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenline reflections of a matrix with distinct eigenvalues

For a matrix $`A` over a field $`K` and a family $`\rho : n \to K`, the *eigenline reflection*
$`\operatorname{eigenlineReflection}(A, \rho, i)` ({forward}`Matrix.eigenlineReflection`) evaluates
at $`A` the Lagrange interpolation polynomial taking
$`1` at $`\rho i` and $`-1` at $`\rho j` ($`j \ne i`) when $`\rho` is injective. It commutes with
$`A` ({forward}`Matrix.commute_eigenlineReflection`), is equivariant under conjugation
({forward}`Matrix.eigenlineReflection_conj`), and for injective $`\rho` evaluates to
$`\operatorname{diagonal}(\operatorname{Pi.single}(i, 2)) - 1` on $`\operatorname{diagonal}(\rho)`
({forward}`Matrix.eigenlineReflection_diagonal`).

When $`\rho` enumerates distinct eigenvalues of $`A`, simultaneously diagonalizing $`A` and its
eigenline reflections ({forward}`Matrix.exists_conj_diagonal_and_eigenlineReflection`) shows each is
a negative reflection ({forward}`Matrix.isNegReflection_eigenlineReflection`), and when
$`(2 : K) \ne 0` every negative reflection commuting with $`A` equals a unique
$`\operatorname{eigenlineReflection}(A, \rho, i)` with $`A \cdot (J + 1) = \rho(i) \cdot (J + 1)`
({forward}`Matrix.exists_eq_eigenlineReflection_of_commute`).

## References

* lsernau/grh-lean (commit
  [72fead1](https://github.com/lsernau/grh-lean/commit/72fead102f663d5c7a407964a13dc0cf9d977207),
  Apache 2.0),
  [src/Lib/Shimura/Transfer/MarkedPairs.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/src/Lib/Shimura/Transfer/MarkedPairs.lean):
  the source's lemma on simultaneous diagonal conjugation of marked reflections, the source's lemma
  that marked reflections are reflections, and the source's characterization of reflections equal to
  a marked reflection, generalized to arbitrary fields.
-/

public section

open Finset Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The *eigenline reflection* of {lean}`A` at {lean}`ρ i`: the Lagrange interpolation polynomial on
{lean}`ρ` for the indicator {lean}`fun j ↦ if j = i then (1 : K) else -1`, evaluated at {lean}`A`.
When {lean}`ρ` is injective, this polynomial takes $`1` at {lean}`ρ i` and $`-1` at $`\rho j` for
$`j \ne i`. -/
noncomputable def eigenlineReflection (A : Matrix n n K) (ρ : n → K) (i : n) : Matrix n n K :=
  aeval A (Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1)

/-- Definitional unfolding of {name}`Matrix.eigenlineReflection`. -/
theorem eigenlineReflection_def (A : Matrix n n K) (ρ : n → K) (i : n) :
    eigenlineReflection A ρ i =
      aeval A (Lagrange.interpolate univ ρ fun j ↦ if j = i then (1 : K) else -1) := by
  rfl

/-- For injective {lean}`ρ`, {lean}`eigenlineReflection (diagonal ρ) ρ i` is the standard diagonal
negative reflection {lean}`diagonal (Pi.single i 2) - 1`. -/
@[simp]
theorem eigenlineReflection_diagonal {ρ : n → K} (hρ : Function.Injective ρ) (i : n) :
    eigenlineReflection (diagonal ρ) ρ i = diagonal (Pi.single i (2 : K)) - 1 := by
  rw [eigenlineReflection_def, aeval_diagonal, ← diagonal_one, diagonal_sub]
  congr 1; ext j
  rw [Lagrange.eval_interpolate_at_node _ hρ.injOn (mem_univ j)]
  by_cases hji : j = i
  · subst hji; simp only [↓reduceIte, Pi.single_eq_same]; ring
  · simp only [hji, ↓reduceIte, Pi.single_eq_of_ne hji, zero_sub]

/-- Every eigenline reflection {lean}`eigenlineReflection A ρ i` commutes with {lean}`A`. -/
theorem commute_eigenlineReflection (A : Matrix n n K) (ρ : n → K) (i : n) :
    Commute A (eigenlineReflection A ρ i) := by
  rw [eigenlineReflection_def]
  simpa only [aeval_X] using (Commute.all (X : K[X]) _).map (aeval A)

/-- Conjugating {lean}`A` by {lean}`P : GL n K` conjugates every {lean}`eigenlineReflection A ρ i`
by {lean}`P`. -/
theorem eigenlineReflection_conj (P : GL n K) (A : Matrix n n K) (ρ : n → K) (i : n) :
    eigenlineReflection (P.val * A * (P⁻¹).val) ρ i =
      P.val * eigenlineReflection A ρ i * (P⁻¹).val := by
  have hP : P.val * A * (P⁻¹).val * P.val = P.val * A := by
    rw [Matrix.mul_assoc, Units.inv_mul, mul_one]
  rw [eigenlineReflection_def, eigenlineReflection_def,
    ← mul_one (aeval (P.val * A * (P⁻¹).val) _), ← Units.mul_inv P, ← Matrix.mul_assoc,
    aeval_mul_eq_mul_aeval hP]

/-- A matrix {lean}`A` with distinct prescribed eigenvalues $`\rho : n \to K` is simultaneously
conjugate to {lean}`diagonal ρ` and has each $`\operatorname{eigenlineReflection}(A, \rho, i)`
conjugate to $`\operatorname{diagonal}(\operatorname{Pi.single}(i, 2)) - 1`.
-/
theorem exists_conj_diagonal_and_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) :
    ∃ P : GL n K, A = P.val * diagonal ρ * (P⁻¹).val ∧
      ∀ i : n, eigenlineReflection A ρ i =
        P.val * (diagonal (Pi.single i (2 : K)) - 1) * (P⁻¹).val := by
  obtain ⟨P, hP⟩ := A.exists_mul_eq_mul_diagonal_of_isRoot_charpoly hρ hA
  have hdiag : A = P.val * diagonal ρ * (P⁻¹).val := by
    rw [← hP, Matrix.mul_assoc, Units.mul_inv, mul_one]
  refine ⟨P, hdiag, fun i ↦ ?_⟩
  rw [hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ]

/-- When {lean}`ρ` enumerates distinct eigenvalues of {lean}`A`, every
{lean}`eigenlineReflection A ρ i` is a negative reflection. -/
theorem isNegReflection_eigenlineReflection {A : Matrix n n K} {ρ : n → K}
    (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i)) (i : n) :
    IsNegReflection (eigenlineReflection A ρ i) := by
  obtain ⟨P, -, hP⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  rw [hP i]; exact (isNegReflection_diagonal_single_sub_one i).conj P

/-- Over a field with $`(2 : K) \ne 0`, when {lean}`ρ` enumerates distinct eigenvalues of {lean}`A`,
every negative reflection {lean}`J` commuting with {lean}`A` equals
$`\operatorname{eigenlineReflection}(A, \rho, i)` for a unique $`i`, with
$`A \cdot (J + 1) = \rho(i) \cdot (J + 1)`. -/
theorem exists_eq_eigenlineReflection_of_commute {A : Matrix n n K} {ρ : n → K}
    (h2 : (2 : K) ≠ 0) (hρ : Function.Injective ρ) (hA : ∀ i, A.charpoly.IsRoot (ρ i))
    {J : Matrix n n K} (hJ : IsNegReflection J) (hcomm : Commute A J) :
    ∃ i : n, A * (J + 1) = ρ i • (J + 1) ∧
      ∀ j : n, J = eigenlineReflection A ρ j ↔ i = j := by
  obtain ⟨P, hdiag, -⟩ := exists_conj_diagonal_and_eigenlineReflection hρ hA
  let e := GeneralLinearGroup.innerAut P
  have hdiag' : A = e (diagonal ρ) := by rw [GeneralLinearGroup.innerAut_apply]; exact hdiag
  have hJ' : IsNegReflection (e.symm J) := by
    rwa [← isNegReflection_conj_iff P, ← GeneralLinearGroup.innerAut_apply, e.apply_symm_apply]
  have hcomm' : Commute (diagonal ρ) (e.symm J) := by
    simpa only [hdiag', e.symm_apply_apply] using hcomm.map e.symm
  obtain ⟨i, hi⟩ := hJ'.exists_eq_diagonal_single_sub_one_of_commute_diagonal h2 hρ hcomm'
  have hJeq : J = e (diagonal (Pi.single i (2 : K)) - 1) := e.symm_apply_eq.mp hi
  refine ⟨i, ?_, fun j ↦ ?_⟩
  · have hJ1 : J + 1 = e (diagonal (Pi.single i (2 : K))) := by
      rw [hJeq, map_sub, map_one, sub_add_cancel]
    have hρdiag : diagonal ρ * diagonal (Pi.single i (2 : K)) =
        ρ i • diagonal (Pi.single i (2 : K)) := by
      rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext a; by_cases ha : a = i <;> simp [ha]
    rw [hdiag', hJ1, ← map_mul, hρdiag, map_smul]
  · refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ by
      rw [hJeq, h, hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ,
        GeneralLinearGroup.innerAut_apply]⟩
    have hcancel : diagonal (Pi.single i (2 : K)) - 1 = diagonal (Pi.single j (2 : K)) - 1 :=
      e.injective <| by
        rw [← hJeq, h, hdiag, eigenlineReflection_conj, eigenlineReflection_diagonal hρ,
          GeneralLinearGroup.innerAut_apply]
    exact h2 (by
      simpa only [Pi.single_eq_same, Pi.single_eq_of_ne hne] using
        congrFun (diagonal_injective (sub_left_inj.1 hcancel)) i)

end Matrix
