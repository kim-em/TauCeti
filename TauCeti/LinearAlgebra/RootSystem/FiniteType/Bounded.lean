/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# A finite-type Cartan inequality has finitely many natural solutions

Let $`A` be an integer matrix of finite type, that is a generalized Cartan matrix carrying a
positive symmetrizer whose symmetrization is positive definite ({name}`TauCeti.IsFiniteType`). This
file proves that for every integer vector $`y` the system of inequalities

$`\sum_j A(i, j) \cdot c(j) \le y(i)`  (for every index $`i`)

has only finitely many solutions $`c` in the *nonnegative* integers.

The system is the shape in which dominance bounds a weight from below. A weight $`\mu` lying under
$`\lambda` is $`\lambda - \sum_j c(j) \cdot \alpha_j` for natural numbers $`c(j)`, and its value on
the simple coroot $`\alpha_i^\vee` is
$`\lambda(\alpha_i^\vee) - \sum_j c(j) \cdot \langle \alpha_j, \alpha_i^\vee \rangle`; asking that
value to be a natural number is exactly the displayed inequality for the transposed Cartan matrix.
Finiteness of the solution set is therefore finiteness of the set of dominant weights under
$`\lambda`, which is how {module -checked}`TauCeti.LinearAlgebra.RootSystem.DominantCone` uses it.

## Main results

* {forward}`TauCeti.finite_setOf_forall_sum_mul_le`: *an inequality whose matrix has a positive
  symmetrizer has finitely many natural solutions.*

## The argument

Everything happens in the rational bilinear form $`F(u, v) = u \cdot (S v)` of the symmetrization
$`S(i, j) = d(i) \cdot A(i, j)`, which is symmetric and positive definite. Positive definiteness
makes $`S` invertible, so every linear functional on $`B \to \mathbb{Q}` is $`F (\cdot) w` for some
$`w`; the two functionals this file represents that way are
$`c \mapsto \sum_i d(i) \cdot y(i) \cdot c(i)` and, for each index $`k`, the $`k`-th coordinate.

* Because the entries of $`c` are nonnegative and the symmetrizer is positive, the inequalities sum
  to $`F x x \le F x z`, where $`x` is $`c` viewed rationally and $`z` represents the first
  functional. Cauchy-Schwarz for a positive semidefinite symmetric form
  ({name}`LinearMap.BilinForm.apply_sq_le_of_symm`) turns that into $`F x x \le F z z`: a bound on
  the length of $`x` that does not depend on $`c`.
* Cauchy-Schwarz applied a second time, against the vector representing the $`k`-th coordinate,
  bounds each $`c(k)` in terms of $`F(x, x)`. So the solutions lie in a product of finite intervals.

No compactness, completeness or eigenvalue theory enters; the two applications of Cauchy-Schwarz
replace them, which is what keeps the argument inside $`\mathbb{Q}`.

## References

* J. E. Humphreys, _Introduction to Lie Algebras and Representation Theory_, GTM 9, §13.2, Lemma B.
-/

public section

open scoped Matrix

namespace TauCeti

variable {B : Type*} [Fintype B] {A : Matrix B B ℤ}

/-- *A positively symmetrized matrix inequality has finitely many natural solutions.* Let {lean}`d`
be a positive rational vector such that the matrix with entries $`d(i) \cdot A(i, j)` is positive
definite. For any integer vector {lean}`y`, only finitely many vectors $`c` of natural numbers
satisfy $`\sum_j A(i, j) \cdot c(j) \le y(i)` at every index $`i`.

Positive definiteness of the symmetrization of {lean}`A` is what makes the solution set bounded: the
inequalities force the length of $`c` in the symmetrized form to stay below a bound read off from
{lean}`y` alone. -/
theorem finite_setOf_forall_sum_mul_le (d : B → ℚ) (hd : ∀ i, 0 < d i)
    (hpd : (Matrix.of fun i j ↦ d i * (A i j : ℚ)).PosDef) (y : B → ℤ) :
    {c : B → ℕ | ∀ i, ∑ j, A i j * (c j : ℤ) ≤ y i}.Finite := by
  classical
  obtain ⟨M, hM⟩ := hpd.exists_sq_le_of_dotProduct_mulVec_le fun i ↦ d i * (y i : ℚ)
  refine Set.Finite.subset
    (Set.Finite.pi fun _ : B ↦ Set.finite_Iic ⌈max 1 M⌉₊) fun c hc ↦ ?_
  simp only [Set.mem_ofPred_eq] at hc
  rw [Set.mem_univ_pi]
  intro k
  -- Summing the inequalities against the nonnegative vector `c` gives `c ⬝ᵥ S *ᵥ c ≤ c ⬝ᵥ w`.
  have hrow : ∀ i, ((Matrix.of fun i j ↦ d i * (A i j : ℚ)) *ᵥ fun j ↦ (c j : ℚ)) i
      = d i * ((∑ j, A i j * (c j : ℤ) : ℤ) : ℚ) := by
    intro i
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.of_apply]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hle : (fun j ↦ (c j : ℚ)) ⬝ᵥ (Matrix.of fun i j ↦ d i * (A i j : ℚ)) *ᵥ
      (fun j ↦ (c j : ℚ)) ≤ (fun j ↦ (c j : ℚ)) ⬝ᵥ fun i ↦ d i * (y i : ℚ) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hrow i]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc i) (hd i).le
  have hck : (c k : ℚ) ≤ max 1 M := by
    rcases le_or_gt (c k : ℚ) 1 with hsmall | hlarge
    · exact hsmall.trans (le_max_left _ _)
    · have hsq : (c k : ℚ) ≤ (c k : ℚ) ^ 2 := by nlinarith
      exact (hsq.trans (hM _ hle k)).trans (le_max_right _ _)
  rw [Set.mem_Iic, ← Nat.cast_le (α := ℚ)]
  exact hck.trans (Nat.le_ceil _)

end TauCeti
