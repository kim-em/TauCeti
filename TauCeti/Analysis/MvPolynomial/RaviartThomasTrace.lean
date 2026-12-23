/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.RingTheory.MvPolynomial.RaviartThomas
import scripts.DocRoles

set_option doc.verso true

/-!
# Normal traces of Raviart–Thomas fields

On an affine hyperplane $`\langle n, x \rangle = c` the normal component $`n \cdot v` of a field
$`v` of the Raviart–Thomas space $`RT_k = P_k^d + x H_k` ({name}`TauCeti.raviartThomas`) agrees with
a polynomial of total degree at most $`k`, although $`v` itself has degree $`k + 1` (Ern and
Guermond, Lemma 14.7, pp. 163–164). For $`v = p + x q` with $`p \in P_k^d` and $`q` homogeneous of
degree $`k`, $`n \cdot v = n \cdot p + (n \cdot x) q = n \cdot p + c q` on the hyperplane.

## Main definitions

* {forward}`TauCeti.normalComp` of $`v`, $`n` and $`x`: the normal component $`\sum_l n_l v_l(x)` of
  a real polynomial field $`v` at a point $`x` of {forward_lean}`EuclideanSpace ℝ ι`, in the
  direction $`n`.

## Main results

* {forward}`TauCeti.exists_normalComp_eq_of_mem_raviartThomas`: the normal component of a real field
  of $`RT_k` on the hyperplane $`\langle n, x \rangle = c` of {forward_lean}`EuclideanSpace ℝ ι` is
  a polynomial function of total degree at most $`k`.

## References

* A. Ern and J.-L. Guermond, _Finite Elements I: Approximation and Interpolation_, Springer,
  2021, Lemma 14.7, pp. 163–164.
-/

public section

noncomputable section

namespace TauCeti

open MvPolynomial
open scoped InnerProductSpace

variable {ι : Type*} [Fintype ι]

/-- The normal component $`\sum_l n_l v_l(x)` of the real polynomial field {lean}`v` at the point
{lean}`x`, in the direction {lean}`n`. -/
def normalComp (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ l, n l * polynomialEvalₗ ι (v l) x

theorem normalComp_def (v : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp v n x = ∑ l, n l * polynomialEvalₗ ι (v l) x := (rfl)

/-- The zero polynomial field has zero normal component. -/
@[simp] theorem normalComp_zero (n x : EuclideanSpace ℝ ι) : normalComp 0 n x = 0 := by
  simp [normalComp_def]

/-- The normal component preserves addition of polynomial fields. -/
@[simp] theorem normalComp_add (v w : ι → MvPolynomial ι ℝ) (n x : EuclideanSpace ℝ ι) :
    normalComp (v + w) n x = normalComp v n x + normalComp w n x := by
  simp [normalComp_def, mul_add, Finset.sum_add_distrib]

/-- The normal component preserves scalar multiplication of polynomial fields. -/
@[simp] theorem normalComp_smul (a : ℝ) (v : ι → MvPolynomial ι ℝ)
    (n x : EuclideanSpace ℝ ι) : normalComp (a • v) n x = a * normalComp v n x := by
  simp [normalComp_def, Finset.mul_sum, mul_left_comm]

/-- *Normal traces of Raviart–Thomas fields* (Ern and Guermond, Lemma 14.7): on every affine
hyperplane $`\langle n, x \rangle = c` of {lean}`EuclideanSpace ℝ ι`, the normal component
{lean}`normalComp v n` of a field $`v \in RT_k` agrees with a polynomial function of total degree at
most {lean}`k`. -/
theorem exists_normalComp_eq_of_mem_raviartThomas {k : ℕ} {v : ι → MvPolynomial ι ℝ}
    (hv : v ∈ raviartThomas ι ℝ k) (n : EuclideanSpace ℝ ι) (c : ℝ) :
    ∃ r ∈ restrictTotalDegree ι ℝ k,
      ∀ x : EuclideanSpace ℝ ι, ⟪n, x⟫_ℝ = c → normalComp v n x = polynomialEvalₗ ι r x := by
  obtain ⟨r, hr, h⟩ := exists_sum_mul_eval_eq_of_mem_raviartThomas hv (fun l ↦ n l) c
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rw [normalComp_def, polynomialEvalₗ_apply, ← h]
  · simp only [polynomialEvalₗ_apply]
  · rw [← hx, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [RCLike.inner_apply', conj_trivial]

end TauCeti
