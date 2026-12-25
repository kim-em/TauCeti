/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.ReciprocalQuadratic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import scripts.DocRoles

set_option doc.verso true

/-!
# Eigenvalues on the unit circle of a $`2 \times 2` matrix of determinant $`\pm 1`

Let $`A` be a real $`2 \times 2` matrix with trace $`\tau` and determinant $`\delta = \pm 1`. Its
characteristic polynomial is $`X^2 - \tau X + \delta`, and a root $`z` of modulus one satisfies
$`z \overline{z} = 1`, so $`z + \delta \overline{z} = \tau`. For $`\delta = 1` this says
$`\tau = 2 re z`, and for $`\delta = -1` it says $`\tau = 2 i im z`. Hence no complex eigenvalue of
$`A` has modulus one exactly when $`1 + \delta < |\tau|`: when $`|\tau| > 2` for $`\delta = 1` and
when $`\tau \ne 0` for $`\delta = -1` ({forward}`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`).
Conversely, for $`\delta = 1` and $`|\tau| \le 2` both roots of $`X^2 - \tau X + 1` lie on the unit
circle ({name}`TauCeti.norm_eq_one_of_sq_sub_mul_add_one_eq_zero`), and for $`\delta = -1` and
$`\tau = 0` they are $`\pm 1`.

## Main results

* {forward}`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`: a real $`2 \times 2` matrix with
  $`|\det A| = 1` has no complex eigenvalue of modulus one exactly when
  $`1 + \det A < |\operatorname{trace} A|`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, Section 3.1.
-/

public section

open Polynomial

namespace Matrix

/-- If a real $`2 \times 2` matrix {lean}`A` with {lean}`|det A| = 1` has
{lean}`|trace A| ≤ 1 + det A`, then it has a complex eigenvalue of modulus one: any eigenvalue for
{lean}`det A = 1`, where {lean}`|trace A| ≤ 2`, and $`1` for {lean}`det A = -1`, where
{lean}`trace A = 0`. -/
private theorem exists_mem_aroots_norm_eq_one_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) (h : |A.trace| ≤ 1 + A.det) :
    ∃ z ∈ A.charpoly.aroots ℂ, ‖z‖ = 1 := by
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ
  · rw [hδ] at h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ A.charpoly
      (by simp [charpoly_degree_eq_dim])
    have hz' : z ∈ A.charpoly.aroots ℂ := mem_aroots.2 ⟨(charpoly_monic A).ne_zero, hz⟩
    refine ⟨z, hz', TauCeti.norm_eq_one_of_sq_sub_mul_add_one_eq_zero (y := A.trace)
      (by linarith) ?_⟩
    simpa [hδ] using (mem_aroots_charpoly_iff_fin_two A z).1 hz'
  · rw [hδ, add_neg_cancel, abs_nonpos_iff] at h
    exact ⟨1, (mem_aroots_charpoly_iff_fin_two A 1).2 (by simp [h, hδ]), norm_one⟩

/-- If a real $`2 \times 2` matrix {lean}`A` with {lean}`|det A| = 1` has a complex eigenvalue
{lean}`z` of modulus one, then {lean}`|trace A| ≤ 1 + det A`: since $`z \overline{z} = 1`,
{tactic}`trace A = z + det A conj z`, which is $`2 \operatorname{re} z` for {lean}`det A = 1` and
$`2 i \operatorname{im} z` for {lean}`det A = -1`. -/
private theorem abs_trace_le_of_mem_aroots_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) {z : ℂ} (hz : z ∈ A.charpoly.aroots ℂ) (hz1 : ‖z‖ = 1) :
    |A.trace| ≤ 1 + A.det := by
  have hc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj', hz1]
    norm_num
  have hz' := (mem_aroots_charpoly_iff_fin_two A z).1 hz
  rw [Complex.coe_algebraMap] at hz'
  have hsum : z + A.det * (starRingEnd ℂ) z = A.trace := by
    linear_combination (starRingEnd ℂ) z * hz' - (z - A.trace) * hc
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ <;> rw [hδ] at hre ⊢
  · rw [← hre, one_mul]
    linarith [abs_add_le z.re z.re, (Complex.abs_re_le_norm z).trans hz1.le]
  · rw [← hre]
    norm_num

/-- *Eigenvalues of modulus one of a $`2 \times 2` matrix of determinant $`\pm 1`.* A real
$`2 \times 2` matrix {lean}`A` with {lean}`|det A| = 1` has no complex eigenvalue of modulus one
exactly when {lean}`1 + det A < |trace A|`, that is, when {lean}`|trace A| > 2` for
{lean}`det A = 1` and when {lean}`trace A ≠ 0` for {lean}`det A = -1`. -/
theorem forall_mem_aroots_norm_ne_one_iff_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) :
    (∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1) ↔ 1 + A.det < |A.trace| := by
  refine ⟨fun h ↦ ?_, fun h z hz hz1 ↦ ?_⟩
  · by_contra! h'
    obtain ⟨z, hz, hz1⟩ := exists_mem_aroots_norm_eq_one_fin_two hdet h'
    exact h z hz hz1
  · exact (abs_trace_le_of_mem_aroots_fin_two hdet hz hz1).not_gt h

end Matrix
