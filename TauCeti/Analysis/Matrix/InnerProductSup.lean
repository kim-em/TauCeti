/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hilbert-space supremum of a real matrix

For a finite real matrix $`a` of type {forward_lean}`Matrix ι κ ℝ`, let $`\Gamma(a)` be the supremum
of $`\left|\sum_i \sum_j a(i, j) \langle u(i), v(j) \rangle\right|` over all families
$`u : \iota \to E`, $`v : \kappa \to E` of vectors of norm at most one in all real inner product
spaces $`E`. Grothendieck's inequality bounds $`\Gamma(a)` by a universal constant times the
supremum of $`\left|\sum_i \sum_j a(i, j) \, s(i) \, t(j)\right|` over scalars
$`|s i|, |t j| \le 1`, which is the case $`E = \mathbb{R}`.

Inner products of finitely many vectors only depend on their span, which has dimension at most
$`\operatorname{card} \iota + \operatorname{card} \kappa` and therefore embeds isometrically into
{forward_lean}`EuclideanSpace ℝ (ι ⊕ κ)`. We define {forward}`Matrix.innerProductSup` of $`a` as the
supremum over this single Euclidean space, and prove that it bounds the sum in every real inner
product space, in any universe. Together with {forward}`Matrix.innerProductSup_le_iff`, this
identifies it with the supremum over all real inner product spaces. It is finite, being at most
$`\sum_i \sum_j |a(i, j)|`.

The bound in an arbitrary space is what makes $`\Gamma(a)` usable in the truncation proof of
Grothendieck's inequality, where it is applied to Gaussian variables in $`L^2` and to their
truncation errors, whose norms are small but not at most one; hence the scaled form
{forward}`Matrix.abs_sum_sum_mul_inner_le_innerProductSup_mul_mul`.

## Main declarations

* {forward}`Matrix.innerProductSup`: the supremum $`\Gamma(a)`.
* {forward}`Matrix.abs_sum_sum_mul_inner_le_innerProductSup`: $`\Gamma(a)` bounds the sum for
  unit-ball families in every real inner product space.
* {forward}`Matrix.abs_sum_sum_mul_inner_le_innerProductSup_mul_mul`: the bound
  $`\Gamma(a) \cdot R \cdot S` for families of norms at most $`R` and $`S`.
* {forward}`Matrix.innerProductSup_le_iff`: $`\Gamma(a) \le c` as soon as $`c` bounds the sum for
  unit-ball families in {forward_lean}`EuclideanSpace ℝ (ι ⊕ κ)`.
* {forward}`Matrix.abs_sum_sum_mul_mul_le_innerProductSup`: the scalar sum is at most $`\Gamma(a)`.
* {forward}`Matrix.innerProductSup_le_sum_sum_abs`, {forward}`Matrix.innerProductSup_smul`:
  finiteness and homogeneity.
* {forward}`Matrix.abs_sum_sum_mul_inner_le_sum_sum_abs`: the entrywise bound
  $`\sum_i \sum_j |a(i, j)|` for unit-ball families in any real inner product space.

## References

* F. Albiac and N. J. Kalton, _Topics in Banach Space Theory_, §8.1.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The supremum $`\Gamma(a)` of $`\left|\sum_i \sum_j a(i, j) \langle u(i), v(j) \rangle\right|`
over families of vectors of norm at most one. It is defined in {lean}`EuclideanSpace ℝ (ι ⊕ κ)`; by
{forward}`Matrix.abs_sum_sum_mul_inner_le_innerProductSup` and
{forward}`Matrix.innerProductSup_le_iff` it is the supremum over all real inner product spaces
jointly: it bounds the sum in each such space, but the supremum in a single space of small dimension
can be strictly smaller. -/
noncomputable def innerProductSup (a : Matrix ι κ ℝ) : ℝ :=
  sSup {r | ∃ (u : ι → EuclideanSpace ℝ (ι ⊕ κ)) (v : κ → EuclideanSpace ℝ (ι ⊕ κ)),
    (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| = r}

/-- For families of vectors of norm at most one, each inner product has absolute value at most
one, so the sum is at most {lean}`∑ i, ∑ j, |a i j|`. -/
theorem abs_sum_sum_mul_inner_le_sum_sum_abs (a : Matrix ι κ ℝ) {u : ι → E}
    {v : κ → E} (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ ∑ i, ∑ j, |a i j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) <| (abs_real_inner_le_norm _ _).trans <|
    (mul_le_mul (hu i) (hv j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem bddAbove_innerProductSup_set (a : Matrix ι κ ℝ) :
    BddAbove {r | ∃ (u : ι → EuclideanSpace ℝ (ι ⊕ κ)) (v : κ → EuclideanSpace ℝ (ι ⊕ κ)),
      (∀ i, ‖u i‖ ≤ 1) ∧ (∀ j, ‖v j‖ ≤ 1) ∧ |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| = r} := by
  refine ⟨∑ i, ∑ j, |a i j|, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  exact abs_sum_sum_mul_inner_le_sum_sum_abs a hu hv

/-- $`\Gamma(a)` bounds $`\left|\sum_i \sum_j a(i, j) \langle u(i), v(j) \rangle\right|` for
families of vectors of norm at most one in any real inner product space. -/
theorem abs_sum_sum_mul_inner_le_innerProductSup (a : Matrix ι κ ℝ) {u : ι → E} {v : κ → E}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hv : ∀ j, ‖v j‖ ≤ 1) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ a.innerProductSup := by
  obtain ⟨w, hw, hw'⟩ := EuclideanSpace.exists_norm_eq_and_inner_eq (𝕜 := ℝ) (Sum.elim u v)
  refine le_csSup (bddAbove_innerProductSup_set a) ⟨fun i ↦ w (.inl i), fun j ↦ w (.inr j),
    fun i ↦ (hw _).trans_le (hu i), fun j ↦ (hw _).trans_le (hv j), ?_⟩
  simp only [hw', Sum.elim_inl, Sum.elim_inr]

/-- $`\Gamma(a)` is at most {lean}`c` if and only if {lean}`c` bounds
$`\left|\sum_i \sum_j a(i, j) \langle u(i), v(j) \rangle\right|` for families of vectors of norm at
most one in {lean}`EuclideanSpace ℝ (ι ⊕ κ)`. -/
theorem innerProductSup_le_iff {a : Matrix ι κ ℝ} {c : ℝ} :
    a.innerProductSup ≤ c ↔
      ∀ (u : ι → EuclideanSpace ℝ (ι ⊕ κ)) (v : κ → EuclideanSpace ℝ (ι ⊕ κ)),
        (∀ i, ‖u i‖ ≤ 1) → (∀ j, ‖v j‖ ≤ 1) → |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ c := by
  refine ⟨fun h u v hu hv ↦ (abs_sum_sum_mul_inner_le_innerProductSup a hu hv).trans h,
    fun h ↦ csSup_le ⟨_, 0, 0, by simp, by simp, rfl⟩ ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  exact h u v hu hv

/-- $`\Gamma(a)` is nonnegative. -/
theorem innerProductSup_nonneg (a : Matrix ι κ ℝ) : 0 ≤ a.innerProductSup :=
  (abs_nonneg _).trans <|
    a.abs_sum_sum_mul_inner_le_innerProductSup (E := ℝ) (u := 0) (v := 0) (by simp) (by simp)

/-- $`\Gamma(a)` is finite: it is at most the sum of the absolute values of the entries of
{lean}`a`. -/
theorem innerProductSup_le_sum_sum_abs (a : Matrix ι κ ℝ) :
    a.innerProductSup ≤ ∑ i, ∑ j, |a i j| :=
  innerProductSup_le_iff.2 fun _ _ hu hv ↦ abs_sum_sum_mul_inner_le_sum_sum_abs a hu hv

/-- The zero matrix has $`\Gamma(0) = 0`. -/
@[simp]
theorem innerProductSup_zero : (0 : Matrix ι κ ℝ).innerProductSup = 0 :=
  le_antisymm (by simpa using innerProductSup_le_sum_sum_abs (0 : Matrix ι κ ℝ))
    (innerProductSup_nonneg 0)

/-- For families of vectors of norms at most {lean}`R` and {lean}`S` in any real inner product
space, $`\left|\sum_i \sum_j a(i, j) \langle u(i), v(j) \rangle\right|` is at most
$`\Gamma(a) \cdot R \cdot S`. -/
theorem abs_sum_sum_mul_inner_le_innerProductSup_mul_mul (a : Matrix ι κ ℝ) {u : ι → E}
    {v : κ → E} {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hu : ∀ i, ‖u i‖ ≤ R)
    (hv : ∀ j, ‖v j‖ ≤ S) :
    |∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ| ≤ a.innerProductSup * R * S := by
  rcases hR.eq_or_lt with rfl | hR
  · simp [fun i ↦ norm_le_zero_iff.1 (hu i)]
  rcases hS.eq_or_lt with rfl | hS
  · simp [fun j ↦ norm_le_zero_iff.1 (hv j)]
  -- Rescale both families into the closed unit ball.
  have hu' (i : ι) : ‖R⁻¹ • u i‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 hR.le)]
    exact inv_mul_le_one_of_le₀ (hu i) hR.le
  have hv' (j : κ) : ‖S⁻¹ • v j‖ ≤ 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.2 hS.le)]
    exact inv_mul_le_one_of_le₀ (hv j) hS.le
  have key := a.abs_sum_sum_mul_inner_le_innerProductSup hu' hv'
  have hsum : ∑ i, ∑ j, a i j * ⟪R⁻¹ • u i, S⁻¹ • v j⟫_ℝ =
      (R * S)⁻¹ * ∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ := by
    simp only [real_inner_smul_left, real_inner_smul_right, Finset.mul_sum, mul_inv]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hR hS))] at key
  rw [mul_assoc, mul_comm]
  exact (inv_mul_le_iff₀ (mul_pos hR hS)).1 key

/-- The scalar sum {lean}`|∑ i, ∑ j, a i j * s i * t j|` with $`|s i|, |t j| \le 1` is at most
$`\Gamma(a)`: this is the case $`E = \mathbb{R}`, the trivial direction of Grothendieck's
inequality. -/
theorem abs_sum_sum_mul_mul_le_innerProductSup (a : Matrix ι κ ℝ) {s : ι → ℝ} {t : κ → ℝ}
    (hs : ∀ i, |s i| ≤ 1) (ht : ∀ j, |t j| ≤ 1) :
    |∑ i, ∑ j, a i j * s i * t j| ≤ a.innerProductSup := by
  simpa [mul_assoc, mul_comm (t _)] using
    a.abs_sum_sum_mul_inner_le_innerProductSup (E := ℝ) (u := s) (v := t) hs ht

private theorem innerProductSup_smul_le (c : ℝ) (a : Matrix ι κ ℝ) :
    (c • a).innerProductSup ≤ |c| * a.innerProductSup := by
  refine innerProductSup_le_iff.2 fun u v hu hv ↦ ?_
  have : ∑ i, ∑ j, (c • a) i j * ⟪u i, v j⟫_ℝ = c * ∑ i, ∑ j, a i j * ⟪u i, v j⟫_ℝ := by
    simp [Finset.mul_sum, mul_assoc]
  rw [this, abs_mul]
  exact mul_le_mul_of_nonneg_left (a.abs_sum_sum_mul_inner_le_innerProductSup hu hv)
    (abs_nonneg c)

/-- $`\Gamma` is absolutely homogeneous. -/
theorem innerProductSup_smul (c : ℝ) (a : Matrix ι κ ℝ) :
    (c • a).innerProductSup = |c| * a.innerProductSup := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  refine le_antisymm (innerProductSup_smul_le c a) ?_
  have h := innerProductSup_smul_le c⁻¹ (c • a)
  rw [inv_smul_smul₀ hc, abs_inv] at h
  exact (le_inv_mul_iff₀ (abs_pos.2 hc)).1 h

end Matrix
