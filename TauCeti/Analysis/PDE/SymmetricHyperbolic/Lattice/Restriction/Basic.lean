/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Lattice.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import TauCeti.Data.Matrix.DotProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Grid points and restriction of functions to the lattice

The grid point of mesh $`h` at the lattice index $`j \colon \operatorname{Fin}(n) \to \mathbb{Z}` is
$`x_j = h j` ({forward_lean (ns := TauCeti.SymmetricHyperbolic.LatticeGrid)}`gridPoint h j`, a point
of {forward_lean}`EuclideanSpace ℝ (Fin n)`). The restriction of a function
$`f \colon \operatorname{EuclideanSpace}(\mathbb{R}, \operatorname{Fin}(n)) \to (\operatorname{Fin}(N) \to \mathbb{R})`
to the grid is $`j \mapsto f (x_j)`. If $`f` vanishes outside the box $`\|x\|_{\infty} \le R`, its
restriction is finitely supported for $`h > 0`
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.finite_support_comp_gridPoint)}`finite_support_comp_gridPoint`),
and for $`R \ge 0` its discrete squared norm is at most $`(2R + h)^n \sup_x |f(x)|^2`
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNormSq_ofSupportFinite_comp_gridPoint_le)}`gridNormSq_ofSupportFinite_comp_gridPoint_le`):
the restriction is supported in the lattice box $`|j_i| \le \lfloor R/h\rfloor`, and
$`h (2\lfloor R/h\rfloor + 1) \le 2R + h`, so the box bound
{name (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNormSq_le_of_abs_le)}`gridNormSq_le_of_abs_le`
applies. For $`0 < h \le 1` and $`R \ge 0` this gives the bound $`(2R + 2)^n \sup_x |f(x)|^2`,
uniform in the mesh
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two)}`gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two`),
and the discrete norm is at most $`\sqrt{(2R + 2)^n \sup_x |f(x)|^2}`
({forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt)}`gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt`).
The support bound $`|j_i| \le \lfloor R/h\rfloor` itself is
{forward (full := TauCeti.SymmetricHyperbolic.LatticeGrid.abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint)}`abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint`,
in the form taken by the support lemmas of the difference quotients.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid

variable {n N : ℕ}

/-- The grid point $`x_j = h j` of mesh {lean}`h` at the lattice index {lean}`j`. -/
noncomputable def gridPoint (h : ℝ) (j : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ h * j i

/-- The coordinates of a grid point. -/
@[simp] theorem gridPoint_apply (h : ℝ) (j : Fin n → ℤ) (i : Fin n) :
    gridPoint h j i = h * j i := by
  rw [gridPoint, PiLp.toLp_apply]

/-- The grid point of the origin of the lattice is the origin. -/
@[simp] theorem gridPoint_zero (h : ℝ) : gridPoint h (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

/-- Grid points are additive in the lattice index. -/
@[simp] theorem gridPoint_add (h : ℝ) (j d : Fin n → ℤ) :
    gridPoint h (j + d) = gridPoint h j + gridPoint h d := by
  ext i
  simp [mul_add]

/-- The grid point of $`-j` is the negative of the grid point of {lean}`j`. -/
@[simp] theorem gridPoint_neg (h : ℝ) (j : Fin n → ℤ) :
    gridPoint h (-j) = -gridPoint h j := by
  ext i
  simp

/-- The grid point of $`j - d` is the difference of the grid points of {lean}`j` and {lean}`d`. -/
@[simp] theorem gridPoint_sub (h : ℝ) (j d : Fin n → ℤ) :
    gridPoint h (j - d) = gridPoint h j - gridPoint h d := by
  ext i
  simp [mul_sub]

/-- The grid point of the unit lattice vector in direction {lean}`i` is $`h e_i`. -/
@[simp] theorem gridPoint_single (h : ℝ) (i : Fin n) :
    gridPoint h (Pi.single i 1) = EuclideanSpace.single i h := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- The grid point of a unit lattice vector has norm $`|h|`. -/
theorem norm_gridPoint_single (h : ℝ) (i : Fin n) :
    ‖gridPoint h (Pi.single i 1)‖ = |h| := by
  rw [gridPoint_single, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]

/-- Grid points two steps apart in a coordinate direction are at distance $`2h`. -/
theorem norm_gridPoint_add_single_sub_gridPoint_sub_single {h : ℝ} (hh : 0 ≤ h)
    (j : Fin n → ℤ) (i : Fin n) :
    ‖gridPoint h (j + Pi.single i 1) - gridPoint h (j - Pi.single i 1)‖ = 2 * h := by
  rw [gridPoint_add, gridPoint_sub, gridPoint_single, add_sub_sub_cancel, ← two_smul ℝ]
  simp [norm_smul, abs_of_nonneg hh]

/-- A lattice index whose grid point has {lean}`i`-th coordinate at most {lean}`R` in absolute value
satisfies $`|j_i| \le \lfloor R/h\rfloor`. -/
private theorem abs_le_floor_of_abs_gridPoint_apply_le {h R : ℝ} (hh : 0 < h)
    {j : Fin n → ℤ} {i : Fin n} (hj : |gridPoint h j i| ≤ R) : |j i| ≤ ⌊R / h⌋ := by
  rw [gridPoint_apply, abs_mul, abs_of_pos hh, ← le_div_iff₀' hh] at hj
  exact Int.le_floor.2 (by exact_mod_cast hj)

/-- The restriction to the grid of a function vanishing outside the box $`\|x\|_{\infty} \le R` is
supported in the lattice box $`|j_i| \le \lfloor R/h\rfloor`. -/
private theorem support_comp_gridPoint_subset {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    Function.support (f ∘ gridPoint h) ⊆ latticeBox n ⌊R / h⌋ :=
  fun _ hj ↦ mem_latticeBox.2 fun i ↦ abs_le_floor_of_abs_gridPoint_apply_le hh (hf _ hj i)

/-- The restriction to the grid of mesh $`h > 0` of a function vanishing outside a box
$`\|x\|_{\infty} \le R` is finitely supported. -/
theorem finite_support_comp_gridPoint {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    (Function.support (f ∘ gridPoint h)).Finite :=
  (latticeBox n ⌊R / h⌋).finite_toSet.subset (support_comp_gridPoint_subset hh hf)

/-- The restriction to the grid of mesh $`h > 0` of a function vanishing outside the box
$`\|x\|_{\infty} \le R` vanishes outside the lattice box $`|j_i| \le \lfloor R/h\rfloor`. -/
theorem abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint {h R : ℝ} (hh : 0 < h)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) :
    ∀ j ∈ (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)).support, ∀ i,
      |j i| ≤ ⌊R / h⌋ := by
  intro j hj i
  rw [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] at hj
  exact abs_le_floor_of_abs_gridPoint_apply_le hh (hf _ hj i)

/-- *Restriction bound.* For $`h > 0` and $`R \ge 0`, if {lean}`f` vanishes outside the box
$`\|x\|_{\infty} \le R` and $`|f(x)|^2 \le M` everywhere, the restriction of {lean}`f` to the grid
has discrete squared norm at most $`(2R + h)^n M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le {h R M : ℝ} (hh : 0 < h) (hR : 0 ≤ R)
    {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R)
    (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + h) ^ n * M := by
  have hJ : 0 ≤ ⌊R / h⌋ := by positivity
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  refine (gridNormSq_le_of_abs_le (M := M) hh.le hJ
    (abs_le_floor_of_mem_support_ofSupportFinite_comp_gridPoint hh hf) fun j ↦ ?_).trans ?_
  · rw [Finsupp.ofSupportFinite_coe]
    exact hM _
  · have := Int.sub_floor_div_mul_nonneg R hh
    gcongr
    linarith

/-- *Restriction bound* for $`0 < h \le 1` and $`R \ge 0`: if {lean}`f` vanishes outside the box
$`\|x\|_{\infty} \le R` and $`|f(x)|^2 \le M` everywhere, the restriction of {lean}`f` to the grid
has discrete squared norm at most $`(2R + 2)^n M`. -/
theorem gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNormSq h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      (2 * R + 2) ^ n * M := by
  have hM0 : 0 ≤ M := (dotProduct_self_nonneg _).trans (hM 0)
  refine (gridNormSq_ofSupportFinite_comp_gridPoint_le hh hR hf hM).trans ?_
  gcongr
  linarith

/-- *Restriction bound* for the discrete norm, for $`0 < h \le 1` and $`R \ge 0`: if {lean}`f`
vanishes outside the box $`\|x\|_{\infty} \le R` and $`|f(x)|^2 \le M` everywhere, the restriction
of {lean}`f` to the grid has discrete norm at most $`\sqrt{(2R + 2)^n M}`. -/
theorem gridNorm_ofSupportFinite_comp_gridPoint_le_sqrt {h R M : ℝ} (hh : 0 < h)
    (hh1 : h ≤ 1) (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    (hf : ∀ x, f x ≠ 0 → ∀ i, |x i| ≤ R) (hM : ∀ x, f x ⬝ᵥ f x ≤ M) :
    gridNorm h (Finsupp.ofSupportFinite _ (finite_support_comp_gridPoint hh hf)) ≤
      √((2 * R + 2) ^ n * M) := by
  rw [gridNorm_def]
  exact Real.sqrt_le_sqrt
    (gridNormSq_ofSupportFinite_comp_gridPoint_le_two_mul_add_two hh hh1 hR hf hM)

end TauCeti.SymmetricHyperbolic.LatticeGrid
