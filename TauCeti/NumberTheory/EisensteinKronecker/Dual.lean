/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.BilinFormDual
public import TauCeti.NumberTheory.EisensteinKronecker.Series

import TauCeti.LinearAlgebra.BilinearForm.Dual.Lattice
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.FundamentalDomain
import scripts.DocRoles

set_option doc.verso true

/-!
# The alternating dual lattice and the metric covolume

Let $`H(z, w) = \sum_i h_i z_i \overline{w_i}` be the diagonal Hermitian form on
$`\mathbb{C}^{\iota}` with real coefficients $`h`. Its imaginary part
$`\langle z, w\rangle = \operatorname{Im} H(z, w)` is a real alternating form, nondegenerate exactly
when every $`h_i` is nonzero. For a full lattice $`\Lambda \subseteq \mathbb{C}^{\iota}` this file
develops the two pieces of data in which the functional equation of the Eisenstein–Kronecker series
$`K^{\nu}(z, w, s; \Lambda)` is stated:

* the _alternating dual_
  $`\Lambda^* = \{ l \mid \langle l, m\rangle \in \mathbb{Z} \text{ for every } m \in \Lambda \}`,
  the lattice by whose vectors translating $`w` leaves $`K^{\nu}` unchanged
  ({name}`TauCeti.EisensteinKronecker.kroneckerSeries_add_right`), and which replaces $`\Lambda` on
  the other side of the functional equation;
* the _metric covolume_
  $`\operatorname{vol}_H \Lambda = \left(\prod_i h_i\right) \operatorname{covol}(\Lambda)`, where
  $`\operatorname{covol}` is the covolume for Lebesgue measure on $`\mathbb{C}^{\iota}`. For
  positive $`h` it is the covolume for the volume of the Euclidean metric $`\operatorname{Re} H`,
  since $`z \mapsto (\sqrt{h}_i z_i)` has real determinant $`\prod_i h_i`; it is the denominator of
  the residue of $`K^0` at $`s = d`.

For nonzero coefficients $`\Lambda^*` is again a full lattice, $`\Lambda\cdot\cdot = \Lambda`, and
$`\operatorname{vol}_H \Lambda^* = (\operatorname{vol}_H \Lambda)^{-1}`. The last identity holds for
all coefficients, both sides being zero when some $`h_i` vanishes; it is what makes the functional
equation an involution.

## Main definitions

* {forward}`TauCeti.EisensteinKronecker.alternatingForm` applied to $`h`: the real bilinear form
  $`\operatorname{Im} H`.
* {forward}`TauCeti.EisensteinKronecker.alternatingDual` applied to $`h` and $`\Lambda`: the dual
  lattice $`\Lambda^*` of $`\Lambda` for $`\operatorname{Im} H`.
* {forward}`TauCeti.EisensteinKronecker.metricCovolume` applied to $`h` and $`\Lambda`: the
  metric covolume $`\operatorname{vol}_H \Lambda`.

## Main results

* {forward}`TauCeti.EisensteinKronecker.mem_alternatingDual`: $`l \in \Lambda^*` if and only if
  $`\operatorname{Im} H(l, m)` is an integer for every $`m \in \Lambda`.
* {forward}`TauCeti.EisensteinKronecker.discreteTopology_alternatingDual`,
  {forward}`TauCeti.EisensteinKronecker.isZLattice_alternatingDual`: for nonzero coefficients
  $`\Lambda^*` is a full lattice.
* {forward}`TauCeti.EisensteinKronecker.alternatingDual_alternatingDual`:
  $`\Lambda\cdot\cdot = \Lambda`.
* {forward}`TauCeti.EisensteinKronecker.metricCovolume_alternatingDual`:
  $`\operatorname{vol}_H \Lambda^* = (\operatorname{vol}_H \Lambda)^{-1}`.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, Definition 3.11 and Proposition 3.13.
-/

public section

noncomputable section

open Complex ComplexConjugate MeasureTheory

namespace TauCeti.EisensteinKronecker

variable {ι : Type*} [Fintype ι]

/-! ### The metric covolume -/

/-- The metric covolume
$`\operatorname{vol}_H \Lambda = \left(\prod_i h_i\right) \operatorname{covol}(\Lambda)` of a
lattice $`\Lambda \subseteq \mathbb{C}^{\iota}` for the diagonal Hermitian form with coefficients
{lean}`h`, where $`\operatorname{covol}` is the covolume for Lebesgue measure on
$`\mathbb{C}^{\iota}`. For positive {lean}`h` it is the covolume for the volume of the metric
$`\operatorname{Re} H`. -/
def metricCovolume (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) : ℝ :=
  (∏ i, h i) * ZLattice.covolume Λ

theorem metricCovolume_def (h : ι → ℝ) (Λ : Submodule ℤ (ι → ℂ)) :
    metricCovolume h Λ = (∏ i, h i) * ZLattice.covolume Λ :=
  (rfl)

/-- The metric covolume of a full lattice is positive for positive coefficients. -/
theorem metricCovolume_pos {h : ι → ℝ} (hh : ∀ i, 0 < h i) (Λ : Submodule ℤ (ι → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] : 0 < metricCovolume h Λ :=
  mul_pos (Finset.prod_pos fun i _ ↦ hh i) (ZLattice.covolume_pos Λ volume)

variable [DecidableEq ι]

/-! ### The alternating form -/

/-- The alternating pairing $`\langle z, w\rangle = \operatorname{Im} H(z, w)` of the diagonal
Hermitian form with coefficients {lean}`h`, as a real bilinear form on $`\mathbb{C}^{\iota}`. -/
def alternatingForm (h : ι → ℝ) : LinearMap.BilinForm ℝ (ι → ℂ) :=
  LinearMap.mk₂ ℝ (fun z w ↦ (hermitianPairing h z w).im)
    (fun z₁ z₂ w ↦ by simp only [map_add, LinearMap.add_apply, add_im])
    (fun c z w ↦ by
      simp only [← Complex.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, im_ofReal_mul])
    (fun z w₁ w₂ ↦ by simp only [map_add, add_im])
    (fun c z w ↦ by
      simp only [← Complex.coe_smul, LinearMap.map_smulₛₗ, conj_ofReal, smul_eq_mul,
        im_ofReal_mul])

variable (h : ι → ℝ)

@[simp]
theorem alternatingForm_apply (z w : ι → ℂ) :
    alternatingForm h z w = (hermitianPairing h z w).im :=
  (rfl)

/-- $`\operatorname{Im} H` is alternating. -/
theorem isAlt_alternatingForm : (alternatingForm h).IsAlt := fun z ↦ by
  rw [alternatingForm_apply, im_hermitianPairing_self]

/-- Swapping the arguments of $`\operatorname{Im} H` changes its sign. -/
theorem flip_alternatingForm : (alternatingForm h).flip = -alternatingForm h := by
  refine LinearMap.ext fun z ↦ LinearMap.ext fun w ↦ ?_
  rw [LinearMap.BilinForm.flip_apply, LinearMap.neg_apply, LinearMap.neg_apply,
    alternatingForm_apply, alternatingForm_apply, im_hermitianPairing_swap]

variable {h}

/-- For nonzero coefficients $`\operatorname{Im} H` is nondegenerate. -/
theorem nondegenerate_alternatingForm (hh : ∀ i, h i ≠ 0) :
    (alternatingForm h).Nondegenerate := by
  -- Pairing `z` with `i zⱼ / hⱼ` in the `j`-th coordinate gives `-‖zⱼ‖²`.
  refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun z hz ↦ funext fun i ↦ ?_
  have hsingle : hermitianPairing h z (Pi.single i (I * z i / h i)) = -I * ‖z i‖ ^ 2 := by
    rw [hermitianPairing_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, map_div₀, map_mul, conj_I, conj_ofReal]
    have hi : (h i : ℂ) ≠ 0 := ofReal_ne_zero.2 (hh i)
    rw [← Complex.mul_conj']
    field_simp
  have := hz (Pi.single i (I * z i / h i))
  rw [alternatingForm_apply, hsingle] at this
  simpa [← ofReal_pow] using this

/-- The Gram matrix of $`\operatorname{Im} H` in the real basis $`(e_i, i e_i)` of
$`\mathbb{C}^{\iota}` is block diagonal, with blocks
$`h_i \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}`. -/
theorem toMatrix_pi_basisOneI_alternatingForm :
    LinearMap.BilinForm.toMatrix (Pi.basis fun _ : ι ↦ basisOneI) (alternatingForm h) =
      Matrix.blockDiagonal' fun i ↦ !![0, -h i; h i, 0] := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [LinearMap.BilinForm.toMatrix_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.blockDiagonal'_apply_eq]
    fin_cases a <;> fin_cases b <;> simp [Pi.basis_apply, hermitianPairing_apply, Pi.single_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij]
    simp [Pi.basis_apply, hermitianPairing_apply, Pi.single_apply, hij]

/-! ### The alternating dual lattice -/

variable (h) in
/-- The alternating dual
$`\Lambda^* = \{ l \mid \operatorname{Im} H(l, m) \in \mathbb{Z} \text{ for every } m \in \Lambda \}`
of $`\Lambda \subseteq \mathbb{C}^{\iota}`. It is Mathlib's
{name}`LinearMap.BilinForm.dualSubmodule` of $`\operatorname{Im} H`. -/
def alternatingDual (Λ : Submodule ℤ (ι → ℂ)) : Submodule ℤ (ι → ℂ) :=
  (alternatingForm h).dualSubmodule Λ

variable (h) in
theorem alternatingDual_def (Λ : Submodule ℤ (ι → ℂ)) :
    alternatingDual h Λ = (alternatingForm h).dualSubmodule Λ :=
  (rfl)

/-- A vector lies in the alternating dual of {lean}`Λ` exactly when its pairing
$`\operatorname{Im} H` with every vector of {lean}`Λ` is an integer. -/
@[simp]
theorem mem_alternatingDual {Λ : Submodule ℤ (ι → ℂ)} {l : ι → ℂ} :
    l ∈ alternatingDual h Λ ↔ ∀ m ∈ Λ, ∃ n : ℤ, (hermitianPairing h l m).im = n := by
  simp only [alternatingDual_def, LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_one,
    alternatingForm_apply, algebraMap_int_eq, eq_intCast, eq_comm]

variable (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- For nonzero coefficients the alternating dual of a full lattice is discrete. -/
theorem discreteTopology_alternatingDual (hh : ∀ i, h i ≠ 0) :
    DiscreteTopology (alternatingDual h Λ) := by
  rw [alternatingDual_def]
  exact (alternatingForm h).discreteTopology_dualSubmodule (nondegenerate_alternatingForm hh) Λ

/-- For nonzero coefficients the alternating dual of a full lattice is a full lattice; it is
discrete by {name}`TauCeti.EisensteinKronecker.discreteTopology_alternatingDual`. -/
theorem isZLattice_alternatingDual (hh : ∀ i, h i ≠ 0)
    [hd : DiscreteTopology (alternatingDual h Λ)] : IsZLattice ℝ (alternatingDual h Λ) := by
  revert hd
  rw [alternatingDual_def]
  intro _
  exact (alternatingForm h).isZLattice_dualSubmodule (nondegenerate_alternatingForm hh) Λ

/-- *Double duality.* For nonzero coefficients a full lattice is the alternating dual of its
alternating dual. -/
theorem alternatingDual_alternatingDual (hh : ∀ i, h i ≠ 0) :
    alternatingDual h (alternatingDual h Λ) = Λ := by
  rw [alternatingDual_def, alternatingDual_def]
  have := (alternatingForm h).dualSubmodule_flip_dualSubmodule_of_isZLattice
    (nondegenerate_alternatingForm hh) Λ
  rwa [flip_alternatingForm, LinearMap.BilinForm.dualSubmodule_neg] at this

/-- *The metric covolume of the alternating dual* is the inverse of the metric covolume:
$`\operatorname{vol}_H \Lambda^* = (\operatorname{vol}_H \Lambda)^{-1}`. When some $`h_i` vanishes
both sides are $`0`. -/
theorem metricCovolume_alternatingDual :
    metricCovolume h (alternatingDual h Λ) = (metricCovolume h Λ)⁻¹ := by
  -- For nonzero coefficients the Gram determinant of `Im H` in the real basis `(eᵢ, i eᵢ)` is
  -- `∏ᵢ hᵢ²`, so `covol(Λ*) covol(Λ) = (∏ᵢ hᵢ)⁻²`.
  by_cases hh : ∀ i, h i ≠ 0
  · have hmul := (alternatingForm h).covolume_dualSubmodule_mul_covolume
      (nondegenerate_alternatingForm hh) Λ volume (Pi.basis fun _ : ι ↦ basisOneI)
    rw [measureReal_def, volume_fundamentalDomain_pi_basisOneI,
      toMatrix_pi_basisOneI_alternatingForm, Matrix.det_blockDiagonal'] at hmul
    have hdet (i : ι) : !![0, -h i; h i, 0].det = h i ^ 2 := by
      rw [Matrix.det_fin_two_of]
      ring
    simp only [hdet, ENNReal.toReal_one, one_pow, Finset.prod_pow, abs_pow, sq_abs] at hmul
    refine eq_inv_of_mul_eq_one_left ?_
    rw [metricCovolume_def, metricCovolume_def, alternatingDual_def]
    calc (∏ i, h i) * ZLattice.covolume ((alternatingForm h).dualSubmodule Λ) *
          ((∏ i, h i) * ZLattice.covolume Λ)
        = (∏ i, h i) ^ 2 *
            (ZLattice.covolume ((alternatingForm h).dualSubmodule Λ) * ZLattice.covolume Λ) := by
          ring
      _ = 1 := by
        rw [hmul]
        exact mul_one_div_cancel (pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ hh i))
  · obtain ⟨i, hi⟩ := not_forall_not.1 hh
    simp [metricCovolume_def, Finset.prod_eq_zero (Finset.mem_univ i) hi]

end TauCeti.EisensteinKronecker
