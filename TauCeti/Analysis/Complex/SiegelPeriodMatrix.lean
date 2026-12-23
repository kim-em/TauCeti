/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.Complex.SiegelUpperHalfSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.SymplecticGroup
import scripts.DocRoles

set_option doc.verso true

/-!
# Period matrices and the symplectic action on the fibres of the Siegel family

For $`\Omega` in the Siegel upper half space $`H_g`, the fibre of the Siegel family over $`\Omega`
is the torus $`\mathbb{C}^g / (\mathbb{Z}^g + \Omega \mathbb{Z}^g)`, whose lattice is the image of
the *period map* $`\Pi_{\Omega} : \mathbb{Z}^g \times \mathbb{Z}^g \to \mathbb{C}^g`,
$`(a, b) \mapsto \Omega a + b`. In matrix form $`\Pi_{\Omega}` is the $`g \times 2g` matrix
$`[\Omega 1]` ({forward}`TauCeti.siegelPeriodMatrix`). Its real-linear extension
$`\mathbb{R}^{2g} \to \mathbb{C}^g` ({forward}`TauCeti.siegelRealPeriodMap`) is bijective when
$`\operatorname{Im} \Omega` is invertible ({forward}`TauCeti.bijective_siegelRealPeriodMap`), in
particular for $`\Omega \in H_g`.

An integral symplectic matrix $`M = [[A, B], [C, D]]` acts on $`H_g` by
$`\Omega \mapsto M \cdot \Omega` ({name}`TauCeti.siegelAction` of its real image), on the fibres by
the linear maps $`R_M(\Omega) = (C \Omega + D)^{-T}` ({forward}`TauCeti.siegelFiberMap`), and on the
lattice $`\mathbb{Z}^{2g}` by $`\rho(M) = M^{-T}` ({forward}`TauCeti.siegelLatticeMap`). This file
proves that these three actions are compatible: the *period-equivariance law*
$`R_M(\Omega) \Pi_{\Omega}(v) = \Pi_{M \cdot \Omega}(M^{-T} v)`
({forward}`TauCeti.siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec`), and the *cocycle law*
$`R_{M N}(\Omega) = R_M(N \cdot \Omega) R_N(\Omega)` ({forward}`TauCeti.siegelFiberMap_mul`), with
$`\rho` multiplicative ({forward}`TauCeti.siegelLatticeMap_mul`). The proof of equivariance is the
identity $`[\Omega 1] M^T = [(A \Omega + B)^T (C \Omega + D)^T]` for symmetric $`\Omega`, combined
with the symmetry of $`M \cdot \Omega`.

## Main definitions

* {forward_lean}`TauCeti.siegelPeriodMatrix Ω`: the period matrix $`[\Omega 1]`.
* {forward_lean}`TauCeti.siegelFiberMap M Ω`: the fibre map $`R_M(\Omega) = (C \Omega + D)^{-T}`.
* {forward_lean}`TauCeti.siegelLatticeMap M`: the lattice action $`\rho(M) = M^{-T}`.
* {forward_lean}`TauCeti.siegelRealPeriodMap Ω`: the real-linear period map
  $`\mathbb{R}^{2g} \to \mathbb{C}^g`, $`v \mapsto \Pi_{\Omega} v`.

## Main results

* {forward}`TauCeti.siegelPeriodMatrix_mulVec_sumElim`: $`\Pi_{\Omega}(a, b) = \Omega a + b`.
* {forward}`TauCeti.bijective_siegelRealPeriodMap`: the real period map is bijective when
  $`\operatorname{Im} \Omega` is invertible.
* {forward}`TauCeti.siegelPeriodMatrix_mul_transpose`:
  $`[\Omega 1] M^T = [(A \Omega + B)^T (C \Omega + D)^T]` for a real block matrix $`M` and symmetric
  $`\Omega`.
* {forward}`TauCeti.siegelFiberMap_mul_siegelPeriodMatrix`:
  $`R_M(\Omega) \Pi_{\Omega} = \Pi_{M \cdot \Omega} M^{-T}` for symplectic $`M` and
  $`\Omega \in H_g`, and its vector form
  {forward}`TauCeti.siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec`.
* {forward}`TauCeti.siegelFiberMap_mul_of_isUnit`: the cocycle law
  $`R_{M N}(\Omega) = R_M(N \cdot \Omega) R_N(\Omega)` when $`C_N \Omega + D_N` is invertible, and
  {forward}`TauCeti.siegelFiberMap_mul` for symplectic $`N` and $`\Omega \in H_g`.
* {forward}`TauCeti.siegelFiberMap_mul_transpose_siegelFactor_of_isUnit` and
  {forward}`TauCeti.transpose_siegelFactor_mul_siegelFiberMap_of_isUnit`: $`R_M(\Omega)` is the
  two-sided inverse of $`(C \Omega + D)^T` when $`C \Omega + D` is invertible.
* {forward}`TauCeti.siegelLatticeMap_mul`: $`\rho(M N) = \rho(M) \rho(N)`.
* {forward}`TauCeti.siegelLatticeMap_mem_symplecticGroup`: $`\rho(M)` is symplectic for symplectic
  $`M`.

## References

* Faltings–Chai, I.6, pp. 29–30, for the Siegel space and the action of
  $`\operatorname{Sp}_{2g}(\mathbb{Z})`.
-/

public section

open Matrix

namespace TauCeti

variable {g : ℕ}

/-- The *period matrix* $`\Pi_{\Omega} = [\Omega 1]` of a complex $`g \times g` matrix {lean}`Ω`:
the $`g \times 2g` matrix of the period map $`(a, b) \mapsto \Omega a + b`, whose image is the
lattice $`\mathbb{Z}^g + \Omega \mathbb{Z}^g`. -/
def siegelPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ :=
  fromCols Ω 1

theorem siegelPeriodMatrix_def (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelPeriodMatrix Ω = fromCols Ω 1 :=
  (rfl)

/-- The period map sends $`(a, b)` to $`\Omega a + b`. -/
@[simp]
theorem siegelPeriodMatrix_mulVec_sumElim (Ω : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ) :
    siegelPeriodMatrix Ω *ᵥ Sum.elim a b = Ω *ᵥ a + b := by
  rw [siegelPeriodMatrix_def, fromCols_mulVec_sumElim, one_mulVec]

/-- The *real period map* $`\mathbb{R}^{2g} \to \mathbb{C}^g`, $`(a, b) \mapsto \Omega a + b`: the
real-linear extension of the period map $`\Pi_{\Omega}` of {name}`TauCeti.siegelPeriodMatrix`. -/
noncomputable def siegelRealPeriodMap (Ω : Matrix (Fin g) (Fin g) ℂ) :
    (Fin g ⊕ Fin g → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  (siegelPeriodMatrix Ω).mulVecLin.restrictScalars ℝ ∘ₗ
    Complex.ofRealCLM.toLinearMap.compLeft (Fin g ⊕ Fin g)

/-- The real period map is the period matrix applied to the complexified vector. -/
theorem siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ) :
    siegelRealPeriodMap Ω v = siegelPeriodMatrix Ω *ᵥ fun i ↦ (v i : ℂ) :=
  (rfl)

/-- The real period map sends $`(a, b)` to $`\Omega a + b`. -/
theorem siegelRealPeriodMap_apply_eq (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ) :
    siegelRealPeriodMap Ω v =
      (Ω *ᵥ fun i ↦ (v (.inl i) : ℂ)) + fun i ↦ (v (.inr i) : ℂ) := by
  rw [siegelRealPeriodMap_apply, ← siegelPeriodMatrix_mulVec_sumElim]
  congr 1
  ext (i | i) <;> rfl

/-- The real part of $`\Pi_{\Omega} (a, b)` is $`(\operatorname{Re} \Omega) a + b`. -/
theorem re_siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ)
    (i : Fin g) :
    (siegelRealPeriodMap Ω v i).re =
      ((Ω.map Complex.re) *ᵥ (v ∘ Sum.inl)) i + v (.inr i) := by
  simp [siegelRealPeriodMap_apply_eq, mulVec, dotProduct, Complex.re_sum]

/-- The imaginary part of $`\Pi_{\Omega} (a, b)` is $`(\operatorname{Im} \Omega) a`. -/
theorem im_siegelRealPeriodMap_apply (Ω : Matrix (Fin g) (Fin g) ℂ) (v : Fin g ⊕ Fin g → ℝ)
    (i : Fin g) :
    (siegelRealPeriodMap Ω v i).im = ((Ω.map Complex.im) *ᵥ (v ∘ Sum.inl)) i := by
  simp [siegelRealPeriodMap_apply_eq, mulVec, dotProduct, Complex.im_sum]

/-- *The real period map is injective when $`\operatorname{Im} \Omega` is invertible*: the imaginary
part of $`\Omega a + b` is $`(\operatorname{Im} \Omega) a`, which determines $`a`, and then the real
part determines $`b`. -/
theorem injective_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : (Ω.map Complex.im).det ≠ 0) : Function.Injective (siegelRealPeriodMap Ω) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have ha : v ∘ Sum.inl = 0 := eq_zero_of_mulVec_eq_zero hΩ <| funext fun i ↦ by
    rw [← im_siegelRealPeriodMap_apply, hv, Pi.zero_apply, Complex.zero_im, Pi.zero_apply]
  ext (i | i)
  · exact congrFun ha i
  · have h := (re_siegelRealPeriodMap_apply Ω v i).symm.trans (congrArg (fun z ↦ (z i).re) hv)
    simpa [ha] using h

/-- *The real period map is bijective when $`\operatorname{Im} \Omega` is invertible*: it is an
injective real-linear map between spaces of the same real dimension $`2g`. -/
theorem bijective_siegelRealPeriodMap {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hΩ : (Ω.map Complex.im).det ≠ 0) : Function.Bijective (siegelRealPeriodMap Ω) := by
  refine ⟨injective_siegelRealPeriodMap hΩ, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (injective_siegelRealPeriodMap hΩ)
  simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
  ring

/-- The *fibre map* $`R_M(\Omega) = (C \Omega + D)^{-T}` of an integral block matrix
$`M = [[A, B], [C, D]]` at {lean}`Ω`, where $`(\cdot)^{-1}` is {name}`Matrix.inv`. It is defined
for every integral {lean}`M`, but it is the invertible linear map from the fibre over {lean}`Ω` to
the fibre over $`M \cdot \Omega` only for symplectic {lean}`M` and $`\Omega \in H_g` (see
{forward}`TauCeti.isUnit_det_siegelFiberMap` and the period-equivariance theorems below); otherwise
$`C \Omega + D` may be singular, and then this matrix is $`0`. -/
noncomputable def siegelFiberMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)⁻¹ᵀ

theorem siegelFiberMap_def (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFiberMap M Ω = (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)⁻¹ᵀ :=
  (rfl)

/-- The *lattice action* $`\rho(M) = M^{-T}` on $`\mathbb{Z}^{2g}`, where $`(\cdot)^{-1}` is
{name}`Matrix.inv` over $`\mathbb{Z}`. It is the inverse transpose of {lean}`M`, and so an
automorphism of $`\mathbb{Z}^{2g}`, only for unimodular (for instance symplectic) {lean}`M`;
otherwise $`M^{-1} = 0` and so $`\rho(M) = 0`. -/
noncomputable def siegelLatticeMap (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  M⁻¹ᵀ

theorem siegelLatticeMap_def (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    siegelLatticeMap M = M⁻¹ᵀ :=
  (rfl)

@[simp]
theorem siegelFiberMap_one (Ω : Matrix (Fin g) (Fin g) ℂ) : siegelFiberMap 1 Ω = 1 := by
  rw [siegelFiberMap_def, Matrix.map_one _ Int.cast_zero Int.cast_one, siegelFactor_one, inv_one,
    transpose_one]

@[simp]
theorem siegelLatticeMap_one :
    siegelLatticeMap (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) = 1 := by
  rw [siegelLatticeMap_def, inv_one, transpose_one]

/-- The fibre map of a translation $`[[1, B], [0, 1]]` is the identity. -/
@[simp]
theorem siegelFiberMap_translation (B : Matrix (Fin g) (Fin g) ℤ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    siegelFiberMap (fromBlocks 1 B 0 1) Ω = 1 := by
  simp [siegelFiberMap_def, fromBlocks_map]

/-- The lattice action of a translation $`[[1, B], [0, 1]]` is $`[[1, 0], [-B^T, 1]]`. -/
@[simp]
theorem siegelLatticeMap_translation (B : Matrix (Fin g) (Fin g) ℤ) :
    siegelLatticeMap (fromBlocks 1 B 0 1) = fromBlocks 1 0 (-Bᵀ) 1 := by
  simp [siegelLatticeMap_def, inv_fromBlocks_zero₂₁_of_isUnit_iff 1 B 1 Iff.rfl,
    fromBlocks_transpose]

/-- $`\rho` is multiplicative: $`(M N)^{-T} = M^{-T} N^{-T}`. -/
theorem siegelLatticeMap_mul (M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    siegelLatticeMap (M * N) = siegelLatticeMap M * siegelLatticeMap N := by
  rw [siegelLatticeMap_def, siegelLatticeMap_def, siegelLatticeMap_def, Matrix.mul_inv_rev,
    transpose_mul]

/-- For unimodular {lean}`M`, $`\rho(M) = M^{-T}` is a right inverse of $`M^T`. -/
theorem transpose_mul_siegelLatticeMap {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : IsUnit M.det) : Mᵀ * siegelLatticeMap M = 1 := by
  rw [siegelLatticeMap_def, ← transpose_mul, nonsing_inv_mul _ hM, transpose_one]

/-- For unimodular {lean}`M`, $`\rho(M) = M^{-T}` is a left inverse of $`M^T`. -/
theorem siegelLatticeMap_mul_transpose {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : IsUnit M.det) : siegelLatticeMap M * Mᵀ = 1 := by
  rw [siegelLatticeMap_def, ← transpose_mul, mul_nonsing_inv _ hM, transpose_one]

/-- For unimodular {lean}`M`, the lattice action $`\rho(M)` is unimodular. -/
theorem isUnit_det_siegelLatticeMap {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : IsUnit M.det) : IsUnit (siegelLatticeMap M).det := by
  rw [siegelLatticeMap_def, det_transpose]
  exact isUnit_nonsing_inv_det _ hM

/-- For symplectic {lean}`M`, the lattice action $`\rho(M) = M^{-T}` is symplectic. -/
theorem siegelLatticeMap_mem_symplecticGroup {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) : siegelLatticeMap M ∈ symplecticGroup (Fin g) ℤ := by
  simp [siegelLatticeMap_def, hM]

/-- *The cocycle law* $`R_{M N}(\Omega) = R_M(N \cdot \Omega) R_N(\Omega)`, whenever
$`j(N, \Omega) = C_N \Omega + D_N` is invertible. -/
theorem siegelFiberMap_mul_of_isUnit {M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hN : IsUnit (siegelFactor (N.map ((↑) : ℤ → ℝ)) Ω).det) :
    siegelFiberMap (M * N) Ω =
      siegelFiberMap M (siegelAction (N.map ((↑) : ℤ → ℝ)) Ω) * siegelFiberMap N Ω := by
  rw [siegelFiberMap_def, Matrix.map_mul_intCast, siegelFactor_mul_of_isUnit hN, Matrix.mul_inv_rev,
    transpose_mul, siegelFiberMap_def, siegelFiberMap_def]

/-- *The cocycle law* $`R_{M N}(\Omega) = R_M(N \cdot \Omega) R_N(\Omega)` for symplectic {lean}`N`
and {lean}`Ω` in the Siegel space. -/
theorem siegelFiberMap_mul {M N : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hN : N ∈ symplecticGroup (Fin g) ℤ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFiberMap (M * N) Ω =
      siegelFiberMap M (siegelAction (N.map ((↑) : ℤ → ℝ)) Ω) * siegelFiberMap N Ω :=
  siegelFiberMap_mul_of_isUnit (isUnit_det_siegelFactor_map_intCast hN hΩ)

/-- For symplectic {lean}`M` and {lean}`Ω` in the Siegel space, the fibre map is invertible. -/
theorem isUnit_det_siegelFiberMap {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hM : M ∈ symplecticGroup (Fin g) ℤ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) : IsUnit (siegelFiberMap M Ω).det := by
  rw [siegelFiberMap_def, det_transpose]
  exact isUnit_nonsing_inv_det _
    (isUnit_det_siegelFactor_map_intCast hM hΩ)

/-- When $`j(M, \Omega) = C \Omega + D` is invertible, $`R_M(\Omega) = j(M, \Omega)^{-T}` is a left
inverse of $`j(M, \Omega)^T`. -/
theorem siegelFiberMap_mul_transpose_siegelFactor_of_isUnit
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : IsUnit (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω).det) :
    siegelFiberMap M Ω * (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)ᵀ = 1 := by
  rw [siegelFiberMap_def, ← transpose_mul, mul_nonsing_inv _ hM, transpose_one]

/-- When $`j(M, \Omega) = C \Omega + D` is invertible, $`R_M(\Omega) = j(M, \Omega)^{-T}` is a right
inverse of $`j(M, \Omega)^T`. -/
theorem transpose_siegelFactor_mul_siegelFiberMap_of_isUnit
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : IsUnit (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω).det) :
    (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)ᵀ * siegelFiberMap M Ω = 1 := by
  rw [siegelFiberMap_def, ← transpose_mul, nonsing_inv_mul _ hM, transpose_one]

/-- For symplectic {lean}`M` and {lean}`Ω` in the Siegel space, $`R_M(\Omega) j(M, \Omega)^T = 1`.
-/
theorem siegelFiberMap_mul_transpose_siegelFactor {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hM : M ∈ symplecticGroup (Fin g) ℤ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFiberMap M Ω * (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)ᵀ = 1 :=
  siegelFiberMap_mul_transpose_siegelFactor_of_isUnit (isUnit_det_siegelFactor_map_intCast hM hΩ)

/-- For symplectic {lean}`M` and {lean}`Ω` in the Siegel space, $`j(M, \Omega)^T R_M(\Omega) = 1`.
-/
theorem transpose_siegelFactor_mul_siegelFiberMap {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hM : M ∈ symplecticGroup (Fin g) ℤ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    (siegelFactor (M.map ((↑) : ℤ → ℝ)) Ω)ᵀ * siegelFiberMap M Ω = 1 :=
  transpose_siegelFactor_mul_siegelFiberMap_of_isUnit (isUnit_det_siegelFactor_map_intCast hM hΩ)

/-- For symplectic {lean}`M` and {lean}`Ω` in the Siegel space, the fibre map sends
$`(A \Omega + B)^T` to $`(M \cdot \Omega)^T = M \cdot \Omega`. -/
theorem siegelFiberMap_mul_transpose_siegelNumerator
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFiberMap M Ω * (siegelNumerator (M.map ((↑) : ℤ → ℝ)) Ω)ᵀ =
      siegelAction (M.map ((↑) : ℤ → ℝ)) Ω := by
  rw [← transpose_siegelAction (transpose_map_intCast_mul_J_mul hM) one_ne_zero hΩ,
    siegelAction_def, transpose_mul, siegelFiberMap_def]

/-- *The period matrix times $`M^T`.* For a symmetric {lean}`Ω` and a real block matrix
$`M = [[A, B], [C, D]]`, $`[\Omega 1] M^T = [(A \Omega + B)^T (C \Omega + D)^T]`. -/
theorem siegelPeriodMatrix_mul_transpose (M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ωᵀ = Ω) :
    siegelPeriodMatrix Ω * (M.map ((↑) : ℝ → ℂ))ᵀ =
      fromCols (siegelNumerator M Ω)ᵀ (siegelFactor M Ω)ᵀ := by
  conv_lhs => rw [← fromBlocks_toBlocks (M.map ((↑) : ℝ → ℂ))]
  simp only [siegelPeriodMatrix_def, siegelNumerator_def, siegelFactor_def, fromBlocks_transpose,
    fromCols_mul_fromBlocks, transpose_add, transpose_mul, hΩ, Matrix.one_mul]

/-- *Period equivariance, matrix form with $`M^T`.* For symplectic {lean}`M` and {lean}`Ω` in the
Siegel space, $`R_M(\Omega) \Pi_{\Omega} M^T = \Pi_{M \cdot \Omega}`. -/
theorem siegelFiberMap_mul_siegelPeriodMatrix_mul_transpose
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFiberMap M Ω * siegelPeriodMatrix Ω * (M.map ((↑) : ℤ → ℂ))ᵀ =
      siegelPeriodMatrix (siegelAction (M.map ((↑) : ℤ → ℝ)) Ω) := by
  have hMC : (M.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = M.map ((↑) : ℤ → ℂ) := by
    ext i j
    simp
  -- `R_M(Ω) = j(M, Ω)⁻ᵀ` cancels `j(M, Ω)ᵀ`, and turns `(A Ω + B)ᵀ` into `(M · Ω)ᵀ = M · Ω`.
  rw [Matrix.mul_assoc, ← hMC,
    siegelPeriodMatrix_mul_transpose _ (SiegelUpperHalfSpace.transpose_eq hΩ), mul_fromCols,
    siegelFiberMap_mul_transpose_siegelFactor hM hΩ,
    siegelFiberMap_mul_transpose_siegelNumerator hM hΩ, siegelPeriodMatrix_def]

/-- *Period equivariance*, matrix form: for symplectic {lean}`M` and {lean}`Ω` in the Siegel space,
$`R_M(\Omega) \Pi_{\Omega} = \Pi_{M \cdot \Omega} \rho(M)` with $`\rho(M) = M^{-T}`. -/
theorem siegelFiberMap_mul_siegelPeriodMatrix {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hM : M ∈ symplecticGroup (Fin g) ℤ)
    (hΩ : Ω ∈ SiegelUpperHalfSpace g) :
    siegelFiberMap M Ω * siegelPeriodMatrix Ω =
      siegelPeriodMatrix (siegelAction (M.map ((↑) : ℤ → ℝ)) Ω) *
        (siegelLatticeMap M).map ((↑) : ℤ → ℂ) := by
  rw [← siegelFiberMap_mul_siegelPeriodMatrix_mul_transpose hM hΩ, Matrix.mul_assoc,
    ← transpose_map, ← Matrix.map_mul_intCast,
    transpose_mul_siegelLatticeMap (SymplecticGroup.symplectic_det hM),
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]

/-- *Period equivariance* $`R_M(\Omega) \Pi_{\Omega}(v) = \Pi_{M \cdot \Omega}(M^{-T} v)` for
symplectic {lean}`M`, {lean}`Ω` in the Siegel space and a lattice vector $`v \in \mathbb{Z}^{2g}`.
-/
theorem siegelFiberMap_mulVec_siegelPeriodMatrix_mulVec
    {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} {Ω : Matrix (Fin g) (Fin g) ℂ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) (hΩ : Ω ∈ SiegelUpperHalfSpace g)
    (v : Fin g ⊕ Fin g → ℤ) :
    siegelFiberMap M Ω *ᵥ (siegelPeriodMatrix Ω *ᵥ ((↑) ∘ v)) =
      siegelPeriodMatrix (siegelAction (M.map ((↑) : ℤ → ℝ)) Ω) *ᵥ
        ((↑) ∘ (siegelLatticeMap M *ᵥ v)) := by
  rw [mulVec_mulVec, siegelFiberMap_mul_siegelPeriodMatrix hM hΩ, ← mulVec_mulVec]
  congr 1
  funext i
  simpa using (RingHom.map_mulVec (Int.castRingHom ℂ) (siegelLatticeMap M) v i).symm

end TauCeti
