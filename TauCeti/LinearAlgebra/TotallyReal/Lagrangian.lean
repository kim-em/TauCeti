/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Polar.Deformation
public import TauCeti.LinearAlgebra.TotallyReal.Euclidean
import scripts.DocRoles

set_option doc.verso true

/-!
# Deforming closed frames of totally real subspaces to unitary frames

A continuous path $`M` of invertible complex matrices whose real spans $`M t \mathbb{R}^n`
({name}`Matrix.realImage`) close up, $`M 0 \mathbb{R}^n = M 1 \mathbb{R}^n`, is deformed through
such closed paths to a path of unitary matrices
({forward}`TauCeti.exists_realImage_homotopy_unitaryGroup`). The subspaces $`U \mathbb{R}^n` with
$`U` unitary are Lagrangian for the standard symplectic form
$`\operatorname{Im} \langle \cdot, \cdot \rangle` of $`\mathbb{C}^n`
({name}`TauCeti.im_inner_eq_zero_of_mem_realImage`), so this deforms loops of maximal totally real
subspaces of $`\mathbb{C}^n` with a continuous frame to loops of Lagrangian subspaces.

The homotopy has two stages. The closedness of the path says $`M 1 = M 0 G` for a real invertible
matrix $`G` ({name}`Matrix.exists_eq_mul_map_ofReal`).

* *Orthonormalization.* Replacing $`M` by $`B = M \operatorname{Re}(M^{\mathsf{H}} M)^{-1/2}`
  ({forward}`Matrix.GeneralLinearGroup.realOrthonormalize`) does not change the real spans
  $`M t \mathbb{R}^n`, because the correction is real and invertible, and it makes the columns of
  $`B t` orthonormal for the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle`.
  Two such frames with the same real span differ by a real orthogonal matrix
  ({name}`Matrix.exists_mem_orthogonalGroup_eq_mul_map_ofReal`), so $`B 1 = B 0 O` with $`O`
  orthogonal, hence unitary.
* *Polar contraction.* Contracting the positive factor of the polar decomposition $`B t = P t V t`,
  through $`P t^{1 - s} V t` ({name}`Matrix.GeneralLinearGroup.polarDeformation`), is equivariant
  under right multiplication by the unitary monodromy $`O`
  ({name}`Matrix.GeneralLinearGroup.polarDeformation_mul_toUnits`). So every intermediate path still
  closes up, and at $`s = 1` it reaches the unitary path $`V`.

Without the orthonormalization the monodromy $`G` need not be orthogonal, and the polar
contraction of $`M` need not close up.

## Main declarations

* {forward}`Matrix.GeneralLinearGroup.realOrthonormalize`: the frame
  $`M \operatorname{Re}(M^{\mathsf{H}} M)^{-1/2}`, with the same real span as $`M`, columns
  orthonormal for $`\operatorname{Re} \langle \cdot, \cdot \rangle`, and continuous in $`M`.
* {forward}`Matrix.GeneralLinearGroup.realOrthonormalize_mem_unitaryGroup`: when $`M \mathbb{R}^n`
  is Lagrangian, the real orthonormalization is a unitary frame of it.
* {forward}`Matrix.GeneralLinearGroup.exists_pos_det_realOrthonormalize_eq_mul_det`: the real
  orthonormalization multiplies the determinant by a positive real number.
* {forward}`TauCeti.exists_realImage_homotopy_unitaryGroup`: a closed frame deforms through closed
  frames to a path of unitary matrices.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., AMS
  Colloquium Publications *52*, 2012, Appendix C.3 (loops of totally real subspaces and the
  comparison with Lagrangian loops).
* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford University
  Press, 2017, Section 2.3 (the Lagrangian Grassmannian $`U(n) / O(n)`).
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator unitInterval

namespace Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Orthonormalizing a frame by a real change of basis -/

/-- The real matrix $`\operatorname{Re}(M^{\mathsf{H}} M)^{-1/2}`. Multiplying {lean}`M` by it on
the right makes the columns orthonormal for $`\operatorname{Re} \langle \cdot, \cdot \rangle`. -/
private abbrev gramNormalizer (M : GL n ℂ) : Matrix n n ℝ :=
  ((M : Matrix n n ℂ)ᴴ * M).map Complex.re ^ (-(1 / 2) : ℝ)

private theorem isStrictlyPositive_map_re (M : GL n ℂ) :
    IsStrictlyPositive (((M : Matrix n n ℂ)ᴴ * M).map Complex.re) :=
  isStrictlyPositive_iff_posDef.2 <|
    PosDef.map_re_conjTranspose_mul_self _ (mulVec_injective_of_isUnit M.isUnit)

private theorem posDef_gramNormalizer (M : GL n ℂ) : (gramNormalizer M).PosDef :=
  isStrictlyPositive_iff_posDef.1 <| IsStrictlyPositive.rpow _ _ (isStrictlyPositive_map_re M)

private theorem gramNormalizer_mul_realGram_mul (M : GL n ℂ) :
    (gramNormalizer M)ᵀ * ((M : Matrix n n ℂ)ᴴ * M).map Complex.re * gramNormalizer M = 1 := by
  have hT : (gramNormalizer M)ᵀ = gramNormalizer M := by
    exact (by simpa [conjTranspose_eq_transpose_of_trivial] using (posDef_gramNormalizer M).1 :
      (gramNormalizer M).IsSymm).eq
  have hH := isStrictlyPositive_map_re M
  rw [hT, gramNormalizer]
  nth_rw 2 [← CFC.rpow_one (((M : Matrix n n ℂ)ᴴ * M).map Complex.re) hH.nonneg]
  rw [← CFC.rpow_add hH.isUnit, ← CFC.rpow_add hH.isUnit]
  norm_num [CFC.rpow_zero _ hH.nonneg]

private theorem isUnit_gramNormalizer_map (M : GL n ℂ) :
    IsUnit ((gramNormalizer M).map ((↑) : ℝ → ℂ)) :=
  (posDef_gramNormalizer M).isUnit.map Complex.ofRealHom.mapMatrix

/-- *The real orthonormalization of a frame*: $`M \operatorname{Re}(M^{\mathsf{H}} M)^{-1/2}`. It
spans the same real subspace as {lean}`M`
({forward}`Matrix.GeneralLinearGroup.realImage_realOrthonormalize`), its columns are orthonormal for
the real inner product $`\operatorname{Re} \langle \cdot, \cdot \rangle`
({forward}`Matrix.GeneralLinearGroup.map_re_conjTranspose_mul_self_realOrthonormalize`), and it
depends continuously on {lean}`M`
({forward}`Matrix.GeneralLinearGroup.continuous_realOrthonormalize`). -/
def realOrthonormalize (M : GL n ℂ) : GL n ℂ :=
  M * (isUnit_gramNormalizer_map M).unit

/-- The real orthonormalization of {lean}`M` is $`M \operatorname{Re}(M^{\mathsf{H}} M)^{-1/2}`. -/
theorem coe_realOrthonormalize (M : GL n ℂ) :
    (realOrthonormalize M : Matrix n n ℂ) =
      M * (((M : Matrix n n ℂ)ᴴ * M).map Complex.re ^ (-(1 / 2) : ℝ)).map ((↑) : ℝ → ℂ) := by
  rw [realOrthonormalize, Units.val_mul, IsUnit.unit_spec]

/-- The real orthonormalization of {lean}`M` is {lean}`M` times a positive definite real matrix. In
particular it changes the determinant of {lean}`M` by a positive real factor. -/
theorem exists_posDef_coe_realOrthonormalize (M : GL n ℂ) :
    ∃ P : Matrix n n ℝ, P.PosDef ∧
      (realOrthonormalize M : Matrix n n ℂ) = M * P.map ((↑) : ℝ → ℂ) :=
  ⟨_, posDef_gramNormalizer M, coe_realOrthonormalize M⟩

/-- The real orthonormalization of {lean}`M` spans the same real subspace $`M \mathbb{R}^n` as
{lean}`M`. -/
@[simp]
theorem realImage_realOrthonormalize (M : GL n ℂ) :
    (realOrthonormalize M : Matrix n n ℂ).realImage = (M : Matrix n n ℂ).realImage := by
  rw [coe_realOrthonormalize]
  exact realImage_mul_map_ofReal _ (posDef_gramNormalizer M).isUnit

/-- The real orthonormalization multiplies the determinant by a positive real number, so the
determinants of {lean}`M` and of its real orthonormalization have the same phase. -/
theorem exists_pos_det_realOrthonormalize_eq_mul_det (M : GL n ℂ) :
    ∃ r : ℝ, 0 < r ∧ (realOrthonormalize M : Matrix n n ℂ).det = r * (M : Matrix n n ℂ).det := by
  refine ⟨(gramNormalizer M).det, (posDef_gramNormalizer M).det_pos, ?_⟩
  rw [coe_realOrthonormalize, det_mul, mul_comm]
  congr 1
  exact (RingHom.map_det Complex.ofRealHom (gramNormalizer M)).symm

/-- A frame whose columns are already orthonormal for
$`\operatorname{Re} \langle \cdot, \cdot \rangle` is its own real orthonormalization. -/
theorem coe_realOrthonormalize_of_map_re_conjTranspose_mul_self_eq_one {M : GL n ℂ}
    (hM : ((M : Matrix n n ℂ)ᴴ * M).map Complex.re = 1) :
    (realOrthonormalize M : Matrix n n ℂ) = M := by
  rw [coe_realOrthonormalize, hM, CFC.one_rpow,
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one]

/-- The columns of the real orthonormalization of {lean}`M` are orthonormal for
$`\operatorname{Re} \langle \cdot, \cdot \rangle`: its real Gram matrix is the identity. -/
@[simp]
theorem map_re_conjTranspose_mul_self_realOrthonormalize (M : GL n ℂ) :
    ((realOrthonormalize M : Matrix n n ℂ)ᴴ * realOrthonormalize M).map Complex.re = 1 := by
  rw [coe_realOrthonormalize, map_re_conjTranspose_mul_self_mul_map_ofReal,
    gramNormalizer_mul_realGram_mul]

/-- *Orthonormalizing a Lagrangian frame gives a unitary frame.* If the columns of {lean}`M` are
pairwise orthogonal for the symplectic form $`\operatorname{Im} \langle \cdot, \cdot \rangle`, that
is, $`M \mathbb{R}^n` is Lagrangian, then its real orthonormalization is unitary: the real change of
basis keeps $`\operatorname{Im}(M^{\mathsf{H}} M) = 0` and makes
$`\operatorname{Re}(M^{\mathsf{H}} M) = 1`. -/
theorem realOrthonormalize_mem_unitaryGroup {M : GL n ℂ}
    (hM : ((M : Matrix n n ℂ)ᴴ * M).map Complex.im = 0) :
    (realOrthonormalize M : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  have hre := map_re_conjTranspose_mul_self_realOrthonormalize M
  have him : (((realOrthonormalize M : Matrix n n ℂ))ᴴ * realOrthonormalize M).map Complex.im =
      0 := by
    rw [coe_realOrthonormalize, map_im_conjTranspose_mul_self_mul_map_ofReal, hM, Matrix.mul_zero,
      Matrix.zero_mul]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  have h₁ := congrFun (congrFun hre i) j
  have h₂ := congrFun (congrFun him i) j
  apply Complex.ext <;> by_cases hij : i = j <;> simp_all [Matrix.one_apply]

/-- The real orthonormalization of a continuous family of frames is continuous. -/
theorem continuous_realOrthonormalize {X : Type*} [TopologicalSpace X] {M : X → GL n ℂ}
    (hM : Continuous M) : Continuous fun x ↦ realOrthonormalize (M x) := by
  refine Units.isOpenEmbedding_val.continuous_iff.2 ?_
  have hval : Continuous fun x ↦ (M x : Matrix n n ℂ) := Units.continuous_val.comp hM
  have hG : Continuous fun x ↦ ((M x : Matrix n n ℂ)ᴴ * M x).map Complex.re :=
    (hval.matrix_conjTranspose.mul hval).matrix_map Complex.continuous_re
  have hQ : Continuous fun x ↦ gramNormalizer (M x) :=
    (Matrix.contDiffOn_rpow (𝕜 := ℝ) (n := n) (-(1 / 2)) (k := 0)).continuousOn.comp_continuous
      hG fun x ↦ isStrictlyPositive_iff_posDef.1 (isStrictlyPositive_map_re (M x))
  exact hval.mul (hQ.matrix_map Complex.continuous_ofReal)

end Matrix.GeneralLinearGroup

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The deformation to unitary frames -/

/-- *The Lagrangian deformation of a closed frame.* A continuous path {lean}`M` of invertible
complex matrices with $`M 0 \mathbb{R}^n = M 1 \mathbb{R}^n` is deformed, through continuous paths
$`F (s, \cdot)` with $`F (s, 0) \mathbb{R}^n = F (s, 1) \mathbb{R}^n`, from a path with the same
real spans as {lean}`M` to a path of unitary matrices. First orthonormalize the real frames, so that
the endpoint monodromy is orthogonal; then contract the positive factor of the polar decomposition,
which is equivariant under that monodromy. -/
theorem exists_realImage_homotopy_unitaryGroup {M : I → GL n ℂ} (hM : Continuous M)
    (h01 : (M 0 : Matrix n n ℂ).realImage = (M 1 : Matrix n n ℂ).realImage) :
    ∃ F : I × I → GL n ℂ, Continuous F ∧
      (∀ t, (F (0, t) : Matrix n n ℂ).realImage = (M t : Matrix n n ℂ).realImage) ∧
      (∀ s, (F (s, 0) : Matrix n n ℂ).realImage = (F (s, 1) : Matrix n n ℂ).realImage) ∧
      ∀ t, (F (1, t) : Matrix n n ℂ) ∈ unitaryGroup n ℂ := by
  obtain ⟨O, hOO, hO⟩ := exists_mem_orthogonalGroup_eq_mul_map_ofReal
    (M := GeneralLinearGroup.realOrthonormalize (M 0))
    (M' := GeneralLinearGroup.realOrthonormalize (M 1)) (by simp [h01])
    (GeneralLinearGroup.map_re_conjTranspose_mul_self_realOrthonormalize _)
    (GeneralLinearGroup.map_re_conjTranspose_mul_self_realOrthonormalize _)
  have hOu := map_ofReal_mem_unitaryGroup hOO
  have hO1 : GeneralLinearGroup.realOrthonormalize (M 1) =
      GeneralLinearGroup.realOrthonormalize (M 0) * Unitary.toUnits ⟨_, hOu⟩ := Units.ext hO
  have hOunit : IsUnit O := (Matrix.isUnit_iff_isUnit_det O).2
    (Matrix.isUnit_det_of_left_inverse ((mem_orthogonalGroup_iff' n ℝ).1 hOO))
  refine ⟨fun p ↦ GeneralLinearGroup.polarDeformation
    (GeneralLinearGroup.realOrthonormalize (M p.2)) p.1, ?_, fun t ↦ ?_, fun s ↦ ?_, fun t ↦ ?_⟩
  · have h := (GeneralLinearGroup.contMDiff_polarDeformation (n := n) (𝕜 := ℂ) (k := 0)).continuous
    exact h.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      ((GeneralLinearGroup.continuous_realOrthonormalize hM).comp continuous_snd))
  · simp
  · simp only
    rw [hO1, GeneralLinearGroup.polarDeformation_mul_toUnits, Units.val_mul,
      Unitary.val_toUnits_apply]
    exact (realImage_mul_map_ofReal _ hOunit).symm
  · simp

end TauCeti
