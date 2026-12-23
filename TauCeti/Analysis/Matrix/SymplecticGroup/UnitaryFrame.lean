/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian
public import TauCeti.LinearAlgebra.TotallyReal.RealCoord
import TauCeti.Geometry.Symplectic.WittExtension
import scripts.DocRoles

set_option doc.verso true

/-!
# Unitary frames of images of Lagrangians under symplectic matrices

A real symplectic matrix $`\Psi` acts on $`\mathbb{C}^n` in the real coordinates
$`(\operatorname{Re} z, \operatorname{Im} z)` ({name}`Matrix.realCoordLin`), and maps the Lagrangian
$`U \mathbb{R}^n` framed by a unitary matrix $`U` to a Lagrangian with the invertible frame
$`\operatorname{realCoordMul}(\Psi, U)` ({name}`Matrix.det_realCoordMul_ne_zero`). Its real
orthonormalization is a unitary frame of the image
({forward}`TauCeti.GLSymplectic.imageUnitaryFrame`), continuous in $`\Psi` and $`U`
({forward}`TauCeti.GLSymplectic.continuous_imageUnitaryFrame`). A symplectic matrix is a linear
isomorphism, so it keeps the dimension of the intersection of two Lagrangians
({forward}`TauCeti.GLSymplectic.finrank_realImage_imageUnitaryFrame_inf`).

Every real-linear symplectomorphism of $`\mathbb{C}^n` for
$`\operatorname{Im} \langle \cdot, \cdot \rangle` acts in real coordinates by a symplectic matrix
({forward}`Matrix.exists_realCoordLin_eq_of_isSymplectomorphism`). By the linear Darboux theorem
some symplectomorphism carries the Lagrangian $`\mathbb{R}^n`
({name}`TauCeti.isLagrangian_realSubspace`) onto any given Lagrangian $`L`, so moving the identity
frame of $`\mathbb{R}^n` by its matrix gives a unitary frame of $`L`: every Lagrangian subspace of
$`\mathbb{C}^n` is $`U \mathbb{R}^n` for a unitary matrix $`U`
({forward}`Matrix.UnitaryGroup.exists_realImage_eq_of_isLagrangian`).

## Main declarations

* {forward}`TauCeti.GLSymplectic.imageUnitaryFrame`: a unitary frame of the image of a Lagrangian
  under a symplectic matrix.
* {forward}`TauCeti.GLSymplectic.realImage_imageUnitaryFrame`: it frames the image.
* {forward}`Matrix.UnitaryGroup.exists_realImage_eq_of_isLagrangian`: Lagrangian subspaces of
  $`\mathbb{C}^n` have unitary frames.

## References

* D. McDuff and D. Salamon, _Introduction to Symplectic Topology_, third edition, Oxford
  University Press, 2017, Section 2.3 (the action of the symplectic group on the Lagrangian
  Grassmannian).
-/

public section

noncomputable section

open Module Matrix Matrix.GeneralLinearGroup
open scoped Matrix

namespace TauCeti.GLSymplectic

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The invertible frame $`\operatorname{realCoordMul}(\Psi, U)` of $`\Psi(U \mathbb{R}^n)`. -/
private def realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : GL n ℂ :=
  ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2
    (det_realCoordMul_ne_zero (mem_iff_mem_symplecticGroup.1 Ψ.property) (Unitary.toUnits U).isUnit
      (map_im_conjTranspose_mul_self_of_mem_unitaryGroup U.property)))).unit

private theorem coe_realCoordMulUnit (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (realCoordMulUnit Ψ U : Matrix n n ℂ) =
      realCoordMul ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) U :=
  IsUnit.unit_spec _

/-- *A unitary frame of the image of a Lagrangian under a symplectic matrix.* The image
$`\Psi(U \mathbb{R}^n)` of the Lagrangian $`U \mathbb{R}^n` under a symplectic matrix {lean}`Ψ`,
acting on $`\mathbb{C}^n` in real coordinates ({name}`Matrix.realCoordLin`), is again Lagrangian;
this is the real orthonormalization of its frame $`\operatorname{realCoordMul}(\Psi, U)`, which is
unitary. -/
def imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) : unitaryGroup n ℂ :=
  ⟨realOrthonormalize (realCoordMulUnit Ψ U), realOrthonormalize_mem_unitaryGroup (by
    rw [coe_realCoordMulUnit,
      map_im_conjTranspose_mul_self_realCoordMul (mem_iff_mem_symplecticGroup.1 Ψ.property),
      map_im_conjTranspose_mul_self_of_mem_unitaryGroup U.property])⟩

/-- {lean}`TauCeti.GLSymplectic.imageUnitaryFrame Ψ U` frames the image of $`U \mathbb{R}^n` under
{lean}`Ψ`. -/
@[simp]
theorem realImage_imageUnitaryFrame (Ψ : GLSymplectic n ℝ) (U : unitaryGroup n ℂ) :
    (imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage =
      (U : Matrix n n ℂ).realImage.map
        (realCoordLin ((Ψ : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ)) := by
  rw [imageUnitaryFrame, Subtype.coe_mk, realImage_realOrthonormalize, coe_realCoordMulUnit,
    realImage_realCoordMul]

/-- The identity moves no frame. -/
@[simp]
theorem imageUnitaryFrame_one (U : unitaryGroup n ℂ) : imageUnitaryFrame 1 U = U := by
  have h : (realCoordMulUnit 1 U : Matrix n n ℂ) = U := by simp [coe_realCoordMulUnit]
  refine Subtype.ext ?_
  rw [imageUnitaryFrame, Subtype.coe_mk,
    coe_realOrthonormalize_of_map_re_conjTranspose_mul_self_eq_one, h]
  rw [h, map_re_conjTranspose_mul_self_of_mem_unitaryGroup U.property]

open scoped Matrix.Norms.L2Operator in
theorem continuous_imageUnitaryFrame :
    Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ imageUnitaryFrame p.1 p.2 := by
  have hP : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) :=
    Units.continuous_val.comp (continuous_subtypeVal.comp continuous_fst)
  have hU : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ (p.2 : Matrix n n ℂ) :=
    continuous_subtypeVal.comp continuous_snd
  have hM : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦
      realCoordMul ((p.1 : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) p.2 :=
    hP.matrix_realCoordMul hU
  have hM' : Continuous fun p : GLSymplectic n ℝ × unitaryGroup n ℂ ↦ realCoordMulUnit p.1 p.2 :=
    (Units.isOpenEmbedding_val (R := Matrix n n ℂ)).continuous_iff.2
      (hM.congr fun p ↦ (coe_realCoordMulUnit p.1 p.2).symm)
  exact (Units.continuous_val.comp (continuous_realOrthonormalize hM')).subtype_mk _

/-- A symplectic matrix carries the intersection of two Lagrangians onto the intersection of
their images, so the two intersections have the same dimension. -/
theorem finrank_realImage_imageUnitaryFrame_inf (Ψ : GLSymplectic n ℝ)
    (U V : unitaryGroup n ℂ) :
    finrank ℝ ((imageUnitaryFrame Ψ U : Matrix n n ℂ).realImage ⊓
        (imageUnitaryFrame Ψ V : Matrix n n ℂ).realImage : Submodule ℝ (EuclideanSpace ℂ n)) =
      finrank ℝ ((U : Matrix n n ℂ).realImage ⊓ (V : Matrix n n ℂ).realImage :
        Submodule ℝ (EuclideanSpace ℂ n)) := by
  have hinj := realCoordLin_injective (Units.isUnit (Ψ : GL (n ⊕ n) ℝ))
  rw [realImage_imageUnitaryFrame, realImage_imageUnitaryFrame, ← Submodule.map_inf _ hinj]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm

end TauCeti.GLSymplectic

namespace Matrix

open TauCeti TauCeti.SymplecticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A linear symplectomorphism of $`\mathbb{C}^n` for
$`\operatorname{Im} \langle \cdot, \cdot \rangle` is {name}`Matrix.realCoordLin` of $`P` for a
symplectic matrix $`P`, read in the symplectic subgroup of the general linear group. -/
theorem exists_realCoordLin_eq_of_isSymplectomorphism
    {g : EuclideanSpace ℂ n ≃ₗ[ℝ] EuclideanSpace ℂ n}
    (hg : IsSymplectomorphism (imInnerSymplecticForm _) (imInnerSymplecticForm _) g) :
    ∃ P : GLSymplectic n ℝ,
      realCoordLin ((P : GL (n ⊕ n) ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℝ) = g := by
  set Q := LinearMap.toMatrix
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    ((EuclideanSpace.basisFun n ℂ).imInnerSymplecticBasis.reindex (Equiv.sumComm n n))
    (g : EuclideanSpace ℂ n →ₗ[ℝ] EuclideanSpace ℂ n)
  have hQ : Q ∈ symplecticGroup n ℝ :=
    toMatrix_mem_symplecticGroup_iff_isIsometry.2 (BilinForm.isIsometry_iff.2 hg.apply)
  exact ⟨⟨GLSymplectic.ofSymplecticGroup n ℝ ⟨Q, hQ⟩, GLSymplectic.ofSymplecticGroup_mem _ _ _⟩,
    by simp [Q]⟩

namespace UnitaryGroup

/-- *Lagrangian subspaces of $`\mathbb{C}^n` have unitary frames.* Every Lagrangian subspace of
$`\mathbb{C}^n`, for the form $`\operatorname{Im} \langle \cdot, \cdot \rangle`, is the image
$`U \mathbb{R}^n` of $`\mathbb{R}^n` under a unitary matrix $`U`. -/
theorem exists_realImage_eq_of_isLagrangian {L : Submodule ℝ (EuclideanSpace ℂ n)}
    (hL : (imInnerSymplecticForm (EuclideanSpace ℂ n)).IsLagrangian L) :
    ∃ U : unitaryGroup n ℂ, (U : Matrix n n ℂ).realImage = L := by
  -- A symplectomorphism carrying `ℝⁿ` onto `L` acts by a symplectic matrix `P`, and the image of
  -- the identity frame under `P` frames `L`.
  obtain ⟨g, hg, hgL⟩ := exists_isSymplectomorphism_map_eq _ _ rfl isLagrangian_realSubspace hL
  obtain ⟨P, hP⟩ := exists_realCoordLin_eq_of_isSymplectomorphism hg
  refine ⟨GLSymplectic.imageUnitaryFrame P 1, ?_⟩
  rw [GLSymplectic.realImage_imageUnitaryFrame, hP, ← hgL]
  congr 1
  simpa using realImage_map_ofReal (isUnit_one (M := Matrix n n ℝ))

end UnitaryGroup

end Matrix
