/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.Dual
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.FormSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The dual of a positive definite form

The _dual_ of a positive definite form $`A` is the inverse matrix $`A^{-1}`, again positive
definite. It is the Gram matrix of the dual lattice: in the Euclidean space
{forward_lean (ns := TauCeti.PosDefForm.Similar)}`FormSpace A`, where $`\mathbb{Z}^n` has Gram
matrix $`A`, the dual lattice
$`(\mathbb{Z}^n)^\vee = \{x \mid \langle x, v\rangle \in \mathbb{Z} \text{ for all } v \in \mathbb{Z}^n\}`
consists of the points $`x` with $`Ax \in \mathbb{Z}^n`, and $`x \mapsto Ax` is a linear isometry
from {forward_lean (ns := TauCeti.PosDefForm.Similar)}`FormSpace A` onto
$`\operatorname{FormSpace}(A^{-1})` carrying $`(\mathbb{Z}^n)^\vee` onto $`\mathbb{Z}^n`. So
$`A^{-1}` is the form of the dual lattice in the basis dual to the standard basis.

Duality is an involution, inverts the determinant and the positive scalings, and is compatible with
the action of $`\operatorname{GL}_n(\mathbb{Z})` through the contragredient:
$`(U^TAU)^{-1} = (U^{-T})^T A^{-1} U^{-T}`. Hence it maps similarity classes to similarity classes,
so similarity invariants of $`A^{-1}`, such as its Hermite invariant, are similarity invariants of
$`A`. Duality enters the extremal theory of forms through these invariants of $`A^{-1}` and through
eutaxy, which asks for $`A^{-1}` to be a positive combination of the matrices $`x x^T` over the
minimal vectors $`x` of $`A`.

## Main definitions

* {forward_lean}`TauCeti.PosDefForm.dual A`: the dual form $`A^{-1}`.
* {forward_lean}`TauCeti.PosDefForm.dualIsometry A`: the linear isometry $`x \mapsto Ax` from
  {forward_lean (ns := TauCeti.PosDefForm.Similar)}`FormSpace A` onto
  $`\operatorname{FormSpace}(A^{-1})`.

## Main results

* {forward}`TauCeti.PosDefForm.dual_dual`, {forward}`TauCeti.PosDefForm.det_dual`: duality is an
  involution and inverts the determinant.
* {forward}`TauCeti.PosDefForm.dual_actGL`: $`(U^TAU)^{-1} = (U^{-T})^T A^{-1} U^{-T}`.
* {forward}`TauCeti.PosDefForm.dual_smulPos`: $`(c \cdot A)^{-1} = c^{-1} \cdot A^{-1}`.
* {forward}`TauCeti.PosDefForm.similar_dual_iff`: $`A^{-1}` and $`B^{-1}` are similar exactly when
  $`A` and $`B` are.
* {forward}`TauCeti.PosDefForm.mem_dual_stdLattice_iff`: $`x \in (\mathbb{Z}^n)^\vee` in
  {forward_lean (ns := TauCeti.PosDefForm.Similar)}`FormSpace A` exactly when
  $`Ax \in \mathbb{Z}^n`.
* {forward}`TauCeti.PosDefForm.map_dual_stdLattice_dualIsometry`: $`x \mapsto Ax` carries the dual
  lattice $`(\mathbb{Z}^n)^\vee \subseteq \operatorname{FormSpace}(A)` onto
  $`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(A^{-1})`.

## References

* J. Martinet, _Perfect Lattices in Euclidean Spaces_, Grundlehren 327, Springer, 2003, §1.3
  and §2.8.
* J. H. Conway, N. J. A. Sloane, _Sphere Packings, Lattices and Groups_, 3rd ed., Springer, 1999,
  Ch. 1 §2.3.
-/

public section

open Matrix
open scoped InnerProductSpace

namespace TauCeti

namespace PosDefForm

variable {n : ℕ}

/-! ### The dual form -/

/-- The dual $`A^{-1}` of a positive definite form {lean}`A`. It is the form of the dual lattice of
$`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(A)`
({forward}`TauCeti.PosDefForm.map_dual_stdLattice_dualIsometry`). -/
noncomputable def dual (A : PosDefForm n) : PosDefForm n :=
  ⟨A.val⁻¹, A.prop.inv⟩

@[simp]
theorem coe_dual (A : PosDefForm n) :
    ((dual A : PosDefForm n) : Matrix (Fin n) (Fin n) ℝ) = A.val⁻¹ :=
  (rfl)

/-- Duality is an involution: $`(A^{-1})^{-1} = A`. -/
@[simp]
theorem dual_dual (A : PosDefForm n) : dual (dual A) = A :=
  Subtype.ext <| nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 A.prop.isUnit)

theorem dual_involutive : Function.Involutive (dual (n := n)) :=
  dual_dual

@[simp]
theorem dual_inj {A B : PosDefForm n} : dual A = dual B ↔ A = B :=
  dual_involutive.injective.eq_iff

/-- The dual form has the inverse determinant: $`\det A^{-1} = (\det A)^{-1}`. -/
theorem det_dual (A : PosDefForm n) : (dual A).val.det = A.val.det⁻¹ := by
  rw [coe_dual, det_nonsing_inv, Ring.inverse_eq_inv']

/-- The form $`x^Tx` is self-dual. -/
@[simp]
theorem dual_one : dual (⟨1, .one⟩ : PosDefForm n) = ⟨1, .one⟩ :=
  Subtype.ext inv_one

/-- $`A^{-1}(Ax) = x`. -/
theorem dual_mulVec_mulVec (A : PosDefForm n) (x : Fin n → ℝ) :
    (dual A).val *ᵥ (A.val *ᵥ x) = x := by
  rw [coe_dual, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 A.prop.isUnit),
    one_mulVec]

/-- $`(Ax)^TA^{-1}y = x^Ty`: the dual form pairs $`Ax` with {lean}`y` as the standard dot product.
-/
@[simp]
theorem pairing_dual_mulVec_left (A : PosDefForm n) (x y : Fin n → ℝ) :
    (dual A).pairing (A.val *ᵥ x) y = x ⬝ᵥ y := by
  rw [pairing_eq_mulVec_dotProduct, dual_mulVec_mulVec]

/-- $`x^TA^{-1}(Ay) = x^Ty`: the dual form pairs {lean}`x` with $`Ay` as the standard dot product.
-/
@[simp]
theorem pairing_dual_mulVec_right (A : PosDefForm n) (x y : Fin n → ℝ) :
    (dual A).pairing x (A.val *ᵥ y) = x ⬝ᵥ y := by
  rw [pairing_comm, pairing_dual_mulVec_left, dotProduct_comm]

/-- $`(Ax)^TA^{-1}(Ay) = x^TAy`. -/
theorem pairing_dual_mulVec (A : PosDefForm n) (x y : Fin n → ℝ) :
    (dual A).pairing (A.val *ᵥ x) (A.val *ᵥ y) = A.pairing x y := by
  rw [pairing_dual_mulVec_left, pairing_apply]

/-- $`(Ax)^TA^{-1}(Ax) = x^TAx`. -/
@[simp]
theorem eval_dual_mulVec (A : PosDefForm n) (x : Fin n → ℝ) :
    (dual A).eval (A.val *ᵥ x) = A.eval x := by
  rw [← pairing_self, pairing_dual_mulVec, pairing_self]

/-! ### Duality, congruence and scaling -/

/-- *The contragredient law.* The dual of $`U^TAU` is $`V^TA^{-1}V` for $`V = U^{-T}`, that is,
$`(U^TAU)^{-1} = U^{-1}A^{-1}U^{-T}`. -/
@[simp]
theorem dual_actGL (U : GL (Fin n) ℤ) (A : PosDefForm n) :
    dual (actGL U A) =
      actGL (GeneralLinearGroup.transposeMulEquiv (Fin n) U⁻¹).unop (dual A) := by
  -- Over `ℝ`, the inverse of the image of `U` is the image of `U⁻¹`.
  have hU : ((U : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ))⁻¹ =
      ((U⁻¹ : GL (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ).map ((↑) : ℤ → ℝ) := by
    rw [GeneralLinearGroup.coe_inv]
    simpa only [Int.coe_castRingHom] using
      inv_eq_right_inv (GeneralLinearGroup.coe_map_mul_map_inv (Int.castRingHom ℝ) U)
  refine Subtype.ext ?_
  simp only [coe_dual, coe_actGL, GeneralLinearGroup.coe_unop_transposeMulEquiv, transpose_map,
    transpose_transpose, ← hU, Matrix.mul_inv_rev, transpose_nonsing_inv, Matrix.mul_assoc]

/-- Duality inverts positive scalings: $`(c \cdot A)^{-1} = c^{-1} \cdot A^{-1}`. -/
@[simp]
theorem dual_smulPos (c : ℝ) (hc : 0 < c) (A : PosDefForm n) :
    dual (smulPos c hc A) = smulPos c⁻¹ (inv_pos.2 hc) (dual A) :=
  Subtype.ext <| by
    simpa [Units.smul_def] using
      Matrix.inv_smul' A.val (Units.mk0 c hc.ne') ((isUnit_iff_isUnit_det _).1 A.prop.isUnit)

/-- Similar forms have similar duals. -/
theorem Similar.dual {A B : PosDefForm n} (h : Similar A B) : Similar (dual A) (dual B) := by
  obtain ⟨c, hc, U, rfl⟩ := similar_def.1 h
  rw [dual_smulPos, dual_actGL]
  exact (similar_actGL _ _).trans (similar_smulPos _ _ _)

/-- Two forms are similar exactly when their duals are. -/
@[simp]
theorem similar_dual_iff {A B : PosDefForm n} : Similar (dual A) (dual B) ↔ Similar A B :=
  ⟨fun h ↦ by simpa using h.dual, Similar.dual⟩

/-! ### The dual lattice -/

open FormSpace

variable (A : PosDefForm n)

/-- A point {lean}`x` of {lean}`FormSpace A` lies in the dual lattice of $`\mathbb{Z}^n` exactly
when $`Ax \in \mathbb{Z}^n`. -/
theorem mem_dual_stdLattice_iff {x : FormSpace A} :
    x ∈ ZLattice.dual (stdLattice A) ↔ ∃ v : Fin n → ℤ, A.val *ᵥ toCoords A x = intCast v := by
  rw [ZLattice.mem_dual]
  refine ⟨fun h ↦ ?_, fun ⟨v, hv⟩ y hy ↦ ?_⟩
  · have hmem (i : Fin n) : stdBasis A i ∈ stdLattice A := by
      rw [stdLattice_eq_span]
      exact Submodule.subset_span (Set.mem_range_self i)
    choose v hv using fun i ↦ h _ (hmem i)
    exact ⟨v, funext fun i ↦ by rw [← inner_stdBasis_right, hv, intCast_apply]⟩
  · obtain ⟨w, hw⟩ := (mem_stdLattice_iff A).1 hy
    refine ⟨v ⬝ᵥ w, ?_⟩
    rw [inner_eq_pairing, pairing_eq_mulVec_dotProduct, hv, hw]
    simp [dotProduct]

/-- The linear isometry $`x \mapsto Ax` from {lean}`FormSpace A` onto
$`\operatorname{FormSpace}(A^{-1})`; its inverse is $`y \mapsto A^{-1}y`. -/
noncomputable def dualIsometry : FormSpace A ≃ₗᵢ[ℝ] FormSpace (dual A) :=
  (((toCoords A).trans (Matrix.GeneralLinearGroup.toLin A.prop.isUnit.unit).toLinearEquiv).trans
      (toCoords (dual A)).symm).isometryOfInner fun x y ↦ by
    simpa [inner_eq_pairing] using pairing_dual_mulVec A (toCoords A x) (toCoords A y)

/-- In coordinates, {lean}`dualIsometry A` is multiplication by {lean}`A`. -/
@[simp]
theorem toCoords_dualIsometry (x : FormSpace A) :
    toCoords (dual A) (dualIsometry A x) = A.val *ᵥ toCoords A x := by
  simp [dualIsometry]

/-- In coordinates, the inverse of {lean}`dualIsometry A` is multiplication by $`A^{-1}`. -/
@[simp]
theorem toCoords_dualIsometry_symm (y : FormSpace (dual A)) :
    toCoords A ((dualIsometry A).symm y) = A.val⁻¹ *ᵥ toCoords (dual A) y := by
  conv_rhs => rw [← (dualIsometry A).apply_symm_apply y, toCoords_dualIsometry]
  exact (dual_mulVec_mulVec A _).symm

/-- $`x \mapsto Ax` carries the dual lattice of
$`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(A)` onto
$`\mathbb{Z}^n \subseteq \operatorname{FormSpace}(A^{-1})`. -/
@[simp]
theorem dualIsometry_mem_stdLattice_iff {x : FormSpace A} :
    dualIsometry A x ∈ stdLattice (dual A) ↔ x ∈ ZLattice.dual (stdLattice A) := by
  rw [mem_stdLattice_iff, mem_dual_stdLattice_iff, toCoords_dualIsometry]

/-- The isometry $`x \mapsto Ax` maps the dual lattice of {lean}`stdLattice A` onto
$`\operatorname{stdLattice}(A^{-1})`, so $`A^{-1}` is the Gram matrix of the dual lattice. -/
theorem map_dual_stdLattice_dualIsometry :
    (ZLattice.dual (stdLattice A)).map
        ((dualIsometry A).toLinearEquiv.restrictScalars ℤ : FormSpace A →ₗ[ℤ] FormSpace _) =
      stdLattice (dual A) := by
  ext y
  rw [Submodule.mem_map_equiv, ← dualIsometry_mem_stdLattice_iff A]
  simp

end PosDefForm

end TauCeti
