/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.OrthonormalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Frame
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Projection
import scripts.DocRoles

set_option doc.verso true

/-!
# The compact Spin double cover in an orthonormal frame

Let $`V` be a real inner product space with an orthonormal basis $`b` indexed by
{forward_lean}`Fin n`, and $`Q` the form $`Q(v) = \|v\|^2`. The coordinates of $`b` identify the
Spin group of $`Q` with the compact Spin group $`\operatorname{Spin}(n)` as a topological group.
Composing with the projection between the closed Spin and special-orthogonal unit-group carriers
gives the Spin projection of $`Q` written in the frame $`b`: a continuous homomorphism from the Spin
group of $`Q` to the determinant-one orthogonal matrices, viewed as a subgroup of
$`\operatorname{GL}(n, \mathbb{R})`. It sends a Spin element to the matrix, in the basis $`b`, of
its vector action.

This frame projection is onto and a covering map whose kernel consists of $`1` and $`-1` (only $`1`
in dimension zero, where the Spin group is trivial). These are the properties of the compact Spin
double cover, transported along the frame to the unit-group carrier of $`\operatorname{SO}(n)` that
serves as the structure group of orthonormal frame bundles.

## Main definitions

* {forward}`OrthonormalBasis.realCliffordSpinFrameProjection` applied to $`b` and $`hQ`: the Spin
  projection of $`Q` in the frame $`b`, with values in the special-orthogonal carrier in
  $`\operatorname{GL}(n, \mathbb{R})`.

## Main results

* {forward}`OrthonormalBasis.coe_realCliffordSpinFrameProjection_apply`: the frame projection of
  $`x` is the matrix of the vector action of $`x` in the basis $`b`.
* {forward}`OrthonormalBasis.realCliffordSpinFrameProjection_surjective`: the frame projection is
  onto.
* {forward}`OrthonormalBasis.realCliffordSpinFrameProjection_eq_one_iff`: its kernel consists of
  $`1` and $`-1` (only $`1` in dimension zero, where $`-1` is not a Spin element).
* {forward}`OrthonormalBasis.isCoveringMap_realCliffordSpinFrameProjection`: it is a covering map.
* {forward}`OrthonormalBasis.realCliffordSpinFrameProjection_eq_conj` and
  {forward}`OrthonormalBasis.exists_realCliffordSpinFrameProjection_eq_conj`: changing to an equally
  oriented frame conjugates the frame projection by the projection of a Spin element.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter II, §1.
-/

public section

noncomputable section

open CliffordAlgebra TauCeti TauCeti.CliffordAlgebra

namespace OrthonormalBasis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {Q : QuadraticForm ℝ V}
  {n : ℕ} (b b' : OrthonormalBasis (Fin n) ℝ V) (hQ : ∀ v, Q v = ‖v‖ ^ 2)

/-- The Spin projection of the form $`Q(v) = \|v\|^2` written in the orthonormal frame {lean}`b`:
the frame identification of the Spin group of {lean}`Q` with $`\operatorname{Spin}(n)`, followed by
the projection between the closed Spin and special-orthogonal unit-group carriers. -/
def realCliffordSpinFrameProjection :
    -- `realCliffordForm n 0` lives on `Fin (n + 0) → ℝ`, which is `Fin n → ℝ` by definition. As in
    -- `realCliffordSpinToSpecialOrthogonalRange`, the `show` states it on `Fin n → ℝ`, so that the
    -- codomain is a subgroup of `GL(n, ℝ)` indexed by `Fin n`.
    spinGroup Q →ₜ* MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
      (show QuadraticForm ℝ (Fin n → ℝ) from realCliffordForm n 0)) :=
  (realCliffordSpinToSpecialOrthogonalRange n).comp
    (ContinuousMonoidHom.ofClass
      ((b.isometryEquivRealCliffordFormZero hQ).spinGroupContinuousMulEquiv.trans
        (realCliffordSpinContinuousMulEquivUnitsRange n)) :
        spinGroup Q →ₜ* MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0)))

/-- The frame projection applies the carrier projection to the unit-group carrier point of the
element of $`\operatorname{Spin}(n)` that corresponds to {lean}`x` in the frame {lean}`b`. -/
theorem realCliffordSpinFrameProjection_apply (x : spinGroup Q) :
    b.realCliffordSpinFrameProjection hQ x =
      realCliffordSpinToSpecialOrthogonalRange n (realCliffordSpinContinuousMulEquivUnitsRange n
        ((b.isometryEquivRealCliffordFormZero hQ).spinGroupEquiv x)) := by
  simp [realCliffordSpinFrameProjection]

/-- The frame projection of {lean}`x` is the matrix, in the basis {lean}`b`, of the vector action of
{lean}`x`. -/
@[simp]
theorem coe_realCliffordSpinFrameProjection_apply (x : spinGroup Q) :
    ((b.realCliffordSpinFrameProjection hQ x : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) =
      LinearMap.toMatrix b.toBasis b.toBasis
        ((spinToSpecialOrthogonal Q x : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V) := by
  ext i j
  -- The frame isometry sends `b j` to the `j`-th coordinate vector and intertwines the vector
  -- actions of `x` and of its image in `Spin(n)`.
  have h := (b.isometryEquivRealCliffordFormZero hQ).toIsometry.spinGroupMap_spinVectorAction x
    (b j)
  simp only [QuadraticMap.IsometryEquiv.toIsometry_apply,
    isometryEquivRealCliffordFormZero_apply_self] at h
  simp [realCliffordSpinFrameProjection_apply, LinearMap.toMatrix_apply, h]

/-- The frame projection is onto the special-orthogonal carrier. -/
theorem realCliffordSpinFrameProjection_surjective :
    Function.Surjective (b.realCliffordSpinFrameProjection hQ) :=
  (realCliffordSpinToSpecialOrthogonalRange_surjective n).comp
    ((b.isometryEquivRealCliffordFormZero hQ).spinGroupContinuousMulEquiv.trans
      (realCliffordSpinContinuousMulEquivUnitsRange n)).surjective

/-- A Spin element of {lean}`Q` has trivial frame projection exactly when it is $`1` or $`-1`. -/
theorem realCliffordSpinFrameProjection_eq_one_iff (x : spinGroup Q) :
    b.realCliffordSpinFrameProjection hQ x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by
  rw [realCliffordSpinFrameProjection_apply, realCliffordSpinContinuousMulEquivUnitsRange_apply,
    realCliffordSpinToSpecialOrthogonalRange_eq_one_iff]
  simp only [Units.ext_iff, spinGroup.val_toUnits_apply, Units.val_one, Units.val_neg,
    OneMemClass.coe_eq_one, EmbeddingLike.map_eq_one_iff,
    QuadraticMap.IsometryEquiv.coe_spinGroupEquiv_eq_neg_one_iff]

/-- If the Spin element {lean}`s` acts on coordinates by the transition from the frame {lean}`b` to
the frame {lean}`b'`, then the frame projection along {lean}`b'` is the one along {lean}`b`
conjugated by the carrier projection of {lean}`s`. -/
theorem realCliffordSpinFrameProjection_eq_conj (s : realCliffordSpinGroupZero n)
    (hs : ∀ v, spinVectorAction (realCliffordForm n 0) s
      (b.isometryEquivRealCliffordFormZero hQ v) = b'.isometryEquivRealCliffordFormZero hQ v)
    (x : spinGroup Q) :
    b'.realCliffordSpinFrameProjection hQ x =
      realCliffordSpinToSpecialOrthogonalRange n
          (realCliffordSpinContinuousMulEquivUnitsRange n s) *
        b.realCliffordSpinFrameProjection hQ x *
          (realCliffordSpinToSpecialOrthogonalRange n
            (realCliffordSpinContinuousMulEquivUnitsRange n s))⁻¹ := by
  simp only [realCliffordSpinFrameProjection_apply,
    b.spinGroupEquiv_isometryEquivRealCliffordFormZero_eq_conj b' hQ s hs, map_mul, map_inv]

/-- For two orthonormal frames {lean}`b` and {lean}`b'` with the same orientation, the frame
projections along {lean}`b` and {lean}`b'` differ by an inner automorphism of the special-orthogonal
carrier. -/
theorem exists_realCliffordSpinFrameProjection_eq_conj
    (h : b.toBasis.orientation = b'.toBasis.orientation) :
    ∃ g : MonoidHom.range (QuadraticMap.specialOrthogonalToGeneralLinear
        (show QuadraticForm ℝ (Fin n → ℝ) from realCliffordForm n 0)),
      ∀ x : spinGroup Q,
        b'.realCliffordSpinFrameProjection hQ x =
          g * b.realCliffordSpinFrameProjection hQ x * g⁻¹ := by
  obtain ⟨s, hs⟩ := (b.exists_spinVectorAction_eq_iff_orientation_eq b' hQ).mpr h
  exact ⟨_, b.realCliffordSpinFrameProjection_eq_conj b' hQ s hs⟩

/-- The frame projection is a covering map. -/
theorem isCoveringMap_realCliffordSpinFrameProjection :
    IsCoveringMap (b.realCliffordSpinFrameProjection hQ) :=
  (isCoveringMap_realCliffordSpinToSpecialOrthogonalRange n).comp_homeomorph
    ((b.isometryEquivRealCliffordFormZero hQ).spinGroupContinuousMulEquiv.trans
      (realCliffordSpinContinuousMulEquivUnitsRange n)).toHomeomorph

end OrthonormalBasis
