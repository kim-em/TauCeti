/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.LocalDiffeomorph
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Manifold
import scripts.DocRoles

set_option doc.verso true

/-!
# The Lie algebra of compact Spin is $`\operatorname{so}(n)`

The native compact Spin group $`\operatorname{Spin}(n)`, with the Lie-group structure pulled back
from its embedded range in the Clifford units
({name}`TauCeti.CliffordAlgebra.instLieGroupRealSpin`), has Lie algebra $`\operatorname{so}(n)`, the
real skew-symmetric $`n \times n` matrices ({forward}`TauCeti.CliffordAlgebra.realSpinLieEquivSo`).
The equivalence is the differential of the projection
$`\operatorname{Spin}(n) \to \operatorname{SO}(n)`, read in skew-matrix coordinates: it is the
composite of

* the Lie map of the isomorphism of $`\operatorname{Spin}(n)` with its range in the Clifford units,
  bijective because this isomorphism is the diffeomorphism
  {name}`TauCeti.CliffordAlgebra.realSpinDiffeomorphUnitsRange`;
* the differential of the projection of that range onto the range of $`\operatorname{SO}(n)` in the
  matrix units, bijective by
  {name}`TauCeti.CliffordAlgebra.realCliffordSpinToSpecialOrthogonalRangeLieEquiv`;
* the skew-matrix coordinates of the Lie algebra of that range,
  {name}`TauCeti.CliffordAlgebra.realCliffordSpecialOrthogonalLieEquivSo`.

Since $`\operatorname{Spin}(3)` is simply connected, Lie-algebra homomorphisms out of
$`\operatorname{so}(3)` integrate along this equivalence to smooth homomorphisms out of
$`\operatorname{Spin}(3)`.

## Main definitions

* {forward}`TauCeti.CliffordAlgebra.realSpinContMDiffMonoidMorphismUnitsRange`: the isomorphism of
  compact $`\operatorname{Spin}(n)` with its range in the Clifford units, as a smooth homomorphism.
* {forward}`TauCeti.CliffordAlgebra.realSpinLieEquivSo`: the Lie algebra of compact
  $`\operatorname{Spin}(n)` is $`\operatorname{so}(n)`.

## Main results

* {forward}`TauCeti.CliffordAlgebra.realSpinLieEquivSo_apply`: it is the differential of the
  projection $`\operatorname{Spin}(n) \to \operatorname{SO}(n)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2.
-/

public section

open Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

namespace TauCeti.CliffordAlgebra

open _root_.CliffordAlgebra TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The isomorphism {name}`TauCeti.CliffordAlgebra.realCliffordSpinContinuousMulEquivUnitsRange` of
compact $`\operatorname{Spin}(n)` with its range in the Clifford units, as a smooth homomorphism: it
is the diffeomorphism {name}`TauCeti.CliffordAlgebra.realSpinDiffeomorphUnitsRange`. -/
def realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, realSpinLieModel n) 𝓘(ℝ, realSpinLieModel n) ∞
      (spinGroup (realCliffordForm n 0))
      (MonoidHom.range (spinGroup.toUnits (Q := realCliffordForm n 0))) where
  toMonoidHom := (realCliffordSpinContinuousMulEquivUnitsRange n).toMonoidHom
  contMDiff_toFun := by
    convert (realSpinDiffeomorphUnitsRange n).contMDiff using 1
    funext s
    exact (realSpinDiffeomorphUnitsRange_apply n s).symm

@[simp]
theorem coe_realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    ⇑(realSpinContMDiffMonoidMorphismUnitsRange n) =
      realCliffordSpinContinuousMulEquivUnitsRange n :=
  (rfl)

/-- The isomorphism of compact $`\operatorname{Spin}(n)` with its range in the Clifford units is a
local diffeomorphism. -/
theorem isLocalDiffeomorph_realSpinContMDiffMonoidMorphismUnitsRange (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, realSpinLieModel n) 𝓘(ℝ, realSpinLieModel n) ∞
      (realSpinContMDiffMonoidMorphismUnitsRange n) := by
  convert (realSpinDiffeomorphUnitsRange n).isLocalDiffeomorph using 1
  funext s
  exact (realSpinDiffeomorphUnitsRange_apply n s).symm

/-- *The Lie algebra of compact $`\operatorname{Spin}(n)` is $`\operatorname{so}(n)`.* The
differential of the projection $`\operatorname{Spin}(n) \to \operatorname{SO}(n)`, in
skew-symmetric-matrix coordinates ({forward}`TauCeti.CliffordAlgebra.realSpinLieEquivSo_apply`). -/
def realSpinLieEquivSo (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0)) ≃ₗ⁅ℝ⁆
      LieAlgebra.Orthogonal.so (Fin n) ℝ :=
  ((lieEquivOfIsLocalDiffeomorphAt (realSpinContMDiffMonoidMorphismUnitsRange n)
      (isLocalDiffeomorph_realSpinContMDiffMonoidMorphismUnitsRange n 1)).trans
    (realCliffordSpinToSpecialOrthogonalRangeLieEquiv n)).trans
    (realCliffordSpecialOrthogonalLieEquivSo n)

/-- {name}`TauCeti.CliffordAlgebra.realSpinLieEquivSo` is the Lie map of the projection of compact
$`\operatorname{Spin}(n)` onto the range of $`\operatorname{SO}(n)` in the matrix units, read in
skew-symmetric-matrix coordinates. -/
theorem realSpinLieEquivSo_apply (n : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, realSpinLieModel n) (spinGroup (realCliffordForm n 0))) :
    realSpinLieEquivSo n X = realCliffordSpecialOrthogonalLieEquivSo n
      (lieMap ((realCliffordSpinToSpecialOrthogonalSmoothRange n).comp
        (realSpinContMDiffMonoidMorphismUnitsRange n)) X) := by
  simp [realSpinLieEquivSo, lieMap_comp, realCliffordSpinToSpecialOrthogonalRangeLieMap_eq_lieMap]

end TauCeti.CliffordAlgebra
