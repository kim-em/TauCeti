/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.UnitaryCons
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.AxisRotation
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Inclusion
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.UnitaryLift
import TauCeti.Algebra.Group.Fin.Tuple
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Stabilizing the $`\operatorname{Spin}^c` lift of a plane field to the $`U(2)` lift

Let $`Y` be an oriented Riemannian three-manifold with a unit vector field $`R` and the oriented
plane field $`\xi = R^\perp`, and let $`X = S^1 \times Y` with the product metric and the unit
vector field $`\partial_s`. The almost complex structure $`J` on $`X` with $`J \partial_s = R` that
turns $`\xi` by a right angle is compatible with the metric, so $`X` carries two
$`\operatorname{Spin}^c` structures with the same determinant line: the canonical
$`\operatorname{Spin}^c` structure of $`J`, associated to the unitary frames of $`J` through the
lift $`U(2) \to \operatorname{Spin}^c(4)`, and the stabilization of the $`\operatorname{Spin}^c`
structure of $`\xi`, associated to the frames of $`Y` adapted to $`R` through the lift
$`SO(2) \to \operatorname{Spin}^c(3)` followed by the stabilization
$`\operatorname{Spin}^c(3) \to \operatorname{Spin}^c(4)` that adds the line $`\mathbb{R} \partial_s`
first. Equality of determinant lines does not identify two $`\operatorname{Spin}^c` structures. This
file proves the identification at the level of structure groups: the two homomorphisms
$`SO(2) \to \operatorname{Spin}^c(4)` agree.

*The stabilization.* Prepending a first coordinate $`0` induces the injective homomorphism
$`\operatorname{Spin}^c(n) \to \operatorname{Spin}^c(n + 1)`
({name}`TauCeti.realCliffordSpinCFirstInclusion`, in
{module}`TauCeti.LinearAlgebra.CliffordAlgebra.Spin.SpinC.Inclusion`), whose rotation fixes the
first coordinate. It sends the plane lift of $`(e_i, e_j)` to that of $`(e_{i+1}, e_{j+1})`
({forward}`TauCeti.realCliffordSpinCFirstInclusion_spinCCircle`).

*The comparison.* On $`\mathbb{R}^4` with standard basis $`e_0, e_1, e_2, e_3`, let $`J_0` be the
orthogonal complex structure with $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`, the model of $`J` in a
frame $`(\partial_s, R, f_1, f_2)`. A rotation $`g` of $`\mathbb{R}^3` about its first axis, turning
$`\langle e_1, e_2\rangle` by the angle $`z`, stabilizes to the unitary transformation $`1 \oplus g`
of $`\mathbb{R}^4` ({name}`EuclideanSpace.unitaryConsHom`), which commutes with $`J_0`
({forward}`TauCeti.stabilizedAxisRotation`) and is the unitary matrix $`\operatorname{diag}(1, z)`
in the complex coordinates of the standard frame
({forward}`TauCeti.centralizerToUnitaryGroup_stabilizedAxisRotation`). The main theorem is

$`\operatorname{realCliffordSpinCFirstInclusion}(3, \operatorname{axisSpinCLift}(g)) = \operatorname{unitarySpinCLift}(1 \oplus g)`

({forward}`TauCeti.realCliffordSpinCFirstInclusion_axisSpinCLift`, and as homomorphisms
{forward}`TauCeti.realCliffordSpinCFirstInclusion_comp_axisSpinCLift`).

Both sides are lifts of the plane rotations {name}`CliffordAlgebra.spinCCircle`, but in two
conventions: the axis lift is taken for the positive-definite form on the ordered pair $`(e_2, e_1)`
of $`\mathbb{R}^3`, the unitary lift for the form $`v \mapsto -\|v\|^2` on the pair $`(e_2, e_3)` of
$`\mathbb{R}^4`. They are compared through the frame comparison of $`\operatorname{Spin}^c` groups
({name}`OrthonormalBasis.realSpinCGroupHom`), which reverses the order of the pair because it sends
a bivector $`\iota u \iota w` to $`-\iota u \iota w = \iota w \iota u`
({name}`OrthonormalBasis.realSpinCGroupHom_spinCCircle`).

## Main definitions

* {forward}`TauCeti.stabilizedAxisRotation`: the homomorphism $`g \mapsto 1 \oplus g` from the
  rotations of $`\mathbb{R}^3` about the first axis to the unitary group of $`(\mathbb{R}^4, J_0)`.

## Main results

* {forward}`TauCeti.realCliffordSpinCFirstInclusion_spinCCircle`: the stabilization sends the plane
  lift of $`(e_i, e_j)` to that of $`(e_{i+1}, e_{j+1})`.
* {forward}`TauCeti.centralizerToUnitaryGroup_stabilizedAxisRotation`: the unitary matrix of
  $`1 \oplus g` is $`\operatorname{diag}(1, z)`.
* {forward}`TauCeti.realCliffordSpinCFirstInclusion_axisSpinCLift`: the stabilized axis lift is the
  unitary lift of $`1 \oplus g`.

## References

* P. B. Kronheimer and T. S. Mrowka, _Monopoles and contact structures_, Inventiones Mathematicae
  130 (1997), 209–255 (the canonical $`\operatorname{Spin}^c` structure of an oriented plane field).
* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Appendix D.
-/

public section

noncomputable section

open CliffordAlgebra QuadraticMap

namespace TauCeti

/-! ### The stabilization of a coordinate plane lift -/

section FirstInclusion

variable (n : ℕ) [NeZero n]

/-- *The stabilization of a coordinate plane lift.* The stabilization
$`\operatorname{Spin}^c(n) \to \operatorname{Spin}^c(n + 1)` sends the lift
{name}`CliffordAlgebra.spinCCircle` of the rotations of the plane of $`(e_i, e_j)` in
$`\mathbb{R}^n` to the lift of the rotations of the plane of $`(e_{i+1}, e_{j+1})` in
$`\mathbb{R}^{n+1}`. -/
theorem realCliffordSpinCFirstInclusion_spinCCircle {i j : Fin n} (hij : i ≠ j) (z : Circle) :
    realCliffordSpinCFirstInclusion n
        (spinCCircle (realCliffordForm n 0) (nondegenerate_realCliffordForm n 0).ne_zero
          (Pi.single i 1) (Pi.single j 1) (isOrtho_realCliffordForm_single hij 1 1)
          (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])
          z) =
      spinCCircle (realCliffordForm (n + 1) 0) (nondegenerate_realCliffordForm (n + 1) 0).ne_zero
        (Pi.single i.succ 1) (Pi.single j.succ 1)
        (isOrtho_realCliffordForm_single (p := n + 1) (q := 0)
          ((Fin.succ_injective n).ne hij) 1 1)
        (by rw [realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul])
        z := by
  have hf (k : Fin n) :
      realCliffordSpinFirstInclusionIsometry n (Pi.single k 1) = Pi.single k.succ 1 := by
    simp
  rw [realCliffordSpinCFirstInclusion_eq_spinCGroupMap, spinCGroupMap_spinCCircle]
  · simp only [hf]
  case huw' =>
    rw [hf, hf]
    exact isOrtho_realCliffordForm_single (p := n + 1) (q := 0) ((Fin.succ_injective n).ne hij) 1 1
  case h' =>
    rw [hf, hf, realCliffordForm_zero_single_one, realCliffordForm_zero_single_one, one_mul]

end FirstInclusion

/-! ### The stabilized axis lift is the unitary lift -/

section Comparison

/-- The Euclidean space `ℝ⁴`. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

variable {J₀ : unitary (ℝ⁴ →L[ℝ] ℝ⁴)} (hJ₀ : ∀ v, (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) ((J₀ : ℝ⁴ →L[ℝ] ℝ⁴) v) = -v)
  (h₀ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 0) =
    EuclideanSpace.basisFun (Fin 4) ℝ 1)
  (h₂ : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) (EuclideanSpace.basisFun (Fin 4) ℝ 2) =
    EuclideanSpace.basisFun (Fin 4) ℝ 3)

/-- In coordinates, $`1 \oplus g` is
$`(x_0, x_1, x_2, x_3) \mapsto (x_0, x_1, \operatorname{Re} z x_2 - \operatorname{Im} z x_3, \operatorname{Im} z x_2 + \operatorname{Re} z x_3)`,
where $`z` is the angle of {lean}`g`. -/
private theorem unitaryConsHom_axisRotation_apply_eq (g : axisRotationGroup) (x : ℝ⁴) :
    (EuclideanSpace.unitaryConsHom ℝ 3 g : ℝ⁴ →L[ℝ] ℝ⁴) x =
      WithLp.toLp 2 ![x 0, x 1,
        (axisRotationAngle g : ℂ).re * x 2 - (axisRotationAngle g : ℂ).im * x 3,
        (axisRotationAngle g : ℂ).im * x 2 + (axisRotationAngle g : ℂ).re * x 3] := by
  have hx : x = WithLp.toLp 2 (Fin.cons (x 0) (Fin.tail (WithLp.ofLp x))) := by simp
  rw [hx, EuclideanSpace.unitaryConsHom_apply_toLp_cons]
  ext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  simp only [Fin.cons_succ]
  fin_cases j
  · simp [Fin.tail]
  · simpa [Fin.tail] using axisRotation_apply_one g (WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))
  · simpa [Fin.tail] using axisRotation_apply_two g (WithLp.toLp 2 (Fin.tail (WithLp.ofLp x)))

include hJ₀ h₀ h₂ in
/-- The stabilization $`1 \oplus g` of a rotation of $`\mathbb{R}^3` about the first axis commutes
with {lean}`J₀`. -/
private theorem unitaryConsHom_axisRotation_mem_centralizer (g : axisRotationGroup) :
    EuclideanSpace.unitaryConsHom ℝ 3 g ∈ Subgroup.centralizer {J₀} := by
  have hJ (x : ℝ⁴) : (J₀ : ℝ⁴ →L[ℝ] ℝ⁴) x = WithLp.toLp 2 ![-x 1, x 0, -x 3, x 2] := by
    ext i
    exact AlmostComplexStructure.repr_apply (J := ⟨(J₀ : ℝ⁴ →L[ℝ] ℝ⁴), LinearMap.ext hJ₀⟩) h₀ h₂ x i
  rw [Subgroup.mem_centralizer_singleton_iff]
  refine Subtype.ext (ContinuousLinearMap.ext fun x ↦ ?_)
  simp only [Submonoid.coe_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    unitaryConsHom_axisRotation_apply_eq, hJ]
  ext i
  fin_cases i <;> simp <;> ring

/-- *The stabilization of the rotations about an axis into the unitary group of
$`(\mathbb{R}^4, J_0)`*: the homomorphism sending a rotation $`g` of $`\mathbb{R}^3` about the first
axis to $`1 \oplus g` ({name}`EuclideanSpace.unitaryConsHom`), which fixes $`e_0`, sends $`e_1` to
itself and turns the plane $`\langle e_2, e_3\rangle` by the angle of $`g`, and so commutes with
{lean}`J₀`. -/
def stabilizedAxisRotation : axisRotationGroup →* Subgroup.centralizer {J₀} :=
  ((EuclideanSpace.unitaryConsHom ℝ 3).comp axisRotationGroup.subtype).codRestrict _
    (unitaryConsHom_axisRotation_mem_centralizer hJ₀ h₀ h₂)

/-- The stabilized rotation {forward_lean}`stabilizedAxisRotation g` is $`1 \oplus g`. -/
@[simp]
theorem coe_stabilizedAxisRotation_apply (g : axisRotationGroup) :
    (stabilizedAxisRotation hJ₀ h₀ h₂ g : unitary (ℝ⁴ →L[ℝ] ℝ⁴)) =
      EuclideanSpace.unitaryConsHom ℝ 3 g :=
  (rfl)

/-- *The unitary matrix of $`1 \oplus g` is $`\operatorname{diag}(1, z)`*, where $`z` is the angle
of {lean}`g`, in the complex coordinates of the standard frame. -/
@[simp]
theorem centralizerToUnitaryGroup_stabilizedAxisRotation (g : axisRotationGroup) :
    (EuclideanSpace.basisFun (Fin 4) ℝ).centralizerToUnitaryGroup hJ₀ h₀ h₂
        (stabilizedAxisRotation hJ₀ h₀ h₂ g) =
      unitaryTorusHom (Fin 2) (Pi.mulSingle 1 (axisRotationAngle g)) := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  rw [OrthonormalBasis.coe_centralizerToUnitaryGroup_apply_eq_inner,
    coe_stabilizedAxisRotation_apply, unitaryConsHom_axisRotation_apply_eq]
  fin_cases i <;> fin_cases j <;>
    simp [Complex.ext_iff, Pi.mulSingle_apply]

/-- *The stabilized $`\operatorname{Spin}^c` lift of a plane field is the canonical
$`\operatorname{Spin}^c` lift of $`U(2)`.* For a rotation {lean}`g` of $`\mathbb{R}^3` about the
first axis, stabilizing its lift $`\operatorname{axisSpinCLift}(g) \in \operatorname{Spin}^c(3)` by
a first coordinate gives the lift
$`\operatorname{unitarySpinCLift}(1 \oplus g) \in \operatorname{Spin}^c(4)` of the unitary
transformation $`1 \oplus g` of $`(\mathbb{R}^4, J_0)`, where $`J_0 e_0 = e_1` and $`J_0 e_2 = e_3`.
-/
theorem realCliffordSpinCFirstInclusion_axisSpinCLift (g : axisRotationGroup) :
    realCliffordSpinCFirstInclusion 3 (axisSpinCLift g) =
      unitarySpinCLift hJ₀ (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂
        (stabilizedAxisRotation hJ₀ h₀ h₂ g) := by
  set e := EuclideanSpace.basisFun (Fin 4) ℝ
  -- The unitary side: `1 ⊕ g` is `diag (1, z)`, whose lift is the plane lift of `(e₂, e₃)` for the
  -- form `v ↦ -‖v‖²`, read in the coordinate group through the frame comparison.
  have hunit : unitarySpinCLift hJ₀ e h₀ h₂ (stabilizedAxisRotation hJ₀ h₀ h₂ g) =
      (e.realSpinCGroupEquiv negNormSqForm_apply (nondegenerate_realCliffordForm 4 0).ne_zero
        negNormSqForm_ne_zero).symm
        (spinCCircle negNormSqForm negNormSqForm_ne_zero (e 2) (e 3)
          (e.isOrtho_apply negNormSqForm_apply (by decide))
          (e.map_apply_mul_map_apply negNormSqForm_apply 2 3) (axisRotationAngle g)) := by
    rw [unitarySpinCLift_eq_comp hJ₀ e h₀ h₂ negNormSqForm_apply negNormSqForm_ne_zero,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      OrthonormalBasis.centralizerSpinCLift_eq_comp, MonoidHom.comp_apply,
      centralizerToUnitaryGroup_stabilizedAxisRotation,
      OrthonormalBasis.spinCUnitary_unitaryTorusHom_mulSingle_one]
  -- The stabilized side: the plane lift of `(e₂, e₁)` in `ℝ³` stabilizes to that of `(e₃, e₂)` in
  -- `ℝ⁴`, which the frame comparison carries to the plane lift of the reversed pair `(e₂, e₃)`.
  rw [hunit, MulEquiv.eq_symm_apply, axisSpinCLift_eq_comp, MonoidHom.comp_apply,
    realCliffordSpinCFirstInclusion_spinCCircle 3 (by decide),
    OrthonormalBasis.coe_realSpinCGroupEquiv, OrthonormalBasis.realSpinCGroupHom_spinCCircle]
  · simp [e]
  case huw' => simpa [e] using e.isOrtho_apply negNormSqForm_apply (i := 2) (j := 3) (by decide)
  case h' => simp

/-- *The stabilized $`\operatorname{Spin}^c` lift of a plane field is the canonical
$`\operatorname{Spin}^c` lift of $`U(2)`*, as homomorphisms from the rotations of $`\mathbb{R}^3`
about the first axis to $`\operatorname{Spin}^c(4)`. -/
theorem realCliffordSpinCFirstInclusion_comp_axisSpinCLift :
    (realCliffordSpinCFirstInclusion 3).comp axisSpinCLift =
      (unitarySpinCLift hJ₀ (EuclideanSpace.basisFun (Fin 4) ℝ) h₀ h₂).comp
        (stabilizedAxisRotation hJ₀ h₀ h₂) :=
  MonoidHom.ext (realCliffordSpinCFirstInclusion_axisSpinCLift hJ₀ h₀ h₂)

end Comparison

end TauCeti
