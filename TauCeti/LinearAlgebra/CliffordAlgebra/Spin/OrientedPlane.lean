/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Neg
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Rotation
public import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Complex
import TauCeti.Analysis.InnerProductSpace.TwoDim
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.LowRank.Two
import scripts.DocRoles

set_option doc.verso true

/-!
# The Spin group of an oriented Euclidean plane

Let $`V` be an oriented Euclidean plane, with the geometric Clifford convention $`Q(v) = -\|v\|^2`,
so that $`c(v)^2 = -\|v\|^2`. Its volume element $`\omega = c(e_0) c(e_1)`, for any positively
oriented orthonormal basis $`(e_0, e_1)`, squares to $`-1`, and the unit complex number $`z` gives
the element

$`z \mapsto \operatorname{Re} z + \operatorname{Im} z \cdot \omega`,

which for $`z = \exp(i(\theta))` is $`\cos \theta + \sin \theta e_0 e_1`. This is a frame-free
isomorphism of the unit circle onto $`\operatorname{Spin}(V)`
({forward}`Orientation.spinCircleEquiv`). This file pins the characters of the three basic
representations of $`\operatorname{Spin}(V)` in these coordinates.

* *Vectors.* The element $`z` acts on $`V` by multiplication by $`z^2` for the complex structure
  given by the quarter turn $`J` of the orientation:
  $`v \mapsto \operatorname{Re} (z^2) v + \operatorname{Im} (z^2) J v`. In particular
  $`\cos \theta + \sin \theta e_0 e_1` rotates $`V` by the angle $`2\theta`, and the complex line
  $`(V, J)` has weight $`z^2`.
* *Half-spinors.* On every module $`E` over the complexified Clifford algebra, the chirality element
  is $`\Gamma = i c(e_0) c(e_1)` ({name}`CliffordAlgebra.complexVolume`), so $`\omega` acts as
  $`-i\Gamma` and $`z` acts on the positive half-spinors $`E^+ = \{\Gamma = 1\}` by $`z^{-1}` and on
  the negative half-spinors $`E^- = \{\Gamma = -1\}` by $`z`. Thus $`E^+` has weight $`z^{-1}` and
  $`E^-` has weight $`z`. These are the characters behind the isomorphisms $`(S^-)^2 \cong (V, J)`,
  $`(S^+)^2 \cong (V, J)^*` and $`S^- \cong (S^+)^*` for the half-spin lines of the spinor module;
  the isomorphisms themselves are not constructed here.
* *Positive form.* Under the comparison {name}`CliffordAlgebra.spinGroupEquivNeg` of
  $`\operatorname{Spin}(Q)` with the Spin group of the positive definite form $`-Q`, which negates
  bivectors, the element $`\operatorname{Re} z + \operatorname{Im} z \cdot \omega` goes to
  $`\operatorname{Re} z - \operatorname{Im} z \cdot \omega_+`, with $`\omega_+` the volume element
  of $`-Q`; that is, $`\cos \theta + \sin \theta e_0 e_1` goes to
  $`\cos \theta - \sin \theta e_0 e_1`.

Reversing the orientation negates $`\omega`, so it replaces $`z` by $`z^{-1}`
({forward}`Orientation.spinCircle_neg_orientation`), and it interchanges the two half-spinor labels.

These are the pointwise inputs for spin structures on oriented rank-two bundles: a spin lift of an
oriented Euclidean plane bundle is a square root of the corresponding Hermitian line bundle. The
positive-form coordinate isomorphism of $`\operatorname{Spin}(2)` with the circle, as topological
groups, is
{name (scope := "TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Real.Two")}`CliffordAlgebra.realCliffordSpinTwoContinuousMulEquivCircle`;
the isomorphism here is attached to the orientation rather than to coordinates, and uses the
negative form.

## Main definitions

* {forward}`Orientation.spinCircle` applied to $`o` and $`hQ`: the homomorphism
  $`z \mapsto \operatorname{Re} z + \operatorname{Im} z \cdot \omega` from the unit circle to the
  Spin group of an oriented Euclidean plane with $`Q(v) = -\|v\|^2`.
* {forward}`Orientation.spinCircleEquiv` applied to $`o` and $`hQ`: the same map, as an isomorphism
  $`\operatorname{Circle} \simeq_{*} \operatorname{Spin}(Q)`.

## Main results

* {forward}`Orientation.coe_spinCircle` and {forward}`Orientation.spinCircle_eq_spinCircle`: the
  Clifford value of $`z`, and its frame formula
  $`\operatorname{Re} z + \operatorname{Im} z c(e_0) c(e_1)` for every positively oriented
  orthonormal basis.
* {forward}`Orientation.spinVectorAction_spinCircle`: $`z` acts on $`V` by $`z^2` for the complex
  structure $`J`, and {forward}`Orientation.spinVectorAction_spinCircle_exp`: $`\exp(i(\theta))`
  acts as the rotation by $`2\theta`.
* {forward}`Orientation.ofBaseChangeAux_spinCircle`: in the complexified Clifford algebra,
  $`z = \operatorname{Re} z - i \operatorname{Im} z \Gamma`.
* {forward}`Orientation.ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace_one` and
  {forward}`Orientation.ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace_neg_one`: $`z` acts on the
  positive half-spinors by $`z^{-1}` and on the negative ones by $`z`.
* {forward}`Orientation.coe_spinGroupEquivNeg_spinCircle`: the corresponding element for the
  positive form is $`\operatorname{Re} z - \operatorname{Im} z \cdot \omega_+`.
* {forward}`Orientation.spinCircle_neg_orientation`: reversing the orientation inverts the
  parameter.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §2 and §5.
-/

public section

noncomputable section

open Module CliffordAlgebra Module.End
open scoped InnerProductSpace

attribute [local instance] FiniteDimensional.of_fact_finrank_eq_two

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fact (finrank ℝ V = 2)]
  {Q : QuadraticForm ℝ V} (o : Orientation ℝ V (Fin 2)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)

include hQ

/-- *The circle subgroup of the Spin group of an oriented Euclidean plane*, for $`Q(v) = -\|v\|^2`:
the unit complex number $`z` maps to $`\operatorname{Re} z + \operatorname{Im} z \cdot \omega`,
where $`\omega` is the volume element ({forward}`Orientation.coe_spinCircle`). In a positively
oriented orthonormal basis $`(e_0, e_1)` this is
$`\operatorname{Re} z + \operatorname{Im} z c(e_0) c(e_1)`
({forward}`Orientation.spinCircle_eq_spinCircle`). It is an isomorphism onto
$`\operatorname{Spin}(Q)` ({forward}`Orientation.spinCircleEquiv`). -/
def spinCircle : Circle →* spinGroup Q :=
  CliffordAlgebra.spinCircle Q (o.finOrthonormalBasis two_pos Fact.out 0)
    (o.finOrthonormalBasis two_pos Fact.out 1)
    ((o.finOrthonormalBasis two_pos Fact.out).isOrtho_apply hQ (by decide))
    ((o.finOrthonormalBasis two_pos Fact.out).map_apply_mul_map_apply hQ 0 1)

/-- The Clifford value of {lean}`o.spinCircle hQ z` is
$`\operatorname{Re} z + \operatorname{Im} z \cdot \omega`, with $`\omega` the volume element of the
orientation. -/
@[simp]
theorem coe_spinCircle (z : Circle) :
    (o.spinCircle hQ z : CliffordAlgebra Q) =
      algebraMap ℝ _ (z : ℂ).re + (z : ℂ).im • volumeElement Q o := by
  rw [spinCircle, CliffordAlgebra.coe_spinCircle,
    volumeElement_eq_ι_mul_ι o _ (o.finOrthonormalBasis_orientation two_pos Fact.out)
      ((o.finOrthonormalBasis two_pos Fact.out).isOrthoᵢ_associated hQ)]

/-- *Frame formula*: for every positively oriented orthonormal basis $`(e_0, e_1)`, the circle
subgroup of the orientation is the circle subgroup
$`z \mapsto \operatorname{Re} z + \operatorname{Im} z c(e_0) c(e_1)` of the pair $`(e_0, e_1)`. -/
theorem spinCircle_eq_spinCircle {b : OrthonormalBasis (Fin 2) ℝ V}
    (hb : b.toBasis.orientation = o) :
    o.spinCircle hQ = CliffordAlgebra.spinCircle Q (b 0) (b 1) (b.isOrtho_apply hQ (by decide))
      (b.map_apply_mul_map_apply hQ 0 1) := by
  ext z
  rw [coe_spinCircle, CliffordAlgebra.coe_spinCircle,
    volumeElement_eq_ι_mul_ι o b hb (b.isOrthoᵢ_associated hQ)]

/-- Reversing the orientation inverts the parameter of the circle subgroup. -/
@[simp]
theorem spinCircle_neg_orientation (z : Circle) :
    (-o).spinCircle hQ z = o.spinCircle hQ z⁻¹ := by
  apply Subtype.ext
  rw [coe_spinCircle, coe_spinCircle, Circle.coe_inv_eq_conj, volumeElement_neg_orientation]
  simp

/-! ### The action on vectors -/

/-- *The tangent weight*: the circle element {lean}`z` acts on the plane by multiplication by $`z^2`
for the complex structure given by the quarter turn $`J` of the orientation,
$`v \mapsto \operatorname{Re} (z^2) v + \operatorname{Im} (z^2) J v`. -/
theorem spinVectorAction_spinCircle (z : Circle) (v : V) :
    spinVectorAction Q (o.spinCircle hQ z) v =
      ((z : ℂ) ^ 2).re • v + ((z : ℂ) ^ 2).im • o.rightAngleRotation v := by
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  have h : (spinVectorAction Q (o.spinCircle hQ z) : V →ₗ[ℝ] V) =
      ((z : ℂ) ^ 2).re • LinearMap.id + ((z : ℂ) ^ 2).im •
        (o.rightAngleRotation.toLinearEquiv : V →ₗ[ℝ] V) := by
    refine b.toBasis.ext fun i ↦ ?_
    fin_cases i
    · simp [spinCircle_eq_spinCircle o hQ hb, spinVectorAction_spinCircle_left,
        o.rightAngleRotation_basis_zero hb, hQ, b.orthonormal.1 0, sub_eq_add_neg]
    · simp [spinCircle_eq_spinCircle o hQ hb, spinVectorAction_spinCircle_right,
        o.rightAngleRotation_basis_one hb, hQ, b.orthonormal.1 1]
  simpa using LinearMap.congr_fun h v

/-- The circle element $`\exp(i(\theta))`, that is $`\cos \theta + \sin \theta e_0 e_1`, acts on the
plane as the rotation by the angle $`2\theta`. -/
theorem spinVectorAction_spinCircle_exp (θ : ℝ) (v : V) :
    spinVectorAction Q (o.spinCircle hQ (Circle.exp θ)) v = o.rotation (2 * θ : ℝ) v := by
  have h : ((Circle.exp θ : ℂ)) ^ 2 = Complex.exp ((2 * θ : ℝ) * Complex.I) := by
    rw [Circle.coe_exp, ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  rw [spinVectorAction_spinCircle, h, o.rotation_apply, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.Angle.cos_coe, Real.Angle.sin_coe]

/-! ### The action on half-spinors -/

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [Module (CliffordAlgebra (Q.baseChange ℂ)) E]
  [IsScalarTower ℂ (CliffordAlgebra (Q.baseChange ℂ)) E]

/-- In the complexified Clifford algebra the circle element {lean}`z` is
$`\operatorname{Re} z - i \operatorname{Im} z \Gamma`, with $`\Gamma` the chirality element of the
orientation. -/
theorem ofBaseChangeAux_spinCircle (z : Circle) :
    ofBaseChangeAux ℂ Q (o.spinCircle hQ z) =
      ((z : ℂ).re : ℂ) • 1 - (Complex.I * (z : ℂ).im) • complexVolume Q o := by
  rw [coe_spinCircle, map_add, map_smul, AlgHom.commutes, ofBaseChangeAux_volumeElement,
    show (2 + 1) / 2 = 1 by rfl, pow_one, Algebra.algebraMap_eq_smul_one]
  -- Real scalars act on the complexified algebra through `ℝ → ℂ`.
  refine (congrArg₂ (· + ·) (algebraMap_smul ℂ (z : ℂ).re (1 : CliffordAlgebra (Q.baseChange ℂ)))
    (algebraMap_smul ℂ (z : ℂ).im ((-Complex.I) • complexVolume Q o))).symm.trans ?_
  rw [Complex.coe_algebraMap]
  module

/-- The circle element {lean}`z` acts on the {lean}`μ`-eigenspace of $`\Gamma` by
$`\operatorname{Re} z - i \mu \operatorname{Im} z`. -/
private theorem ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace {μ : ℂ} {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace μ) (z : Circle) :
    ofBaseChangeAux ℂ Q (o.spinCircle hQ z) • ψ =
      (((z : ℂ).re : ℂ) - Complex.I * μ * (z : ℂ).im) • ψ := by
  simp only [mem_eigenspace_iff, Algebra.lsmul_coe] at hψ
  rw [ofBaseChangeAux_spinCircle, sub_smul, smul_assoc, one_smul, smul_assoc, hψ, smul_smul]
  module

/-- *The positive half-spinor weight*: the circle element {lean}`z` acts on the positive
half-spinors $`\{\Gamma = 1\}` of every complex Clifford module by $`z^{-1}`. -/
theorem ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace_one {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace 1) (z : Circle) :
    ofBaseChangeAux ℂ Q (o.spinCircle hQ z) • ψ = (z : ℂ)⁻¹ • ψ := by
  rw [ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace o hQ hψ, ← Circle.coe_inv,
    Circle.coe_inv_eq_conj]
  congr 1
  apply Complex.ext <;> simp

/-- *The negative half-spinor weight*: the circle element {lean}`z` acts on the negative
half-spinors $`\{\Gamma = -1\}` of every complex Clifford module by {lean}`z`. -/
theorem ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace_neg_one {ψ : E}
    (hψ : ψ ∈ (Algebra.lsmul ℂ ℂ E (complexVolume Q o)).eigenspace (-1)) (z : Circle) :
    ofBaseChangeAux ℂ Q (o.spinCircle hQ z) • ψ = (z : ℂ) • ψ := by
  rw [ofBaseChangeAux_spinCircle_smul_of_mem_eigenspace o hQ hψ]
  congr 1
  apply Complex.ext <;> simp

/-! ### The positive definite form -/

/-- *The bivector sign*: under the isomorphism {name}`CliffordAlgebra.spinGroupEquivNeg` with the
Spin group of the positive definite form $`-Q`, the circle element
$`\operatorname{Re} z + \operatorname{Im} z \cdot \omega` goes to
$`\operatorname{Re} z - \operatorname{Im} z \cdot \omega_+`, where $`\omega_+` is the volume element
of $`-Q`. Thus $`\cos \theta + \sin \theta e_0 e_1` goes to $`\cos \theta - \sin \theta e_0 e_1`. -/
theorem coe_spinGroupEquivNeg_spinCircle (z : Circle) :
    (spinGroupEquivNeg Q (o.spinCircle hQ z) : CliffordAlgebra (-Q)) =
      algebraMap ℝ _ (z : ℂ).re - (z : ℂ).im • volumeElement (-Q) o := by
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  have hQb : Q (b 0) = -1 := by simp [hQ, b.orthonormal.1 0]
  -- The circle element is the product of `e₀` with `-Re z e₀ + Im z e₁`.
  have hx : (o.spinCircle hQ z : CliffordAlgebra Q) =
      ι Q (b 0) * ι Q (-((z : ℂ).re • b 0) + (z : ℂ).im • b 1) := by
    rw [coe_spinCircle, volumeElement_eq_ι_mul_ι o b hb (b.isOrthoᵢ_associated hQ)]
    simp only [map_add, map_neg, map_smul, mul_add, mul_neg, mul_smul_comm, ι_sq_scalar, hQb]
    simp [Algebra.algebraMap_eq_smul_one]
  have hneg : (QuadraticMap.associated (-Q)).IsOrthoᵢ b.toBasis :=
    LinearMap.isOrthoᵢ_def.2 fun i j hij ↦ by
    rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
      LinearMap.isOrthoᵢ_def.1 (b.isOrthoᵢ_associated hQ) i j hij, neg_zero]
  rw [coe_spinGroupEquivNeg_apply_of_coe_eq_ι_mul_ι Q hx, volumeElement_eq o b hb hneg]
  simp only [map_add, map_neg, map_smul, mul_add, mul_neg, mul_smul_comm, ι_sq_scalar]
  simp [List.finRange_succ, Algebra.algebraMap_eq_smul_one, hQb, sub_eq_add_neg, add_comm]

/-! ### The isomorphism with the circle -/

/-- The circle subgroup is injective. -/
theorem spinCircle_injective : Function.Injective (o.spinCircle hQ) := by
  intro z z' h
  have h' := congrArg ((↑) : spinGroup Q → CliffordAlgebra Q) h
  rw [coe_spinCircle, coe_spinCircle] at h'
  obtain ⟨hre, him⟩ := (algebraMap_add_smul_volumeElement_inj o two_ne_zero).1 h'
  exact Circle.ext (Complex.ext hre him)

/-- Every element of the Spin group of the plane is $`r + s \omega` with $`r^2 + s^2 = 1`. -/
private theorem exists_coe_eq_algebraMap_add_smul_volumeElement (x : spinGroup Q) :
    ∃ r s : ℝ, r ^ 2 + s ^ 2 = 1 ∧
      (x : CliffordAlgebra Q) = algebraMap ℝ _ r + s • volumeElement Q o := by
  let b := o.finOrthonormalBasis two_pos Fact.out
  have hb : b.toBasis.orientation = o := o.finOrthonormalBasis_orientation two_pos Fact.out
  have hQb : Q (b 0) = -1 := by simp [hQ, b.orthonormal.1 0]
  let _ : Invertible (Q (b 0)) := invertibleOfNonzero (by rw [hQb]; norm_num)
  obtain ⟨w, hw⟩ := (mem_even_iff_exists_ι_mul_ι_of_finrank_eq_two Q Fact.out (b 0)).1
    (spinGroup.mem_even x.property)
  -- Expand `w` in the basis: `e₀ (α e₀ + β e₁) = -α + β ω`.
  have hxω : (x : CliffordAlgebra Q) =
      algebraMap ℝ _ (-⟪b 0, w⟫_ℝ) + ⟪b 1, w⟫_ℝ • volumeElement Q o := by
    conv_lhs => rw [hw, ← b.sum_repr' w, Fin.sum_univ_two]
    rw [volumeElement_eq_ι_mul_ι o b hb (b.isOrthoᵢ_associated hQ)]
    simp only [map_add, map_smul, mul_add, mul_smul_comm, ι_sq_scalar, hQb]
    simp [Algebra.algebraMap_eq_smul_one]
  refine ⟨-⟪b 0, w⟫_ℝ, ⟪b 1, w⟫_ℝ, ?_, hxω⟩
  -- The spinor norm `x x⋆ = r² + s²` is one.
  have hn := spinGroup.mul_star_self_of_mem x.property
  rw [hxω, algebraMap_add_smul_volumeElement_mul_star_self o hQ (by decide),
    ← map_one (algebraMap ℝ (CliffordAlgebra Q))] at hn
  exact (algebraMap ℝ (CliffordAlgebra Q)).injective hn

/-- The circle subgroup is onto the Spin group of the plane. -/
theorem spinCircle_surjective : Function.Surjective (o.spinCircle hQ) := by
  intro x
  obtain ⟨r, s, hrs, hx⟩ := exists_coe_eq_algebraMap_add_smul_volumeElement o hQ x
  let z : Circle := ⟨r + s * Complex.I, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_add_mul_I, hrs, Real.sqrt_one])⟩
  refine ⟨z, Subtype.ext ?_⟩
  rw [coe_spinCircle, hx]
  simp [z]

/-- *The Spin group of an oriented Euclidean plane is the circle*: for $`Q(v) = -\|v\|^2`, the map
$`z \mapsto \operatorname{Re} z + \operatorname{Im} z \cdot \omega` is an isomorphism from the unit
circle onto $`\operatorname{Spin}(Q)`. -/
def spinCircleEquiv : Circle ≃* spinGroup Q :=
  MulEquiv.ofBijective (o.spinCircle hQ) ⟨o.spinCircle_injective hQ, o.spinCircle_surjective hQ⟩

@[simp]
theorem spinCircleEquiv_apply (z : Circle) : o.spinCircleEquiv hQ z = o.spinCircle hQ z :=
  (rfl)

end Orientation
