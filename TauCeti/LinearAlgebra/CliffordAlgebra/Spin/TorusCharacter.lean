/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import TauCeti.LinearAlgebra.CliffordAlgebra.OrthonormalBasis
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.HalfSpin
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Rotation
-- Private: the commuting of orthogonal bivectors, the square of a bivector and `w + w⁻¹ = 2 Re w`
-- on the circle are used only in proofs.
import TauCeti.Analysis.Complex.Circle.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.VolumeElement.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The torus characters of the half-spin representations of $`\operatorname{Spin}(4)` and
$`\operatorname{Spin}^c(4)`

Let $`V` be an oriented real inner product space of dimension four, $`Q(v) = -\|v\|^2`, and let
$`b = (b_0, b_1, b_2, b_3)` be a positively oriented orthonormal basis. The two coordinate planes
$`\langle b_0, b_1\rangle` and $`\langle b_2, b_3\rangle` give commuting circle subgroups of
$`\operatorname{Spin}(4)` ({name}`CliffordAlgebra.spinCircle`), and hence a two-dimensional torus
{forward}`OrthonormalBasis.spinTorus` $`: U(1) \times U(1) \to \operatorname{Spin}(4)`,
$`(w_1, w_2) \mapsto (\operatorname{Re} w_1 + \operatorname{Im} w_1 b_0 b_1) (\operatorname{Re} w_2 + \operatorname{Im} w_2 b_2 b_3)`.
On $`V`, $`(w_1, w_2)` rotates the two planes by $`w_1^2` and $`w_2^2`. Writing
$`w_j = \exp(i(x_j) / 2)`, the rotation angles $`x_1, x_2` are the weights of the tangent
representation.

On a complex Clifford module $`W`, the chirality element is $`\Gamma = -J_1 J_2` with
$`J_1 = c(b_0) c(b_1)` and $`J_2 = c(b_2) c(b_3)` ({name}`CliffordAlgebra.chirality_eq`). As
$`J_1^2 = -1`, $`J_2 = \varepsilon J_1` on the $`\varepsilon`-eigenspace of $`\Gamma`. Hence on the
positive half-spinors $`W^+` the torus element $`(w_1, w_2)` acts as $`(w_1 w_2, 1)`, and on $`W^-`
as $`(w_1 w_2^{-1}, 1)`. The element $`(w, 1)` acts as
$`\operatorname{Re} w + \operatorname{Im} w J_1`, by $`w` on the line where $`J_1 = i` and by
$`w^{-1}` on the line where $`J_1 = -i`. So the weights of $`W^+` are $`\pm(x_1 + x_2) / 2` and
those of $`W^-` are $`\pm(x_1 - x_2) / 2`. In complex dimension two, the $`\operatorname{Spin}^c(4)`
element $`[(w_1, w_2), z]` has the characters
$`\operatorname{tr} \rho^+ = z (w_1 w_2 + w_1^{-1} w_2^{-1})` and
$`\operatorname{tr} \rho^- = z (w_1 w_2^{-1} + w_1^{-1} w_2)`, so
$`tr \rho^+ - tr \rho^- = z (w_1 - w_1^{-1}) (w_2 - w_2^{-1})`. Under the formal substitution
$`z = \exp \zeta`, $`w_j = \exp (x_j / 2)` of Chern roots, this identity reads
$`\operatorname{ch}(W^+ - W^-) = \exp \zeta \prod_j 2 \sinh(x_j / 2)`, the character input to the
index formula of the $`\operatorname{Spin}^c` Dirac operator. Since $`[(w_1, w_2), z]` acts on
$`\det W^\pm` by $`z^2`, the determinant line has Chern root $`l = 2\zeta`.

## Main definitions

* {forward}`OrthonormalBasis.spinTorus` of $`b` and hQ: the torus homomorphism
  $`U(1) \times U(1) \to \operatorname{Spin}(4)` of the coordinate planes $`\langle b_0, b_1\rangle`
  and $`\langle b_2, b_3\rangle`.

## Main results

* {forward}`OrthonormalBasis.spinTorus_apply`:
  {forward (full := OrthonormalBasis.spinTorus)}`spinTorus` is the product of the two circle
  subgroups.
* {forward}`OrthonormalBasis.spinVectorAction_spinTorus_zero`,
  {forward}`OrthonormalBasis.spinVectorAction_spinTorus_one`,
  {forward}`OrthonormalBasis.spinVectorAction_spinTorus_two` and
  {forward}`OrthonormalBasis.spinVectorAction_spinTorus_three`: $`(w_1, w_2)` rotates
  $`\langle b_0, b_1\rangle` by $`w_1^2` and $`\langle b_2, b_3\rangle` by $`w_2^2`.
* {forward}`CliffordAlgebra.map_ι_mul_ι_two_three_apply`: on the $`\varepsilon`-eigenspace of
  $`\Gamma`, $`c(b_2) c(b_3) = \varepsilon c(b_0) c(b_1)`.
* {forward}`CliffordAlgebra.halfSpinRep_one_spinTorus`,
  {forward}`CliffordAlgebra.halfSpinRep_neg_one_spinTorus`: on $`W^+`, $`(w_1, w_2)` acts as
  $`(w_1 w_2, 1)`, and on $`W^-` as $`(w_1 w_2^{-1}, 1)`.
* {forward}`CliffordAlgebra.halfSpinRep_spinTorus_mk_one`: $`(w, 1)` acts as
  $`\operatorname{Re} w + \operatorname{Im} w c(b_0) c(b_1)`.
* {forward}`CliffordAlgebra.coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_I_smul`,
  {forward}`CliffordAlgebra.coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_neg_I_smul`: the weights
  $`w` and $`w^{-1}` on the eigenlines of $`c(b_0) c(b_1)`.
* {forward}`CliffordAlgebra.trace_halfSpinRep_one_spinTorus`,
  {forward}`CliffordAlgebra.trace_halfSpinRep_neg_one_spinTorus`: the characters of the half-spin
  representations of $`\operatorname{Spin}(4)` on the torus.
* {forward}`CliffordAlgebra.trace_spinCGroupHalfSpinRep_one_mk_spinTorus`,
  {forward}`CliffordAlgebra.trace_spinCGroupHalfSpinRep_neg_one_mk_spinTorus` and
  {forward}`CliffordAlgebra.trace_spinCGroupHalfSpinRep_one_sub_neg_one_mk_spinTorus`: the
  characters of the half-spin representations of $`\operatorname{Spin}^c(4)` and their difference
  $`z (w_1 - w_1^{-1}) (w_2 - w_2^{-1})`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I, §8, Chapter III, §11 and
  Appendix D.
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
-/

public section

noncomputable section

open CliffordAlgebra Module Module.End

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} (b : OrthonormalBasis (Fin 4) ℝ V) (hQ : ∀ v, Q v = -‖v‖ ^ 2)

namespace OrthonormalBasis

include hQ

/-- The circle subgroups of the two coordinate planes commute. -/
private theorem commute_spinCircle (w₁ w₂ : Circle) :
    Commute
      (spinCircle Q (b 0) (b 1) (b.isOrtho_apply hQ (by decide))
        (b.map_apply_mul_map_apply hQ 0 1) w₁)
      (spinCircle Q (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
        (b.map_apply_mul_map_apply hQ 2 3) w₂) := by
  have hJ := (commute_ι_mul_ι_ι_of_isOrtho (b.isOrtho_apply hQ (by decide : (0 : Fin 4) ≠ 2))
    (b.isOrtho_apply hQ (by decide : (1 : Fin 4) ≠ 2))).mul_right
      (commute_ι_mul_ι_ι_of_isOrtho (b.isOrtho_apply hQ (by decide : (0 : Fin 4) ≠ 3))
        (b.isOrtho_apply hQ (by decide : (1 : Fin 4) ≠ 3)))
  refine Subtype.ext ?_
  simp only [Submonoid.coe_mul, coe_spinCircle]
  exact ((Algebra.commute_algebraMap_right _ _).add_right
    ((Algebra.commute_algebraMap_left _ _).add_left ((hJ.smul_right _).smul_left _))).eq

/-- *The torus of $`\operatorname{Spin}(4)` attached to an orthonormal basis* {lean}`b` of a
four-space with $`Q(v) = -\|v\|^2`:
$`(w_1, w_2) \mapsto (\operatorname{Re} w_1 + \operatorname{Im} w_1 b_0 b_1) (\operatorname{Re} w_2 + \operatorname{Im} w_2 b_2 b_3)`,
the product of the commuting circle subgroups of the coordinate planes $`\langle b_0, b_1\rangle`
and $`\langle b_2, b_3\rangle`. -/
def spinTorus : Circle × Circle →* spinGroup Q :=
  (spinCircle Q (b 0) (b 1) (b.isOrtho_apply hQ (by decide))
    (b.map_apply_mul_map_apply hQ 0 1)).noncommCoprod
    (spinCircle Q (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
      (b.map_apply_mul_map_apply hQ 2 3)) (b.commute_spinCircle hQ)

/-- The underlying Clifford element of {name}`spinTorus`. -/
@[simp]
theorem coe_spinTorus_apply (w : Circle × Circle) :
    (b.spinTorus hQ w : CliffordAlgebra Q) =
      (algebraMap ℝ _ (w.1 : ℂ).re + (w.1 : ℂ).im • (ι Q (b 0) * ι Q (b 1))) *
        (algebraMap ℝ _ (w.2 : ℂ).re + (w.2 : ℂ).im • (ι Q (b 2) * ι Q (b 3))) := by
  simp [spinTorus]

/-- {name}`spinTorus` is the product of the circle subgroups of the planes
$`\langle b_0, b_1\rangle` and $`\langle b_2, b_3\rangle`. -/
theorem spinTorus_apply (w : Circle × Circle) :
    b.spinTorus hQ w =
      spinCircle Q (b 0) (b 1) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 0 1) w.1 *
        spinCircle Q (b 2) (b 3) (b.isOrtho_apply hQ (by decide))
          (b.map_apply_mul_map_apply hQ 2 3) w.2 :=
  MonoidHom.noncommCoprod_apply ..

/-- $`(w_1, w_2)` rotates $`b_0` towards $`b_1` by $`w_1^2`. -/
theorem spinVectorAction_spinTorus_zero (w : Circle × Circle) :
    spinVectorAction Q (b.spinTorus hQ w) (b 0) =
      ((w.1 : ℂ) ^ 2).re • b 0 + ((w.1 : ℂ) ^ 2).im • b 1 := by
  rw [spinTorus_apply, spinVectorAction_mul, mul_apply_eq_comp,
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide)),
    spinVectorAction_spinCircle_left]
  simp [hQ, b.orthonormal.1 0, sub_eq_add_neg]

/-- $`(w_1, w_2)` rotates $`b_1` away from $`b_0` by $`w_1^2`. -/
theorem spinVectorAction_spinTorus_one (w : Circle × Circle) :
    spinVectorAction Q (b.spinTorus hQ w) (b 1) =
      ((w.1 : ℂ) ^ 2).re • b 1 - ((w.1 : ℂ) ^ 2).im • b 0 := by
  rw [spinTorus_apply, spinVectorAction_mul, mul_apply_eq_comp,
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide)),
    spinVectorAction_spinCircle_right]
  simp [hQ, b.orthonormal.1 1, sub_eq_add_neg]

/-- $`(w_1, w_2)` rotates $`b_2` towards $`b_3` by $`w_2^2`. -/
theorem spinVectorAction_spinTorus_two (w : Circle × Circle) :
    spinVectorAction Q (b.spinTorus hQ w) (b 2) =
      ((w.2 : ℂ) ^ 2).re • b 2 + ((w.2 : ℂ) ^ 2).im • b 3 := by
  rw [spinTorus_apply, spinVectorAction_mul, mul_apply_eq_comp,
    spinVectorAction_spinCircle_left, map_sub, map_smul, map_smul,
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide)),
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide))]
  simp [hQ, b.orthonormal.1 2, sub_eq_add_neg]

/-- $`(w_1, w_2)` rotates $`b_3` away from $`b_2` by $`w_2^2`. -/
theorem spinVectorAction_spinTorus_three (w : Circle × Circle) :
    spinVectorAction Q (b.spinTorus hQ w) (b 3) =
      ((w.2 : ℂ) ^ 2).re • b 3 - ((w.2 : ℂ) ^ 2).im • b 2 := by
  rw [spinTorus_apply, spinVectorAction_mul, mul_apply_eq_comp,
    spinVectorAction_spinCircle_right, map_add, map_smul, map_smul,
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide)),
    spinVectorAction_spinCircle_of_isOrtho _ _ (b.isOrtho_apply hQ (by decide))
      (b.isOrtho_apply hQ (by decide))]
  simp [hQ, b.orthonormal.1 3, sub_eq_add_neg]

end OrthonormalBasis

namespace CliffordAlgebra

variable [Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4)) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)

section Action

include hQ

omit [Fact (finrank ℝ V = 4)] in
/-- $`(w, 1)` acts on {lean}`W` as $`\operatorname{Re} w + \operatorname{Im} w c(b_0) c(b_1)`. -/
private theorem map_spinTorus_mk_one_apply (w : Circle) (ψ : W) :
    ρ (b.spinTorus hQ (w, 1)) ψ =
      ((w : ℂ).re : ℂ) • ψ + ((w : ℂ).im : ℂ) • ρ (ι Q (b 0) * ι Q (b 1)) ψ := by
  rw [OrthonormalBasis.coe_spinTorus_apply]
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, map_one, zero_smul, add_zero,
    mul_one, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Algebra.algebraMap_eq_smul_one, one_apply_eq_self, ← Complex.coe_smul]

variable {o} (hb : b.toBasis.orientation = o)
include hb

/-- On the {lean}`ε`-eigenspace of $`\Gamma = -c(b_0) c(b_1) c(b_2) c(b_3)`,
$`c(b_2) c(b_3) = \varepsilon c(b_0) c(b_1)`. -/
theorem map_ι_mul_ι_two_three_apply {ε : ℂ} {ψ : W}
    (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) :
    ρ (ι Q (b 2) * ι Q (b 3)) ψ = ε • ρ (ι Q (b 0) * ι Q (b 1)) ψ := by
  rw [mem_eigenspace_iff, chirality_eq o hQ b hb, mul_assoc (ι Q (b 0) * ι Q (b 1)), map_neg,
    map_mul] at hψ
  simp only [LinearMap.neg_apply, mul_apply_eq_comp] at hψ
  -- `J₁² = -1`, so `J₂ ψ = -J₁ (J₁ (J₂ ψ)) = J₁ (ε ψ)`.
  have h₁ (x : W) : ρ (ι Q (b 0) * ι Q (b 1)) (ρ (ι Q (b 0) * ι Q (b 1)) x) = -x := by
    rw [← mul_apply_eq_comp, ← map_mul,
      ι_mul_ι_mul_self_of_isOrtho (b.isOrtho_apply hQ (by decide)), b.map_apply_mul_map_apply hQ]
    simp
  calc ρ (ι Q (b 2) * ι Q (b 3)) ψ
      = ρ (ι Q (b 0) * ι Q (b 1)) (-ρ (ι Q (b 0) * ι Q (b 1)) (ρ (ι Q (b 2) * ι Q (b 3)) ψ)) := by
        rw [map_neg, h₁, neg_neg]
    _ = ε • ρ (ι Q (b 0) * ι Q (b 1)) ψ := by rw [hψ, map_smul]

/-- $`(1, w)` acts on the {lean}`ε`-eigenspace of $`\Gamma` as
$`\operatorname{Re} w + \varepsilon \operatorname{Im} w c(b_0) c(b_1)`. -/
private theorem map_spinTorus_one_mk_apply {ε : ℂ} {ψ : W}
    (hψ : ψ ∈ eigenspace (ρ (chirality Q o)) ε) (w : Circle) :
    ρ (b.spinTorus hQ (1, w)) ψ =
      ((w : ℂ).re : ℂ) • ψ + (ε * (w : ℂ).im) • ρ (ι Q (b 0) * ι Q (b 1)) ψ := by
  rw [OrthonormalBasis.coe_spinTorus_apply]
  simp only [Circle.coe_one, Complex.one_re, Complex.one_im, map_one, zero_smul, add_zero,
    one_mul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Algebra.algebraMap_eq_smul_one, one_apply_eq_self, ← Complex.coe_smul]
  rw [map_ι_mul_ι_two_three_apply b hQ ρ hb hψ, smul_smul, mul_comm]

omit [Fact (finrank ℝ V = 4)] hb in
/-- If $`(1, w_2)` acts on {lean}`ψ` as $`(w, 1)`, then $`(w_1, w_2)` acts on {lean}`ψ` as
$`(w_1 w, 1)`. -/
private theorem map_spinTorus_apply_eq {ψ : W} {w₁ w₂ w : Circle}
    (hw : ρ (b.spinTorus hQ (1, w₂)) ψ = ρ (b.spinTorus hQ (w, 1)) ψ) :
    ρ (b.spinTorus hQ (w₁, w₂)) ψ = ρ (b.spinTorus hQ (w₁ * w, 1)) ψ := by
  have h₁ : b.spinTorus hQ (w₁, w₂) = b.spinTorus hQ (w₁, 1) * b.spinTorus hQ (1, w₂) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
  have h₂ : b.spinTorus hQ (w₁ * w, 1) = b.spinTorus hQ (w₁, 1) * b.spinTorus hQ (w, 1) := by
    rw [← map_mul, Prod.mk_mul_mk, mul_one]
  rw [h₁, h₂, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, hw]

/-- *The torus acts on $`W^+` through the product of its coordinates*: on the positive
half-spinors, $`(w_1, w_2)` acts as $`(w_1 w_2, 1)`. -/
theorem halfSpinRep_one_spinTorus (w₁ w₂ : Circle) :
    halfSpinRep o ρ 1 (b.spinTorus hQ (w₁, w₂)) =
      halfSpinRep o ρ 1 (b.spinTorus hQ (w₁ * w₂, 1)) := by
  ext ψ
  simp only [coe_halfSpinRep_apply]
  refine map_spinTorus_apply_eq b hQ ρ ?_
  rw [map_spinTorus_one_mk_apply b hQ ρ hb ψ.property, map_spinTorus_mk_one_apply, one_mul]

/-- *The torus acts on $`W^-` through the quotient of its coordinates*: on the negative
half-spinors, $`(w_1, w_2)` acts as $`(w_1 w_2^{-1}, 1)`. -/
theorem halfSpinRep_neg_one_spinTorus (w₁ w₂ : Circle) :
    halfSpinRep o ρ (-1) (b.spinTorus hQ (w₁, w₂)) =
      halfSpinRep o ρ (-1) (b.spinTorus hQ (w₁ * w₂⁻¹, 1)) := by
  ext ψ
  simp only [coe_halfSpinRep_apply]
  refine map_spinTorus_apply_eq b hQ ρ ?_
  rw [map_spinTorus_one_mk_apply b hQ ρ hb ψ.property, map_spinTorus_mk_one_apply,
    Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im, Complex.ofReal_neg, neg_one_mul]

end Action

include hQ

/-- $`(w, 1)` acts on each eigenspace of $`\Gamma` as
$`\operatorname{Re} w + \operatorname{Im} w c(b_0) c(b_1)`. -/
theorem halfSpinRep_spinTorus_mk_one (ε : ℂ) (w : Circle) :
    halfSpinRep o ρ ε (b.spinTorus hQ (w, 1)) =
      ((w : ℂ).re : ℂ) • 1 +
        ((w : ℂ).im : ℂ) • evenHalfSpinAction o ρ ε ((even.ι Q).bilin (b 0) (b 1)) := by
  ext ψ
  simp

/-- *The weight {lean}`w`*: $`(w, 1)` acts by {lean}`w` on a half-spinor on which $`c(b_0) c(b_1)`
acts by $`i`. -/
theorem coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_I_smul {ε : ℂ} (w : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) ε}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = Complex.I • (ψ : W)) :
    (halfSpinRep o ρ ε (b.spinTorus hQ (w, 1)) ψ : W) = (w : ℂ) • (ψ : W) := by
  rw [coe_halfSpinRep_apply, map_spinTorus_mk_one_apply, hψ, smul_smul, ← add_smul,
    Complex.re_add_im]

/-- *The weight $`w^{-1}`*: $`(w, 1)` acts by $`w^{-1}` on a half-spinor on which $`c(b_0) c(b_1)`
acts by $`-i`. -/
theorem coe_halfSpinRep_spinTorus_mk_one_apply_of_eq_neg_I_smul {ε : ℂ} (w : Circle)
    {ψ : eigenspace (ρ (chirality Q o)) ε}
    (hψ : ρ (ι Q (b 0) * ι Q (b 1)) ψ = -Complex.I • (ψ : W)) :
    (halfSpinRep o ρ ε (b.spinTorus hQ (w, 1)) ψ : W) = ((w : ℂ))⁻¹ • (ψ : W) := by
  rw [coe_halfSpinRep_apply, map_spinTorus_mk_one_apply, hψ, smul_smul, ← add_smul]
  congr 1
  linear_combination -Circle.coe_add_inv_coe w - Complex.re_add_im (w : ℂ)

variable [FiniteDimensional ℂ W]

/-- The trace of $`(w, 1)` on an eigenspace of $`\Gamma` is $`\operatorname{Re} w` times its
dimension. -/
theorem trace_halfSpinRep_spinTorus_mk_one (ε : ℂ) (w : Circle) :
    LinearMap.trace ℂ _ (halfSpinRep o ρ ε (b.spinTorus hQ (w, 1))) =
      (w : ℂ).re * finrank ℂ (eigenspace (ρ (chirality Q o)) ε) := by
  rw [halfSpinRep_spinTorus_mk_one, map_add, map_smul, map_smul, LinearMap.trace_one,
    trace_evenHalfSpinAction_ι_bilin o ρ ε hQ, b.orthonormal.2 (by decide : (0 : Fin 4) ≠ 1)]
  simp

variable {o} (hb : b.toBasis.orientation = o)
include hb

/-- *The character of $`W^+` on the torus*: $`(w_1, w_2)` has trace
$`\operatorname{Re}(w_1 w_2) \dim W^+`. -/
theorem trace_halfSpinRep_one_spinTorus (w₁ w₂ : Circle) :
    LinearMap.trace ℂ _ (halfSpinRep o ρ 1 (b.spinTorus hQ (w₁, w₂))) =
      ((w₁ : ℂ) * w₂).re * finrank ℂ (eigenspace (ρ (chirality Q o)) 1) := by
  rw [halfSpinRep_one_spinTorus b hQ ρ hb, trace_halfSpinRep_spinTorus_mk_one, Circle.coe_mul]

/-- *The character of $`W^-` on the torus*: $`(w_1, w_2)` has trace
$`\operatorname{Re}(w_1 w_2^{-1}) \dim W^-`. -/
theorem trace_halfSpinRep_neg_one_spinTorus (w₁ w₂ : Circle) :
    LinearMap.trace ℂ _ (halfSpinRep o ρ (-1) (b.spinTorus hQ (w₁, w₂))) =
      ((w₁ : ℂ) * (w₂ : ℂ)⁻¹).re * finrank ℂ (eigenspace (ρ (chirality Q o)) (-1)) := by
  rw [halfSpinRep_neg_one_spinTorus b hQ ρ hb, trace_halfSpinRep_spinTorus_mk_one,
    Circle.coe_mul, Circle.coe_inv]

variable (hQ₀ : Q ≠ 0) (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) 1) = 2)
include h₂

/-- *The character of the positive half-spin representation of $`\operatorname{Spin}^c(4)`* on the
torus: $`[(w_1, w_2), z]` has trace $`z (w_1 w_2 + w_1^{-1} w_2^{-1})` on a two-dimensional $`W^+`.
-/
theorem trace_spinCGroupHalfSpinRep_one_mk_spinTorus (w₁ w₂ z : Circle) :
    LinearMap.trace ℂ _
        (spinCGroupHalfSpinRep o ρ 1 hQ₀ (spinCGroup.mk Q hQ₀ (b.spinTorus hQ (w₁, w₂), z))) =
      (z : ℂ) * ((w₁ : ℂ) * w₂ + (w₁ : ℂ)⁻¹ * (w₂ : ℂ)⁻¹) := by
  rw [spinCGroupHalfSpinRep_mk, spinCHalfSpinRep_apply, map_smul,
    trace_halfSpinRep_one_spinTorus b hQ ρ hb, h₂, smul_eq_mul]
  have hw := Circle.coe_add_inv_coe (w₁ * w₂)
  simp only [Circle.coe_mul] at hw
  push_cast
  linear_combination -(z : ℂ) * hw

/-- *The character of the negative half-spin representation of $`\operatorname{Spin}^c(4)`* on the
torus: $`[(w_1, w_2), z]` has trace $`z (w_1 w_2^{-1} + w_1^{-1} w_2)` on $`W^-`, when $`W^+` is
two-dimensional. -/
theorem trace_spinCGroupHalfSpinRep_neg_one_mk_spinTorus (w₁ w₂ z : Circle) :
    LinearMap.trace ℂ _
        (spinCGroupHalfSpinRep o ρ (-1) hQ₀ (spinCGroup.mk Q hQ₀ (b.spinTorus hQ (w₁, w₂), z))) =
      (z : ℂ) * ((w₁ : ℂ) * (w₂ : ℂ)⁻¹ + (w₁ : ℂ)⁻¹ * w₂) := by
  rw [spinCGroupHalfSpinRep_mk, spinCHalfSpinRep_apply, map_smul,
    trace_halfSpinRep_neg_one_spinTorus b hQ ρ hb, finrank_eigenspace_chirality_neg o ρ, h₂,
    smul_eq_mul]
  have hw := Circle.coe_add_inv_coe (w₁ * w₂⁻¹)
  simp only [Circle.coe_mul, Circle.coe_inv, mul_inv, inv_inv] at hw
  push_cast
  linear_combination -(z : ℂ) * hw

/-- *The character of $`W^+ - W^-` on the torus of $`\operatorname{Spin}^c(4)`*: on two-dimensional
half-spinors, $`tr \rho^+ - tr \rho^- = z (w_1 - w_1^{-1}) (w_2 - w_2^{-1})` at $`[(w_1, w_2), z]`.
-/
theorem trace_spinCGroupHalfSpinRep_one_sub_neg_one_mk_spinTorus (w₁ w₂ z : Circle) :
    LinearMap.trace ℂ _
        (spinCGroupHalfSpinRep o ρ 1 hQ₀ (spinCGroup.mk Q hQ₀ (b.spinTorus hQ (w₁, w₂), z))) -
      LinearMap.trace ℂ _
        (spinCGroupHalfSpinRep o ρ (-1) hQ₀ (spinCGroup.mk Q hQ₀ (b.spinTorus hQ (w₁, w₂), z))) =
      (z : ℂ) * ((w₁ : ℂ) - (w₁ : ℂ)⁻¹) * ((w₂ : ℂ) - (w₂ : ℂ)⁻¹) := by
  rw [trace_spinCGroupHalfSpinRep_one_mk_spinTorus b hQ ρ hb hQ₀ h₂,
    trace_spinCGroupHalfSpinRep_neg_one_mk_spinTorus b hQ ρ hb hQ₀ h₂]
  ring

end CliffordAlgebra
