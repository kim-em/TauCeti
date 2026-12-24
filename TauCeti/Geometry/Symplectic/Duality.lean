/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Topology.Algebra.Module.BilinearForm
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import scripts.DocRoles

set_option doc.verso true

/-!
# Contraction with a symplectic form

On a finite-dimensional real normed space, contraction with a symplectic form is an
invertible continuous linear map to the continuous dual. This identifies covectors with
vectors and allows the contraction equation in Moser's deformation argument to be solved
using the continuous-linear-map inverse. The symplectic pairing of two continuous maps is
continuous, that of two maps of class $`C^n` is of class $`C^n`, and that of two differentiable
curves satisfies the product rule. The pairing is bounded by the operator norm of the form, and
the continuous bilinear map minus its transpose is twice the form.

## Main declarations

* {forward}`TauCeti.SymplecticForm.flatEquiv`: the isomorphism
  $`\omega^\flat : v \mapsto \omega(v, \cdot)` of $`V` with its continuous dual.
* {forward}`TauCeti.SymplecticForm.rightDualEquiv`: the isomorphism $`v \mapsto \omega(\cdot, v)` of
  a finite-dimensional symplectic vector space with its algebraic dual.
* {forward}`TauCeti.SymplecticForm.leftAdjointL`: the $`\omega`-transpose $`L \mapsto L^T` of
  endomorphisms, $`\omega(L^T(v), w) = \omega(v, L(w))`, Mathlib's
  {name}`LinearMap.BilinForm.leftAdjointOfNondegenerate` for $`\omega` as a continuous linear map in
  $`L`.
* {forward}`TauCeti.SymplecticForm.leftAdjointL_mul`,
  {forward}`TauCeti.SymplecticForm.leftAdjointL_one`: the $`\omega`-transpose reverses products and
  fixes the identity.
* {forward}`TauCeti.SymplecticForm.leftAdjointRingHom`: the $`\omega`-transpose as a ring
  homomorphism into the opposite ring.
* {forward}`TauCeti.SymplecticForm.leftAdjointL_exp`: the $`\omega`-transpose commutes with the
  exponential.
* {forward}`TauCeti.SymplecticForm.Invariant.leftAdjointL_eq_neg`: a complex structure preserving
  $`\omega` has $`\omega`-transpose $`-J`.

See McDuff--Salamon, _Introduction to Symplectic Topology_, Section 3.2.
-/

public section

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Contraction with a finite-dimensional symplectic form is an isomorphism to the
continuous dual. -/
@[simp]
theorem isInvertible_toContinuousBilinearMap (ω : SymplecticForm V) :
    ω.toBilinForm.toContinuousBilinearMap.IsInvertible :=
  TauCeti.isInvertible_toContinuousBilinearMap_iff_separatingLeft.mpr
    ω.nondegenerate.1

section Continuity

variable {X : Type*} [TopologicalSpace X] {p q : X → V} {s : Set X}

/-- The symplectic pairing of two maps continuous on a set is continuous on that set. -/
theorem continuousOn_apply_comp (ω : SymplecticForm V) (hp : ContinuousOn p s)
    (hq : ContinuousOn q s) : ContinuousOn (fun z ↦ ω (p z) (q z)) s := by
  simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply] using
    ContinuousOn.clm_apply (ω.toBilinForm.toContinuousBilinearMap.continuous.comp_continuousOn hp)
      hq

/-- The symplectic pairing of two continuous maps is continuous. -/
theorem continuous_apply_comp (ω : SymplecticForm V) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun z ↦ ω (p z) (q z) :=
  continuousOn_univ.mp <| ω.continuousOn_apply_comp hp.continuousOn hq.continuousOn

end Continuity

/-- A symplectic form on a finite-dimensional space is bounded by the operator norm of its
continuous bilinear map: $`|\omega(v, w)| \le \|\omega\| \|v\| \|w\|`. -/
theorem abs_apply_le_opNorm_mul_norm_mul_norm (ω : SymplecticForm V) (v w : V) :
    |ω v w| ≤ ‖ω.toBilinForm.toContinuousBilinearMap‖ * ‖v‖ * ‖w‖ := by
  simpa only [LinearMap.toContinuousBilinearMap_apply, Real.norm_eq_abs] using
    ω.toBilinForm.toContinuousBilinearMap.le_opNorm₂ v w

/-- The continuous bilinear map of a symplectic form minus its transpose is twice the form:
$`\omega(x, y) - \omega(y, x) = 2 \omega(x, y)`. This is the integrand of the Green formulas for
symplectic area. -/
theorem toContinuousBilinearMap_sub_swap (ω : SymplecticForm V) (x y : V) :
    ω.toBilinForm.toContinuousBilinearMap x y - ω.toBilinForm.toContinuousBilinearMap y x =
      2 * ω x y := by
  rw [LinearMap.toContinuousBilinearMap_apply, LinearMap.toContinuousBilinearMap_apply,
    ← ω.isAlt.neg_eq x y]
  ring

/-- The product rule for the symplectic pairing of two curves. -/
theorem hasDerivAt_apply_comp (ω : SymplecticForm V) {p q : ℝ → V} {p' q' : V} {t : ℝ}
    (hp : HasDerivAt p p' t) (hq : HasDerivAt q q' t) :
    HasDerivAt (fun t ↦ ω (p t) (q t)) (ω p' (q t) + ω (p t) q') t := by
  simpa only [LinearMap.toContinuousBilinearMap_apply, add_comm] using
    ω.toBilinForm.toContinuousBilinearMap.hasDerivAt_of_bilinear (fun _ ↦ hp) (fun _ ↦ hq)

/-- The symplectic pairing of two maps of class $`C^n` at a point is of class $`C^n` there. -/
theorem contDiffAt_apply_comp (ω : SymplecticForm V) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p q : E → V} {x : E} {n : WithTop ℕ∞} (hp : ContDiffAt ℝ n p x)
    (hq : ContDiffAt ℝ n q x) : ContDiffAt ℝ n (fun z ↦ ω (p z) (q z)) x := by
  simpa only [Function.comp_apply, LinearMap.toContinuousBilinearMap_apply] using
    (ω.toBilinForm.toContinuousBilinearMap.contDiff.contDiffAt.comp x hp).clm_apply hq

/-- For a $`C^n` family {lean}`D` of linear maps into {lean}`V`, such as the derivatives of a
$`C^{n+1}` map, and a fixed vector {lean}`v`, the linear functions $`\omega(D(x) v, \cdot)` form a
$`C^n` function of $`(x, y)`. -/
theorem contDiffAt_apply_clm_apply (ω : SymplecticForm V) {X W : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] {D : X → W →L[ℝ] V} {x : X}
    (v : W) (y : V) {n : WithTop ℕ∞} (hD : ContDiffAt ℝ n D x) :
    ContDiffAt ℝ n (fun p : X × V ↦ ω (D p.1 v) p.2) (x, y) :=
  ω.contDiffAt_apply_comp ((hD.clm_apply contDiffAt_const).comp (x, y) contDiffAt_fst)
    contDiffAt_snd

/-! ### Covectors as vectors through $`\omega` -/

/-- The isomorphism $`\omega^\flat : v \mapsto \omega(v, \cdot)` of a finite-dimensional symplectic
vector space with its continuous dual. -/
noncomputable def flatEquiv (ω : SymplecticForm V) : V ≃L[ℝ] (V →L[ℝ] ℝ) :=
  ((ω.toBilinForm.toDual ω.nondegenerate).trans
    LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

@[simp]
theorem flatEquiv_apply (ω : SymplecticForm V) (v w : V) : ω.flatEquiv v w = ω v w := by
  simp [flatEquiv, LinearMap.BilinForm.toDual_def]

@[simp]
theorem apply_flatEquiv_symm_apply (ω : SymplecticForm V) (φ : V →L[ℝ] ℝ) (w : V) :
    ω (ω.flatEquiv.symm φ) w = φ w := by
  rw [← flatEquiv_apply, ContinuousLinearEquiv.apply_symm_apply]

/-- As a continuous linear map, $`\omega^\flat` is the contraction map
{lean}`ω.toBilinForm.toContinuousBilinearMap`. -/
theorem coe_flatEquiv (ω : SymplecticForm V) :
    (ω.flatEquiv : V →L[ℝ] (V →L[ℝ] ℝ)) = ω.toBilinForm.toContinuousBilinearMap := by
  ext v w
  simp

/-- As a continuous linear map, $`(\omega^\flat)^{-1}` is the inverse
{lean}`ω.toBilinForm.toContinuousBilinearMap.inverse` used to define Hamiltonian vector fields. -/
theorem coe_flatEquiv_symm (ω : SymplecticForm V) :
    (ω.flatEquiv.symm : (V →L[ℝ] ℝ) →L[ℝ] V) =
      ω.toBilinForm.toContinuousBilinearMap.inverse := by
  rw [← coe_flatEquiv, ContinuousLinearMap.inverse_equiv]

/-- $`\|\varphi\|^2 \le \|\omega^\flat\|^2 \, \|(\omega^\flat)^{-1}(\varphi)\|^2`. -/
theorem norm_sq_le_norm_flatEquiv_sq_mul_norm_flatEquiv_symm_apply_sq (ω : SymplecticForm V)
    (φ : V →L[ℝ] ℝ) :
    ‖φ‖ ^ 2 ≤ ‖(ω.flatEquiv : V →L[ℝ] (V →L[ℝ] ℝ))‖ ^ 2 * ‖ω.flatEquiv.symm φ‖ ^ 2 := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa using (ω.flatEquiv : V →L[ℝ] (V →L[ℝ] ℝ)).le_opNorm (ω.flatEquiv.symm φ)

/-- $`\|(\omega^\flat)^{-1}(\varphi)\|^2 \le \|(\omega^\flat)^{-1}\|^2 \, \|\varphi\|^2`. -/
theorem norm_flatEquiv_symm_apply_sq_le (ω : SymplecticForm V) (φ : V →L[ℝ] ℝ) :
    ‖ω.flatEquiv.symm φ‖ ^ 2 ≤ ‖(ω.flatEquiv.symm : (V →L[ℝ] ℝ) →L[ℝ] V)‖ ^ 2 * ‖φ‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((ω.flatEquiv.symm : _ →L[ℝ] V).le_opNorm φ) 2

/-- The derivative of the vector field $`(\omega^\flat)^{-1} \circ \eta` is $`(\omega^\flat)^{-1}`
of the derivative of the covector field {lean}`η`. -/
theorem fderiv_flatEquiv_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : SymplecticForm V) (η : E → V →L[ℝ] ℝ) (z v : E) :
    fderiv ℝ (fun w ↦ ω.flatEquiv.symm (η w)) z v = ω.flatEquiv.symm (fderiv ℝ η z v) := by
  rw [← Function.comp_def ω.flatEquiv.symm η, ContinuousLinearEquiv.comp_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]

omit [FiniteDimensional ℝ V] in
/-- Two endomorphisms that pair in the same way under {lean}`ω` are equal. -/
theorem continuousLinearMap_ext_of_apply_eq (ω : SymplecticForm V) {L L' : V →L[ℝ] V}
    (h : ∀ v w, ω (L v) w = ω (L' v) w) : L = L' :=
  ContinuousLinearMap.coe_injective
    (ω.toBilinForm.compLeft_injective ω.nondegenerate (LinearMap.BilinForm.ext h))

section AlgebraicDual

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
  (ω : SymplecticForm W)

/-- The isomorphism $`v \mapsto \omega(\cdot, v)` of a finite-dimensional symplectic vector space
with its algebraic dual, contraction of {lean}`ω` in the second slot. It is the algebraic
counterpart, in the other slot, of the contraction $`\omega^\flat`
({name}`TauCeti.SymplecticForm.flatEquiv`).
-/
noncomputable def rightDualEquiv : W ≃ₗ[ℝ] Module.Dual ℝ W :=
  ω.toBilinForm.flip.toDual ω.nondegenerate.flip

/-- The covector {lean}`ω.rightDualEquiv v` is $`\omega(\cdot, v)`. -/
theorem rightDualEquiv_apply (v : W) : ω.rightDualEquiv v = ω.toBilinForm.flip v :=
  LinearMap.ext fun _ ↦ LinearMap.BilinForm.toDual_def _

/-- The covector {lean}`ω.rightDualEquiv v` evaluates at {lean}`w` to {lean}`ω w v`. -/
@[simp]
theorem rightDualEquiv_apply_apply (v w : W) : ω.rightDualEquiv v w = ω w v := by
  rw [rightDualEquiv_apply, LinearMap.BilinForm.flip_apply]

/-- The vector {lean}`ω.rightDualEquiv.symm α` represents {lean}`α` through $`\omega(\cdot, -)`. -/
@[simp]
theorem apply_rightDualEquiv_symm_apply (α : Module.Dual ℝ W) (w : W) :
    ω w (ω.rightDualEquiv.symm α) = α w := by
  rw [← rightDualEquiv_apply_apply, LinearEquiv.apply_symm_apply]

end AlgebraicDual

/-! ### The $`\omega`-transpose -/

private theorem apply_leftAdjointOfNondegenerate_apply (ω : SymplecticForm V) (L : V →L[ℝ] V)
    (v w : V) :
    ω (ω.toBilinForm.leftAdjointOfNondegenerate ω.nondegenerate (L : V →ₗ[ℝ] V) v) w =
      ω v (L w) :=
  ω.toBilinForm.isAdjointPairLeftAdjointOfNondegenerate ω.nondegenerate _ v w

/-- The {lean}`ω`-transpose $`L \mapsto L^T` of endomorphisms, Mathlib's
{name}`LinearMap.BilinForm.leftAdjointOfNondegenerate` for {lean}`ω`, as a continuous linear map in
$`L`. It is characterized by $`\omega(L^T(v), w) = \omega(v, L(w))`
({forward}`apply_leftAdjointL_apply`). -/
noncomputable def leftAdjointL (ω : SymplecticForm V) : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun L ↦ LinearMap.toContinuousLinearMap
        (ω.toBilinForm.leftAdjointOfNondegenerate ω.nondegenerate (L : V →ₗ[ℝ] V))
      map_add' := fun L L' ↦ ω.continuousLinearMap_ext_of_apply_eq fun v w ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', add_apply, map_add, LinearMap.add_apply,
          apply_leftAdjointOfNondegenerate_apply]
      map_smul' := fun c L ↦ ω.continuousLinearMap_ext_of_apply_eq fun v w ↦ by
        simp only [LinearMap.coe_toContinuousLinearMap', smul_apply, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, apply_leftAdjointOfNondegenerate_apply] }

/-- The {lean}`ω`-transpose of {lean}`L` is Mathlib's
{name}`LinearMap.BilinForm.leftAdjointOfNondegenerate` of {lean}`L` for {lean}`ω`, as a continuous
linear map. This holds by definition of {name}`leftAdjointL`. -/
theorem leftAdjointL_apply (ω : SymplecticForm V) (L : V →L[ℝ] V) :
    ω.leftAdjointL L = LinearMap.toContinuousLinearMap
      (ω.toBilinForm.leftAdjointOfNondegenerate ω.nondegenerate (L : V →ₗ[ℝ] V)) := by
  rw [leftAdjointL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

@[simp]
theorem apply_leftAdjointL_apply (ω : SymplecticForm V) (L : V →L[ℝ] V) (v w : V) :
    ω (ω.leftAdjointL L v) w = ω v (L w) := by
  rw [leftAdjointL_apply, LinearMap.coe_toContinuousLinearMap',
    apply_leftAdjointOfNondegenerate_apply]

/-- The {lean}`ω`-transpose reverses products: $`(L M)^T = M^T L^T`. -/
@[simp]
theorem leftAdjointL_mul (ω : SymplecticForm V) (L M : V →L[ℝ] V) :
    ω.leftAdjointL (L * M) = ω.leftAdjointL M * ω.leftAdjointL L :=
  ω.continuousLinearMap_ext_of_apply_eq fun v w ↦ by simp

/-- The {lean}`ω`-transpose of the identity is the identity. -/
@[simp]
theorem leftAdjointL_one (ω : SymplecticForm V) : ω.leftAdjointL 1 = 1 :=
  ω.continuousLinearMap_ext_of_apply_eq fun v w ↦ by simp

/-- The {lean}`ω`-transpose $`L \mapsto L^T` as a ring homomorphism into the opposite ring: it is
additive, reverses products ({name}`TauCeti.SymplecticForm.leftAdjointL_mul`) and fixes the identity
({name}`TauCeti.SymplecticForm.leftAdjointL_one`). -/
noncomputable def leftAdjointRingHom (ω : SymplecticForm V) :
    (V →L[ℝ] V) →+* (V →L[ℝ] V)ᵐᵒᵖ where
  toFun L := MulOpposite.op (ω.leftAdjointL L)
  map_one' := by simp
  map_mul' L M := by simp
  map_zero' := by simp
  map_add' L M := by simp

/-- The ring homomorphism {name}`TauCeti.SymplecticForm.leftAdjointRingHom` sends {lean}`L` to
$`L^T`. -/
@[simp]
theorem leftAdjointRingHom_apply (ω : SymplecticForm V) (L : V →L[ℝ] V) :
    ω.leftAdjointRingHom L = MulOpposite.op (ω.leftAdjointL L) :=
  (rfl)

section Exponential

open NormedSpace

attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- The {lean}`ω`-transpose commutes with the exponential: $`(\exp L)^T = \exp (L^T)`. -/
theorem leftAdjointL_exp (ω : SymplecticForm V) (L : V →L[ℝ] V) :
    ω.leftAdjointL (exp L) = exp (ω.leftAdjointL L) := by
  have h := map_exp ω.leftAdjointRingHom
    (MulOpposite.continuous_op.comp ω.leftAdjointL.continuous) L
  rw [leftAdjointRingHom_apply, leftAdjointRingHom_apply, exp_op] at h
  exact MulOpposite.op_injective h

end Exponential

/-- For a complex structure {lean}`J` preserving {lean}`ω`, the {lean}`ω`-transpose of {lean}`J` is
$`-J`. -/
theorem Invariant.leftAdjointL_eq_neg {ω : SymplecticForm V} {J : AlmostComplexStructure V}
    (hJ : ω.Invariant J) :
    ω.leftAdjointL J.toLinearMap.toContinuousLinearMap = -J.toLinearMap.toContinuousLinearMap :=
  ω.continuousLinearMap_ext_of_apply_eq fun v w ↦ by simp [hJ.apply_apply_eq_neg]

end TauCeti.SymplecticForm
