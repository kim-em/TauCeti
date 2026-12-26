/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.CliffordAlgebra.BaseChange
public import TauCeti.RepresentationTheory.Spin.Polarization.ComplexStructure
public import TauCeti.LinearAlgebra.CliffordAlgebra.BaseChange.Basic
public import TauCeti.RepresentationTheory.Spin.Polarization.DegreeScaling
-- Private: the parity of the real dimension and the structure theorem are used only in the proof
-- of bijectivity.
import TauCeti.Geometry.Symplectic.Finrank
import TauCeti.RepresentationTheory.Spin.Structure
-- Private: the symmetry of the polar form is used only in the proof of the vacuum formula.
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The normalized Fock action of a complex structure

Let $`Q` be a nondegenerate quadratic form on a finite-dimensional real vector space $`V` and $`J`
an almost complex structure preserving $`Q`. The $`i`-eigenspace $`W` of the complexified complex
structure and the $`-i`-eigenspace $`W'` polarize $`Q_{\mathbb{C}}`
({name}`TauCeti.AlmostComplexStructure.spinPolarizationData`), so {name}`TauCeti.spinAction` makes
$`\bigwedge W` a module over the complexified Clifford algebra. On a real vector $`v`, with
$`1 \otimes v = v^{1,0} + v^{0,1}`, this native action is exterior multiplication by $`v^{1,0}` plus
contraction against the polar form $`\operatorname{polar}(Q_{\mathbb{C}})(\cdot, v^{0,1})`.

In the geometric convention $`Q(v) = -g(v, v)` for a metric $`g`, the polar form is
$`-2 g_{\mathbb{C}}`, so the native action is $`\varepsilon(v^{1,0}) - 2 \iota(v^{0,1})`, where
$`\iota` contracts against $`g_{\mathbb{C}}`. Its two halves carry different factors. Conjugating by
the degree scaling $`T` of $`\bigwedge W` by $`\sqrt{2}`, which acts on $`\bigwedge^p W` by
$`\sqrt{2}^p = 2^{p / 2}`, gives the $`\sqrt{2}`-normalized Fock action
$`c(v) = \sqrt{2} (\varepsilon(v^{1,0}) - \iota(v^{0,1}))`, in which both halves carry the factor
$`\sqrt{2}`. This file defines that action and proves the intertwining equation
$`T \circ \operatorname{spinAction}(a) = \operatorname{fockAction}(a) \circ T` together with the
formula for $`c(v)`.

## Main definitions

* {forward}`TauCeti.AlmostComplexStructure.fockAction`: the $`\sqrt{2}`-normalized Fock action.
* {forward}`TauCeti.AlmostComplexStructure.realFockAction`: its restriction to the real Clifford
  algebra {name}`CliffordAlgebra` of $`Q`, making $`\bigwedge W` a complex Clifford module of the
  real space $`(V, Q)`.

## Main results

* {forward}`TauCeti.AlmostComplexStructure.spinAction_ι_one_tmul`: the native action of a real
  vector.
* {forward}`TauCeti.AlmostComplexStructure.degreeScaling_comp_spinAction_eq_fockAction_comp`: the
  degree scaling by $`\sqrt{2}` intertwines the native action with the normalized one.
* {forward}`TauCeti.AlmostComplexStructure.fockAction_bijective`: the normalized action is an
  isomorphism onto the endomorphisms of $`\bigwedge W`.
* {forward}`TauCeti.AlmostComplexStructure.fockAction_ι_one_tmul`: the normalized action of a real
  vector,
  $`c(v) = \sqrt{2} \left(\varepsilon(v^{1,0}) + \tfrac{1}{2} \cdot \text{contraction against } \operatorname{polar}(Q_{\mathbb{C}})(\cdot, v^{0,1})\right)`.
* {forward}`TauCeti.AlmostComplexStructure.fockAction_ι_one_tmul_mul_self`: the Clifford relation
  $`c(v)^2 = Q v`, which is $`-|v|^2 \operatorname{Id}` in the geometric convention.
* {forward}`TauCeti.AlmostComplexStructure.fockAction_ι_coe_W`: a vector of $`W` acts by $`\sqrt{2}`
  times exterior multiplication, and {forward}`TauCeti.AlmostComplexStructure.fockAction_ι_coe_W'`:
  a vector of $`W'` acts by $`1 / \sqrt{2}` times contraction.
* {forward}`TauCeti.AlmostComplexStructure.realFockAction_ι`: a real generator $`\iota Q v` acts by
  $`c(v)`.
* {forward}`TauCeti.AlmostComplexStructure.liftBaseChange_realFockAction`: the normalized Fock
  action is the complex-linear extension {name}`CliffordAlgebra.liftBaseChange` of the real one.
* {forward}`TauCeti.AlmostComplexStructure.realFockAction_ι_mul_ι_apply_apply_one`: on the vacuum,
  $`c(u) c(J u) 1 = i Q(u)`.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_ (1989), Chapter I §5.
-/

public section

open CliffordAlgebra ExteriorAlgebra
open TauCeti.ExteriorAlgebra
open scoped TensorProduct

namespace TauCeti.AlmostComplexStructure

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V] (J : AlmostComplexStructure V)
  {Q : QuadraticForm ℝ V} [FiniteDimensional ℝ V] (hQJ : ∀ v, Q (J v) = Q v)
  (hQ : Q.Nondegenerate)

/-- The rescaled action of a real vector splits into its holomorphic creation part and
antiholomorphic contraction part. -/
theorem scaledSpinAction_ι_one_tmul (r : ℂˣ) (v : V) :
    (J.spinPolarizationData hQJ hQ).scaledSpinAction r
        (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) =
      (r : ℂ) • (J.spinPolarizationData hQJ hQ).wedge
          ⟨J.holomorphicPart v, J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ v⟩ +
        ((r⁻¹ : ℂˣ) : ℂ) • (J.spinPolarizationData hQJ hQ).contract
          ⟨J.antiholomorphicPart v,
            J.antiholomorphicPart_mem_spinPolarizationData_W' hQJ hQ v⟩ := by
  have hW := (J.spinPolarizationData hQJ hQ).scaledSpinAction_ι_coe_W r
    ⟨J.holomorphicPart v, J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ v⟩
  have hW' := (J.spinPolarizationData hQJ hQ).scaledSpinAction_ι_coe_W' r
    ⟨J.antiholomorphicPart v, J.antiholomorphicPart_mem_spinPolarizationData_W' hQJ hQ v⟩
  -- Reduce the subtype coercions before using the common holomorphic decomposition.
  dsimp only at hW hW'
  rw [← J.holomorphicPart_add_antiholomorphicPart v, map_add, map_add, hW, hW']

private noncomputable def sqrtTwoUnit : ℂˣ :=
  Units.mk0 (Real.sqrt 2 : ℂ) (by norm_num)

private theorem coe_sqrtTwoUnit : (sqrtTwoUnit : ℂ) = Real.sqrt 2 := rfl

/-- *The native action of a real vector* on the spinor module $`\bigwedge W` of the polarization by
a complex structure: exterior multiplication by $`v^{1,0}` plus contraction against
$`\operatorname{polar}(Q_{\mathbb{C}})(\cdot, v^{0,1})`. -/
theorem spinAction_ι_one_tmul (v : V) :
    spinAction _ (J.spinPolarizationData hQJ hQ) (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) =
      (J.spinPolarizationData hQJ hQ).wedge
          ⟨J.holomorphicPart v, J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ v⟩ +
        (J.spinPolarizationData hQJ hQ).contract
          ⟨J.antiholomorphicPart v,
            J.antiholomorphicPart_mem_spinPolarizationData_W' hQJ hQ v⟩ := by
  simpa only [SpinPolarizationData.scaledSpinAction_one, inv_one, Units.val_one, one_smul]
    using J.scaledSpinAction_ι_one_tmul hQJ hQ 1 v

/-- *The $`\sqrt{2}`-normalized Fock action* of the complexified Clifford algebra on $`\bigwedge W`:
the conjugate of the native action {name}`TauCeti.spinAction` by the degree scaling of
$`\bigwedge W` by $`\sqrt{2}`. A real vector $`v` acts by
$`\sqrt{2} (\varepsilon(v^{1,0}) - \iota(v^{0,1}))`, where $`\iota` contracts against the
complex-bilinear form $`g_{\mathbb{C}} = -\operatorname{polar}(Q_{\mathbb{C}}) / 2`
({forward}`TauCeti.AlmostComplexStructure.fockAction_ι_one_tmul`). -/
noncomputable def fockAction :
    CliffordAlgebra (Q.baseChange ℂ) →ₐ[ℂ]
      Module.End ℂ (ExteriorAlgebra ℂ (J.spinPolarizationData hQJ hQ).W) :=
  (J.spinPolarizationData hQJ hQ).scaledSpinAction sqrtTwoUnit

/-- The normalized Fock action is the rescaled spinor representation for any unit of value
$`\sqrt{2}`. -/
theorem fockAction_eq_scaledSpinAction {r : ℂˣ} (hr : (r : ℂ) = Real.sqrt 2) :
    J.fockAction hQJ hQ = (J.spinPolarizationData hQJ hQ).scaledSpinAction r := by
  rw [fockAction]
  exact congrArg _ (Units.ext (coe_sqrtTwoUnit.trans hr.symm))

/-- *The degree scaling by $`\sqrt{2}` intertwines the native and the normalized Fock actions*:
$`T \circ \operatorname{spinAction}(a) = \operatorname{fockAction}(a) \circ T`, where $`T`
multiplies $`\bigwedge^p W` by $`\sqrt{2}^p`
({name}`TauCeti.ExteriorAlgebra.degreeScaling_of_mem_exteriorPower`). -/
theorem degreeScaling_comp_spinAction_eq_fockAction_comp {r : ℂˣ}
    (hr : (r : ℂ) = Real.sqrt 2) (a : CliffordAlgebra (Q.baseChange ℂ)) :
    (degreeScaling r).toLinearMap ∘ₗ spinAction _ (J.spinPolarizationData hQJ hQ) a =
      J.fockAction hQJ hQ a ∘ₗ (degreeScaling r).toLinearMap := by
  rw [J.fockAction_eq_scaledSpinAction hQJ hQ hr]
  exact (J.spinPolarizationData hQJ hQ).degreeScaling_comp_spinAction r a

/-- *The normalized Fock action is bijective*: like the native action {name}`TauCeti.spinAction`, of
which it is a conjugate, it identifies the complexified Clifford algebra with the endomorphisms of
$`\bigwedge W`. The dimension of {lean}`V` is even because {lean}`V` carries the complex structure
{lean}`J`.
-/
theorem fockAction_bijective :
    Function.Bijective (J.fockAction hQJ hQ) := by
  have hfock : ⇑(J.fockAction hQJ hQ) =
      (degreeScaling sqrtTwoUnit).toLinearEquiv.conjAlgEquiv ℂ ∘
        spinAction _ (J.spinPolarizationData hQJ hQ) := by
    funext a
    refine LinearMap.ext fun s ↦ ?_
    simp [J.fockAction_eq_scaledSpinAction hQJ hQ coe_sqrtTwoUnit,
      SpinPolarizationData.scaledSpinAction_apply, degreeScaling_symm]
  rw [hfock]
  exact (AlgEquiv.bijective _).comp
    (spinAction_bijective _ (by rw [Module.finrank_baseChange]; exact J.even_finrank_real))

/-- *The normalized Fock action of a real vector*: $`c(v)` is $`\sqrt{2}` times exterior
multiplication by $`v^{1,0}` plus $`\sqrt{2} / 2` times contraction against
$`\operatorname{polar}(Q_{\mathbb{C}})(\cdot, v^{0,1})`. In the geometric convention
$`Q(v) = -g(v, v)` that contraction is $`-2 \iota(v^{0,1})` for the contraction $`\iota` against
$`g_{\mathbb{C}}`, so this is $`c(v) = \sqrt{2} (\varepsilon(v^{1,0}) - \iota(v^{0,1}))`. -/
theorem fockAction_ι_one_tmul (v : V) :
    J.fockAction hQJ hQ (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) =
      (Real.sqrt 2 : ℂ) • ((J.spinPolarizationData hQJ hQ).wedge
          ⟨J.holomorphicPart v, J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ v⟩ +
        (2 : ℂ)⁻¹ • (J.spinPolarizationData hQJ hQ).contract
          ⟨J.antiholomorphicPart v,
            J.antiholomorphicPart_mem_spinPolarizationData_W' hQJ hQ v⟩) := by
  have hsqrt : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hinv : (Real.sqrt 2 : ℂ)⁻¹ = Real.sqrt 2 * 2⁻¹ :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, hsqrt, mul_inv_cancel₀ two_ne_zero])
  rw [J.fockAction_eq_scaledSpinAction hQJ hQ coe_sqrtTwoUnit,
    J.scaledSpinAction_ι_one_tmul hQJ hQ, Units.val_inv_eq_inv_val, coe_sqrtTwoUnit,
    hinv, smul_add, smul_smul]

/-- *The Clifford relation for the normalized Fock action*: $`c(v)^2 = Q v`. In the geometric
convention $`Q(v) = -g(v, v)` this is $`c(v)^2 = -|v|^2 \operatorname{Id}`. -/
theorem fockAction_ι_one_tmul_mul_self (v : V) :
    J.fockAction hQJ hQ (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) *
        J.fockAction hQJ hQ (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) =
      algebraMap ℂ _ (Q v : ℂ) := by
  rw [← map_mul, ι_sq_scalar, AlgHom.commutes, QuadraticForm.baseChange_tmul, mul_one,
    Complex.real_smul, mul_one]

/-- In the normalized Fock action a vector of $`W` acts by $`\sqrt{2}` times exterior
multiplication. -/
@[simp]
theorem fockAction_ι_coe_W (x : (J.spinPolarizationData hQJ hQ).W) :
    J.fockAction hQJ hQ (ι (Q.baseChange ℂ) (x : ℂ ⊗[ℝ] V)) =
      (Real.sqrt 2 : ℂ) • (J.spinPolarizationData hQJ hQ).wedge x := by
  rw [J.fockAction_eq_scaledSpinAction hQJ hQ coe_sqrtTwoUnit,
    SpinPolarizationData.scaledSpinAction_ι_coe_W, coe_sqrtTwoUnit]

/-- In the normalized Fock action a vector of $`W'` acts by $`1 / \sqrt{2}` times contraction. -/
@[simp]
theorem fockAction_ι_coe_W' (y : (J.spinPolarizationData hQJ hQ).W') :
    J.fockAction hQJ hQ (ι (Q.baseChange ℂ) (y : ℂ ⊗[ℝ] V)) =
      (Real.sqrt 2 : ℂ)⁻¹ • (J.spinPolarizationData hQJ hQ).contract y := by
  rw [J.fockAction_eq_scaledSpinAction hQJ hQ coe_sqrtTwoUnit,
    SpinPolarizationData.scaledSpinAction_ι_coe_W', Units.val_inv_eq_inv_val, coe_sqrtTwoUnit]

/-- *The Fock action of the real Clifford algebra*: the normalized Fock action
{name}`TauCeti.AlmostComplexStructure.fockAction` restricted along the canonical map
{lean}`CliffordAlgebra.ofBaseChangeAux : CliffordAlgebra Q → CliffordAlgebra (Q.baseChange ℂ)`,
which sends $`\iota Q v` to $`\iota (1 \otimes v)`. It makes $`\bigwedge W` a complex Clifford
module of the real quadratic space $`(V, Q)`, on which a real vector $`v` acts by
$`c(v) = \sqrt{2} (\varepsilon(v^{1,0}) - \iota(v^{0,1}))`. -/
noncomputable def realFockAction :
    CliffordAlgebra Q →ₐ[ℝ]
      Module.End ℂ (ExteriorAlgebra ℂ (J.spinPolarizationData hQJ hQ).W) :=
  ((J.fockAction hQJ hQ).restrictScalars ℝ).comp (ofBaseChangeAux ℂ Q)

/-- Unfolding lemma for {name}`TauCeti.AlmostComplexStructure.realFockAction`. -/
theorem realFockAction_apply (a : CliffordAlgebra Q) :
    J.realFockAction hQJ hQ a = J.fockAction hQJ hQ (ofBaseChangeAux ℂ Q a) :=
  (rfl)

/-- The normalized Fock action is the complex-linear extension of the real Fock action. -/
theorem liftBaseChange_realFockAction :
    liftBaseChange ℂ Q (J.realFockAction hQJ hQ) = J.fockAction hQJ hQ :=
  ((eq_liftBaseChange_iff Q _ _).2 fun a ↦ (J.realFockAction_apply hQJ hQ a).symm).symm

/-- In the real Fock action a real generator {lean}`ι Q v` acts by the normalized Fock operator
$`c(v)` of $`1 \otimes v`. -/
@[simp]
theorem realFockAction_ι (v : V) :
    J.realFockAction hQJ hQ (ι Q v) = J.fockAction hQJ hQ (ι (Q.baseChange ℂ) ((1 : ℂ) ⊗ₜ v)) := by
  rw [realFockAction_apply, ofBaseChangeAux_ι]

/-- *The Fock operators of {lean}`u` and {lean}`J u` on the vacuum*: $`c(u) c(J u) 1 = i Q(u)` for
the vacuum $`1` of $`\bigwedge W`. -/
theorem realFockAction_ι_mul_ι_apply_apply_one (u : V) :
    J.realFockAction hQJ hQ (ι Q u * ι Q (J u)) 1 = (Complex.I * Q u) • 1 := by
  set P := J.spinPolarizationData hQJ hQ
  have hW : (⟨J.holomorphicPart (J u), J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ _⟩ :
      P.W) = Complex.I • ⟨J.holomorphicPart u,
        J.holomorphicPart_mem_spinPolarizationData_W hQJ hQ u⟩ :=
    Subtype.ext (J.holomorphicPart_apply_apply u)
  have hpolar : QuadraticMap.polar (Q.baseChange ℂ) (J.holomorphicPart u)
      (J.antiholomorphicPart u) = Q u := by
    have h0 : QuadraticMap.polar Q u (J u) = 0 :=
      J.bilinForm_apply_apply_self_eq_zero Q.isSymm_polarBilin (J.polar_apply_apply hQJ) u
    rw [J.polar_holomorphicPart_antiholomorphicPart hQJ, h0, QuadraticMap.polar_self]
    push_cast
    ring
  have hsqrt : (Real.sqrt 2 : ℂ) * Real.sqrt 2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  simp only [map_mul, mul_apply_eq_comp, realFockAction_ι, fockAction_ι_one_tmul,
    LinearMap.smul_apply, LinearMap.add_apply, SpinPolarizationData.wedge_apply,
    SpinPolarizationData.contract_apply, hW, map_smul, mul_one, contractLeft_one, smul_zero,
    add_zero, smul_add, ExteriorAlgebra.ι_sq_zero, contractLeft_ι,
    SpinPolarizationData.pairingEquiv_apply, hpolar, Algebra.algebraMap_eq_smul_one]
  match_scalars
  linear_combination (Complex.I * (Q u : ℂ) / 2) * hsqrt

end TauCeti.AlmostComplexStructure
