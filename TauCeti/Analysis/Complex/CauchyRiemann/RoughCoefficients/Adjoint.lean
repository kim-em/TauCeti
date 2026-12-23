/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Weak
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.Local.ChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal adjoint of a real Cauchy–Riemann operator as a Cauchy–Riemann operator

Let $`\Omega \subseteq \mathbb{C}` be open, write $`z = s + i t`, and let $`V` be a real Hilbert
space (finite-dimensional in the applications). The real Cauchy–Riemann operator
$`D \varphi = \partial_s \varphi + J \partial_t \varphi + S \varphi` with Sobolev coefficients has
formal adjoint
$`D^* \eta = -\partial_s \eta - J^T \partial_t \eta - (\partial_t J)^T \eta + S^T \eta`, an operator
of $`\partial`-type: the sign of $`\partial_s` is reversed. Precomposing with the reflection
$`\rho(z) = -\operatorname{conj}(z)`, that is $`(s, t) \mapsto (-s, t)`, turns it back into an
operator of the form $`\partial_s + J' \partial_t + S'`, with

* $`J' z = -(J (\rho z))^T`,
* $`S'(z) = (S(\rho(z)))^T - (\partial_t J(\rho(z)))^T`,
* $`DJ'(z, v) = -(DJ(\rho(z), \rho(v)))^T`, the weak derivative of $`J'` by the chain rule.

The defining identity is $`D'^* (\varphi \circ \rho) = (D \varphi) \circ \rho`
({forward}`TauCeti.crFormalAdjoint_crReflectedAdjoint`): the term $`-(\partial_t J')^T` of $`D'^*`
is $`\partial_t J \circ \rho`, and the correction $`-(\partial_t J)^T` in $`S'` cancels it. Since
$`\rho` preserves Lebesgue measure, a locally $`L^q` field $`\eta` satisfies
$`\int \langle D \varphi, \eta \rangle = \int \langle \varphi, \zeta \rangle` for every test
function $`\varphi` on $`\Omega` exactly when $`\eta \circ \rho` is a weak solution of
$`D' (\eta \circ \rho) = \zeta \circ \rho` on $`\rho^{-1} \Omega` in the sense of
{name}`TauCeti.IsWeakCRSolution`. In particular an element annihilating the range of $`D` on test
functions is, after reflection, a weak solution of a homogeneous real Cauchy–Riemann equation with
Sobolev coefficients. Interior regularity for such equations needs more than Sobolev coefficients:
$`V` finite-dimensional, $`J'^2 = -1` (equivalent to $`J^2 = -1` at the reflected point, by
{forward}`TauCeti.crReflectedAdjointCoeff_mul_self_eq_neg_one_iff`) and exponent conditions such as
$`p > 2`. When these hold, that regularity theory applies to the reflected element. The reflection
$`\rho` preserves the closed upper half-plane, which is what makes it suitable for boundary problems
as well.

## Main declarations

* {forward}`TauCeti.crReflectedAdjointCoeff`, {forward}`TauCeti.crReflectedAdjointDeriv`,
  {forward}`TauCeti.crReflectedAdjointZeroth`: the coefficients $`J'`, $`DJ'` and $`S'`.
* {forward}`TauCeti.fderiv_crReflectedAdjointCoeff`: $`DJ'` is the derivative of $`J'` when $`DJ` is
  that of $`J`; {forward}`TauCeti.crReflectedAdjointCoeff_crReflectedAdjointCoeff` and its
  companions: the reflected adjoint is an involution on coefficient triples.
* {forward}`TauCeti.crFormalAdjoint_crReflectedAdjoint`:
  $`D'^* (\varphi \circ \rho) = (D \varphi) \circ \rho`.
* {forward}`TauCeti.HasWeakFDerivOn.crReflectedAdjoint`,
  {forward}`TauCeti.MemWkpLoc.crReflectedAdjointCoeff`,
  {forward}`ContDiffOn.crReflectedAdjointCoeff` and their analogues for $`DJ'` and $`S'`: weak
  derivatives, local Sobolev classes of every order and smoothness transfer to the reflected
  coefficients.
* {forward}`TauCeti.IsSobolevCRCoefficients.crReflectedAdjoint`: Sobolev coefficients transfer to
  $`(J', DJ', S')` on every open set mapped into $`\Omega` by $`\rho`.
* {forward}`TauCeti.crReflectedAdjointCoeff_mul_self_eq_neg_one_iff`: $`J'^2 = -1` exactly when
  $`J^2 = -1` at the reflected point;
  {forward}`TauCeti.crReflectedAdjointCoeff_eq_of_adjoint_mul_self`: $`J' = J \circ \rho` for
  orthogonal complex structures $`J`.
* The weak equation for the adjoint, after reflection:
  {forward (full := TauCeti.IsSobolevCRCoefficients.forall_integral_inner_eq_iff_isWeakCRSolution_crReflectedAdjoint)}`IsSobolevCRCoefficients.forall_integral_inner_eq_iff_isWeakCRSolution_crReflectedAdjoint`;
  {forward}`TauCeti.IsSobolevCRCoefficients.forall_integral_inner_eq_zero_iff` is its homogeneous
  case, the annihilator of the range.
* {forward}`TauCeti.crReflectedAdjointCoeff_mul_I`,
  {forward}`TauCeti.integral_inner_fderiv_add_I_mul_fderiv_conj_eq_zero`: for $`J = i` the reflected
  coefficient is $`i` again, and $`\eta = \operatorname{conj}` annihilates the range of
  $`\partial_s + i \partial_t`, since $`\eta \circ \rho = -id` is holomorphic.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Appendix C.1 and the proof of Theorem C.2.3.
-/

public noncomputable section

open MeasureTheory TopologicalSpace Complex Set
open scoped InnerProductSpace ComplexConjugate Distributions ENNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {Ω Ω' : Opens ℂ} {p q : ℝ≥0∞}
  {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V}

local notation "ρ" => Complex.negConjLIE.toContinuousLinearEquiv

/-- The Hilbert adjoint on {lean}`V →L[ℝ] V`, as a real-linear equivalence. -/
private def adjointCLE : (V →L[ℝ] V) ≃L[ℝ] V →L[ℝ] V :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).toContinuousLinearEquiv

private theorem adjointCLE_apply (A : V →L[ℝ] V) :
    adjointCLE A = ContinuousLinearMap.adjoint A := by
  simp [adjointCLE]

/-- The reflection {lean}`fun z : ℂ ↦ -conj z` preserves Lebesgue integrals. -/
private theorem integral_comp_negConj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℂ → E) : ∫ z, g (-conj z) = ∫ z, g z := by
  simpa using Complex.setIntegral_preimage_negConj g Set.univ

/-! ### The reflected adjoint coefficients -/

/-- The coefficient $`J'(z) = -(J(-\operatorname{conj}(z)))^T` of the reflected formal adjoint of
$`\partial_s + J \partial_t + S`, with $`{}^T` the Hilbert adjoint. -/
def crReflectedAdjointCoeff (J : ℂ → V →L[ℝ] V) (z : ℂ) : V →L[ℝ] V :=
  -ContinuousLinearMap.adjoint (J (-conj z))

/-- The weak derivative $`DJ'(z, v) = -(DJ(-\operatorname{conj}(z), -\operatorname{conj}(v)))^T` of
the reflected adjoint coefficient {name}`TauCeti.crReflectedAdjointCoeff` of $`J`, by the chain rule
from a weak derivative {lean}`DJ` of $`J`. -/
def crReflectedAdjointDeriv (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (z : ℂ) : ℂ →L[ℝ] V →L[ℝ] V :=
  -((adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V).comp
    ((DJ (-conj z)).comp (ρ : ℂ →L[ℝ] ℂ)))

/-- The zeroth-order coefficient
$`S'(z) = (S(-\operatorname{conj}(z)))^T - (DJ(-\operatorname{conj}(z), I))^T` of the reflected
formal adjoint of $`\partial_s + J \partial_t + S`. The second term cancels the derivative of $`J'`
in the formal adjoint of $`\partial_s + J' \partial_t + S'`. -/
def crReflectedAdjointZeroth (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V) (z : ℂ) :
    V →L[ℝ] V :=
  ContinuousLinearMap.adjoint (S (-conj z)) - ContinuousLinearMap.adjoint (DJ (-conj z) I)

theorem crReflectedAdjointCoeff_apply (z : ℂ) :
    crReflectedAdjointCoeff J z = -ContinuousLinearMap.adjoint (J (-conj z)) := (rfl)

theorem crReflectedAdjointDeriv_apply (z v : ℂ) :
    crReflectedAdjointDeriv DJ z v = -ContinuousLinearMap.adjoint (DJ (-conj z) (-conj v)) := by
  simp [crReflectedAdjointDeriv, adjointCLE_apply]

theorem crReflectedAdjointZeroth_apply (z : ℂ) :
    crReflectedAdjointZeroth DJ S z =
      ContinuousLinearMap.adjoint (S (-conj z)) - ContinuousLinearMap.adjoint (DJ (-conj z) I) :=
  (rfl)

/-- $`J'` is {lean}`J` precomposed with the reflection and postcomposed with the negated adjoint. -/
private theorem crReflectedAdjointCoeff_eq_comp (J : ℂ → V →L[ℝ] V) :
    crReflectedAdjointCoeff J = fun z => -adjointCLE (J (ρ z)) := by
  funext z
  simp [crReflectedAdjointCoeff_apply, adjointCLE_apply]

/-- $`DJ'` is {lean}`DJ` precomposed with the reflection in both arguments and postcomposed with the
negated adjoint. -/
private theorem crReflectedAdjointDeriv_eq_comp (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) :
    crReflectedAdjointDeriv DJ = fun z =>
      -(adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V).comp
        ((DJ (ρ z)).comp (ρ : ℂ →L[ℝ] ℂ)) := by
  funext z
  ext v : 1
  simp [crReflectedAdjointDeriv_apply, adjointCLE_apply]

/-- $`S'` is assembled from {lean}`S` and {lean}`DJ` precomposed with the reflection and the
adjoint. -/
private theorem crReflectedAdjointZeroth_eq_comp (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V)
    (S : ℂ → V →L[ℝ] V) :
    crReflectedAdjointZeroth DJ S = fun z =>
      adjointCLE (S (ρ z)) - adjointCLE (DJ (ρ z) I) := by
  funext z
  simp [crReflectedAdjointZeroth_apply, adjointCLE_apply]

@[simp]
theorem crReflectedAdjointCoeff_zero : crReflectedAdjointCoeff (0 : ℂ → V →L[ℝ] V) = 0 := by
  funext z
  simp [crReflectedAdjointCoeff_apply]

@[simp]
theorem crReflectedAdjointDeriv_zero :
    crReflectedAdjointDeriv (0 : ℂ → ℂ →L[ℝ] V →L[ℝ] V) = 0 := by
  funext z
  ext v : 1
  simp [crReflectedAdjointDeriv_apply]

@[simp]
theorem crReflectedAdjointZeroth_zero :
    crReflectedAdjointZeroth (0 : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (0 : ℂ → V →L[ℝ] V) = 0 := by
  funext z
  simp [crReflectedAdjointZeroth_apply]

/-- Reflecting the adjoint twice recovers the coefficient: $`J'' = J`. -/
@[simp]
theorem crReflectedAdjointCoeff_crReflectedAdjointCoeff (J : ℂ → V →L[ℝ] V) :
    crReflectedAdjointCoeff (crReflectedAdjointCoeff J) = J := by
  funext z
  simp [crReflectedAdjointCoeff_apply]

/-- Reflecting the adjoint twice recovers the derivative: $`DJ'' = DJ`. -/
@[simp]
theorem crReflectedAdjointDeriv_crReflectedAdjointDeriv (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) :
    crReflectedAdjointDeriv (crReflectedAdjointDeriv DJ) = DJ := by
  funext z
  ext v : 1
  simp [crReflectedAdjointDeriv_apply]

/-- Reflecting the adjoint twice recovers the zeroth-order coefficient: $`S'' = S`, the two
corrections by $`\partial_t J` cancelling. -/
@[simp]
theorem crReflectedAdjointZeroth_crReflectedAdjointDeriv_crReflectedAdjointZeroth
    (DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V) (S : ℂ → V →L[ℝ] V) :
    crReflectedAdjointZeroth (crReflectedAdjointDeriv DJ) (crReflectedAdjointZeroth DJ S) = S := by
  funext z
  simp [crReflectedAdjointZeroth_apply, crReflectedAdjointDeriv_apply]

/-- The reflected adjoint derivative of the Fréchet derivative of {lean}`J` is the Fréchet
derivative of the reflected adjoint coefficient. -/
theorem fderiv_crReflectedAdjointCoeff (J : ℂ → V →L[ℝ] V) :
    fderiv ℝ (crReflectedAdjointCoeff J) = crReflectedAdjointDeriv (fderiv ℝ J) := by
  have h : crReflectedAdjointCoeff J =
      (adjointCLE.trans (ContinuousLinearEquiv.neg ℝ)) ∘ (J ∘ ρ) := by
    simp [crReflectedAdjointCoeff_eq_comp, Function.comp_def]
  funext z
  rw [h, ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv,
    crReflectedAdjointDeriv_eq_comp]
  ext v : 1
  simp

/-- *The reflected adjoint identity.* The formal adjoint of $`\partial_s + J' \partial_t + S'`
applied to $`\varphi \circ \rho`, with {lean}`ρ z = -conj z`, is
$`(\partial_s \varphi + J \partial_t \varphi + S \varphi) \circ \rho`. This holds for every
$`\varphi : \mathbb{C} \to V` and arbitrary coefficient fields. -/
@[simp]
theorem crFormalAdjoint_crReflectedAdjoint (φ : ℂ → V) (z : ℂ) :
    crFormalAdjoint (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z => φ (-conj z)) z =
      fderiv ℝ φ (-conj z) 1 + J (-conj z) (fderiv ℝ φ (-conj z) I) +
        S (-conj z) (φ (-conj z)) := by
  have hφ : fderiv ℝ (fun z => φ (-conj z)) z =
      (fderiv ℝ φ (-conj z)).comp (ρ : ℂ →L[ℝ] ℂ) := by
    simpa only [Function.comp_def, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Complex.negConjLIE_apply] using (ρ).comp_right_fderiv (f := φ) (x := z)
  simp only [crFormalAdjoint_def, hφ, crReflectedAdjointCoeff_apply, crReflectedAdjointDeriv_apply,
    crReflectedAdjointZeroth_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Complex.negConjLIE_apply, map_neg, map_sub,
    ContinuousLinearMap.adjoint_adjoint, conj_I, map_one, neg_neg, neg_apply, sub_apply]
  abel

/-- The integral form of {name}`TauCeti.crFormalAdjoint_crReflectedAdjoint`: since
{forward_lean}`ρ z = -conj z` preserves Lebesgue measure, pairing the reflected adjoint of
$`\varphi \circ \rho` with $`\eta \circ \rho` integrates to the pairing of
$`\partial_s \varphi + J \partial_t \varphi + S \varphi` with {lean}`η`. -/
theorem integral_inner_crFormalAdjoint_crReflectedAdjoint (φ η : ℂ → V) :
    ∫ z, ⟪crFormalAdjoint (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z => φ (-conj z)) z, η (-conj z)⟫_ℝ =
      ∫ z, ⟪fderiv ℝ φ z 1 + J z (fderiv ℝ φ z I) + S z (φ z), η z⟫_ℝ := by
  simp only [crFormalAdjoint_crReflectedAdjoint]
  exact integral_comp_negConj (fun w => ⟪fderiv ℝ φ w 1 + J w (fderiv ℝ φ w I) + S w (φ w), η w⟫_ℝ)

/-! ### Algebraic properties of the reflected coefficient -/

/-- $`J'^2 = -1` at {lean}`z` exactly when $`J^2 = -1` at the reflected point {lean}`-conj z`. -/
@[simp]
theorem crReflectedAdjointCoeff_mul_self_eq_neg_one_iff (z : ℂ) :
    crReflectedAdjointCoeff J z * crReflectedAdjointCoeff J z = -1 ↔
      J (-conj z) * J (-conj z) = -1 := by
  rw [← (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).injective.eq_iff]
  simp [crReflectedAdjointCoeff_apply, ContinuousLinearMap.mul_def,
    ← ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.one_def,
    ContinuousLinearMap.adjoint_id]

/-- For an orthogonal complex structure, $`J' = J \circ \rho`: if {lean}`J (-conj z)` squares to
$`-1` and is orthogonal, then its negative adjoint is itself. -/
theorem crReflectedAdjointCoeff_eq_of_adjoint_mul_self {z : ℂ}
    (h₂ : J (-conj z) * J (-conj z) = -1)
    (ho : ContinuousLinearMap.adjoint (J (-conj z)) * J (-conj z) = 1) :
    crReflectedAdjointCoeff J z = J (-conj z) := by
  rw [crReflectedAdjointCoeff_apply, neg_eq_iff_eq_neg]
  calc ContinuousLinearMap.adjoint (J (-conj z))
      = ContinuousLinearMap.adjoint (J (-conj z)) * -(J (-conj z) * J (-conj z)) := by
        rw [h₂, neg_neg, mul_one]
    _ = -J (-conj z) := by rw [mul_neg, ← mul_assoc, ho, one_mul]

/-! ### Sobolev coefficients -/

/-- Weak derivatives transfer to the reflected adjoint coefficients: if {lean}`DJ` is a weak
derivative of {lean}`J` on {lean}`Ω` and {forward_lean}`ρ z = -conj z` maps {lean}`Ω'` into
{lean}`Ω`, then $`DJ'` is a weak derivative of $`J'` on {lean}`Ω'`. -/
theorem HasWeakFDerivOn.crReflectedAdjoint (hJ : HasWeakFDerivOn volume Ω J DJ)
    (hΩ : MapsTo (fun z : ℂ => -conj z) Ω' Ω) :
    HasWeakFDerivOn volume Ω' (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ) := by
  rw [crReflectedAdjointCoeff_eq_comp, crReflectedAdjointDeriv_eq_comp]
  simpa using (hJ.comp_continuousLinearEquiv_add ρ 0
    (by simpa using hΩ)).clm_comp
    (-(adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V))

/-- Local Sobolev classes of every order transfer to the reflected adjoint coefficient: if
{lean}`MemWkpLoc p U k J` holds and {forward_lean}`ρ z = -conj z` maps {lean}`U'`
into {lean}`U`, then $`J'` lies in {name}`MemWkpLoc`
with exponent $`p`, set $`U'` and order $`k`. -/
theorem MemWkpLoc.crReflectedAdjointCoeff {U U' : Set ℂ} {k : ℕ} (hJ : MemWkpLoc p U k J)
    (hU : MapsTo (fun z : ℂ => -conj z) U' U) :
    MemWkpLoc p U' k (TauCeti.crReflectedAdjointCoeff J) := by
  rw [crReflectedAdjointCoeff_eq_comp]
  simpa using (hJ.comp_continuousLinearEquiv_add ρ 0
    (by simpa using hU)).clm_comp
    (-(adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V))

/-- Local Sobolev classes of every order transfer to the reflected adjoint derivative, under the
hypotheses of {name}`TauCeti.MemWkpLoc.crReflectedAdjointCoeff`. -/
theorem MemWkpLoc.crReflectedAdjointDeriv {U U' : Set ℂ} {k : ℕ} (hDJ : MemWkpLoc p U k DJ)
    (hU : MapsTo (fun z : ℂ => -conj z) U' U) :
    MemWkpLoc p U' k (TauCeti.crReflectedAdjointDeriv DJ) := by
  rw [crReflectedAdjointDeriv_eq_comp]
  simpa using ((hDJ.comp_continuousLinearEquiv_add ρ 0
    (by simpa using hU)).clm_comp (G := ℂ →L[ℝ] V →L[ℝ] V)
      ((ContinuousLinearMap.compL ℝ ℂ ℂ (V →L[ℝ] V)).flip (ρ : ℂ →L[ℝ] ℂ))).clm_comp
    (G := ℂ →L[ℝ] V →L[ℝ] V) (-ContinuousLinearMap.compL ℝ ℂ (V →L[ℝ] V) (V →L[ℝ] V)
      (adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V))

/-- Local Sobolev classes of every order transfer to the reflected zeroth-order coefficient, under
the hypotheses of {name}`TauCeti.MemWkpLoc.crReflectedAdjointCoeff` for {lean}`DJ` and {lean}`S`. -/
theorem MemWkpLoc.crReflectedAdjointZeroth {U U' : Set ℂ} {k : ℕ} (hDJ : MemWkpLoc p U k DJ)
    (hS : MemWkpLoc p U k S) (hU : MapsTo (fun z : ℂ => -conj z) U' U) :
    MemWkpLoc p U' k (TauCeti.crReflectedAdjointZeroth DJ S) := by
  have hU' : MapsTo (fun z => ρ z + 0) U' U := by simpa using hU
  rw [crReflectedAdjointZeroth_eq_comp]
  simpa [Pi.sub_def] using ((hS.comp_continuousLinearEquiv_add ρ 0 hU').clm_comp
    (adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V)).sub
    ((hDJ.comp_continuousLinearEquiv_add ρ 0 hU').clm_comp
      ((adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V) ∘L
        ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I))

/-- Sobolev coefficients transfer to the reflected adjoint coefficients: if {lean}`(J, DJ, S)` are
Sobolev coefficients on {lean}`Ω` and {forward_lean}`ρ z = -conj z` maps {lean}`Ω'` into {lean}`Ω`,
then $`(J', DJ', S')` are Sobolev coefficients on {lean}`Ω'`. -/
theorem IsSobolevCRCoefficients.crReflectedAdjoint (hc : IsSobolevCRCoefficients p Ω J DJ S)
    (hΩ : MapsTo (fun z : ℂ => -conj z) Ω' Ω) :
    IsSobolevCRCoefficients p Ω' (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
      (crReflectedAdjointZeroth DJ S) where
  hasWeakFDerivOn := hc.hasWeakFDerivOn.crReflectedAdjoint hΩ
  memLpLoc_coeff :=
    memWkpLoc_zero_iff.1 ((memWkpLoc_zero_iff.2 hc.memLpLoc_coeff).crReflectedAdjointCoeff hΩ)
  memLpLoc_deriv :=
    memWkpLoc_zero_iff.1 ((memWkpLoc_zero_iff.2 hc.memLpLoc_deriv).crReflectedAdjointDeriv hΩ)
  memLpLoc_zeroth := memWkpLoc_zero_iff.1 (MemWkpLoc.crReflectedAdjointZeroth
    (memWkpLoc_zero_iff.2 hc.memLpLoc_deriv) (memWkpLoc_zero_iff.2 hc.memLpLoc_zeroth) hΩ)

/-! ### Smoothness of the reflected coefficients -/

section ContDiffOn

variable {n : WithTop ℕ∞} {s t : Set ℂ}

/-- Smoothness transfers to the reflected adjoint coefficient: if {lean}`J` is $`C^n` on {lean}`s`
and {forward_lean}`ρ z = -conj z` maps {lean}`t` into {lean}`s`, then $`J'` is $`C^n` on {lean}`t`.
-/
theorem _root_.ContDiffOn.crReflectedAdjointCoeff (hJ : ContDiffOn ℝ n J s)
    (hst : MapsTo (fun z : ℂ => -conj z) t s) :
    ContDiffOn ℝ n (crReflectedAdjointCoeff J) t := by
  rw [crReflectedAdjointCoeff_eq_comp]
  exact ((hJ.comp (n := n) (ρ).contDiff.contDiffOn
    (by simpa [MapsTo] using hst)).continuousLinearMap_comp
    (adjointCLE (V := V) : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V)).neg

/-- Smoothness transfers to the reflected adjoint derivative, under the hypotheses of
{name}`ContDiffOn.crReflectedAdjointCoeff`. -/
theorem _root_.ContDiffOn.crReflectedAdjointDeriv (hDJ : ContDiffOn ℝ n DJ s)
    (hst : MapsTo (fun z : ℂ => -conj z) t s) :
    ContDiffOn ℝ n (TauCeti.crReflectedAdjointDeriv DJ) t := by
  rw [crReflectedAdjointDeriv_eq_comp]
  exact (contDiffOn_const.clm_comp ((hDJ.comp (n := n) (ρ).contDiff.contDiffOn
    (by simpa [MapsTo] using hst)).clm_comp contDiffOn_const)).neg

/-- Smoothness transfers to the reflected zeroth-order coefficient, under the hypotheses of
{name}`ContDiffOn.crReflectedAdjointCoeff` for {lean}`DJ` and {lean}`S`. -/
theorem _root_.ContDiffOn.crReflectedAdjointZeroth (hDJ : ContDiffOn ℝ n DJ s)
    (hS : ContDiffOn ℝ n S s) (hst : MapsTo (fun z : ℂ => -conj z) t s) :
    ContDiffOn ℝ n (TauCeti.crReflectedAdjointZeroth DJ S) t := by
  have hst' : MapsTo ρ t s := by simpa [MapsTo] using hst
  rw [crReflectedAdjointZeroth_eq_comp]
  exact (adjointCLE.contDiff.comp_contDiffOn
    (hS.comp (n := n) (ρ).contDiff.contDiffOn hst')).sub
    ((adjointCLE.contDiff.comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] V) I).contDiff).comp_contDiffOn
      (hDJ.comp (n := n) (ρ).contDiff.contDiffOn hst'))

end ContDiffOn

/-! ### The adjoint equation as a weak Cauchy–Riemann equation -/

/-- *The adjoint equation after reflection.* Let {lean}`(J, DJ, S)` be Sobolev coefficients on
{lean}`Ω` with $`1/p + 1/q \le 1`, let $`\Omega' = \rho^{-1} \Omega` for
{forward_lean}`ρ z = -conj z`, let {lean}`η` be locally $`L^q` and {lean}`ζ` locally integrable on
{lean}`Ω`. Then
$`\int \langle \partial_s \varphi + J \partial_t \varphi + S \varphi, \eta \rangle = \int \langle \varphi, \zeta \rangle`
for every test function $`\varphi` on {lean}`Ω` exactly when $`\eta \circ \rho` is a weak solution
of $`\partial_s \xi + J' \partial_t \xi + S' \xi = \zeta \circ \rho` on {lean}`Ω'`. -/
theorem IsSobolevCRCoefficients.forall_integral_inner_eq_iff_isWeakCRSolution_crReflectedAdjoint
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hΩ : ∀ z, z ∈ Ω' ↔ -conj z ∈ Ω) {η ζ : ℂ → V} (hη : MemLpLoc q Ω η)
    (hζ : LocallyIntegrableOn ζ Ω) :
    (∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z I) +
        S z ((φ : ℂ → V) z), η z⟫_ℝ = ∫ z, ⟪(φ : ℂ → V) z, ζ z⟫_ℝ) ↔
      IsWeakCRSolution q Ω' (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z => η (-conj z)) (fun z => ζ (-conj z)) := by
  have hρ : MapsTo (fun z : ℂ => -conj z) Ω' Ω := fun z hz => (hΩ z).1 hz
  have hmaps : MapsTo ρ Ω' Ω := fun z hz => by simpa using hρ hz
  have hmaps' : MapsTo (ρ).symm Ω Ω' := fun z hz => (hΩ _).2 (by
    simpa using hz)
  have hηρ : MemLpLoc q Ω' (fun z => η (-conj z)) := by
    simpa using
      hη.comp_continuousLinearEquiv_add ρ 0 (by simpa using hρ)
  have hζρ : LocallyIntegrableOn (fun z => ζ (-conj z)) Ω' := by
    simpa using hζ.comp_continuousLinearEquiv_of_mapsTo ρ hmaps
  have hrhs (φ : ℂ → V) : ∫ z, ⟪φ (-conj z), ζ (-conj z)⟫_ℝ = ∫ z, ⟪φ z, ζ z⟫_ℝ :=
    integral_comp_negConj (fun w => ⟪φ w, ζ w⟫_ℝ)
  simp only [isWeakCRSolution_iff, hηρ, hζρ, true_and]
  constructor
  · intro h ψ
    refine ⟨(hc.crReflectedAdjoint hρ).integrable_inner_crFormalAdjoint hpq hηρ ψ, ?_⟩
    have hψ : (ψ : ℂ → V) = fun z => ((ρ).transportTestFunction ℝ hmaps ψ : ℂ → V) (-conj z) :=
      funext fun z => by simp
    rw [hψ, integral_inner_crFormalAdjoint_crReflectedAdjoint, hrhs]
    exact h _
  · intro h φ
    have hψ : ((ρ).symm.transportTestFunction ℝ hmaps' φ : ℂ → V) = fun z => φ (-conj z) :=
      funext fun z => by simp
    have h' := (h ((ρ).symm.transportTestFunction ℝ hmaps' φ)).2
    rwa [hψ, integral_inner_crFormalAdjoint_crReflectedAdjoint, hrhs] at h'

/-- *The annihilator of the range.* Under the hypotheses of
{name}`TauCeti.IsSobolevCRCoefficients.forall_integral_inner_eq_iff_isWeakCRSolution_crReflectedAdjoint`,
a locally $`L^q` field {lean}`η` annihilates
$`\partial_s \varphi + J \partial_t \varphi + S \varphi` under the integral pairing
$`\int \langle \cdot, \eta \rangle` for every test function $`\varphi` on {lean}`Ω` exactly when
$`\eta \circ \rho` is a weak solution of the homogeneous equation
$`\partial_s \xi + J' \partial_t \xi + S' \xi = 0` on $`\Omega' = \rho^{-1} \Omega`.
-/
theorem IsSobolevCRCoefficients.forall_integral_inner_eq_zero_iff
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hpq : p⁻¹ + q⁻¹ ≤ 1)
    (hΩ : ∀ z, z ∈ Ω' ↔ -conj z ∈ Ω) {η : ℂ → V} (hη : MemLpLoc q Ω η) :
    (∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z I) +
        S z ((φ : ℂ → V) z), η z⟫_ℝ = 0) ↔
      IsWeakCRSolution q Ω' (crReflectedAdjointCoeff J) (crReflectedAdjointDeriv DJ)
        (crReflectedAdjointZeroth DJ S) (fun z => η (-conj z)) 0 := by
  simpa [← Pi.zero_def] using
    hc.forall_integral_inner_eq_iff_isWeakCRSolution_crReflectedAdjoint hpq hΩ hη (ζ := 0)
      locallyIntegrableOn_zero

/-! ### Checks -/

/-- For the standard complex structure $`J = i` on $`\mathbb{C}`, the reflected adjoint coefficient
is again $`i`: the adjoint of multiplication by $`i` for the real inner product is multiplication by
$`-i`. -/
@[simp]
theorem crReflectedAdjointCoeff_mul_I :
    crReflectedAdjointCoeff (fun _ => ContinuousLinearMap.mul ℝ ℂ I) =
      fun _ => ContinuousLinearMap.mul ℝ ℂ I := by
  funext z
  rw [crReflectedAdjointCoeff_apply, neg_eq_iff_eq_neg, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp [Complex.inner, mul_comm]
  ring

/-- *The annihilator of $`\partial_s + i \partial_t` contains {lean}`(conj : ℂ → ℂ)`.* For $`J = i`
and $`S = 0` the operator $`\partial_s + J \partial_t` is twice the Wirtinger derivative in
$`\operatorname{conj}(z)`, and the antiholomorphic function $`\eta = \operatorname{conj}`
annihilates its range on test functions: $`\eta \circ \rho = -id` is holomorphic, so it is a weak
solution of the reflected equation, which is $`\partial_s + i \partial_t` again. -/
theorem integral_inner_fderiv_add_I_mul_fderiv_conj_eq_zero (Ω : Opens ℂ) (φ : 𝓓(Ω, ℂ)) :
    ∫ z, ⟪fderiv ℝ (φ : ℂ → ℂ) z 1 + I * fderiv ℝ (φ : ℂ → ℂ) z I, conj z⟫_ℝ = 0 := by
  set M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I
  let Ω' : Opens ℂ := ⟨(fun z : ℂ => -conj z) ⁻¹' Ω, Ω.isOpen.preimage (by fun_prop)⟩
  have hc : IsSobolevCRCoefficients 2 Ω (fun _ => M) 0 0 :=
    ⟨hasWeakFDerivOn_iff.2 fun v => hasWeakLineDerivOn_const M, memLpLoc_const M, memLpLoc_zero,
      memLpLoc_zero⟩
  have hD : crReflectedAdjointDeriv (0 : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℂ) = fderiv ℝ fun _ : ℂ => M := by
    rw [crReflectedAdjointDeriv_zero]; exact (fderiv_const M).symm
  have key := (hc.forall_integral_inner_eq_zero_iff (q := 2)
    (by simp [ENNReal.inv_two_add_inv_two]) (Ω' := Ω') (fun z => by simp [Ω'])
    (η := fun z => conj z) continuous_conj.continuousOn.memLpLoc).2 (by
      rw [crReflectedAdjointCoeff_mul_I, hD, crReflectedAdjointZeroth_zero,
        isWeakCRSolution_iff_of_contDiffOn contDiffOn_const continuous_zero.continuousOn
        (by simpa only [map_neg, conj_conj] using contDiff_neg.contDiffOn)
        continuous_zero.continuousOn]
      intro z _
      simp only [map_neg, conj_conj]
      rw [fderiv_fun_neg (f := fun z : ℂ => z), fderiv_fun_id]
      simp)
  simpa [M] using key φ

end TauCeti
