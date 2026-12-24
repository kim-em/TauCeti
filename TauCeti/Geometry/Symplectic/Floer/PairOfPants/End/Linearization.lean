/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator on the ends of the pair of pants

Let $`K` be the pair-of-pants perturbation {name}`TauCeti.Floer.pairOfPantsPerturbation` of
period-one Hamiltonians $`H_q` on the three ends of $`S = \mathbb{C} \setminus \{0, 1\}`, with
values in a symplectic vector space $`(V, \omega)`, and let $`u` solve the Floer equation
$`(du - X_K)^{0,1} = 0` on $`S` for structures $`J(z, x)`. The linearized operator $`D_u` along $`u`
({name}`TauCeti.SymplecticForm.floerLinearization`) is written in the global coordinate
$`z = s + i t` of $`\mathbb{C}`. Its Fredholm theory is governed by the ends, where $`u` converges
to the asymptotic orbits and $`D_u` to the translation-invariant operator of the orbit
({module -checked}`TauCeti.Geometry.Symplectic.Floer.EndLinearization`); there the natural
coordinates are those of the positive end chart $`\varphi'_q`
({name}`TauCeti.Floer.positiveEndChart`), in which every end is a positive half-cylinder.

This file identifies the operator $`D_u` read on the far part $`s \ge 2` of an end with the
linearized operator of a Floer half-cylinder. In the positive end chart the datum $`K` is
$`H'_q(t) dt` for the end Hamiltonian $`H'_q(t, x) = \pm H_q(\pm t, x)`
({name}`TauCeti.Floer.positiveEndHamiltonian`), so the linearized operator along
$`u \circ \varphi'_q` in the direction $`\xi \circ \varphi'_q` is that of the cylindrical datum
$`K_s = 0`, $`K_t = H'_q(t)` with the structures $`J(\varphi'_q(s, t), \cdot)`. It is
$`a D_u \xi - b J D_u \xi` at $`\varphi'_q(s, t)`, where $`a + i b` is the complex derivative of
$`\varphi'_q` ({forward}`TauCeti.SymplecticForm.floerLinearization_comp_positiveEndChart`). Away
from solutions the Floer operators correspond in the same way
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.FloerOperator")}`TauCeti.SymplecticForm.floerOperator_comp_positiveEndChart`),
and the zeroth-order parts of the linearized operators differ from this correspondence by the term
$`-b (dJ(\cdot)) F(u)` in the Floer operator $`F(u)`
({forward}`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_positiveEndChart_eq_sub`). Only the
regularity of the end Hamiltonian $`H_q` in the target point is used: when it is $`C^2`, the
Hamiltonian vector fields of the components of $`K` on the end are differentiable
({forward}`TauCeti.SymplecticForm.differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart`).
Since $`a - b J` multiplies the form $`g(v, v) = \omega(v, J v)` by $`a^2 + b^2 = \det d\varphi'_q`,
the $`L^2` norms of the two operators, measured by $`g`, correspond under the change of variables
$`\varphi'_q`
({name}`TauCeti.SymplecticForm.integral_associatedBilinForm_floerLinearization_image`). This is the
form in which the estimates of the linearized operator on a cylindrical end apply to the pair of
pants.

The same holds for the energy density of a covector field: if $`\|J(z, u z)\| \le B` at
$`z = \varphi'_q \zeta`, then $`|\det d\varphi'_q(\zeta)| \, \|g(\varphi'_q \zeta)\|^2` is at most
$`(1 + B)^2` times the energy density at $`\zeta` of the pulled-back form
({forward}`TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart`).

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, 2nd ed., Section 3.1
  and Section 8.1.
-/

public section

open Filter Function TauCeti.ThricePuncturedSphere
open scoped Topology

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Puncture → ℝ → V → ℝ}

/-- Where $`K = H_q(t) dt` on the end {lean}`q` and the Hamiltonians $`H_q(t)` are $`C^2`, the
Hamiltonian vector fields of the components of {lean}`K` at the point $`\varphi'_q(\zeta)` of the
end are differentiable. -/
theorem differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart
    (ω : SymplecticForm V) {K : ℂ → V → ℂ →L[ℝ] ℝ} {T₀ : ℝ} {q : Puncture}
    (hKH : ∀ w x, T₀ ≤ q.endSign * (q.endCoord w).re →
      K w x = H q (q.endCoord w).im x • q.endAngularForm w)
    (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {ζ : ℝ × ℝ} (hζ : T₀ ≤ ζ.1) (v : ℂ)
    (y : V) :
    DifferentiableAt ℝ (ω.hamiltonianVectorField
      (fun x ↦ K (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v)) y := by
  simp only [perturbation_positiveEndChart_eq_mul_of_le hKH hζ]
  rw [funext (ω.hamiltonianVectorField_const_mul _ _)]
  exact ((ω.contDiff_hamiltonianVectorField (n := 1) (hHs _)).differentiable
    (by norm_num) _).const_smul _

/-- On the far part $`s \ge 2` of the end {lean}`q`, where the Hamiltonians $`H_q(t)` are $`C^2`,
the components of the pair-of-pants perturbation at $`\varphi'_q(\zeta)` and their Hamiltonian
vector fields are differentiable near the point {lean}`y`, as the transformation laws under
$`\varphi'_q` require, and the pullback of the perturbation along $`\varphi'_q` at {lean}`ζ` is the
cylindrical datum $`H'_q(t) dt` of the end Hamiltonian. -/
private theorem pairOfPantsPerturbation_positiveEndChart_of_two_le (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t)) {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (y : V) :
    (∀ v : ℂ, ∀ᶠ x in 𝓝 y, DifferentiableAt ℝ (fun x ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) x) ∧
    (∀ v : ℂ, DifferentiableAt ℝ (ω.hamiltonianVectorField fun x ↦
      pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) x v) y) ∧
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineReal ζ = (fun _ ↦ 0) ∧
    perturbationPullback (positiveEndChart q)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        stdComplexLineImag ζ = positiveEndHamiltonian H q ζ.2 := by
  -- Beyond the height `2` the perturbation is `H_q(t) dt` on the end `q`.
  have hKH (w : ℂ) (x : V) (hw : 2 ≤ q.endSign * (q.endCoord w).re) :
      pairOfPantsPerturbation H w x = H q (q.endCoord w).im x • q.endAngularForm w :=
    pairOfPantsPerturbation_eq_smul_endAngularForm hw x
  exact ⟨fun v ↦ .of_forall (differentiableAt_perturbation_positiveEndChart hKH
      (fun t ↦ (hHs t).differentiable (by norm_num)) hζ v),
    fun v ↦ ω.differentiableAt_hamiltonianVectorField_perturbation_positiveEndChart hKH hHs hζ v y,
    funext (perturbationPullback_positiveEndChart_stdComplexLineReal_of_le hKH hζ),
    funext (perturbationPullback_positiveEndChart_stdComplexLineImag_of_le hKH hH hζ)⟩

/-- *The linearized operator of the pair of pants on its ends.* Let {lean}`u` solve the Floer
equation for the pair-of-pants perturbation of period-one Hamiltonians $`H_q` at the point
$`\varphi'_q(\zeta)` of the end {lean}`q`, with $`\zeta = (s, t)` and $`s \ge 2`, where
$`\varphi'_q` is the positive end chart, and let each $`H_q(t)` be $`C^2` on {lean}`V`. Read in this
chart, the linearized operator along $`u \circ \varphi'_q` in the direction $`\xi \circ \varphi'_q`,
for the cylindrical datum $`H'_q(t) dt` of the end Hamiltonian and the structures
$`J(\varphi'_q(\cdot), \cdot)`, is $`a D_u \xi - b J D_u \xi`, where $`D_u \xi` is the linearized
operator in the global coordinate at $`\varphi'_q(\zeta)` and $`(a, b) = d\varphi'_q (1, 0)`. -/
theorem floerLinearization_comp_positiveEndChart (ω : SymplecticForm V)
    (hH : ∀ q, Periodic (H q) 1) {q : Puncture} (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ))
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearization
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q)
        (ξ ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearization
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u ξ (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          J (positiveEndChart q ζ) (u (positiveEndChart q ζ)) (ω.floerLinearization
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u ξ (positiveEndChart q ζ)) := by
  obtain ⟨hK, hX, h₀, hH'⟩ :=
    ω.pairOfPantsPerturbation_positiveEndChart_of_two_le (hH q) hHs hζ (u (positiveEndChart q ζ))
  -- The pullback along the positive end chart is the cylindrical datum `H'_q(t) dt` of the end
  -- Hamiltonian, and the linearized operator at `ζ` sees the datum only at `ζ`.
  refine Eq.trans ?_ (ω.floerLinearization_perturbationPullback
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu hξ (hK 1) (hK Complex.I) (hX 1)
    (hX Complex.I) ((floerOperator_eq_zero_iff ω J _ _ u _).2 hfl))
  rw [floerLinearization_def, floerLinearization_def, h₀, hH']

/-- *The zeroth-order part of the linearized operator on an end, off solutions.* Let {lean}`u` be
differentiable at the point $`\varphi'_q(\zeta)` of the end {lean}`q`, with $`\zeta = (s, t)` and
$`s \ge 2`, where the perturbation is the pair-of-pants perturbation of period-one Hamiltonians
$`H_q` with each $`H_q(t)` of class $`C^2`. Read in the positive end chart, the zeroth-order part of
the linearized operator of the end datum $`H'_q(t) dt` along $`u \circ \varphi'_q` is
$`a C - b J C - b (dJ(\cdot)) F(u)`, where $`C` is the zeroth-order part in the coordinate of
$`\mathbb{C}`, $`J = J(\varphi'_q \zeta, u (\varphi'_q \zeta))`, $`dJ` is the target derivative of
$`J(\varphi'_q \zeta, \cdot)`, $`F(u)` is the Floer operator at $`\varphi'_q \zeta` and
$`(a, b) = d\varphi'_q (1, 0)`. The last term vanishes where {lean}`u` solves the Floer equation. -/
theorem floerLinearizationCoeff_comp_positiveEndChart_eq_sub (ω : SymplecticForm V)
    {q : Puncture} (hH : Periodic (H q) 1) (hHs : ∀ t, ContDiff ℝ 2 (H q t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) (hu : DifferentiableAt ℝ u (positiveEndChart q ζ)) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (positiveEndChart q ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ positiveEndHamiltonian H q ζ'.2) (u ∘ positiveEndChart q) ζ =
      (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (positiveEndChart q ζ) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          ((J (positiveEndChart q ζ)
              (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ))) -
        (fderiv ℝ (positiveEndChart q) ζ stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦ (J (positiveEndChart q ζ) y).toLinearMap.toContinuousLinearMap)
            (u (positiveEndChart q ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ pairOfPantsPerturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (positiveEndChart q ζ)) := by
  obtain ⟨hK, hX, h₀, hH'⟩ :=
    ω.pairOfPantsPerturbation_positiveEndChart_of_two_le hH hHs hζ (u (positiveEndChart q ζ))
  -- The pullback along the positive end chart is the cylindrical datum `H'_q(t) dt`, and the
  -- zeroth-order part at `ζ` sees the datum only at `ζ`.
  refine Eq.trans ?_ (ω.floerLinearizationCoeff_perturbationPullback_eq_sub
    ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_positiveEndChart q ζ) hu (hK 1) (hK Complex.I) (hX 1)
    (hX Complex.I))
  exact ω.floerLinearizationCoeff_congr_data _ rfl h₀.symm hH'.symm

end TauCeti.SymplecticForm

namespace TauCeti.Floer

/-- *The $`L^2` density on the band of an end.* If $`\|J(z, u z)\| \le B` at the point
$`z = \varphi'_q \zeta`, then $`|\det d\varphi'_q(\zeta)| \, \|g(\varphi'_q \zeta)\|^2` is at most
$`(1 + B)^2` times the energy density at {lean}`ζ` of the pulled-back form: the positive end chart
$`\varphi'_q` is the real chart of a holomorphic map. -/
theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_positiveEndChart {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : ℝ × ℝ → V → AlmostComplexStructure V) (u : ℝ × ℝ → V) (g : ℝ × ℝ → V →L[ℝ] ℝ)
    (q : Puncture) {ζ : ℝ × ℝ} {B : ℝ}
    (hB : ‖(J (positiveEndChart q ζ)
      (u (positiveEndChart q ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B) :
    |(fderiv ℝ (positiveEndChart q) ζ).det| * ‖g (positiveEndChart q ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (positiveEndChart q)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  have hφ := positiveEndChart_eq_realChart q
  have hf : HasDerivAt (fun w ↦ q.cylindricalEndLift ((q.endSign : ℂ) * w)) _
      (Complex.equivRealProdCLM.symm ζ) :=
    (q.hasDerivAt_cylindricalEndLift _).comp _
      ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul (q.endSign : ℂ))
  have h := abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart hf
    (by rw [← hφ]; exact det_fderiv_positiveEndChart_pos q ζ) J u g (B := B) (by rwa [← hφ])
  rwa [← hφ] at h

end TauCeti.Floer
