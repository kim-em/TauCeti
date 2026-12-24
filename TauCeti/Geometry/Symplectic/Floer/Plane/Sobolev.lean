/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Realization
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import TauCeti.Geometry.Symplectic.Floer.Plane.Curvature
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized Floer operator of a PSS plane on $`W^{1,2}`

The Fredholm theory of the linearized Floer operator on a PSS plane $`\mathbb{C}` uses Sobolev norms
of a metric that is Euclidean near the pole $`0` and cylindrical on the end at $`\infty`, where it
is $`ds^2 + dt^2` in the coordinates $`(s, t)` of the end lift
$`\varphi(s, t) = \exp(2\pi \varepsilon (s + i t))`
({name}`TauCeti.Floer.PSSPlane.cylindricalEndLift`). In the coordinate $`w` of $`\mathbb{C}` the
cylindrical metric is $`|dw|^2 / (4\pi^2 |w|^2)`, so this file fixes the conformal weight

$`\rho(w) = (1 + |w|^2)^{-1}` ({forward}`TauCeti.Floer.PSSPlane.cylindricalWeight`),

a conformal weight on the whole plane
({forward}`TauCeti.Floer.PSSPlane.isWeight_cylindricalWeight`), whose inverse
$`\rho^{-1} = 1 + |w|^2` ({forward}`TauCeti.Floer.PSSPlane.inv_cylindricalWeight`) is continuous
({forward}`TauCeti.Floer.PSSPlane.continuous_inv_cylindricalWeight`). The Sobolev space
{name}`TauCeti.ConformalSobolev.H1` V univ ρ of {module}`TauCeti.Analysis.Sobolev.Conformal` is then
the completion of the compactly supported sections in the norm
$`\int (\rho \|\xi\|^2 + \|\partial s \xi\|^2 + \|\partial t \xi\|^2)`, which is the $`W^{1,2}` norm
of the plane on every disc and agrees on the end, up to constants, with the $`W^{1,2}` norm of the
cylinder.

* *The weight on the end.* The Jacobian of the end lift is $`4\pi^2 |\varphi|^2`
  ({name}`TauCeti.Floer.PSSPlane.det_fderiv_realChart_cylindricalEndLift`), and the weight times the
  Jacobian is at most $`4\pi^2`
  ({forward}`TauCeti.Floer.PSSPlane.cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le`),
  and at least $`2\pi^2` on the part $`\varepsilon s \ge 0` of the end
  ({forward (full := TauCeti.Floer.PSSPlane.two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift)}`two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift`,
  in the namespace {name}`TauCeti.Floer.PSSPlane`). Pointwise, $`\rho(w)^{-1/2} \le 1 + |w|`
  ({forward}`TauCeti.Floer.PSSPlane.inv_sqrt_cylindricalWeight_le`), hence
  $`\rho(w)^{-1/2} \le 2 |w|` on the part $`\varepsilon s \ge 2` of the end
  ({forward}`TauCeti.Floer.PSSPlane.inv_sqrt_cylindricalWeight_cylindricalEndLift_le_two_mul_norm`).
* *The realization of $`D_u`.* Let $`u` solve the Floer equation on the end for the perturbation
  {name}`TauCeti.Floer.PSSPlane.perturbation` of a period-one Hamiltonian $`H`, with values in a
  symplectic vector space. Its linearized operator
  $`D_u \xi = \partial s \xi + J(z, u z) \partial t \xi + C(z) \xi`
  ({name}`TauCeti.SymplecticForm.floerLinearization`) has a zeroth-order part $`C(w)` that decays
  only like $`|w|^{-1}` on the end: there the perturbation is $`H(t)\,dt`, and $`dt` has size
  $`|w|^{-1} / 2\pi`, while the conformal jets carry the factor $`\rho^{-1/2} \sim |w|`. Read in end
  coordinates, the operator at $`\varphi(\zeta)` is $`a D_u - b J D_u` for
  $`(a, b) = d\varphi(1, 0)`
  ({name}`TauCeti.SymplecticForm.floerLinearization_comp_realChart_cylindricalEndLift`), so on
  constant sections $`C_{\mathrm{end}}(\zeta) = (a - b J) C(\varphi(\zeta))`
  ({forward}`TauCeti.SymplecticForm.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply`),
  and since $`a^2 + b^2 = 4\pi^2 |\varphi(\zeta)|^2`,
  $`2\pi |\varphi(\zeta)| \|C(\varphi(\zeta))\| \le (1 + \|J\|) \|C_{\mathrm{end}}(\zeta)\|`
  ({forward}`TauCeti.SymplecticForm.mul_norm_floerLinearizationCoeff_cylindricalEndLift_le`). With
  $`\rho^{-1/2} \le 2 |w|` on the end, the coefficient field of $`D_u` on the conformal jets
  $`(\sqrt{\rho} \xi, \partial s \xi, \partial t \xi)` is bounded where the end datum is
  ({forward}`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_cylindricalEndLift_le`). The same
  bounds hold for the differences of the operators of two Hamiltonians with the same structures on
  the end
  ({forward (full := TauCeti.SymplecticForm.mul_norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_cylindricalEndLift_le)}`mul_norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_cylindricalEndLift_le`,
  {forward (full := TauCeti.SymplecticForm.mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_cylindricalEndLift_le)}`mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_cylindricalEndLift_le`,
  in the namespace {name}`TauCeti.SymplecticForm`). Hence, when far out on the end $`J` is a $`C^1`
  family $`J_q(t)` and $`u` and its slice defect are bounded, the coefficient field is essentially
  bounded on the plane ({forward}`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_pssPlane`),
  and {name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` realizes $`D_u` from $`W^{1,2}`
  to $`L^2`.
* *Finite-dimensional kernel and closed range.* The semi-Fredholm estimate of a PSS plane
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.SemiFredholm")}`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy`)
  bounds the $`W^{1,2}` norm of the cylinder on the end $`\varepsilon s > R` and of the plane on the
  disc $`|w| \le \exp (2\pi R)` by $`\|D_u \xi\|_{L^2}` and an $`L^2` norm on a larger disc $`K`.
  Changing variables along the end lift, which is injective on a strip of angular width one and maps
  the half-strip $`\varepsilon s > R`, $`0 \le t < 1` onto $`|w| > \exp (2\pi R)`, the weighted
  energy of $`\xi` on the end is at most $`4\pi^2` times its energy in end coordinates, and on the
  disc $`\rho \le 1` ({forward}`TauCeti.Floer.PSSPlane.integral_cylindricalWeight_mul_add_le`); on
  $`K` the weight is bounded below. So the estimate becomes
  $`\|x\| \le A (\|D_u x\| + \|\sqrt{\rho} \xi\|_{L^2(K)})` on the jets $`x` of test sections, and
  Peetre's argument gives finite-dimensional kernel
  ({forward}`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_pssPlane`)
  and closed range
  ({forward}`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_pssPlane`).

The target is a symplectic vector space throughout. The finite cokernel and the index of $`D_u` on
the plane are not treated here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  Fredholm theory of the perturbed planes of the PSS maps.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real
open TauCeti.Complex (realChart realChart_apply contDiff_realChart)
open scoped ENNReal Topology

namespace TauCeti

namespace Floer.PSSPlane

/-- The *cylindrical weight* of a PSS plane, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`: $`\rho(w) = (1 + |w|^2)^{-1}`. The conformal
metric $`\rho |dw|^2` is Euclidean up to constants on every disc, and its area is at most $`4\pi^2`
times that of the cylindrical metric $`ds^2 + dt^2` of the end
({forward}`TauCeti.Floer.PSSPlane.cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le`).
-/
def cylindricalWeight (z : ℝ × ℝ) : ℝ :=
  (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹

theorem cylindricalWeight_apply (z : ℝ × ℝ) :
    cylindricalWeight z = (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)⁻¹ :=
  (rfl)

/-- The cylindrical weight is a conformal weight on the whole plane: it is continuous and
positive. -/
theorem isWeight_cylindricalWeight : ConformalSobolev.IsWeight univ cylindricalWeight where
  isOpen := isOpen_univ
  continuousOn :=
    ((continuous_const.add (Complex.equivRealProdCLM.symm.continuous.norm.pow 2)).inv₀
      fun z ↦ (add_pos_of_pos_of_nonneg one_pos
        (sq_nonneg ‖Complex.equivRealProdCLM.symm z‖)).ne').continuousOn
  pos z _ := by
    rw [cylindricalWeight_apply]
    positivity

/-- The cylindrical weight is continuous. -/
theorem continuous_cylindricalWeight : Continuous cylindricalWeight :=
  continuousOn_univ.1 isWeight_cylindricalWeight.continuousOn

/-- The inverse of the cylindrical weight at $`w` is $`1 + |w|^2`. -/
@[simp]
theorem inv_cylindricalWeight (z : ℝ × ℝ) :
    (cylindricalWeight z)⁻¹ = 1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2 := by
  rw [cylindricalWeight_apply, inv_inv]

/-- The inverse $`\rho^{-1} = 1 + |w|^2` of the cylindrical weight is continuous. -/
theorem continuous_inv_cylindricalWeight : Continuous fun z ↦ (cylindricalWeight z)⁻¹ := by
  simp only [inv_cylindricalWeight]
  fun_prop

/-- The inverse square root of the cylindrical weight at $`w` is at most $`1 + |w|`. -/
theorem inv_sqrt_cylindricalWeight_le (z : ℝ × ℝ) :
    (√(cylindricalWeight z))⁻¹ ≤ 1 + ‖Complex.equivRealProdCLM.symm z‖ := by
  rw [cylindricalWeight_apply, Real.sqrt_inv, inv_inv]
  have h := norm_nonneg (Complex.equivRealProdCLM.symm z)
  calc √(1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2)
      ≤ √((1 + ‖Complex.equivRealProdCLM.symm z‖) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 1 + ‖Complex.equivRealProdCLM.symm z‖ := Real.sqrt_sq (by positivity)

/-- *The cylindrical weight on the end.* The cylindrical weight times the Jacobian of the end lift
is at most $`4\pi^2`: the area of the conformal metric $`\rho |dw|^2` is at most $`4\pi^2` times the
area $`ds\,dt` of the cylinder. -/
theorem cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le (p : PSSPlane)
    (ζ : ℝ × ℝ) :
    cylindricalWeight (realChart p.cylindricalEndLift ζ) *
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det ≤ 4 * π ^ 2 := by
  rw [det_fderiv_realChart_cylindricalEndLift, cylindricalWeight_apply, inv_mul_le_iff₀
    (by positivity)]
  nlinarith [sq_nonneg π, sq_nonneg ‖Complex.equivRealProdCLM.symm
    (realChart p.cylindricalEndLift ζ)‖]

/-- On the part $`\varepsilon s \ge 2` of the end, the inverse square root of the cylindrical weight
at the point $`w = \varphi(\zeta)` is at most $`2 |w|`, since $`|w| \ge 1` there. -/
theorem inv_sqrt_cylindricalWeight_cylindricalEndLift_le_two_mul_norm (p : PSSPlane)
    {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1) :
    (√(cylindricalWeight (realChart p.cylindricalEndLift ζ)))⁻¹ ≤
      2 * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ := by
  have hd1 : 1 ≤ ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift]
    exact Real.one_le_exp (by nlinarith [Real.two_pi_pos])
  linarith [inv_sqrt_cylindricalWeight_le (realChart p.cylindricalEndLift ζ)]

/-- *The cylindrical weight on the end, from below.* On the part $`\varepsilon s \ge 0` of the end,
the cylindrical weight times the Jacobian of the end lift is at least $`2\pi^2`: there $`|w| \ge 1`,
and the area factor $`4\pi^2 |w|^2 / (1 + |w|^2)` of the conformal metric $`\rho |dw|^2` in the
coordinates of the end increases to $`4\pi^2`. -/
theorem two_mul_pi_sq_le_cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift
    (p : PSSPlane) {ζ : ℝ × ℝ} (hζ : 0 ≤ p.endSign * ζ.1) :
    2 * π ^ 2 ≤ cylindricalWeight (realChart p.cylindricalEndLift ζ) *
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det := by
  have hn : 1 ≤ ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ := by
    rw [norm_symm_realChart_cylindricalEndLift]
    exact Real.one_le_exp (by positivity)
  rw [det_fderiv_realChart_cylindricalEndLift, cylindricalWeight_apply, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  set n := ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖
  have h1 : 1 ≤ n ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg π) (sub_nonneg.2 h1)]

/-! ### Comparing the weighted energy with the energies on a disc and on the end -/

section Energy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- On the part $`|w| > \exp (2\pi R)` of the plane, the weighted energy of a $`C^1` section
{lean}`ξ` of compact support is at most $`4\pi^2` times the $`W^{1,2}` energy of
$`\xi \circ \varphi` on the half-cylinder $`\varepsilon s > R`, $`0 \le t \le 1`: the end lift maps
the half-strip $`\varepsilon s > R`, $`0 \le t < 1` bijectively onto that part of the plane. -/
private theorem setIntegral_cylindricalWeight_mul_add_le (p : PSSPlane) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (R : ℝ) :
    ∫ z in {z : ℝ × ℝ | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖},
        (cylindricalWeight z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ ξ z (0, 1)‖ ^ 2) ≤
      4 * π ^ 2 * ∫ ζ in {s : ℝ | R < p.endSign * s} ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
          ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2) := by
  set band := {s : ℝ | R < p.endSign * s} ×ˢ Ico (0 : ℝ) 1
  have hband : MeasurableSet band :=
    (measurableSet_lt measurable_const (measurable_id.const_mul _)).prod measurableSet_Ico
  -- The lift of `ξ` vanishes far out on the end, so its energy density is integrable there.
  obtain ⟨N, hN⟩ := p.exists_eventuallyEq_zero_comp_realChart_cylindricalEndLift hξc
  obtain ⟨a, b, -, hab, -, -⟩ := exists_Icc_eq_preimage_endSign_mul p (le_max_left R N)
  have hEc := (p.integrableOn_comp_realChart_cylindricalEndLift hξ
    (measurableSet_lt measurable_const (measurable_id.const_mul _)) fun ζ hζ hζab ↦
      hN ζ ((le_max_right R N).trans_lt
        (not_le.1 fun h ↦ hζab ((hab ζ.1).2 ⟨le_of_lt hζ, h⟩)))).const_mul (4 * π ^ 2)
  rw [← p.image_realChart_cylindricalEndLift_prod_Ico,
    integral_image_eq_integral_of_eq_abs_det_smul hband
    ((p.injOn_realChart_cylindricalEndLift 0).mono
      (prod_mono (subset_univ _) (by rw [zero_add])))
    (fun ζ _ ↦ (contDiff_realChart (n := 1) p.contDiff_cylindricalEndLift).differentiable
      one_ne_zero ζ) (fun ζ _ ↦ rfl), ← integral_const_mul]
  -- Pointwise, the pulled-back weighted density is at most `4π²` times the cylinder density.
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ζ ↦ smul_nonneg (abs_nonneg _)
    (add_nonneg (add_nonneg (mul_nonneg (isWeight_cylindricalWeight.pos _ (mem_univ _)).le
      (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)))
    (IntegrableOn.mono_set hEc (prod_mono subset_rfl Ico_subset_Icc_self))
    ((ae_restrict_iff' hband).2 (Eventually.of_forall fun ζ _ ↦ ?_))).trans
    (setIntegral_mono_set hEc (Eventually.of_forall fun ζ ↦ by positivity)
      (Eventually.of_forall (prod_mono subset_rfl Ico_subset_Icc_self)))
  beta_reduce
  rw [smul_eq_mul, abs_of_pos (p.det_fderiv_realChart_cylindricalEndLift_pos ζ)]
  simpa only [stdComplexLineReal, stdComplexLineImag, Function.comp_apply] using
    TauCeti.Complex.det_fderiv_realChart_mul_le (p.hasDerivAt_cylindricalEndLift _)
      ((hξ.differentiable one_ne_zero) _)
      (cylindricalWeight_mul_det_fderiv_realChart_cylindricalEndLift_le p ζ)
      (by nlinarith [Real.two_le_pi])

/-- *The weighted energy, from the energies on a disc and on the end.* For a $`C^1` section
{lean}`ξ` of compact support and every {lean}`R`, the weighted energy
$`\int (\rho \|\xi\|^2 + \|\partial s \xi\|^2 + \|\partial t \xi\|^2)` of {lean}`ξ` over the plane
is at most its $`W^{1,2}` energy on the disc $`|w| \le \exp (2\pi R)` plus $`4\pi^2` times the
$`W^{1,2}` energy of $`\xi \circ \varphi` on the half-cylinder $`\varepsilon s > R`,
$`0 \le t \le 1` of the end. -/
theorem integral_cylindricalWeight_mul_add_le (p : PSSPlane) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 1 ξ) (hξc : HasCompactSupport ξ) (R : ℝ) :
    ∫ z, (cylindricalWeight z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
        ‖fderiv ℝ ξ z (0, 1)‖ ^ 2) ≤
      (∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
        (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
          ‖ξ z‖ ^ 2)) +
      4 * π ^ 2 * ∫ ζ in {s : ℝ | R < p.endSign * s} ×ˢ Icc (0 : ℝ) 1,
        (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
          ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
          ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2) := by
  set DR := {z : ℝ × ℝ | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)}
  have hDR : IsCompact DR := isCompact_setOf_norm_equivRealProdCLM_symm_le _
  have := hξ.continuous_fderiv one_ne_zero
  have hρc := continuous_cylindricalWeight
  have hGc : Continuous fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 := by fun_prop
  -- The weighted density vanishes off the support of `ξ`.
  have hGi : Integrable fun z ↦ cylindricalWeight z * ‖ξ z‖ ^ 2 + ‖fderiv ℝ ξ z (1, 0)‖ ^ 2 +
      ‖fderiv ℝ ξ z (0, 1)‖ ^ 2 := hGc.integrable_of_hasCompactSupport (hξc.mono' fun z hz ↦ by
    by_contra h
    have hev : ξ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 h
    exact hz (by simp [hev.eq_of_nhds, hev.fderiv_eq]))
  have hc : DRᶜ = {z : ℝ × ℝ | Real.exp (2 * π * R) < ‖Complex.equivRealProdCLM.symm z‖} := by
    ext z
    simp [DR]
  rw [← integral_add_compl hDR.isClosed.measurableSet hGi, hc]
  gcongr ?_ + ?_
  · -- On the disc the weight is at most `1`.
    have hEp : Continuous fun z ↦ ‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 +
        ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 + ‖ξ z‖ ^ 2 := by fun_prop
    refine setIntegral_mono_on (hGc.continuousOn.integrableOn_compact hDR)
      (hEp.continuousOn.integrableOn_compact hDR) hDR.isClosed.measurableSet fun z _ ↦ ?_
    have hρ1 : cylindricalWeight z ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
    have := mul_le_mul_of_nonneg_right hρ1 (sq_nonneg ‖ξ z‖)
    simp only [stdComplexLineReal, stdComplexLineImag]
    linarith
  · exact setIntegral_cylindricalWeight_mul_add_le p hξ hξc R

end Energy

end Floer.PSSPlane

namespace SymplecticForm

open Floer Floer.PSSPlane ConformalSobolev ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : PSSPlane} {H : ℝ → V → ℝ}

/-- The real derivative $`(a, b) = d\varphi(1, 0)` of the end lift $`\varphi` of a PSS plane at
{lean}`ζ` satisfies $`a^2 + b^2 = (2\pi |\varphi \zeta|)^2`, and $`2\pi |\varphi \zeta|` is
positive. -/
private theorem sq_add_sq_fderiv_realChart_cylindricalEndLift (p : PSSPlane) (ζ : ℝ × ℝ) :
    (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 ^ 2 +
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 ^ 2 =
      (2 * π * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖) ^ 2 ∧
    0 < 2 * π * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ := by
  constructor
  · have hab : (fderiv ℝ (realChart p.cylindricalEndLift) ζ).det =
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 ^ 2 +
          (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 ^ 2 :=
      (TauCeti.Complex.sq_add_sq_fderiv_realChart (p.hasDerivAt_cylindricalEndLift _)).symm
    rw [← hab, det_fderiv_realChart_cylindricalEndLift]
  · have hne : Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ) ≠ 0 := by
      rw [TauCeti.Complex.equivRealProdCLM_symm_realChart]
      exact p.cylindricalEndLift_ne_zero _
    exact mul_pos Real.two_pi_pos (norm_pos_iff.2 hne)

/-- *The zeroth-order part of the linearized operator in end coordinates.* Let {lean}`u` solve the
Floer equation for the perturbation of the PSS plane {lean}`p` at the point $`w = \varphi(\zeta)` of
the end, with $`\varepsilon s \ge 2`, where $`\varphi` is the end lift, and let each $`H(t)` be
$`C^2`. Then the zeroth-order part $`C_{\mathrm{end}}(\zeta)` of the linearized operator of the end
datum $`H(t)\,dt` along $`u \circ \varphi`, with the structures $`J \circ \varphi`, is
$`a C(w) - b J C(w)`, where $`C(w)` is the zeroth-order part in the coordinate of $`\mathbb{C}`,
$`J = J(w, u(w))` and $`(a, b) = d\varphi(1, 0)`. -/
theorem floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) (v : V) :
    ω.floerLinearizationCoeff
        (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ v =
      (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).1 •
          ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (realChart p.cylindricalEndLift ζ) v -
        (fderiv ℝ (realChart p.cylindricalEndLift) ζ stdComplexLineReal).2 •
          J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ))
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
              (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
              u (realChart p.cylindricalEndLift ζ) v) := by
  -- The off-solution identity, where the Floer operator vanishes.
  have h := congrArg (fun A : V →L[ℝ] V ↦ A v)
    (ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_eq_sub hH hHs (J := J) hζ hu)
  rw [(floerOperator_eq_zero_iff ω J _ _ u _).2 hfl, map_zero, smul_zero, sub_zero] at h
  simpa only [sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap'] using h

/-- *The zeroth-order part of the linearized operator on the end.* Let {lean}`u` solve the Floer
equation for the perturbation of the PSS plane {lean}`p` at the point $`w = \varphi(\zeta)` of the
end, with $`\varepsilon s \ge 2`, where $`\varphi` is the end lift, and let each $`H(t)` be $`C^2`.
Then the zeroth-order part $`C(w)` of the linearized operator in the coordinate of $`\mathbb{C}` is
controlled by the zeroth-order part $`C_{\mathrm{end}}(\zeta)` of the linearized operator of the end
datum $`H(t)\,dt` along $`u \circ \varphi`, with the factor $`2\pi |w|` of the end lift:
$`2\pi |w| \|C(w)\| \le (1 + \|J(w, u(w))\|) \|C_{\mathrm{end}}(\zeta)\|`. -/
theorem mul_norm_floerLinearizationCoeff_cylindricalEndLift_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    2 * π * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ *
        ‖ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
          u (realChart p.cylindricalEndLift ζ)‖ ≤
      (1 + ‖(J (realChart p.cylindricalEndLift ζ)
          (u (realChart p.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerLinearizationCoeff
          (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ‖ := by
  -- The end coefficient is `(a - b J) C`, and `a² + b²` is `(2π |w|)²`.
  obtain ⟨hdet, hr⟩ := sq_add_sq_fderiv_realChart_cylindricalEndLift p ζ
  exact (J _ _).mul_opNorm_le_of_eq_smul_sub_smul
    (ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply hH hHs hζ hu hfl) hdet hr

/-- *The zeroth-order parts of two PSS-plane perturbations on the end.* Let {lean}`u` solve the
Floer equations for the perturbations of the PSS plane {lean}`p` given by two period-one
Hamiltonians {lean}`H` and {lean}`H'`, with each $`H(t)` and $`H'(t)` of class $`C^2`, for the same
structures {lean}`J` at the point $`w = \varphi(\zeta)` of the end, with $`\varepsilon s \ge 2`.
Then the difference of the zeroth-order parts $`C(w)` and $`C'(w)` of the linearized operators in
the coordinate of $`\mathbb{C}` is controlled by the difference of the zeroth-order parts
$`C_{\mathrm{end}}(\zeta)` and $`C'_{\mathrm{end}}(\zeta)` of the linearized operators of the end
data $`H(t)\,dt` and $`H'(t)\,dt` along $`u \circ \varphi`, with the factor $`2\pi |w|` of the end
lift:
$`2\pi |w| \|C(w) - C'(w)\| \le (1 + \|J(w, u(w))\|) \|C_{\mathrm{end}}(\zeta) - C'_{\mathrm{end}}(\zeta)\|`.
-/
theorem mul_norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_cylindricalEndLift_le
    (ω : SymplecticForm V) {H' : ℝ → V → ℝ} (hH : Periodic H 1) (hH' : Periodic H' 1)
    (hHs : ∀ t, ContDiff ℝ 2 (H t)) (hHs' : ∀ t, ContDiff ℝ 2 (H' t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 2 ≤ p.endSign * ζ.1) (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hfl' : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    2 * π * ‖Complex.equivRealProdCLM.symm (realChart p.cylindricalEndLift ζ)‖ *
        ‖ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (realChart p.cylindricalEndLift ζ) -
          ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x 1)
            (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x Complex.I)
            u (realChart p.cylindricalEndLift ζ)‖ ≤
      (1 + ‖(J (realChart p.cylindricalEndLift ζ)
          (u (realChart p.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerLinearizationCoeff
            (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ -
          ω.floerLinearizationCoeff
            (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ H' ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ‖ := by
  -- The end coefficients are `(a - b J) C` and `(a - b J) C'`, hence so is their difference; and
  -- `a² + b²` is `(2π |w|)²`.
  obtain ⟨hdet, hr⟩ := sq_add_sq_fderiv_realChart_cylindricalEndLift p ζ
  refine (J _ _).mul_opNorm_le_of_eq_smul_sub_smul (fun v ↦ ?_) hdet hr
  rw [sub_apply,
    ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply hH hHs hζ hu hfl v,
    ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_apply hH' hHs' hζ hu hfl' v,
    sub_apply, map_sub, smul_sub, smul_sub]
  abel

/-- *The coefficient field on conformal jets on the end.* Let {lean}`u` solve the Floer equation for
the perturbation of the PSS plane {lean}`p` at the point $`w = \varphi(\zeta)` of the end, with
$`\varepsilon s \ge 2`, for a period-one Hamiltonian {lean}`H` with each $`H(t)` of class $`C^2`,
and let the structures at $`w` be $`J(w, \cdot) = J_q(t)`. If {lean}`B` bounds the coefficient field
on jets of the end datum $`H(t)\,dt`, with the structures $`J_q(t)`, along $`u \circ \varphi` at
{lean}`ζ`, then the coefficient field on the conformal jets of the cylindrical weight is at most
$`1 + B + (1 + B) B / \pi` at $`w`. -/
theorem norm_floerConformalJetCoeff_cylindricalEndLift_le (ω : SymplecticForm V)
    (hH : Periodic H 1) (hHs : ∀ t, ContDiff ℝ 2 (H t))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1)
    (hJz : J (realChart p.cylindricalEndLift ζ) = Jq ζ.2)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) {B : ℝ}
    (hB : ‖ω.floerJetCoeff (fun w y ↦ (Jq w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) (u ∘ realChart p.cylindricalEndLift) ζ‖ ≤ B) :
    ‖ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
      (realChart p.cylindricalEndLift ζ)‖ ≤ 1 + B + (1 + B) * B / π := by
  -- The zeroth-order part `C(w)` is at most `(1 + B) B / (2π d)` with `d = |w| ≥ 1`, and the
  -- inverse square root of the weight is at most `2 d`.
  refine (ω.norm_floerConformalJetCoeff_le_of_norm_floerJetCoeff_comp_le
    (ρ := PSSPlane.cylindricalWeight) (by simp only [hJz]) hB
    (ω.mul_norm_floerLinearizationCoeff_cylindricalEndLift_le hH hHs hζ hu hfl) ?_
    (inv_nonneg.2 pi_pos.le)).trans_eq (by ring)
  exact (p.inv_sqrt_cylindricalWeight_cylindricalEndLift_le_two_mul_norm hζ).trans_eq
    (by field_simp)

/-- *Two PSS-plane perturbations on the end.* Let $`(J, H)` and $`(J', H')` be the data of the PSS
plane {lean}`p` for two period-one Hamiltonians {lean}`H` and {lean}`H'`, with each $`H(t)` and
$`H'(t)` of class $`C^2`, at the point $`w = \varphi(\zeta)` of the end, with
$`\varepsilon s \ge 2`, and with the same structures $`J(w, \cdot) = J'(w, \cdot) = J_q(t)` there.
If {lean}`u` solves both Floer equations at $`w`, the coefficient fields on the conformal jets of
the cylindrical weight of the two linearized operators differ at $`w` by at most
$`(1 + \|J_q(t)(u w)\|) / \pi` times the difference of the zeroth-order parts $`C_{\mathrm{end}}` of
the linearized operators of the end data $`H(t)\,dt` and $`H'(t)\,dt` along $`u \circ \varphi`, with
the structures $`J_q(t)`. -/
theorem mul_norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_cylindricalEndLift_le
    (ω : SymplecticForm V) {H' : ℝ → V → ℝ} (hH : Periodic H 1) (hH' : Periodic H' 1)
    (hHs : ∀ t, ContDiff ℝ 2 (H t)) (hHs' : ∀ t, ContDiff ℝ 2 (H' t))
    {J J' : ℝ × ℝ → V → AlmostComplexStructure V} {Jq : ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ p.endSign * ζ.1)
    (hJz : J (realChart p.cylindricalEndLift ζ) = Jq ζ.2)
    (hJz' : J' (realChart p.cylindricalEndLift ζ) = Jq ζ.2)
    (hu : DifferentiableAt ℝ u (realChart p.cylindricalEndLift ζ))
    (hfl : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hfl' : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J' (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    π * ‖ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) -
      ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H' (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ)‖ ≤
      (1 + ‖(Jq ζ.2 (u (realChart p.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerLinearizationCoeff (fun ζ' y ↦ (Jq ζ'.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ H ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ -
          ω.floerLinearizationCoeff (fun ζ' y ↦ (Jq ζ'.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun ζ' ↦ H' ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ‖ := by
  set w := realChart p.cylindricalEndLift ζ
  -- Both sets of data are read with the structures `J`, as `J' w = J w`.
  have hJJ' : J' w = J w := hJz'.trans hJz.symm
  rw [ω.floerConformalJetCoeff_congr_data _ u
      (J := fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
      (J' := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (by simp only [hJJ']) rfl rfl]
  rw [hJJ'] at hfl'
  -- The end coefficients are read with the structures `J ∘ φ`, which are `J_q(t)` at `ζ`.
  have hCe (G : ℝ → V → ℝ) :
      ω.floerLinearizationCoeff
          (fun ζ' y ↦ (J (realChart p.cylindricalEndLift ζ') y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ G ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ =
        ω.floerLinearizationCoeff (fun ζ' y ↦ (Jq ζ'.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun ζ' ↦ G ζ'.2) (u ∘ realChart p.cylindricalEndLift) ζ :=
    ω.floerLinearizationCoeff_congr_data _ (funext fun y ↦ congrArg
      (fun J₀ : V → AlmostComplexStructure V ↦ (J₀ y).toLinearMap.toContinuousLinearMap) hJz)
      rfl rfl
  rw [← hCe H, ← hCe H', ← hJz]
  -- On conformal jets only the zeroth-order parts differ, scaled by `ρ^(-1/2) ≤ 1 + |w| ≤ 2 |w|`.
  have hρ := p.inv_sqrt_cylindricalWeight_cylindricalEndLift_le_two_mul_norm hζ
  refine le_trans ?_
    (ω.mul_norm_floerLinearizationCoeff_sub_floerLinearizationCoeff_cylindricalEndLift_le hH hH'
      hHs hHs' hζ hu hfl hfl')
  calc π * ‖_‖ ≤ π * ((√(PSSPlane.cylindricalWeight w))⁻¹ * _) := by
        gcongr
        exact ω.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_le _ _ _ _ _ _ _ _
    _ ≤ π * (2 * ‖Complex.equivRealProdCLM.symm w‖ * _) := by gcongr
    _ = _ := by ring

/-- *The linearized operator of a PSS plane is bounded on $`W^{1,2}`.* Let {lean}`H` be a jointly
$`C^2` period-one Hamiltonian, let {lean}`u` be $`C^1` on the plane, and let the almost complex
structures $`J(z, \cdot)` be $`C^1` along the graph of {lean}`u`. Suppose that on the part
$`\varepsilon s \ge T` of the end, read through the end lift $`\varphi`, the structures are a $`C^1`
family $`J_q(t)` of the angular coordinate $`t`, {lean}`u` is bounded and solves the Floer equation
for the perturbation of the plane, and the slice defect
$`\partial t (u \circ \varphi) - X_{H(t)}(u \circ \varphi)` of the end datum is bounded. Then the
coefficient field of the linearized Floer operator on the conformal jets of the cylindrical weight
is essentially bounded on the plane, so that
{name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` realizes $`D_u` from
$`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, V)`. -/
theorem memLp_floerConformalJetCoeff_pssPlane (ω : SymplecticForm V) (hH : Periodic H 1)
    (hHs : ContDiff ℝ 2 (uncurry H)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, ContDiffAt ℝ 1
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ContDiff ℝ 1 u) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun q : ℝ × V ↦ (Jq q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T : ℝ}
    (hJend : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → J (realChart p.cylindricalEndLift ζ) = Jq ζ.2)
    (hfl : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart p.cylindricalEndLift ζ) (u (realChart p.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart p.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {Cu Cδ : ℝ} (hub : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 →
      ‖u (realChart p.cylindricalEndLift ζ)‖ ≤ Cu)
    (hδ : ∀ ζ : ℝ × ℝ, T ≤ p.endSign * ζ.1 →
      ‖sliceDefect (fun t ↦ ω.hamiltonianVectorField (H t))
        (u ∘ realChart p.cylindricalEndLift) ζ‖ ≤ Cδ) :
    MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
      (volume.restrict univ) := by
  set M := ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ p.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
  have hcont : ContinuousOn M univ :=
    ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight (fun z _ ↦ hJ z)
      (fun z _ ↦ (contDiff_uncurry_perturbation (p := p) hH hHs 1).contDiffAt)
      (fun z _ ↦ (contDiff_uncurry_perturbation (p := p) hH hHs Complex.I).contDiffAt)
      hu.contDiffOn
  -- On the compact disc `|w| ≤ exp (2π max T 2)` the field is continuous, hence bounded.
  obtain ⟨B₀, hB₀⟩ := (isCompact_setOf_norm_equivRealProdCLM_symm_le
    (Real.exp (2 * π * max T 2))).exists_bound_of_continuousOn (hcont.mono (subset_univ _))
  -- On the end the coefficient field of the end datum is bounded, by the estimate on cylinders.
  obtain ⟨B, hB⟩ := ω.exists_forall_norm_floerJetCoeff_le hHs hJq
    (u ∘ realChart p.cylindricalEndLift) Cu Cδ
  refine memLp_top_of_bound (hcont.aestronglyMeasurable MeasurableSet.univ)
    (max B₀ (1 + B + (1 + B) * B / π)) (Eventually.of_forall fun z ↦ ?_)
  rcases le_or_gt ‖Complex.equivRealProdCLM.symm z‖ (Real.exp (2 * π * max T 2)) with hz | hz
  · exact (hB₀ z hz).trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  -- A point beyond the disc is `φ(ζ)` for some `ζ = (s, t)` with `ε s > max T 2`, `t ∈ [0, 1)`.
  obtain ⟨ζ, hζ1, hζ2, rfl⟩ := p.exists_realChart_cylindricalEndLift_eq hz
  have hζT := (le_max_left T 2).trans hζ1.le
  exact ω.norm_floerConformalJetCoeff_cylindricalEndLift_le hH
    (fun t ↦ hHs.comp (contDiff_const.prodMk contDiff_id)) ((le_max_right T 2).trans hζ1.le)
    (hJend ζ hζT) ((hu.differentiable one_ne_zero) _) (hfl ζ hζT)
    (hB ζ (Ico_subset_Icc_self hζ2) (hub ζ hζT) (hδ ζ hζT))

/-! ### Peetre's argument on the plane -/

variable {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}

/-- *The semi-Fredholm estimate in the norm of $`W^{1,2}`.* Let the coefficient field of the
linearized Floer operator $`D_u` on conformal jets be essentially bounded on the plane, and let
$`D_u` satisfy the semi-Fredholm estimate of a PSS plane, with the $`W^{1,2}` norm of the cylinder
on the end $`\varepsilon s > R` and of the plane on the disc $`|w| \le \exp (2\pi R)`, up to an
$`L^2` norm on the disc $`K = \{|w| \le \exp(2\pi (R + 1))\}`. Then the realization of $`D_u` on
$`W^{1,2}` satisfies the estimate $`\|x\| \le A (\|D_u x\| + \|\sqrt{\rho} \xi\|_{L^2(K)})` on the
jets $`x` of test sections that Peetre's argument needs. -/
private theorem exists_norm_le_floerConformalSobolevOperator_pssPlane (ω : SymplecticForm V)
    (p : PSSPlane)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight J Ks Kt u) ∞
      (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < p.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2)) :
    ∃ A, ∀ x : H1 V univ PSSPlane.cylindricalWeight,
      (x : Lp (V × V × V) 2 (volume.restrict univ)) ∈
          jetSubmodule V univ PSSPlane.cylindricalWeight →
        ‖x‖ ≤ A * (‖ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight J Ks Kt u x‖ +
          ‖restrictWeightedValue V univ
            {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))} x‖) := by
  -- The weighted energy is at most `4π²` times the left side of the semi-Fredholm estimate.
  refine ω.exists_forall_norm_le_mul_norm_floerConformalSobolevOperator_add_of_integral_le
    isWeight_cylindricalWeight hM (isCompact_setOf_norm_equivRealProdCLM_symm_le _)
    (subset_univ _) (C := 4 * π ^ 2 * C) fun ξ hξ ↦ ?_
  obtain ⟨hξs, hξc, -⟩ := mem_testSection_iff.1 hξ
  have hEp0 : 0 ≤ ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
      (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
        ‖ξ z‖ ^ 2) := setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦ by positivity)
  have hπ : 1 ≤ 4 * π ^ 2 := by nlinarith [Real.two_le_pi]
  rw [setIntegral_univ]
  refine (integral_cylindricalWeight_mul_add_le p (hξs.of_le one_le_two) hξc R).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left (hest hξs hξc) (show (0 : ℝ) ≤ 4 * π ^ 2 by positivity),
    mul_le_mul_of_nonneg_left hEp0 (show (0 : ℝ) ≤ 4 * π ^ 2 - 1 by linarith)]

/-- *The linearized operator of a PSS plane has finite-dimensional kernel on $`W^{1,2}`.* Let the
coefficient field of $`D_u` on the conformal jets of the cylindrical weight be essentially bounded
on the plane ({name}`TauCeti.SymplecticForm.memLp_floerConformalJetCoeff_pssPlane`), and let $`D_u`
satisfy the semi-Fredholm estimate of the PSS plane {lean}`p`: for some {lean}`C` and {lean}`R`,
every $`C^2` section $`\xi` of compact support satisfies

$`\int_{\varepsilon s > R} (\|\partial s (\xi \circ \varphi)\|^2 + \|\partial t (\xi \circ \varphi)\|^2 + \|\xi \circ \varphi\|^2) +`
$`\int_{\|w\| \le e^{2\pi R}} (\|\partial s \xi\|^2 + \|\partial t \xi\|^2 + \|\xi\|^2) \le C \left(\int \|D_u \xi\|^2 + \int_{\|w\| \le e^{2\pi (R + 1)}} \|\xi\|^2\right)`,

the first integral over $`\{s \mid \varepsilon s > R\} \times [0, 1]` in the cylinder coordinates of
the end lift $`\varphi`, as for a finite-energy plane
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Plane.SemiFredholm")}`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_add_of_finite_energy`).
Then the realization of $`D_u` from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, V)` has
finite-dimensional kernel. -/
theorem finiteDimensional_ker_floerConformalSobolevOperator_pssPlane
    (ω : SymplecticForm V) (p : PSSPlane)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight J Ks Kt u) ∞
      (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < p.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2)) :
    FiniteDimensional ℝ
      (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight J Ks Kt u).ker := by
  obtain ⟨A, hA⟩ := exists_norm_le_floerConformalSobolevOperator_pssPlane ω p hM hest
  exact finiteDimensional_ker_of_estimate isWeight_cylindricalWeight
    (isCompact_setOf_norm_equivRealProdCLM_symm_le _) (subset_univ _) _ hA

/-- *The linearized operator of a PSS plane has closed range on $`W^{1,2}`.* Under the
hypotheses of
{name}`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_pssPlane`, the
realization of $`D_u` from $`W^{1,2}(\mathbb{C}, V)` to $`L^2(\mathbb{C}, V)` has closed range. -/
theorem isClosed_range_floerConformalSobolevOperator_pssPlane
    (ω : SymplecticForm V) (p : PSSPlane)
    (hM : MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight J Ks Kt u) ∞
      (volume.restrict univ))
    {C R : ℝ} (hest : ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      (∫ ζ in {s : ℝ | R < p.endSign * s} ×ˢ Icc (0 : ℝ) 1,
          (‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ (ξ ∘ realChart p.cylindricalEndLift) ζ stdComplexLineImag‖ ^ 2 +
            ‖(ξ ∘ realChart p.cylindricalEndLift) ζ‖ ^ 2)) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * R)},
          (‖fderiv ℝ ξ z stdComplexLineReal‖ ^ 2 + ‖fderiv ℝ ξ z stdComplexLineImag‖ ^ 2 +
            ‖ξ z‖ ^ 2) ≤
        C * ((∫ z, ‖ω.floerLinearization J Ks Kt u ξ z‖ ^ 2) +
          ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * (R + 1))},
            ‖ξ z‖ ^ 2)) :
    IsClosed
      (Set.range (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight J Ks Kt u)) := by
  obtain ⟨A, hA⟩ := exists_norm_le_floerConformalSobolevOperator_pssPlane ω p hM hest
  simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using
    isClosed_range_of_estimate isWeight_cylindricalWeight
    (isCompact_setOf_norm_equivRealProdCLM_symm_le _) (subset_univ _) _ hA

end SymplecticForm

end TauCeti
