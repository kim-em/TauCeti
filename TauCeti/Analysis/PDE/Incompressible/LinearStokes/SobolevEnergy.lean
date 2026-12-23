/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.LinearStokes.Convolution
public import TauCeti.Analysis.Sobolev.BesselPotential.Energy.Basic
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`H^s` energy estimate for the linear Stokes system

Let $`E` be a finite-dimensional real inner product space with Lebesgue measure, $`\nu > 0`, and let
$`u` be a weak solution on $`(a, b)` of the linear Stokes system
$`\partial_t u - \nu \Delta u + \nabla p = \operatorname{div} F` with a matrix force
$`F \in L^2(a, b; L^2)` and continuous representative $`w` in $`L^2_{\sigma}(E)`. For every real
$`s` and $`t \in [a, b]`,

$`\|w(t)\|^2_{H^s} + \nu \int_a^t \sum_i \|\partial_i u\|^2_{H^s} \le \|w(a)\|^2_{H^s} + \nu^{-1} \int_a^t \sum_i \|F b_i\|^2_{H^s}`

({forward}`TauCeti.IsLinearStokesSolution.besselEnergy_add_mul_lintegral_le`), with the $`H^s`
energies {name}`TauCeti.besselEnergy` and an orthonormal basis $`(b_i)` of $`E`. The quantities are
extended reals, so the estimate says in particular that $`w(t) \in H^s` and
$`\nabla u \in L^2(a, b; H^s)` when $`w(a) \in H^s` and $`F \in L^2(a, b; H^s)`. Since
$`\sum_i \|\partial_i u\|^2_{H^s}` is $`(2\pi)^2` times $`\|u\|^2_{H^{s+1}} - \|u\|^2_{H^s}`
({name}`TauCeti.besselEnergy_add_one`), this is the gain of one derivative of the parabolic system.

## The argument

The weak formulation gives energy equalities only in $`L^2`. Convolution with an even integrable
kernel $`k` maps weak solutions to weak solutions
({name}`TauCeti.IsLinearStokesSolution.convolution`), so the energy equality for $`k \star u` and
Young's inequality
$`2 |\langle k \star F, \nabla(k \star u)\rangle| \le \nu \|\nabla(k \star u)\|^2 + \nu^{-1} \|k \star F\|^2`
give

$`\|k \star w(t)\|^2 + \nu \int_a^t \|\nabla(k \star u)\|^2 \le \|k \star w(a)\|^2 + \nu^{-1} \int_a^t \|k \star F\|^2`

({forward}`TauCeti.IsLinearStokesSolution.norm_sq_convolutionLp_add_integral_le`). For the smoothed
Bessel kernels $`k_n` of {module}`TauCeti.Analysis.Sobolev.BesselPotential.Energy.Basic` every term
is finite, the right side is at most the right side of the $`H^s` estimate, and the left side
increases with $`n` to the left side of the $`H^s` estimate, by monotone convergence.

## References

* J. Bedrossian and V. Vicol, *The Mathematical Analysis of the Incompressible Euler and
  Navier–Stokes Equations: An Introduction*, Graduate Studies in Mathematics 225, American
  Mathematical Society, 2022, Theorems 2.1 and 3.2, for $`H^s` energy estimates.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Set ContinuousLinearMap Real
open scoped ENNReal NNReal InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι]

open SolenoidalW1p

variable {ν a b : ℝ} {F : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)}
  {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}

/-- The force term of the energy equality, bounded by Young's inequality and integrated over
$`(a, t)`:
$`2 \int_a^t \langle \operatorname{div} F, u\rangle \le \nu \int_a^t \|\nabla u\|^2 + \nu^{-1} \int_a^t \sum_i \|F b_i\|^2`.
-/
private theorem IsLinearStokesSolution.two_mul_integral_divergenceL_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hF : MemLp F 2 (volume.restrict (Ioo a b)))
    (hν : 0 < ν) (bE : OrthonormalBasis ι ℝ E) {t : ℝ} (ht : t ∈ Icc a b) :
    2 * ∫ r in a..t, divergenceL volume (F r) (u r) ≤
      ν * (∫ r in a..t, gradientForm volume (u r) (u r)) +
        ν⁻¹ * ∫ r in a..t, ∑ i, ‖(apply ℝ E (bE i)).compLp (F r)‖ ^ 2 := by
  have hD : IntegrableOn (fun r ↦ gradientForm volume (u r) (u r)) (Ioo a b) :=
    h.memLp.integrable_gradientForm_self
  have hC (i : ι) : IntegrableOn (fun r ↦ ‖(apply ℝ E (bE i)).compLp (F r)‖ ^ 2) (Ioo a b) := by
    have hm : MemLp (fun r ↦ (apply ℝ E (bE i)).compLp (F r)) 2 (volume.restrict (Ioo a b)) :=
      ((apply ℝ E (bE i)).compLpL 2 (volume : Measure E)).comp_memLp' hF
    exact hm.norm.integrable_sq
  have hFu : IntegrableOn (fun r ↦ divergenceL volume (F r) (u r)) (Ioo a b) :=
    (ContinuousLinearMap.comp_memLp' (divergenceL (E := E) volume) hF).integrable_apply h.memLp
  have hCs : IntegrableOn (fun r ↦ ∑ i, ‖(apply ℝ E (bE i)).compLp (F r)‖ ^ 2) (Ioo a b) :=
    integrable_finsetSum _ fun i _ ↦ hC i
  have hII {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b)) : IntervalIntegrable g volume a t := by
    rw [← integrableOn_Icc_iff_integrableOn_Ioo] at hg
    exact (hg.mono_set (uIcc_subset_Icc (left_mem_Icc.2 (ht.1.trans ht.2)) ht)).intervalIntegrable
  have hm := intervalIntegral.integral_mono_on ht.1 ((hII hFu).const_mul 2)
    (((hII hD).const_mul ν).add ((hII hCs).const_mul ν⁻¹))
    fun r _ ↦ two_mul_divergenceL_le_sum hν bE _ _
  rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    ((hII hD).const_mul ν) ((hII hCs).const_mul ν⁻¹), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hm

/-- *The energy inequality after convolution.* Let $`\nu > 0` and let {lean}`u` be a weak solution
of the linear Stokes system on $`(a, b)` with no force $`f`, the matrix force $`F \in L^2` and
continuous representative {lean}`w`. For every even integrable kernel {lean}`k`, every orthonormal
basis $`(b_i)` of {lean}`E` and every $`t \in [a, b]`,
$`\|k \star w(t)\|^2 + \nu \int_a^t \sum_i \|k \star \partial_i u\|^2 \le \|k \star w(a)\|^2 + \nu^{-1} \int_a^t \sum_i \|k \star F b_i\|^2`.
-/
theorem IsLinearStokesSolution.norm_sq_convolutionLp_add_integral_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (bE : OrthonormalBasis ι ℝ E) {k : E → ℝ} (hk : Integrable k) (hke : ∀ x, k (-x) = k x)
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖convolutionLp ENNReal.ofNat_ne_top k volume (w t : Lp E 2 (volume : Measure E))‖ ^ 2 +
        ν * ∫ r in a..t, ∑ i, ‖convolutionLp ENNReal.ofNat_ne_top k volume
          ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))‖ ^ 2 ≤
      ‖convolutionLp ENNReal.ofNat_ne_top k volume (w a : Lp E 2 (volume : Measure E))‖ ^ 2 +
        ν⁻¹ * ∫ r in a..t, ∑ i, ‖convolutionLp ENNReal.ofNat_ne_top k volume
          ((apply ℝ E (bE i)).compLp (F r))‖ ^ 2 := by
  set K := convolutionLp (F := E) (p := 2) ENNReal.ofNat_ne_top k volume
  set KF := convolutionLp (F := E →L[ℝ] E) (p := 2) ENNReal.ofNat_ne_top k volume
  have hL := h.convolution hk hke
  have hL0 : (fun r ↦ K ((0 : ℝ → Lp E 2 (volume : Measure E)) r)) = 0 := by
    funext r
    simp
  rw [hL0] at hL
  -- The continuous representative of `k ⋆ u`.
  set Ks : (solenoidalLp E 2 (volume : Measure E)).toSubmodule →
      (solenoidalLp E 2 (volume : Measure E)).toSubmodule := fun x ↦
    ⟨K x, convolutionLp_mem_solenoidalLp ENNReal.ofNat_ne_top k x.property⟩
  have hKs : Continuous Ks := (K.continuous.comp continuous_subtypeVal).subtype_mk _
  set W := Ks ∘ w
  have hW : ContinuousOn W (Icc a b) := hKs.comp_continuousOn hw
  have hWr (r : ℝ) : (W r : Lp E 2 (volume : Measure E)) = K (w r) := by
    simp only [W, Ks, Function.comp_apply]
  have haeW : (fun r ↦ toLpL E 2 volume (SolenoidalW1p.convolution E hk (u r))) =ᵐ[volume.restrict
      (Ioo a b)] W := by
    filter_upwards [hae] with r hr
    exact Subtype.ext (by rw [coe_toLpL_convolution, hWr, hr])
  have hKF : MemLp (fun r ↦ KF (F r)) 2 (volume.restrict (Ioo a b)) := KF.comp_memLp' hF
  have e := hL.norm_sq_add_two_mul_integral_eq integrableOn_zero hKF hW haeW (left_mem_Icc.2
    (ht.1.trans ht.2)) ht
  simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, mul_zero,
    add_zero] at e
  -- The force term, by Young's inequality.
  have hY := hL.two_mul_integral_divergenceL_le hKF hν bE ht
  -- Rewrite the gradients and the columns of the force through the convolution.
  have hG (r : ℝ) : gradientForm volume (SolenoidalW1p.convolution E hk (u r))
      (SolenoidalW1p.convolution E hk (u r)) =
        ∑ i, ‖K ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))‖ ^ 2 := by
    rw [gradientForm_self_eq_sum bE, weakFDerivL_convolution]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact congrArg (‖·‖ ^ 2) (compLpL_convolutionLp ENNReal.ofNat_ne_top k _ _)
  have hFc (r : ℝ) (i : ι) :
      (apply ℝ E (bE i)).compLp (convolutionLp ENNReal.ofNat_ne_top k volume (F r)) =
      K ((apply ℝ E (bE i)).compLp (F r)) :=
    compLpL_convolutionLp ENNReal.ofNat_ne_top k _ _
  simp only [hG, hFc] at e hY
  have hn (r : ℝ) : ‖W r‖ = ‖K (w r : Lp E 2 (volume : Measure E))‖ := by
    rw [← Submodule.norm_coe, hWr]
  rw [hn, hn] at e
  linarith

/-! ### The limit along the smoothed Bessel kernels -/

/-- The convolved columns of an $`L^2`-in-time matrix field have integrable squared norms. -/
private theorem integrableOn_sum_norm_sq_convolutionLp (bE : OrthonormalBasis ι ℝ E)
    {G : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (k : E → ℝ) :
    IntegrableOn (fun r ↦ ∑ i, ‖convolutionLp ENNReal.ofNat_ne_top k volume
      ((apply ℝ E (bE i)).compLp (G r))‖ ^ 2) (Ioo a b) :=
  integrable_finsetSum _ fun i _ ↦ (((convolutionLp (F := E) (p := 2) ENNReal.ofNat_ne_top k
    volume).comp ((apply ℝ E (bE i)).compLpL 2 (volume : Measure E))).comp_memLp'
      hG).norm.integrable_sq

private theorem ofReal_intervalIntegral_sum_norm_sq_convolutionLp (bE : OrthonormalBasis ι ℝ E)
    {G : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (k : E → ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ENNReal.ofReal (∫ r in a..t, ∑ i, ‖convolutionLp ENNReal.ofNat_ne_top k volume
      ((apply ℝ E (bE i)).compLp (G r))‖ ^ 2) =
      ∫⁻ r in Ioo a t, ∑ i, ENNReal.ofReal (‖convolutionLp ENNReal.ofNat_ne_top k volume
        ((apply ℝ E (bE i)).compLp (G r))‖ ^ 2) := by
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal ((integrableOn_sum_norm_sq_convolutionLp bE hG k).mono_set
      (Ioo_subset_Ioo_right ht.2)) (ae_of_all _ fun r ↦ by simp only [Pi.zero_apply]; positivity)]
  exact lintegral_congr fun r ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity

private theorem lintegral_sum_besselEnergy_eq_iSup (bE : OrthonormalBasis ι ℝ E)
    {G : ℝ → Lp (E →L[ℝ] E) 2 (volume : Measure E)} (hG : MemLp G 2 (volume.restrict (Ioo a b)))
    (s : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    ∫⁻ r in Ioo a t, ∑ i, besselEnergy s ((apply ℝ E (bE i)).compLp (G r)) =
      ⨆ n : ℕ, ∫⁻ r in Ioo a t, ∑ i, ENNReal.ofReal (‖convolutionLp ENNReal.ofNat_ne_top
        (gaussBesselKernel s n) volume ((apply ℝ E (bE i)).compLp (G r))‖ ^ 2) := by
  have hm (r : ℝ) : Monotone fun n : ℕ ↦ ∑ i, ENNReal.ofReal (‖convolutionLp
      ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume ((apply ℝ E (bE i)).compLp (G r))‖ ^ 2) :=
    fun m n hmn ↦ Finset.sum_le_sum fun i _ ↦
      monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq s _ hmn
  rw [← lintegral_iSup' (fun n ↦ ?_) (.of_forall hm)]
  · refine lintegral_congr fun r ↦ ?_
    simp_rw [← iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq s]
    exact ENNReal.finsetSum_iSup_of_monotone fun i ↦
      monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq s _
  · exact ((integrableOn_sum_norm_sq_convolutionLp bE hG (gaussBesselKernel s n)).mono_set
      (Ioo_subset_Ioo_right ht.2)).aemeasurable.ennreal_ofReal.congr
      (ae_of_all _ fun r ↦ ENNReal.ofReal_sum_of_nonneg fun i _ ↦ by positivity)

/-- *The $`H^s` energy estimate for the linear Stokes system.* Let $`\nu > 0` and let {lean}`u` be a
weak solution of the linear Stokes system on $`(a, b)` with no force $`f`, the matrix force
$`F \in L^2` and continuous representative {lean}`w`. For every real {lean}`s`, every orthonormal
basis $`(b_i)` of {lean}`E` and every $`t \in [a, b]`,
$`\|w(t)\|^2_{H^s} + \nu \int_a^t \sum_i \|\partial_i u\|^2_{H^s} \le \|w(a)\|^2_{H^s} + \nu^{-1} \int_a^t \sum_i \|F b_i\|^2_{H^s}`
in $`[0, \infty]`, with $`\partial_i u = (\nabla u) b_i`. -/
theorem IsLinearStokesSolution.besselEnergy_add_mul_lintegral_le
    (h : IsLinearStokesSolution ν 0 F a b u) (hν : 0 < ν)
    (hF : MemLp F 2 (volume.restrict (Ioo a b))) (hw : ContinuousOn w (Icc a b))
    (hae : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (bE : OrthonormalBasis ι ℝ E) (s : ℝ) {t : ℝ} (ht : t ∈ Icc a b) :
    besselEnergy s (w t : Lp E 2 (volume : Measure E)) +
        ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ∑ i, besselEnergy s
          ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r))) ≤
      besselEnergy s (w a : Lp E 2 (volume : Measure E)) +
        ENNReal.ofReal ν⁻¹ * ∫⁻ r in Ioo a t, ∑ i, besselEnergy s
          ((apply ℝ E (bE i)).compLp (F r)) := by
  have hD : MemLp (fun r ↦ weakFDerivL E 2 (volume : Measure E) (u r)) 2
      (volume.restrict (Ioo a b)) := (weakFDerivL E 2 (volume : Measure E)).comp_memLp' h.memLp
  have hg : Monotone fun n : ℕ ↦ ENNReal.ofReal ν * ∫⁻ r in Ioo a t, ∑ i, ENNReal.ofReal
      (‖convolutionLp ENNReal.ofNat_ne_top (gaussBesselKernel s n) volume
        ((apply ℝ E (bE i)).compLp (weakFDerivL E 2 volume (u r)))‖ ^ 2) := fun m n hmn ↦
    mul_le_mul_right (lintegral_mono fun r ↦ Finset.sum_le_sum fun i _ ↦
      monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq s _ hmn) _
  rw [lintegral_sum_besselEnergy_eq_iSup bE hD s ht,
    ← iSup_ofReal_norm_convolutionLp_gaussBesselKernel_sq s (w t : Lp E 2 (volume : Measure E)),
    ENNReal.mul_iSup, ENNReal.iSup_add_iSup_of_monotone
      (monotone_ofReal_norm_convolutionLp_gaussBesselKernel_sq s _) hg]
  refine iSup_le fun n ↦ ?_
  have hr := ENNReal.ofReal_le_ofReal (h.norm_sq_convolutionLp_add_integral_le hν hF hw hae bE
    (integrable_gaussBesselKernel s n) (gaussBesselKernel_neg s n) ht)
  rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hν.le
      (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ by positivity)),
    ENNReal.ofReal_add (by positivity) (mul_nonneg (inv_nonneg.2 hν.le)
      (intervalIntegral.integral_nonneg ht.1 fun r _ ↦ by positivity)),
    ENNReal.ofReal_mul hν.le, ENNReal.ofReal_mul (inv_nonneg.2 hν.le),
    ofReal_intervalIntegral_sum_norm_sq_convolutionLp bE hD _ ht,
    ofReal_intervalIntegral_sum_norm_sq_convolutionLp bE hF _ ht] at hr
  refine hr.trans ?_
  gcongr with r i
  · exact ofReal_norm_convolutionLp_gaussBesselKernel_sq_le s n _
  · exact ofReal_norm_convolutionLp_gaussBesselKernel_sq_le s n _

end TauCeti
