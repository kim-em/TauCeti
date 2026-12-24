/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Fredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Adjoint
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel along the capped input-exchange family pre-glued at its output end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at $`0`, $`K_c = \operatorname{cappedExchangePerturbation}(H, L, c)`
({name}`TauCeti.Floer.cappedExchangePerturbation`), $`0 \le c \le 1`, on the capped surface
$`\mathbb{C} \setminus \{1\}` ({name}`TauCeti.Floer.cappedDomain`), in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`. Let $`u` solve the Floer equation of $`K_c`,
converging exponentially along the output end recentred at $`c` to an orbit $`x`, and let $`v` be a
Floer cylinder breaking off there. Gluing the broken configuration starts from the map
$`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` pre-glued at the recentred output
end ({name}`TauCeti.Floer.preglueAffineEnd`), which is $`u` up to the height $`R - 1` of the
recentred end and the translate of $`v` beyond $`R + 1`.

If $`u` and $`v` are regular in the sense that the formal adjoints $`D^*_u` and $`D^*_v` satisfy
injectivity estimates, the formal adjoint along $`w_R` satisfies an injectivity estimate whose
constant does not depend on $`R`
({name (full := TauCeti.SymplecticForm.eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueAffineEnd_of_cappedExchange)}`eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueAffineEnd_of_cappedExchange`
in the namespace {name}`TauCeti.SymplecticForm`). This file draws the consequence for the
realization
$`D_{w_R} : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` of the
linearized Floer operator of $`K_c` along $`w_R`, for the cylindrical weight of the capped surface:
for every large $`R` at which its coefficient field is essentially bounded, the orthogonal
complement of its range is zero. So the cokernel of the linearized operator along the pre-glued map
vanishes for long necks: the range of $`D_{w_R}` is dense, and $`D_{w_R}` is onto whenever its range
is closed. This is the linear surjectivity on which gluing a Floer cylinder to the output of the
capped family rests.

The proof applies the vanishing of the cokernel under an injectivity estimate on the capped surface,
{name}`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_capped_eq_bot`, to
$`w_R`, which is $`C^3` on the capped surface when $`u`, $`v` and the orbit $`x` are
({name}`TauCeti.Floer.contDiffOn_preglueAffineEnd_inf`).

The target is a symplectic vector space. A bound on the norm of a right inverse of $`D_{w_R}` that
is uniform in $`R`, which the Newton iteration needs, is not treated here; it is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Coefficient")}`TauCeti.SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_cappedDomain`,
in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.OutputEnd.Coefficient`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the gluing of Floer cylinders to the ends of a pair of pants and the unit
  of the product.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Real

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℝ}

/-- *The cokernel along the capped input-exchange family pre-glued at its output end vanishes for
long necks.* For $`L > 4`, $`0 \le c \le 1` and one-periodic jointly $`C^4` Hamiltonians {lean}`H`,
let $`J(z, y)` be structures, $`C^3` on the capped surface $`\mathbb{C} \setminus \{1\}` times
{lean}`V`, which are $`J_e(t)` at the points of the recentred output end chart
$`\varphi_c(\zeta) = \varphi'_{\infty}(\zeta) + (c, 0)` beyond the height $`2`, for a $`C^2` family
$`J_e`. Let {lean}`x` be a one-periodic orbit of the end Hamiltonian $`H'_{\infty}` of the positive
output end, let {lean}`u` be $`C^3` on the capped surface and a solution of the Floer equation of
the capped input-exchange datum {lean}`TauCeti.Floer.cappedExchangePerturbation H L c` at the points
of $`\varphi_c` beyond the height $`2`, and let {lean}`v` be a $`C^3` Floer cylinder for $`J_e(t)`
and $`H'_{\infty}(t) dt`, of period one in $`t`. Suppose that $`u \circ \varphi_c` converges to
{lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as $`s \to \infty`, and {lean}`v` as
$`s \to -\infty`, and that

* $`D^*_u` satisfies the injectivity estimate $`E_u(\eta) \le C_0 \int \rho^{-1} \|D^*_u \eta\|^2`
  for every $`C^2` covector field $`\eta` with compact support in the capped surface, where
  $`E_u(\eta)` is the energy of $`\eta` read beyond the height $`T \ge 0` in the charts
  {forward_lean}`TauCeti.Floer.cappedEndChart c e` of the input end and the recentred output end, as
  the $`(0, 1)`-forms $`\eta (\varphi \cdot) \circ (a' + b' J)`, plus the energy of $`\eta` on the
  core $`\Sigma_T`, and $`\rho` is the cylindrical weight of the capped surface;
* $`D^*_v` satisfies the injectivity estimate
  $`\|\eta\|^2_{W^{1,2}} \le \mathit{Cv} \|D^*_v \eta\|^2_{L^2}` on $`C^2` covector fields of period
  one in $`t` vanishing outside a strip.

Then for every large gluing parameter $`R` at which the coefficient field of the linearized Floer
operator along $`w_R = \operatorname{preglueAffineEnd}(c, 1, \infty, x, u, v, R)` on conformal jets
is essentially bounded on the capped surface, the orthogonal complement of the range of the
realization
$`D_{w_R} : W^{1,2}_0(\mathbb{C} \setminus \{1\}, V) \to L^2(\mathbb{C} \setminus \{1\}, V)` is
zero. -/
theorem
eventually_orthogonal_range_floerConformalSobolevOperator_preglueAffineEnd_eq_bot_of_cappedExchange
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 3 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C₀ * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 inf x u v R)) ∞
          (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}) →
      (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd c 1 inf x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C⁴` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    ((contDiff_uncurry_positiveEndHamiltonian (hHs inf)).of_le (by norm_num)) hx
  -- Beyond the height `2` the recentred output end stays in the capped surface, where `u` is `C³`.
  have hu₂ (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)) :=
    (hu.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2
      (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ (by linarith))))).of_le
      (by norm_num)
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_sum_setIntegral_le_floerLinearizationAdjoint_preglueAffineEnd_of_cappedExchange ω hH
      (fun q ↦ (hHs q).of_le (by norm_num)) hL hc₀ hc₁
      (fun z hz y ↦ (hJ z hz y).of_le (by norm_num)) hJe hJeq hx hxp (hu.of_le (by norm_num)) hu₂
      hF (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued map is `C³` on the capped surface.
  have hw := contDiffOn_preglueAffineEnd_inf (n := 3) (c := c) one_ne_zero hx₃ hxp hv hvp hR1
    isOpen_cappedDomain hu
  exact ω.orthogonal_range_floerConformalSobolevOperator_capped_eq_bot hc₀ hc₁
    (fun z hz ↦ hJ z (mem_cappedDomain.2 hz) _)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ 1)
    (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz _ Complex.I)
    (fun z hz ↦ hw.contDiffAt (isOpen_cappedDomain.mem_nhds (mem_cappedDomain.2 hz))) hM hT hR

end TauCeti.SymplecticForm
