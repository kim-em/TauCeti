/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Patching
import TauCeti.Geometry.Symplectic.Floer.Plane.Fredholm
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# The cokernel of the linearized operator along a pre-glued PSS plane

Let $`u` be a map of the positive PSS plane $`\mathbb{C}`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, whose end, read in the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`, converges exponentially to a one-periodic orbit $`x`, and
let $`v` be a Floer cylinder breaking off that end at $`x`. Gluing the broken plane $`(u, v)` starts
from the pre-glued plane $`w_R` = {forward_lean}`TauCeti.Floer.PSSPlane.preglueEnd x u v R`, which
is $`u` up to the height $`R - 1` of the end and the translate $`v(s - 2R, t)` beyond $`R + 1`.

If $`u` and $`v` are regular in the sense that the formal adjoints $`D^*_u` and $`D^*_v` satisfy
injectivity estimates, the formal adjoint along $`w_R` satisfies an injectivity estimate whose
constant does not depend on $`R`
({name (full := TauCeti.Floer.PSSPlane.eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates)}`eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates`
in the namespace {name}`TauCeti.Floer.PSSPlane`). This file draws the consequence for the
realization $`D_{w_R} : W^{1,2}(\mathbb{C}, V) \to L^2(\mathbb{C}, V)` of the linearized Floer
operator along $`w_R` for the cylindrical weight of the plane: for every large $`R` at which its
coefficient field on conformal jets is essentially bounded, the orthogonal complement of its range
is zero
({forward (full := TauCeti.Floer.PSSPlane.eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot)}`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`
in the namespace {name}`TauCeti.Floer.PSSPlane`). So the cokernel of the linearized operator along
the pre-glued plane vanishes for long necks: the range of $`D_{w_R}` is dense, and $`D_{w_R}` is
onto whenever its range is closed. This is the linear surjectivity on which the gluing of a Floer
cylinder to the end of a regular PSS plane rests.

The proof applies the vanishing of the cokernel of a PSS plane under an injectivity estimate,
{name}`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot`, to
$`w_R`, which is $`C^3` when $`u`, $`v` and the orbit $`x` are
({name}`TauCeti.Floer.PSSPlane.contDiff_preglueEnd`). It is the plane counterpart of the vanishing
of the cokernel along a pair of pants pre-glued at an end
({forward (full := TauCeti.Floer.PSSPlane.eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot)}`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`
in the namespace {name}`TauCeti.SymplecticForm`). Every PSS plane is the positive plane for the
Hamiltonian $`\varepsilon H(\varepsilon t)`
({name}`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the statement covers the negative
plane as well.

The target is a symplectic vector space. A bound on the norm of a right inverse of $`D_{w_R}` that
is uniform in $`R`, which the Newton iteration needs, is not treated here.

## Main results

* {forward (full := TauCeti.Floer.PSSPlane.eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot)}`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`,
  in the namespace {name}`TauCeti.Floer.PSSPlane`: for every long neck, the cokernel of the
  linearized operator along the pre-glued plane vanishes.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in _Contact and symplectic geometry_, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the linearized operator along a pre-glued curve.
-/

public section

open Filter Function Set MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal Real

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The cokernel along the pre-glued PSS plane vanishes for long necks.* Let {lean}`H` be a jointly
$`C^4` period-one Hamiltonian, and let {lean}`J` be almost complex structures on the positive PSS
plane, $`C^3` on the plane times {lean}`V`, which beyond the height {lean}`r` of the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))` are a $`C^2` family $`J_e(t)`. Let {lean}`x` be a
one-periodic orbit of {lean}`H`. Let {lean}`u` be a $`C^3` map of the plane which solves the Floer
equation of the perturbation of the plane on the part $`\|z\| > \exp (2\pi r)` of the end, and let
{lean}`v` be a $`C^3` Floer cylinder for $`J_e(t)` and $`H(t)\, dt`, of period one in $`t`. Suppose
that $`u \circ \varphi` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as
$`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that

* $`D^*_u` satisfies the injectivity estimate $`E_u(\eta) \le C_0 \int \rho^{-1} \|D^*_u \eta\|^2`
  for every $`C^2` covector field $`\eta` with compact support, where $`E_u(\eta)` is the energy of
  $`\eta` read in the end lift beyond the height $`T \ge 0` as the $`(0, 1)`-form
  $`\eta' = \eta (\varphi \cdot) \circ (a' + b' J)`, plus the energy of $`\eta` on the disc
  $`\|z\| \le \exp (2\pi T)`, and $`\rho^{-1} = 1 + \|z\|^2` is the inverse of the cylindrical
  weight;
* $`D^*_v` satisfies the injectivity estimate $`\|\eta\|^2_{W^{1,2}} \le C_v \|D^*_v \eta\|^2_{L^2}`
  on $`C^2` covector fields of period one in $`t` vanishing outside a strip.

Then for every large gluing parameter $`R` at which the coefficient field of the linearized Floer
operator along $`w_R = \operatorname{preglueEnd}(x, u, v, R)` on conformal jets is essentially
bounded, the orthogonal complement of the range of the realization
$`D_{w_R} : W^{1,2}(\mathbb{C}, V) \to L^2(\mathbb{C}, V)` is zero. -/
theorem eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z y, ContDiffAt ℝ 3
      (fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJe : ContDiff ℝ 2 fun q : ℝ × V ↦ (Je q.1 q.2).toLinearMap.toContinuousLinearMap) {r : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, r < ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 3 u)
    (hF : ∀ z, Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖ →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedFDeriv
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
          z : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (κ * s))
    {T C₀ Cv : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀) (hCv : 0 ≤ Cv)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart positive.cylindricalEndLift)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in {z | ‖Complex.equivRealProdCLM.symm z‖ ≤ Real.exp (2 * π * T)},
          sobolevDensity η z ≤
      C₀ * ∫ z, (PSSPlane.cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        u η z‖ ^ 2)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, MemLp (ω.floerConformalJetCoeff PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)) ∞ (volume.restrict univ) →
      (ω.floerConformalSobolevOperator univ PSSPlane.cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
        (preglueEnd x u v R)).rangeᗮ = ⊥ := by
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2)
    (hHs.of_le (by norm_num)) hx
  -- The uniform injectivity estimate of the formal adjoint along `w_R`.
  have hunif :=
    eventually_setIntegral_add_setIntegral_le_floerLinearizationAdjoint_preglueEnd_of_estimates
    ω hH (hHs.of_le (by norm_num)) (fun z y ↦ (hJ z y).of_le (by norm_num)) hJe hJeq hx hxp
    (hu.of_le (by norm_num)) (fun z _ ↦ (hu.of_le (by norm_num)).contDiffAt) hF
    (hv.of_le (by norm_num)) hvp hvF hκ hux hdux hvx hdvx hT hC₀ hCv hest hestv
  filter_upwards [hunif, eventually_ge_atTop 1] with R hR hR1 hM
  -- The pre-glued plane is `C³`, and the perturbation of the plane is `C⁴`.
  have hw : ContDiff ℝ 3 (preglueEnd x u v R) := contDiff_preglueEnd hx₃ hxp hu hv hvp hR1
  exact ω.orthogonal_range_floerConformalSobolevOperator_positive_eq_bot
    (fun z ↦ hJ z _) (fun z ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs 1).contDiffAt)
    (fun z ↦ (contDiff_uncurry_perturbation (p := positive) hH hHs Complex.I).contDiffAt) hw hM hR

end TauCeti.Floer.PSSPlane
