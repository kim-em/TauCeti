/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Cokernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Fredholm
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import scripts.DocRoles

set_option doc.verso true

/-!
# The linearized operator along a pre-glued PSS plane is onto

Let $`u` be a map of the positive PSS plane $`\mathbb{C}`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`, whose end, read in the end lift
$`\varphi(s, t) = \exp(2\pi (s + i t))`, converges exponentially to a one-periodic orbit $`x`, and
let $`v` be a Floer cylinder breaking off that end at $`x`, running from $`x` at $`s = -\infty` to
an orbit at $`s = +\infty`. Gluing the broken plane $`(u, v)` starts from the pre-glued plane $`w_R`
= {forward}`TauCeti.Floer.PSSPlane.preglueEnd` applied to $`x`, $`u`, $`v` and $`R`, which is $`u`
up to the height $`R - 1` of the end and the translate $`v(s - 2R, t)` beyond the height $`R + 1`.
This file proves that the realization $`D_{w_R} : W^{1,2}(\mathbb{C}, V) \to L^2(\mathbb{C}, V)` of
the linearized Floer operator of the plane along $`w_R`, for the cylindrical weight of the plane, is
onto for every large gluing parameter $`R`, when $`u` and $`v` are regular in the sense of
injectivity estimates for their formal adjoints and the orbits of the Hamiltonian in a compact set
containing the values of $`v` are nondegenerate
({forward}`TauCeti.Floer.PSSPlane.eventually_surjective_floerConformalSobolevOperator_preglueEnd`).

Two results combine.

* *The cokernel vanishes for long necks.* For every large $`R` at which the coefficient field of
  $`D_{w_R}` on conformal jets is essentially bounded, the orthogonal complement of the range of
  $`D_{w_R}` is zero
  ({name (full := TauCeti.Floer.PSSPlane.eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot)}`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot`
  in the namespace {name}`TauCeti.Floer.PSSPlane`).
* *The range is closed.* On the end, $`w_R` is the translate of the finite-energy cylinder $`v`, so
  its coefficient field is essentially bounded
  ({name}`TauCeti.Floer.PSSPlane.memLp_floerConformalJetCoeff_preglueEnd`) and $`D_{w_R}` is
  Fredholm ({name}`TauCeti.Floer.PSSPlane.isFredholm_floerConformalSobolevOperator_preglueEnd`).

The two results state the structures on the end in different forms: the vanishing of the cokernel in
the end lift, $`J(\varphi(\zeta)) = J_e(\zeta_2)` beyond a height $`r`, and the Fredholm property at
the angular coordinate of a point of the plane beyond a radius. The first gives the second beyond
the radius $`\exp(2\pi r)`
({name}`TauCeti.Floer.PSSPlane.apply_eq_of_forall_realChart_cylindricalEndLift_eq`).

This is the plane counterpart of the surjectivity along a pair of pants pre-glued at an end
({forward (full := TauCeti.Floer.PSSPlane.eventually_surjective_floerConformalSobolevOperator_preglueEnd)}`eventually_surjective_floerConformalSobolevOperator_preglueEnd`
in the namespace {name}`TauCeti.SymplecticForm`). Every PSS plane is the positive plane for a
rescaled Hamiltonian ({name}`TauCeti.Floer.PSSPlane.perturbation_eq_positive`), so the statement
covers the negative plane as well. The target is a symplectic vector space, and a bound on a right
inverse of $`D_{w_R}` uniform in $`R` is not treated here.

## Main results

* {forward}`TauCeti.Floer.PSSPlane.eventually_surjective_floerConformalSobolevOperator_preglueEnd`:
  for every long neck, the linearized operator along the pre-glued plane is onto.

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
open scoped ENNReal NNReal Real Manifold

namespace TauCeti.Floer.PSSPlane

open SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The linearized operator along the pre-glued PSS plane is onto for long necks.* Let {lean}`H` be
a jointly $`C^4` period-one Hamiltonian, with globally Lipschitz suspended vector field, whose
one-periodic orbits in a compact set {lean}`K` are nondegenerate. Let {lean}`J` be $`C^3` almost
complex structures on the positive PSS plane, compatible with {lean}`ω`, which beyond the height
{lean}`r` of the end lift $`\varphi(s, t) = \exp(2\pi (s + i t))` are a $`C^2` family $`J_e(t)`. Let
{lean}`x` be a one-periodic orbit of {lean}`H`. Let {lean}`u` be a $`C^3` map of the plane which
solves the Floer equation of the perturbation of the plane on the part $`\|z\| > \exp (2\pi r)` of
the end, and let {lean}`v` be a $`C^3` Floer cylinder for $`J_e(t)` and $`H(t)\, dt`, of period one
in $`t`, with values in {lean}`K` and finite energy on $`\mathbb{R} \times [0, 1]`. Suppose that
$`u \circ \varphi` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0` as
$`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the formal adjoints $`D^*_u` and
$`D^*_v` satisfy the injectivity estimates of
{name}`eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot` (in this
namespace). Then for every large gluing parameter $`R` the realization
$`D_{w_R} : W^{1,2}(\mathbb{C}, V) \to L^2(\mathbb{C}, V)` of the linearized Floer operator of the
plane along the pre-glued plane $`w_R = \operatorname{preglueEnd}(x, u, v, R)`, for the cylindrical
weight of the plane, is onto. -/
theorem eventually_surjective_floerConformalSobolevOperator_preglueEnd (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 4 (uncurry H)) {L : ℝ≥0}
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H)) {K : Set V}
    (hK : IsCompact K) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 3 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hJc : ∀ z y, ω.Compatible (J z y))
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
    (hvK : ∀ z, v z ∈ K)
    (hvE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) v z) ≠ ⊤)
    (hnd : ∀ x : ℝ → V, Periodic x 1 →
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) → (∀ t, x t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (x 0))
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
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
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
    ∀ᶠ R in atTop, Surjective (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
      (preglueEnd x u v R)) := by
  -- The end structures `J_e(t)` have period one, as the end lift has, and are values of `J`,
  -- hence compatible with `ω`.
  have hJeper : Periodic Je 1 :=
    periodic_of_forall_comp_eq (realChart_cylindricalEndLift_add_one positive (r + 1))
      fun t ↦ hJeq _ (by simp)
  have hJec (t : ℝ) (y : V) : ω.Compatible (Je t y) := by
    have h := hJc (realChart positive.cylindricalEndLift (r + 1, t)) y
    rwa [hJeq (r + 1, t) (by simp)] at h
  -- Beyond the radius `exp (2π r)`, `J` is `J_e` at the angular coordinate.
  have hJr (z : ℝ × ℝ) (hz : Real.exp (2 * π * r) < ‖Complex.equivRealProdCLM.symm z‖) :
      J z = Je (positive.endCoord (Complex.equivRealProdCLM.symm z)).im :=
    positive.apply_eq_of_forall_realChart_cylindricalEndLift_eq
      (fun ζ hζ ↦ hJeq ζ (by rwa [endSign_positive, one_mul] at hζ)) hz
  have hvF' : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Je z.2 (v z))
        (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) v z : ℝ × ℝ →ₗ[ℝ] V) := fun z _ ↦
    (ω.floerOperator_eq_zero_iff (fun p y ↦ Je p.2 y) _ _ v z).1 (hvF z)
  -- The orbit `x` is `C³`, as an integral curve of a `C³` time-dependent Hamiltonian.
  have hx₃ : ContDiff ℝ 3 x :=
    ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := 2) (hHs.of_le (by norm_num)) hx
  -- The cokernel of `D_{w_R}` vanishes for long necks, once its coefficient field is bounded.
  have hperp := eventually_orthogonal_range_floerConformalSobolevOperator_preglueEnd_eq_bot ω hH
    hHs (fun _ _ ↦ hJ.contDiffAt) hJe hJeq hx hxp hu hF hv hvp hvF hκ hux hdux hvx hdvx hT hC₀
    hCv hest hestv
  filter_upwards [hperp, eventually_ge_atTop 1] with R hR hR1
  -- `D_{w_R}` has an essentially bounded coefficient field and is Fredholm, so its range is
  -- closed, and its orthogonal complement is zero.
  have hM := memLp_floerConformalJetCoeff_preglueEnd ω hH (hHs.of_le (by norm_num)) hL hK hJe
    hJeper (fun t y _ ↦ (hJec t y).tames) (hJ.of_le (by norm_num)) hJr hx₃ hxp hu hv hvp hvK hvF'
    hvE hnd hR1
  have hD := isFredholm_floerConformalSobolevOperator_preglueEnd ω hH hHs hL hK hJe hJeper hJec hJ
    hJr (fun z _ y ↦ hJc z y) hx₃ hxp hu hv hvp hvK hvF' hvE hnd hR1
  have := hD.isClosed_range.completeSpace_coe
  exact LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1 (hR hM))

end TauCeti.Floer.PSSPlane
