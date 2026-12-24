/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint
import TauCeti.Analysis.Complex.ThricePuncturedSphere.MovingEnds
import scripts.DocRoles

set_option doc.verso true

/-!
# Pre-gluing a Floer cylinder at the ends of the associativity family

The associativity family
$`K_{\tau} = \operatorname{associativityPerturbation}(H, \mathrm{Hout}, G, G', L, \tau)`
({name}`TauCeti.Floer.associativityPerturbation`) lives on spheres with three input ends at the
moving punctures $`c_i = \operatorname{associativityCenter}(f, \tau, i)`, of scales
$`a_i = \operatorname{associativityScale}(f, \tau, i)` for the plumbing factor
$`f = e^{-2\pi L} / 4`, and an output end at $`\infty`. The input end $`i` is the end $`0` of the
pair of pants moved by the affine map $`w \mapsto c_i + a_i w`, read in the chart
$`\psi_i = \operatorname{realChart}(z \mapsto c_i + a_i \varphi_0(z))`, and the output end is the
end $`\infty` itself, read in the positive end chart $`\varphi'_{\infty}`. A Floer cylinder breaking
off one of these ends is pre-glued there by {name}`TauCeti.Floer.preglueAffineEnd` (in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine`), which at the output
end is the pre-glued pair of pants $`\operatorname{preglueEnd}(\infty)`. This file supplies the two
estimates that the gluing of these broken configurations starts from, at every end of the family.

* *The end data.* The estimates at a moved end take the end data in angular form. For $`L > 2` and
  every $`\tau`, beyond the height $`2` of the input end $`i` the datum
  $`w \mapsto K_{\tau}(c_i + a_i w) \circ (a_i \cdot)` is $`H_i(t)` times the angular form of the
  end $`0`
  ({name}`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`), and
  beyond the height $`2` of the output end $`K_{\tau}` is $`\mathrm{Hout}(t)` times the angular form
  of the end $`\infty`
  ({name}`TauCeti.Floer.associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf`).
* *The pre-gluing error is exponentially small.* When a solution $`u` of the Floer equation of
  $`K_{\tau}` converges to an orbit $`x` in $`C^1` at an exponential rate on an end, and a Floer
  cylinder $`v` of the end data converges to $`x` as $`s \to -\infty`, the Floer operator of the
  pre-glued map, read in the chart of the end, is at most $`C' e^{-\kappa R}` for large $`R`
  ({forward (full := TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_associativity)}`exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_associativity`
  at an input end,
  {forward (full := TauCeti.SymplecticForm.exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_associativity)}`exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_associativity`
  at the output end, in the namespace {name}`TauCeti.SymplecticForm`).
* *The far-end estimate of the formal adjoint.* If moreover the formal adjoint of the linearized
  operator along $`v` satisfies an injectivity estimate with constant $`C_v`, then for $`L > 4` and
  every large $`R` the formal adjoint $`D^*_{w_R}` of the linearized operator of $`K_{\tau}` along
  the pre-glued map $`w_R` satisfies the injectivity estimate with constant $`64 \pi^2 C_v` on
  covector fields supported in the part $`s > R / 2` of the end, with weight $`|z - c_i|^2` at the
  input end $`i` and $`|z|^2` at the output end. These are, in the same namespace,
  {forward (full := TauCeti.SymplecticForm.eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd)}`eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd`
  and
  {forward (full := TauCeti.SymplecticForm.eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueEnd)}`eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueEnd`.
  The constant does not depend on $`R`; the bound $`L > 4` is the one under which $`K_{\tau}` is
  smooth off the input punctures.

These are the cases of the end $`0` moved by $`w \mapsto c_i + a_i w` and of the end $`\infty` of
the estimates at a moved end, in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine` and
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Adjoint`. The target is a
symplectic vector space. The estimate of the formal adjoint on the rest of the sphere, where $`w_R`
is $`u`, its patching with the far-end estimate, and the Newton iteration are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the pre-gluing construction, its error estimate and the uniformly bounded right inverses of
  glued Cauchy–Riemann operators.
-/

public section

open Filter Set Function ContinuousLinearMap Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_zero_add_one_mul)

namespace TauCeti

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- *The pre-gluing error at an input end of the associativity family.* Let $`L > 2`, let $`\psi_i`
be the chart $`\operatorname{realChart}(z \mapsto c_i + a_i \varphi_0(z))` of the input end
{lean}`i` of the configuration at {lean}`τ`, and let $`H_i` be a one-periodic $`C^2` Hamiltonian.
Let {lean}`u` solve the Floer equation of the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at the points $`\psi_i(\zeta)`
beyond the height $`2`, for an almost complex structure which is $`J_i(t)` there, with $`J_i`
continuous. Let {lean}`x` be a one-periodic orbit of $`H_i`, and {lean}`v` a Floer cylinder for
$`J_i`, $`H_i`, of period one in $`t`. If $`u \circ \psi_i` converges to {lean}`x` in $`C^1` at the
exponential rate $`\kappa > 0` as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, then for every
large $`R` the Floer operator of the map pre-glued at the input end, read in $`\psi_i`, is at most
$`C' e^{-\kappa R}` on $`(2, \infty) \times [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) {i : Fin 3} (hH : Periodic (H i) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H i))) {x : ℝ → V} {u v : ℝ × ℝ → V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ji : ℝ → V → AlmostComplexStructure V} {C κ : ℝ}
    (hJi : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Ji ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Ji t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t) (hxper : Periodic x 1)
    (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H i p.2) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H i p.2)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R ∘
          realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
        z‖ ≤ C' * Real.exp (-(κ * R)) := by
  obtain ⟨ha, -, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- On the input end `0` the end Hamiltonian is `H_i` itself.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H i) zero = H i :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  have h := ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer (q := zero)
    (ha i) (H := fun _ ↦ H i) (T₀ := 2)
    (fun w y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm hL τ hH hw y)
    hH hHs (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hJi ζ hζ) hJc
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hfloer ζ hζ)
    (by rwa [hHe]) hxper hκ (by simpa only [realChart_add_mul_positiveEndChart_zero] using hu')
    (by rwa [realChart_add_mul_comp_positiveEndChart_zero, hHe]) hvd hv (by rwa [hHe]) hvper
    (by simpa only [hHe] using hvF)
  simpa only [hHe, realChart_add_mul_comp_positiveEndChart_zero] using h

/-- *The pre-gluing error at the output end of the associativity family.* Let $`L > 2` and let
{lean}`Hout` be a one-periodic $`C^2` Hamiltonian, whose end Hamiltonian in the positive end chart
$`\varphi'_{\infty}` is $`H'(t, y) = -\mathrm{Hout}(-t, y)`. Let {lean}`u` solve the Floer equation
of the associativity family {lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at the
points $`\varphi'_{\infty}(\zeta)` beyond the height $`2`, for an almost complex structure which is
$`J_{\infty}(t)` there, with $`J_{\infty}` continuous. Let {lean}`x` be a one-periodic orbit of
$`H'`, and {lean}`v` a Floer cylinder for $`J_{\infty}`, $`H'`, of period one in $`t`. If
$`u \circ \varphi'_{\infty}` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0`
as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, then for every large $`R` the Floer operator
of the pre-glued pair of pants {lean}`TauCeti.Floer.preglueEnd inf x u v` at $`R`, read in
$`\varphi'_{\infty}`, is at most $`C' e^{-\kappa R}` on $`(2, \infty) \times [0, 1]`. -/
theorem exists_eventually_norm_floerOperator_preglueEnd_comp_le_of_associativity
    (ω : SymplecticForm V) (hL : 2 < L) (τ : ℝ) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) {x : ℝ → V} {u v : ℝ × ℝ → V}
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Jout : ℝ → V → AlmostComplexStructure V}
    {C κ : ℝ} (hJout : ∀ ζ : ℝ × ℝ, 2 ≤ ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJc : Continuous (uncurry fun t y ↦ (Jout t y).toLinearMap.toContinuousLinearMap))
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → DifferentiableAt ℝ u (positiveEndChart inf ζ))
    (hfloer : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxper : Periodic x 1) (hκ : 0 < κ)
    (hu' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdu : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvd : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ v (s, t))
    (hv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdv : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hvper : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z ∈ univ ×ˢ Icc (0 : ℝ) 1,
      ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v z = 0) :
    ∃ C', ∀ᶠ R in atTop, ∀ z ∈ Ioi 2 ×ˢ Icc (0 : ℝ) 1,
      ‖ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) (preglueEnd inf x u v R ∘ positiveEndChart inf) z‖ ≤
          C' * Real.exp (-(κ * R)) := by
  -- On the output end `∞` the end Hamiltonian is the reversed Hamiltonian `-Hout(-t)`.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
  have h := ω.exists_eventually_norm_floerOperator_preglueAffineEnd_comp_le_of_floer (q := inf)
    (c := 0) (a := 1) one_ne_zero (K := associativityPerturbation H Hout G G' L τ)
    (H := fun _ ↦ Hout) (T₀ := 2)
    (fun w y hw ↦ associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
      hL τ hHout hw y)
    hHout hHouts (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hJout ζ hζ) hJc
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hfloer ζ hζ)
    (by simpa only [hHe] using hx) hxper hκ (by simpa only [realChart_zero_add_one_mul] using hu')
    (by simpa only [comp_def, realChart_zero_add_one_mul, hHe] using hdu) hvd hv
    (by simpa only [hHe] using hdv) hvper (by simpa only [hHe] using hvF)
  simpa only [hHe, preglueAffineEnd_zero_one, comp_def, realChart_zero_add_one_mul]
    using h

/-- *The far-end estimate of the formal adjoint at an input end of the associativity family.* Let
$`L > 4`, let the Hamiltonians {lean}`H i`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^2`
of period one, and let $`\psi_i` be the chart
$`\operatorname{realChart}(z \mapsto c_i + a_i \varphi_0(z))` of the input end {lean}`i` of the
configuration at {lean}`τ`. Let $`J(z, y)` be structures which are $`J_e(t)` at the points
$`\psi_i(\zeta)` beyond the height $`2`, for a $`C^2` family $`J_e`, with {lean}`J` $`C^1` there.
Let {lean}`x` be a one-periodic orbit of $`H_i`, let {lean}`u` be $`C^2` and solve the Floer
equation of the associativity family {lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ`
at those points, and let {lean}`v` be a $`C^2` Floer cylinder for $`J_e(t)` and $`H_i(t) dt`, of
period one in $`t`. Suppose that $`u \circ \psi_i` converges to {lean}`x` in $`C^1` at the
exponential rate $`\kappa > 0` as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the
formal adjoint $`D^*_v` satisfies the injectivity estimate
$`\|\eta\|^2_{W^{1,2}} \le C_v \|D^*_v \eta\|^2_{L^2}` on $`C^2` covector fields of period one in
$`t` vanishing outside a strip. Then for every large gluing parameter $`R`, every $`C^2` covector
field $`\eta` with compact support in the part $`s > R / 2` of the input end satisfies

$`\int_{(0, \infty) \times [0, 1]} (\|\partial_s \eta'\|^2 + \|\partial_t \eta'\|^2 + \|\eta'\|^2) \le 64 \pi^2 C_v \int |z - c_i|^2 \|D^*_{w_R} \eta(z)\|^2`

for the formal adjoint $`D^*_{w_R}` of the linearized Floer operator of the family along the map
$`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` pre-glued at the input end, where
$`\eta'` is $`\eta` read in $`\psi_i` as a $`(0, 1)`-form ({name}`TauCeti.Floer.covectorPullback`).
-/
theorem
eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueAffineEnd
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G')) (i : Fin 3)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
        (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
        ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ H i p.2) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ realChart (fun w ↦ (w - associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) /
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) ⁻¹' endRegion zero (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) η) ζ ≤
        64 * π ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z -
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R) η z‖ ^ 2 := by
  obtain ⟨ha, hsep, -⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- On the input end `0` the end Hamiltonian is `H_i` itself.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ H i) zero = H i :=
    positiveEndHamiltonian_of_endSign_eq_one _ endSign_zero
  -- Beyond the height `0` the input end avoids the three input punctures, where the family is
  -- smooth.
  have hK (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) (y : V) (w : ℂ) : ContDiffAt ℝ 2
      (uncurry fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y w)
      (realChart (fun w ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * w) (positiveEndChart zero ζ), y) :=
    contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's hL
      (fun j ↦ by
        rw [realChart_add_mul_positiveEndChart_zero]
        exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep (ha i)
          (by linarith) j) y w
  have h :=
  eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    ω zero (ha i) (H := fun _ ↦ H i) (R₁ := 2)
    (fun w y hw ↦
      associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ (hH i) hw y)
    (hH i) (hHs i) (fun ζ hζ y ↦ hK ζ hζ y 1) (fun ζ hζ y ↦ hK ζ hζ y Complex.I)
    (fun ζ hζ y ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hJ ζ hζ y) hJe
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hJeq ζ hζ) (by rwa [hHe])
    hxp (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_add_mul_positiveEndChart_zero]; exact hF ζ hζ) hv hvp
    (by simpa only [hHe] using hvF) hκ
    (by simpa only [Function.comp_apply, realChart_add_mul_positiveEndChart_zero] using hux)
    (by rwa [realChart_add_mul_comp_positiveEndChart_zero, hHe]) hvx (by rwa [hHe]) hCv
    (by simpa only [hHe] using hestv)
  simpa only [realChart_add_mul_comp_positiveEndChart_zero, endCenter_zero, mul_zero, add_zero]
    using h

/-- *The far-end estimate of the formal adjoint at the output end of the associativity family.* Let
$`L > 4` and let the Hamiltonians {lean}`H` (at each $`i`), {lean}`Hout`, {lean}`G` and {lean}`G'`
be jointly $`C^2` of period one; the end Hamiltonian of the output end in its positive end chart
$`\varphi'_{\infty}` is $`H'(t, y) = -\mathrm{Hout}(-t, y)`. Let $`J(z, y)` be structures which are
$`J_e(t)` at the points $`\varphi'_{\infty}(\zeta)` beyond the height $`2`, for a $`C^2` family
$`J_e`, with {lean}`J` $`C^1` there. Let {lean}`x` be a one-periodic orbit of $`H'`, let {lean}`u`
be $`C^2` and solve the Floer equation of the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at those points, and let {lean}`v`
be a $`C^2` Floer cylinder for $`J_e(t)` and $`H'(t)\,dt`, of period one in $`t`. Suppose that
$`u \circ \varphi'_{\infty}` converges to {lean}`x` in $`C^1` at the exponential rate $`\kappa > 0`
as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the formal adjoint $`D^*_v`
satisfies the injectivity estimate $`\|\eta\|^2_{W^{1,2}} \le C_v \|D^*_v \eta\|^2_{L^2}` on $`C^2`
covector fields of period one in $`t` vanishing outside a strip. Then for every large gluing
parameter $`R`, every $`C^2` covector field $`\eta` with compact support in the part $`s > R / 2` of
the output end satisfies

$`\int_{(0, \infty) \times [0, 1]} (\|\partial_s \eta'\|^2 + \|\partial_t \eta'\|^2 + \|\eta'\|^2) \le 64 \pi^2 C_v \int |z|^2 \|D^*_{w_R} \eta(z)\|^2`

for the formal adjoint $`D^*_{w_R}` of the linearized Floer operator of the family along the
pre-glued pair of pants $`w_R` = {lean}`TauCeti.Floer.preglueEnd inf x u v` at $`R`, where $`\eta'`
is $`\eta` read in $`\varphi'_{\infty}` as a $`(0, 1)`-form
({name}`TauCeti.Floer.covectorPullback`). -/
theorem eventually_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_preglueEnd
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
      (positiveEndChart inf ζ, y))
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJeq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ))
    (hF : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 2 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤
        C * Real.exp (κ * s))
    {Cv : ℝ} (hCv : 0 ≤ Cv)
    (hestv : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → (∀ s t, η (s, t + 1) = η (s, t)) →
      ∀ ⦃a b : ℝ⦄, a ≤ b → (∀ s t, s ∉ Ioo a b → η (s, t) = 0) →
        ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, (‖fderiv ℝ η z stdComplexLineReal‖ ^ 2 +
            ‖fderiv ℝ η z stdComplexLineImag‖ ^ 2 + ‖η z‖ ^ 2) ≤
          Cv * ∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
            (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p y ↦ -Hout (-p.2) y) v η z‖ ^ 2) :
    ∀ᶠ R in atTop, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ endRegion inf (R / 2) →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (preglueEnd inf x u v R) η) ζ ≤
        64 * π ^ 2 * Cv * ∫ z, ‖Complex.equivRealProdCLM.symm z‖ ^ 2 *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
              Complex.I)
            (preglueEnd inf x u v R) η z‖ ^ 2 := by
  -- On the output end `∞` the end Hamiltonian is the reversed Hamiltonian `-Hout(-t)`.
  have hHe : positiveEndHamiltonian (fun _ : Puncture ↦ Hout) inf = fun t y ↦ -Hout (-t) y :=
    positiveEndHamiltonian_of_endSign_eq_neg_one _ endSign_inf
  -- Beyond the height `1` the output end lies outside the disc containing the input punctures,
  -- where the family is smooth.
  have hK (ζ : ℝ × ℝ) (hζ : 2 < ζ.1) (y : V) (w : ℂ) : ContDiffAt ℝ 2
      (uncurry fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y w)
      (realChart (fun w ↦ 0 + 1 * w) (positiveEndChart inf ζ), y) := by
    rw [realChart_zero_add_one_mul]
    exact contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's hL
      (equivRealProdCLM_symm_positiveEndChart_inf_ne_associativityCenter (by linarith) τ
        (by linarith)) y w
  have h :=
  eventually_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_preglueAffineEnd
    ω inf (c := 0) (a := 1) one_ne_zero (K := associativityPerturbation H Hout G G' L τ)
    (H := fun _ ↦ Hout) (R₁ := 2)
    (fun w y hw ↦ associativityPerturbation_zero_add_one_mul_comp_mul_eq_smul_endAngularForm_inf
      (by linarith) τ hHout hw y)
    hHout hHouts (fun ζ hζ y ↦ hK ζ hζ y 1) (fun ζ hζ y ↦ hK ζ hζ y Complex.I)
    (fun ζ hζ y ↦ by rw [realChart_zero_add_one_mul]; exact hJ ζ hζ y) hJe
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hJeq ζ hζ)
    (by simpa only [hHe] using hx) hxp
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hu ζ hζ)
    (fun ζ hζ ↦ by rw [realChart_zero_add_one_mul]; exact hF ζ hζ) hv hvp
    (by simpa only [hHe] using hvF) hκ
    (by simpa only [Function.comp_apply, realChart_zero_add_one_mul] using hux)
    (by simpa only [comp_def, realChart_zero_add_one_mul, hHe] using hdux) hvx
    (by simpa only [hHe] using hdvx) hCv (by simpa only [hHe] using hestv)
  filter_upwards [h] with R hR η hη hηc hηR
  simpa only [comp_def, realChart_zero_add_one_mul, preglueAffineEnd_zero_one,
    endCenter_inf, mul_zero, add_zero, sub_zero] using
    hR hη hηc fun z hz ↦ by
      simpa only [mem_preimage, sub_zero, div_one, TauCeti.Complex.realChart_apply,
        ContinuousLinearEquiv.apply_symm_apply] using hηR hz

end SymplecticForm

end TauCeti
