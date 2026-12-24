/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.SemiFredholm
import scripts.DocRoles

set_option doc.verso true

/-!
# The semi-Fredholm estimates along the associativity family

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data $`K_{\tau}`, the value of
{name}`TauCeti.Floer.associativityPerturbation` at $`H`, $`\mathit{Hout}`, $`G`, $`G'`, $`L` and
$`\tau`, $`\tau \in \mathbb{R}`, on spheres with three moving input ends: the datum $`\Sigma_{\tau}`
of the moving input ends along the associativity path ({name}`TauCeti.Floer.associativityCenter`,
{name}`TauCeti.Floer.associativityScale` of plumbing factor $`e^{-2\pi L} / 4`), plus the neck data
of the two compositions switched on for $`\tau < 0` and for $`\tau > 1`. The counts along this
family rest on the Fredholm theory of the linearized Floer operator $`D_u` of $`K_{\tau}`, on a
finite-dimensional symplectic vector space $`(V, \omega)`.

This file proves the semi-Fredholm estimate for $`D_u` at every member $`\tau` of the family and
every neck length $`L > 4`
({forward (full := TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearization_associativityPerturbation_add)}`exists_forall_le_mul_integral_floerLinearization_associativityPerturbation_add`,
in the namespace {name}`TauCeti.SymplecticForm`): when the ends of a solution $`u` converge to
nondegenerate orbits, with almost complex structures cylindrical far out on the ends and compatible
along $`u`, there are $`C \ge 0` and $`T \ge 2` such that

$`\sum_i \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s (\xi \circ \psi_i)\|^2 + \|\partial_t (\xi \circ \psi_i)\|^2 + \|\xi \circ \psi_i\|^2\right)`
$`+ \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s (\xi \circ \varphi'_{\infty})\|^2 + \|\partial_t (\xi \circ \varphi'_{\infty})\|^2 + \|\xi \circ \varphi'_{\infty}\|^2\right)`
$`+ \int_{\Sigma_T} \left(\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2\right) \le C \left(\int \|D_u \xi\|^2 + \int_{\Sigma_{T + 1}} \|\xi\|^2\right)`

for every $`C^2` section $`\xi` with compact support in the sphere minus the three input punctures
of the configuration at $`\tau`. Here $`\psi_i` is the chart $`z \mapsto c_i + a_i \varphi_0(z)` of
the input end $`i` of that configuration, $`\varphi'_{\infty}` the positive end chart of the output
end and $`\Sigma_T` the truncation {name}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`
at height $`T`.

On the part $`s > 0` of every input end and the part $`s \ge 1` of the output end in its positive
end chart $`\varphi'_{\infty}` (the part $`s \le -1` along its end lift $`\varphi_{\infty}`, where
$`\varphi'_{\infty}(s, t) = \varphi_{\infty}(-s, -t)`) the neck data vanish, and $`K_{\tau}` is the
datum $`\Sigma_{\tau}` of the moving input ends
({name (full := TauCeti.Floer.associativityPerturbation_add_mul_cylindricalEndLift_eq_puncturedSpherePerturbation)}`associativityPerturbation_add_mul_cylindricalEndLift_eq_puncturedSpherePerturbation`,
{name (full := TauCeti.Floer.associativityPerturbation_cylindricalEndLift_inf_eq_puncturedSpherePerturbation)}`associativityPerturbation_cylindricalEndLift_inf_eq_puncturedSpherePerturbation`,
in the namespace TauCeti.Floer). In the end charts $`\psi_i` and $`\varphi'_{\infty}` this agreement
reads {name}`TauCeti.Floer.associativityPerturbation_realChart_eq` and
{name}`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_eq`, the form in which the
analysis of the family on spheres with moving input ends consumes it. So the estimate is the case of
the semi-Fredholm estimate
{name (full := TauCeti.SymplecticForm.exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds)}`exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds`
on spheres with moving input ends for Floer data that are $`\Sigma_{\tau}` far out on the ends. On
the compact core, where the necks sit, only the smoothness of $`K_{\tau}` off the input punctures is
used ({name}`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`).

The formal adjoint $`D_u^*` of $`D_u`, whose kernel is the cokernel of $`D_u`, satisfies the same
estimate for covector fields $`\eta`, read on the ends as $`(0, 1)`-forms $`\eta'_e`
({name}`TauCeti.Floer.covectorPullback`), with the $`L^2` norm of $`D_u^* \eta` weighted by a weight
$`w` that is continuous and positive on the sphere minus the input punctures and dominates the
Jacobian weights $`|p - c_i|^2` and $`|p|^2` of the end charts far out on the ends
({forward (full := TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_add)}`exists_forall_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_add`):

$`\sum_i \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s \eta'_i\|^2 + \|\partial_t \eta'_i\|^2 + \|\eta'_i\|^2\right)`
$`+ \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s \eta'_{\infty}\|^2 + \|\partial_t \eta'_{\infty}\|^2 + \|\eta'_{\infty}\|^2\right)`
$`+ \int_{\Sigma_T} \left(\|\partial_s \eta\|^2 + \|\partial_t \eta\|^2 + \|\eta\|^2\right) \le C \left(\int w \|D_u^* \eta\|^2 + \int_{\Sigma_{T + 1}} \|\eta\|^2\right)`.

It is the case of the estimate of the formal adjoint on spheres with moving input ends,
{name (full := TauCeti.SymplecticForm.exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds)}`exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds`,
for Floer data that are $`\Sigma_{\tau}` far out on the ends. This is the estimate on which the
finiteness of the cokernel of $`D_u` rests, by Peetre's argument.

The constants depend on $`\tau` and $`L`; no estimate uniform along the family is made. The Sobolev
realization of $`D_u`, the finiteness of its cokernel and the Fredholm index are not treated here.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendix B, on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical
  ends.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold Real
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The semi-Fredholm estimate along the associativity family.* Let the Hamiltonians $`H(i)`,
{lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^2` of period one, let $`L > 4`, and let
$`K_{\tau}` be the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at a parameter {lean}`τ`, a datum on
the sphere with the input ends of centers $`c(i)` and scales $`a(i)` of the associativity path of
plumbing factor $`e^{-2\pi L} / 4` at {lean}`τ`. For each input end $`i`, let $`x(i)` be an orbit of
$`H(i)` starting at a nondegenerate fixed point of its time-one map and let $`J_e i` be a $`C^1`
family of almost complex structures compatible along $`x(i)`; for the output end, let $`x_{out}` and
$`J_{out}` be the same data for the Hamiltonian $`H'(t, y) = -\mathit{Hout}(-t, y)` of the output
end read in its positive end chart. Let {lean}`J` be $`J_e i (t)` beyond a height $`s = R_1` in the
chart $`\psi_i = \operatorname{realChart}(z \mapsto c(i) + a(i) \varphi_0(z))` of each input end and
$`J_{out}(t)` beyond $`s = R_1` in the positive end chart $`\varphi'_{\infty}` of the output end.
Let {lean}`u` and {lean}`J` along {lean}`u` be $`C^1` on the sphere minus the centers $`c(i)`, with
{lean}`J` compatible along {lean}`u` there, let {lean}`u` solve the Floer equation of $`K_{\tau}`
beyond $`s = R_1` on each end, and let its loops in the end charts converge uniformly to the orbits
while the slice defects tend uniformly to zero. Then there are $`C \ge 0` and $`T \ge 2` such that
every $`C^2` section $`\xi` with compact support in the sphere minus the centers satisfies

$`\sum_i \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s (\xi \circ \psi_i)\|^2 + \|\partial_t (\xi \circ \psi_i)\|^2 + \|\xi \circ \psi_i\|^2\right)`
$`+ \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s (\xi \circ \varphi'_{\infty})\|^2 + \|\partial_t (\xi \circ \varphi'_{\infty})\|^2 + \|\xi \circ \varphi'_{\infty}\|^2\right)`
$`+ \int_{\Sigma_T} \left(\|\partial_s \xi\|^2 + \|\partial_t \xi\|^2 + \|\xi\|^2\right) \le C \left(\int \|D_u \xi\|^2 + \int_{\Sigma_{T + 1}} \|\xi\|^2\right)`

for the linearized Floer operator $`D_u` of $`K_{\tau}`, where $`\Sigma_T` is the truncation
{forward_lean}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. -/
theorem exists_forall_le_mul_integral_floerLinearization_associativityPerturbation_add
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) (τ : ℝ) {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {R₁ : ℝ}
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J z (u z)))
    (hF : ∀ i (ζ : ℝ × ℝ), R₁ < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (x i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1)) :
    ∃ C, 0 ≤ C ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity
          (ξ ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ positiveEndChart inf) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T,
          sobolevDensity ξ z ≤
        C * ((∫ z, ‖ω.floerLinearization (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u ξ z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (T + 1),
            ‖ξ z‖ ^ 2) :=
  have ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- Beyond the height `max R₁ 2` the hypotheses hold and the family is the datum of the moving
  -- input ends; on the core only its smoothness off the centers is used.
  have h₁ {ζ : ℝ × ℝ} (hζ : max R₁ 2 < ζ.1) : R₁ < ζ.1 := (le_max_left R₁ 2).trans_lt hζ
  have h₂ {ζ : ℝ × ℝ} (hζ : max R₁ 2 < ζ.1) : 2 < ζ.1 := (le_max_right R₁ 2).trans_lt hζ
  exists_forall_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearization_add_of_movingEnds
    (R₁ := max R₁ 2) ω hH hHs hHout hHouts ha hsep hout hX hx hnd hJe hJex hXout hxout hndout
    hJout hJoutx (fun i ζ hζ ↦ hJeq i ζ (h₁ hζ)) (fun ζ hζ ↦ hJoutq ζ (h₁ hζ))
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith [h₂ hζ]))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith [h₂ hζ])) hJ
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) Complex.I) hu hc (fun i ζ hζ ↦ hF i ζ (h₁ hζ)) (fun ζ hζ ↦ hFout ζ (h₁ hζ)) hux
    hδ huxout hδout

/-- *The semi-Fredholm estimate of the formal adjoint along the associativity family.* Let the
Hamiltonians $`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^2` of period one, let
$`L > 4`, and let $`K_{\tau}` be the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at a parameter {lean}`τ`, a datum on
the sphere with the input ends of centers $`c(i)` and scales $`a(i)` of the associativity path of
plumbing factor $`e^{-2\pi L} / 4` at {lean}`τ`. For each input end $`i`, let $`x(i)` be an orbit of
$`H(i)` starting at a nondegenerate fixed point of its time-one map and let $`J_e i` be a $`C^2`
family of almost complex structures compatible along $`x(i)`; for the output end, let $`x_{out}` and
$`J_{out}` be the same data for the Hamiltonian $`H'(t, y) = -\mathit{Hout}(-t, y)` of the output
end read in its positive end chart. Let {lean}`J` be $`J_e i (t)` beyond $`s = 2` in the chart
$`\psi_i = \operatorname{realChart}(z \mapsto c(i) + a(i) \varphi_0(z))` of each input end and
$`J_{out}(t)` beyond $`s = 2` in the positive end chart $`\varphi'_{\infty}` of the output end. Let
{lean}`u` and {lean}`J` along {lean}`u` be $`C^1` on the sphere minus the centers $`c(i)`, with
{lean}`J` compatible along {lean}`u` there, let {lean}`u` be $`C^2` and solve the Floer equation of
$`K_{\tau}` beyond $`s = 2` on each end, and let its loops in the end charts converge uniformly to
the orbits while the slice defects tend uniformly to zero. Let $`w \ge 0` be a weight that is
continuous and positive on the sphere minus the centers, with $`|p - c(i)|^2 \le w(p)` at the points
$`p = \psi_i(\zeta)` and $`|p|^2 \le w(p)` at the points $`p = \varphi'_{\infty}(\zeta)` with
$`\zeta_1 > 2`. Then there are $`C \ge 0` and $`T \ge 2` such that every $`C^2` covector field
$`\eta` with compact support in the sphere minus the centers satisfies

$`\sum_i \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s \eta'_i\|^2 + \|\partial_t \eta'_i\|^2 + \|\eta'_i\|^2\right)`
$`+ \int_{(T, \infty) \times [0, 1]} \left(\|\partial_s \eta'_{\infty}\|^2 + \|\partial_t \eta'_{\infty}\|^2 + \|\eta'_{\infty}\|^2\right)`
$`+ \int_{\Sigma_T} \left(\|\partial_s \eta\|^2 + \|\partial_t \eta\|^2 + \|\eta\|^2\right) \le C \left(\int w \|D_u^* \eta\|^2 + \int_{\Sigma_{T + 1}} \|\eta\|^2\right)`

for the formal adjoint $`D_u^*` of the linearized Floer operator of $`K_{\tau}`, whose kernel is the
cokernel of $`D_u`. Here $`\eta'_i` and $`\eta'_{\infty}` are $`\eta` read in the charts $`\psi_i`
and $`\varphi'_{\infty}` as $`(0, 1)`-forms ({name}`TauCeti.Floer.covectorPullback`), and
$`\Sigma_T` is the truncation
{forward_lean}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation c a T`. -/
theorem exists_forall_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_add
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) (τ : ℝ) {Λ : Fin 3 → ℝ≥0}
    (hX : ∀ i, LipschitzWith (Λ i) (ω.timeDependentHamiltonianSuspension (H i)))
    {x : Fin 3 → ℝ → V} (hx : ∀ i t, HasDerivAt (x i) (ω.hamiltonianVectorField (H i t) (x i t)) t)
    (hnd : ∀ i, IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (H i) (hX i) 0 1) (x i 0))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 2 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ i t, ω.Compatible (Je i t (x i t))) {Λout : ℝ≥0}
    (hXout : LipschitzWith Λout (ω.timeDependentHamiltonianSuspension fun t y ↦ -Hout (-t) y))
    {xout : ℝ → V}
    (hxout : ∀ t, HasDerivAt xout (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (xout t)) t)
    (hndout : IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (fun t y ↦ -Hout (-t) y) hXout 0 1) (xout 0))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 2 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1 u z)
    (hu₂ : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 → ContDiffAt ℝ 2 u
      (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ))
    (hu₂out : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J z (u z)))
    (hF : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)
          (u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)))
        (ω.perturbedFDeriv
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : ∀ i, TendstoUniformlyOn
      (fun s t ↦ u (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t)))
      (x i) atTop (Icc 0 1))
    (hδ : ∀ i, TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (H i t))
      (u ∘ realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) (s, t))
      0 atTop (Icc 0 1))
    (huxout : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t))) xout atTop
      (Icc 0 1))
    (hδout : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField fun y ↦ -Hout (-t) y) (u ∘ positiveEndChart inf) (s, t))
      0 atTop (Icc 0 1))
    {w : ℝ × ℝ → ℝ} (hw : ∀ z, 0 ≤ w z)
    (hwc : ContinuousOn w {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hwU : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → 0 < w z)
    (hwin : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      ‖Complex.equivRealProdCLM.symm
          (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) -
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i‖ ^ 2 ≤
        w (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ))
    (hwout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2 ≤ w (positiveEndChart inf ζ)) :
    ∃ C, 0 ≤ C ∧ ∃ T, 2 ≤ T ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η →
      HasCompactSupport η → tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} →
      (∑ i, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (realChart fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
            associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        (∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (positiveEndChart inf)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) T,
          sobolevDensity η z ≤
        C * ((∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            1)
          (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u η z‖ ^ 2) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation
              (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (T + 1),
            ‖η z‖ ^ 2) :=
  have hexp : Real.exp (-(2 * π * L)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
  -- Far out on the ends the family is the datum of the moving input ends; on the core only its
  -- smoothness off the centers is used.
  exists_forall_sum_setIntegral_add_le_mul_integral_floerLinearizationAdjoint_add_of_movingEnds
    ω hH hHs hHout hHouts (associativityScale_ne_zero (by positivity) τ)
    (pairwise_add_le_norm_associativityCenter_sub (by positivity) (by linarith) τ)
    (norm_associativityCenter_add_le (by positivity) (by linarith) τ) hX hx hnd hJe hJex hXout
    hxout hndout hJout hJoutx hJeq hJoutq
    (fun i ζ hζ ↦ by
      rw [associativityPerturbation_realChart_eq (G := G) (G' := G') (L := L) (by linarith) hH i
        (by linarith)]
      exact ⟨rfl, rfl⟩)
    (fun ζ hζ ↦ by
      rw [associativityPerturbation_positiveEndChart_inf_eq (H := H) (G := G) (G' := G') (L := L)
        (by linarith) hHout (by linarith)]
      exact ⟨rfl, rfl⟩) hJ
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) Complex.I) hu hu₂ hu₂out hc hF hFout hux hδ huxout hδout hw hwc hwU hwin hwout

end TauCeti.SymplecticForm
