/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Invariance
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.MapInvariance
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fredholm property and the index of the linearized operator along the associativity family

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data
$`K_{\tau} = \operatorname{associativityPerturbation}(H, \mathrm{Hout}, G, G', L, \tau)`
({name}`TauCeti.Floer.associativityPerturbation`), $`\tau \in \mathbb{R}`, on spheres with three
moving input ends: the datum $`\Sigma_{\tau}` of the moving input ends along the associativity path,
with centers $`c_{\tau}` = {name}`TauCeti.Floer.associativityCenter` and scales
{name}`TauCeti.Floer.associativityScale` of plumbing factor $`e^{-2\pi L} / 4`, plus the neck data
of the two compositions switched on for $`\tau < 0` and for $`\tau > 1`. The counts along this
family, whose boundary gives the associativity of the product on homology, need the linearized Floer
operator $`D_u` of $`K_{\tau}` to be Fredholm at every member of the family.

This file proves that the realization $`D_u : W^{1,2}_0 \to L^2` of
{name}`TauCeti.SymplecticForm.floerConformalSobolevOperator` on the sphere minus the centers
$`c_{\tau}`, for the weight $`\operatorname{movingEndsWeight}(c_{\tau})`
({name}`TauCeti.Floer.movingEndsWeight`), is Fredholm at every member $`\tau` of the family and
every neck length $`L > 4`, along a map $`u` that solves the Floer equation of $`K_{\tau}` on the
ends and converges there to nondegenerate orbits
({forward}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_associativityPerturbation`).
Its kernel is finite-dimensional and its range closed by
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Sobolev")}`TauCeti.SymplecticForm.finiteDimensional_ker_floerConformalSobolevOperator_associativityPerturbation`
and
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Sobolev")}`TauCeti.SymplecticForm.isClosed_range_floerConformalSobolevOperator_associativityPerturbation`,
in the namespace {name}`TauCeti.SymplecticForm`; what is new is the finiteness of the cokernel.

On the part $`s > 0` of every input end and the part $`s \ge 1` of the output end the neck data
vanish and $`K_{\tau}` is $`\Sigma_{\tau}`
({name}`TauCeti.Floer.associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq`,
{name}`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq`),
and $`K_{\tau}` is smooth off the centers
({name}`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`). So the result is the case of
the Fredholm property on spheres with moving input ends,
{name}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_of_movingEnds`, for Floer
data equal to $`\Sigma_{\tau}` on the ends. There the cokernel is finite by Peetre's argument, from
the semi-Fredholm estimate of the formal adjoint $`D_u^*`, which along this family is
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.SemiFredholm")}`TauCeti.SymplecticForm.exists_forall_le_mul_integral_floerLinearizationAdjoint_associativityPerturbation_add`
in the namespace {name}`TauCeti.SymplecticForm`.

*The index.* At each member $`\tau` and neck length $`L`, the index of $`D_u` depends only on the
end data. It is the index of the operator of any Floer data on the sphere minus the centers
$`c_{\tau}` that agree with the datum $`\Sigma_{\tau}` of the moving input ends and with the same
almost complex structures beyond $`s = 2` on every end
({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data)}`index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data`,
in the namespace {name}`TauCeti.SymplecticForm`), for instance $`\Sigma_{\tau}` itself. In
particular it does not depend on the neck Hamiltonians $`G` and $`G'` or on the almost complex
structures over the core
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq`),
nor on the map over the core: a second map that agrees with $`u` near the ends gives the same index
({forward}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq_of_map`).
These are the invariance of the index on spheres with moving input ends under the data over the core
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_data`) and under
the map over the core
({name}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_movingEnds_map`), applied
at the member $`\tau`, where the operator of $`K_{\tau}` is Fredholm. For the invariance under the
data, the almost complex structures are $`\omega`-tame everywhere.

The target is a symplectic vector space. The constants of the estimates depend on $`\tau` and $`L`.
The centers $`c_{\tau}`, and so the domain of $`D_u`, move with $`\tau` and $`L`, so the index is
compared only between operators with the same $`\tau` and $`L`. Its value is not computed here: for
the quadratic model ends with slopes in $`(-2\pi, 0)` it is $`0`
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Index")}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq`,
in the namespace {name}`TauCeti.SymplecticForm`, in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Index`).

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1
  and Appendices B and C, on the formal adjoint and the Fredholm property of real Cauchy–Riemann
  operators on punctured Riemann surfaces.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold Real Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *The linearized operator along the associativity family is Fredholm.* Let the Hamiltonians
$`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^4` of period one, let $`L > 4`, and
let $`K_{\tau}` be the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at a parameter {lean}`τ`, a datum on
the sphere with the input ends of centers $`c(i)` and scales $`a(i)` of the associativity path of
plumbing factor $`e^{-2\pi L} / 4` at {lean}`τ`. For each input end $`i`, let $`x(i)` be an orbit of
$`H(i)` starting at a nondegenerate fixed point of its time-one map and let $`J_e i` be a $`C^2`
family of almost complex structures compatible along $`x(i)`; for the output end, let $`x_{out}` and
$`J_{out}` be the same data for the Hamiltonian $`H'(t, y) = -\mathrm{Hout}(-t, y)` of the output
end read in its positive end chart. Let {lean}`J` be $`J_e i (t)` beyond $`s = 2` in the chart
$`\psi_i = \operatorname{realChart}(z \mapsto c(i) + a(i) \varphi_0(z))` of each input end and
$`J_{out}(t)` beyond $`s = 2` in the positive end chart $`\varphi'_{\infty}` of the output end. Let
{lean}`u` and {lean}`J` along {lean}`u` be $`C^3` on the sphere minus the centers $`c(i)`, with
{lean}`J` compatible along {lean}`u` there, let {lean}`u` solve the Floer equation of $`K_{\tau}`
beyond $`s = 2` on each end, and let its loops in the end charts converge uniformly to the orbits
while the slice defects tend uniformly to zero. Then the realization $`D_u : W^{1,2}_0 \to L^2` of
the linearized Floer operator of $`K_{\tau}` on the sphere minus the centers, for the weight
$`\operatorname{movingEndsWeight}(c)`, is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_associativityPerturbation
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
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
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3 u z)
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
      0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).IsFredholm := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- Far out on the ends the family is the datum of the moving input ends; on the core only its
  -- smoothness off the centers is used.
  exact isFredholm_floerConformalSobolevOperator_of_movingEnds ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hJ
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) Complex.I) hu hc hF hFout hux hδ huxout hδout

/-! ### The index -/

/-- *The index along the associativity family is that of any data with the same ends.* Under the
hypotheses of {name}`isFredholm_floerConformalSobolevOperator_associativityPerturbation`, suppose
also that {lean}`J` is {lean}`ω`-tame. Let $`(J', K'_s, K'_t)` be other Floer data on the sphere
minus the centers $`c_{\tau}`, equal beyond $`s = 2` on every end to the structures $`J_e i (t)` and
$`J_{out}(t)` and to the components of the datum
$`\Sigma_{\tau} = \operatorname{puncturedSpherePerturbation}(c_{\tau}, a_{\tau}, H, \mathrm{Hout})`
of the moving input ends, with {lean}`J'` {lean}`ω`-tame, $`C^1` along {lean}`u` and
{lean}`ω`-compatible along {lean}`u`, and $`K'_s`, $`K'_t` $`C^2` along {lean}`u`. Then the
realizations $`D_u : W^{1,2}_0 \to L^2` of the linearized Floer operators of $`K_{\tau}` with
{lean}`J` and of $`(J', K'_s, K'_t)` have the same index. -/
theorem index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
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
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (positiveEndChart inf ζ) = Jout ζ.2)
    {Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hK' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      Ks' (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          (fun y ↦ puncturedSpherePerturbation
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) H Hout
            (Complex.equivRealProdCLM.symm
              (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
                  zero.cylindricalEndLift z) ζ)) y 1) ∧
        Kt' (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
          associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
          fun y ↦ puncturedSpherePerturbation
            (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
            (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) H Hout
            (Complex.equivRealProdCLM.symm
              (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
                associativityScale (Real.exp (-(2 * π * L)) / 4) τ i *
                  zero.cylindricalEndLift z) ζ)) y Complex.I)
    (hKout' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      Ks' (positiveEndChart inf ζ) = (fun y ↦ puncturedSpherePerturbation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
        Kt' (positiveEndChart inf ζ) = fun y ↦ puncturedSpherePerturbation
          (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) H Hout
          (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ContDiffAt ℝ 2 (uncurry Ks') (z, u z))
    (hKt' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ContDiffAt ℝ 2 (uncurry Kt') (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J z (u z)))
    (hc' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J' z (u z)))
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
      0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).index =
      (ω.floerConformalSobolevOperator
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap) Ks' Kt' u).index := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- The operator of `K_τ` is Fredholm, and beyond `s = 2` on every end `K_τ` is the datum of the
  -- moving input ends, as the second data are.
  exact (index_floerConformalSobolevOperator_eq_of_movingEnds_data ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd (fun i ↦ (hJe i).of_le (by norm_num)) hJex hXout hxout hndout (hJout.of_le (by norm_num))
    hJoutx hJeq hJoutq hJeq' hJoutq'
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hK' hKout'
    (fun z hz ↦ (hJ z hz).of_le (by norm_num))
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hz (u z) Complex.I)
    hJ' hKs' hKt' hJt hJ't hc hc' (fun z hz ↦ (hu z hz).of_le (by norm_num)) hF hFout hux hδ
    huxout hδout
    (ω.isFredholm_floerConformalSobolevOperator_associativityPerturbation hH hHs hHout hHouts hG
      hGs hG' hG's hL τ hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hJ hu hc hF
      hFout hux hδ huxout hδout)).symm

/-- *The index along the associativity family does not depend on the neck data or on the almost
complex structures over the core.* Under the hypotheses of
{name}`isFredholm_floerConformalSobolevOperator_associativityPerturbation`, suppose also that
{lean}`J` is {lean}`ω`-tame. Let {lean}`G₂` and {lean}`G₂'` be other jointly $`C^2` period-one neck
Hamiltonians, and {lean}`J'` other {lean}`ω`-tame almost complex structures, $`C^1` along {lean}`u`
and {lean}`ω`-compatible along {lean}`u`, equal to the same structures $`J_e i (t)` and
$`J_{out}(t)` beyond $`s = 2` on every end. Then the realizations $`D_u : W^{1,2}_0 \to L^2` of the
linearized Floer operators of the associativity data {lean}`(J, H, Hout, G, G')` and
{lean}`(J', H, Hout, G₂, G₂')` with the same neck length {lean}`L` at the same member {lean}`τ` have
the same index. -/
theorem index_floerConformalSobolevOperator_associativityPerturbation_eq
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' G₂ G₂' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
    (hG₂ : Periodic G₂ 1) (hG₂s : ContDiff ℝ 2 (uncurry G₂)) (hG₂' : Periodic G₂' 1)
    (hG₂'s : ContDiff ℝ 2 (uncurry G₂'))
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
    (hJoutx : ∀ t, ω.Compatible (Jout t (xout t))) {J J' : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    (hJeq' : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J' (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq' : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J' (positiveEndChart inf ζ) = Jout ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJ' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J' p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, ω.Tames (J z y)) (hJ't : ∀ z y, ω.Tames (J' z y))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3 u z)
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J z (u z)))
    (hc' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ω.Compatible (J' z (u z)))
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
      0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) u).index =
      (ω.floerConformalSobolevOperator
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J' z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦
          associativityPerturbation H Hout G₂ G₂' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦
          associativityPerturbation H Hout G₂ G₂' L τ (Complex.equivRealProdCLM.symm z) x
            Complex.I) u).index := by
  -- Beyond `s = 2` on every end the second associativity datum is the datum of the moving input
  -- ends.
  exact index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data ω hH
    hHs hHout hHouts hG hGs hG' hG's hL τ hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq
    hJoutq hJeq' hJoutq'
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hJ hJ'
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG₂ hG₂s hG₂'
      hG₂'s hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG₂ hG₂s hG₂'
      hG₂'s hL hz (u z) Complex.I) hJt hJ't hu hc hc' hF hFout hux hδ huxout hδout

/-- *The index along the associativity family does not depend on the map over the core.* Under the
hypotheses of {name}`isFredholm_floerConformalSobolevOperator_associativityPerturbation`, let
{lean}`u'` be a second map, $`C^1` off the centers $`c_{\tau}`, which agrees with {lean}`u` near
every point beyond $`s = 2` of every end, and suppose that {lean}`J` is $`C^1`, and compatible with
{lean}`ω`, at the points of the segments between {lean}`u` and {lean}`u'`. Then the realizations
$`D_u : W^{1,2}_0 \to L^2` of the linearized Floer operator of $`K_{\tau}` along {lean}`u'` and
along {lean}`u` have the same index. -/
theorem index_floerConformalSobolevOperator_associativityPerturbation_eq_of_map
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 4 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 4 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 4 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 4 (uncurry G'))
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
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {u u' : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 3 u z)
    (hu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1 u' z)
    (hJu' : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ContDiffAt ℝ 1
        (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hc : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      ∀ y ∈ segment ℝ (u z) (u' z), ω.Compatible (J z y))
    (hu'u : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u' =ᶠ[𝓝 (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)] u)
    (hu'uout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u' =ᶠ[𝓝 (positiveEndChart inf ζ)] u)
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
      0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator
      {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
        Complex.I) u').index =
      (ω.floerConformalSobolevOperator
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).index := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- The data are fixed and beyond `s = 2` on every end they are the datum of the moving input
  -- ends; the operator along `u` is Fredholm.
  exact index_floerConformalSobolevOperator_eq_of_movingEnds_map ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd (fun i ↦ (hJe i).of_le (by norm_num)) hJex hXout hxout hndout (hJout.of_le (by norm_num))
    hJoutx hJeq hJoutq
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hJu'
    (fun z hz y _ ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hz y 1)
    (fun z hz y _ ↦ contDiffAt_uncurry_associativityPerturbation hH
      (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) hG
      (hGs.of_le (by norm_num)) hG' (hG's.of_le (by norm_num)) hL hz y Complex.I)
    (fun z hz ↦ (hu z hz).of_le (by norm_num)) hu' hc hu'u hu'uout hF hFout hux hδ huxout hδout
    (ω.isFredholm_floerConformalSobolevOperator_associativityPerturbation hH hHs hHout hHouts hG
      hGs hG' hG's hL τ hX hx hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq hJ hu
      (fun z hz ↦ hc z hz _ (left_mem_segment ℝ _ _)) hF hFout hux hδ huxout hδout)

end TauCeti.SymplecticForm
