/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transversality
import scripts.DocRoles

set_option doc.verso true

/-!
# Hamiltonian variations along the associativity family detect the cokernel

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data $`K_{\tau}` =
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`\mathit{Hout}`, $`G`, $`G'`, $`L`
and $`\tau`, $`\tau \in \mathbb{R}`, on spheres with three moving input ends, with centers
$`c_{\tau}` = {name}`TauCeti.Floer.associativityCenter` and scales
{name}`TauCeti.Floer.associativityScale` of plumbing factor $`e^{-2\pi L} / 4`: the datum
$`\Sigma_{\tau}` of the moving input ends, plus the neck data of the two compositions switched on
for $`\tau < 0` and for $`\tau > 1`. The moduli spaces of this family are made regular by varying
the perturbation on the core of the sphere, where it is free.

This file proves that these variations detect the whole cokernel of the linearized operator
$`D_u : W^{1,2}_0 \to L^2` of $`K_{\tau}` at every member $`\tau` of the family and every neck
length $`L > 4`: for any nonempty open set $`O` of the sphere minus the centers and any
neighbourhood $`W` of the graph of $`u` over $`O`, the range of $`D_u` and the Hamiltonian
variations supported in $`W` ({name}`TauCeti.SymplecticForm.hamiltonianVariationsOn`) span a dense
subspace of $`L^2`
({forward (full := TauCeti.SymplecticForm.topologicalClosure_range_sup_span_hamiltonianVariationsOn_associativityPerturbation_eq_top)}`topologicalClosure_range_sup_span_hamiltonianVariationsOn_associativityPerturbation_eq_top`,
in the namespace {name}`TauCeti.SymplecticForm`). No hypothesis is placed on $`u` over $`O`, which
may be constant there, or may meet the necks.

On the part $`s > 0` of every input end and the part $`s \ge 1` of the output end $`K_{\tau}` is
$`\Sigma_{\tau}` ({name}`TauCeti.Floer.associativityPerturbation_realChart_eq`,
{name}`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_eq`), and $`K_{\tau}` is smooth
off the centers ({name}`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`). So this is the
case for Floer data equal to $`\Sigma_{\tau}` on the ends of the theorem on spheres with moving
input ends,
{name (full := TauCeti.SymplecticForm.topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_movingEnds)}`topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_movingEnds`
in the namespace {name}`TauCeti.SymplecticForm`.

When the ends of $`u` converge to nondegenerate orbits, $`D_u` is Fredholm
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Fredholm")}`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_associativityPerturbation`),
and its closed range of finite codimension turns density into surjectivity: finitely many
Hamiltonian variations $`y_1, \ldots, y_N` supported in $`W` make the universal operator
$`(\xi, a) \mapsto D_u \xi + \sum a_i y_i` onto
({forward (full := TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation)}`exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation`,
in the namespace {name}`TauCeti.SymplecticForm`), the case for Floer data equal to $`\Sigma_{\tau}`
on the ends of
{name (full := TauCeti.SymplecticForm.exists_surjective_floerConformalSobolevOperator_coprod_of_movingEnds)}`exists_surjective_floerConformalSobolevOperator_coprod_of_movingEnds`.
If $`y_i` is the class of $`-X_{\delta K_i}(u)`, this operator is the linearization at $`(u, 0)` of
the Floer operator of the perturbations $`K_{\tau} + \sum a_i \delta K_i`.

## References

* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.1.
* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the transversality of the moduli spaces of the pair-of-pants product and
  the associativity of the product through families of four-punctured spheres.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped NNReal Manifold Real Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- *Hamiltonian variations make the linearized operator along the associativity family dense.* Let
the Hamiltonians $`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^3` of period one,
let $`L > 4`, and let $`K_{\tau}` be the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at a parameter {lean}`τ`, a datum on
the sphere with the input ends of centers $`c(i)` and scales $`a(i)` of the associativity path of
plumbing factor $`e^{-2\pi L} / 4` at {lean}`τ`. Let {lean}`J` be a $`C^1` family $`J_e i (t)`
beyond $`s = 2` in the chart
$`\psi_i = \operatorname{realChart}(z \mapsto c(i) + a(i) \varphi_0(z))` of each input end and
$`J_{\mathrm{out}}(t)` beyond $`s = 2` in the positive end chart $`\varphi'_{\infty}` of the output
end, let {lean}`u` and {lean}`J` along {lean}`u` be $`C^2` on the sphere minus the centers, and let
{lean}`u` solve the Floer equation of $`K_{\tau}` beyond $`s = 2` on each end, with loops converging
uniformly to loops continuous on $`[0, 1]` and slice defects tending uniformly to zero. Then for
every nonempty open set {lean}`O` of the sphere minus the centers and every neighbourhood {lean}`W`
of the graph of {lean}`u` over {lean}`O`, the range of the linearized operator
$`D_u : W^{1,2}_0 \to L^2` of $`K_{\tau}` for the weight {name}`TauCeti.Floer.movingEndsWeight` of
$`c` and the Hamiltonian variations supported in {lean}`W` span a dense subspace of $`L^2`. -/
theorem topologicalClosure_range_sup_span_hamiltonianVariationsOn_associativityPerturbation_eq_top
    (ω : SymplecticForm V) {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ}
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContDiff ℝ 3 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContDiff ℝ 3 (uncurry Hout)) (hG : Periodic G 1)
    (hGs : ContDiff ℝ 3 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 3 (uncurry G'))
    {L : ℝ} (hL : 4 < L) (τ : ℝ) {x : Fin 3 → ℝ → V} (hx : ∀ i, ContinuousOn (x i) (Icc 0 1))
    {Je : Fin 3 → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ i, ContDiff ℝ 1 fun p : ℝ × V ↦ (Je i p.1 p.2).toLinearMap.toContinuousLinearMap)
    {xout : ℝ → V} (hxout : ContinuousOn xout (Icc 0 1)) {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        Je i ζ.2)
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2) {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 2
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 2 u z)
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
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOS : O ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ((ω.floerConformalSobolevOperator
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).range ⊔
      Submodule.span ℝ (ω.hamiltonianVariationsOn
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} u W)).topologicalClosure =
      ⊤ := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- Far out on the ends the family is the datum of the moving input ends; on the core only its
  -- smoothness off the centers is used.
  exact topologicalClosure_range_sup_span_hamiltonianVariationsOn_eq_top_of_movingEnds ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num))
    ha hsep hout hx hJe hxout hJout hJeq hJoutq
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hJ
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) Complex.I) hu hF hFout hux hδ huxout hδout hO hOne hOS hW


/-- *The universal linearized operator along the associativity family is onto.* Let the Hamiltonians
$`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^4` of period one, let $`L > 4`, and
let $`K_{\tau}` be the associativity family
{lean}`TauCeti.Floer.associativityPerturbation H Hout G G' L τ` at a parameter {lean}`τ`, a datum on
the sphere with the input ends of centers $`c(i)` and scales $`a(i)` of the associativity path of
plumbing factor $`e^{-2\pi L} / 4` at {lean}`τ`. For each input end $`i`, let $`x(i)` be an orbit of
$`H(i)` starting at a nondegenerate fixed point of its time-one map and let $`J_e i` be a $`C^2`
family of almost complex structures compatible along $`x(i)`; for the output end, let
$`x_{\mathrm{out}}` and $`J_{\mathrm{out}}` be the same data for the Hamiltonian
$`H'(t, y) = -\operatorname{Hout}(-t, y)` of the output end read in its positive end chart. Let
{lean}`J` be $`J_e i (t)` beyond $`s = 2` in the chart
$`\psi_i = \operatorname{realChart}(z \mapsto c(i) + a(i) \varphi_0(z))` of each input end and
$`J_{\mathrm{out}}(t)` beyond $`s = 2` in the positive end chart $`\varphi'_{\infty}` of the output
end. Let {lean}`u` and {lean}`J` along {lean}`u` be $`C^3` on the sphere minus the centers $`c(i)`,
with {lean}`J` compatible along {lean}`u` there, let {lean}`u` solve the Floer equation of
$`K_{\tau}` beyond $`s = 2` on each end, and let its loops in the end charts converge uniformly to
the orbits while the slice defects tend uniformly to zero.

Then for every nonempty open set {lean}`O` of the sphere minus the centers and every neighbourhood
{lean}`W` of the graph of {lean}`u` over {lean}`O`, there are finitely many Hamiltonian variations
$`y_1, \ldots, y_N` supported in {lean}`W` such that the operator
$`(\xi, a) \mapsto D_u \xi + \sum a_i y_i` from $`W^{1,2}_0 \times \mathbb{R}^N` to $`L^2` is onto,
where $`D_u` is the linearized operator of $`K_{\tau}` for the weight
{name}`TauCeti.Floer.movingEndsWeight` of $`c`. -/
theorem exists_surjective_floerConformalSobolevOperator_coprod_associativityPerturbation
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
      0 atTop (Icc 0 1))
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty)
    (hOS : O ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    {W : Set ((ℝ × ℝ) × V)} (hW : ∀ z ∈ O, W ∈ 𝓝 (z, u z)) :
    ∃ (N : ℕ) (y : Fin N → Lp V 2 (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})),
      (∀ j, y j ∈ ω.hamiltonianVariationsOn {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i} u W) ∧
      Surjective ((ω.floerConformalSobolevOperator
        {z | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) x
          Complex.I) u).coprod (Fintype.linearCombination ℝ y).toContinuousLinearMap) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  -- Far out on the ends the family is the datum of the moving input ends; on the core only its
  -- smoothness off the centers is used.
  exact exists_surjective_floerConformalSobolevOperator_coprod_of_movingEnds ω hH
    (fun i ↦ (hHs i).of_le (by norm_num)) hHout (hHouts.of_le (by norm_num)) ha hsep hout hX hx
    hnd hJe hJex hXout hxout hndout hJout hJoutx hJeq hJoutq
    (fun i ζ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith) hH
      i (by linarith))
    (fun ζ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) hHout (by linarith)) hJ
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) 1)
    (fun z hz ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz (u z) Complex.I) hu hc hF hFout hux hδ huxout hδout hO hOne hOS hW

end TauCeti.SymplecticForm
