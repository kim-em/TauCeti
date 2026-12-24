/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.Kernel
import TauCeti.Algebra.Ring.Periodic
import scripts.DocRoles

set_option doc.verso true

/-!
# The index and the kernel along the associativity family pre-glued at its output end

The associativity family
$`K_{\tau} = \operatorname{associativityPerturbation}(H, \mathrm{Hout}, G, G', L, \tau)` lives on
spheres with three input ends at the moving punctures
$`c_i = \operatorname{associativityCenter}(f, \tau, i)`, of scales
$`a_i = \operatorname{associativityScale}(f, \tau, i)` for the plumbing factor
$`f = e^{-2\pi L} / 4`, and an output end at $`\infty`, charted by the positive end chart
$`\varphi'_{\infty}`. At the boundary of the one-dimensional moduli spaces of the family, a member
$`u` at a fixed parameter $`\tau` breaks off a Floer cylinder $`v` at the output end. Gluing the
broken configuration starts from the map $`w_R = \operatorname{preglueEnd}(\infty, x, u, v, R)`
pre-glued at the output end ({name}`TauCeti.Floer.preglueEnd`), and the expected tangent space of
the glued solutions near $`w_R`, with $`\tau` fixed, is the kernel of the realization
$`D_{w_R} : W^{1,2}_0 \to L^2` of the linearized Floer operator of $`K_{\tau}` along $`w_R`, on the
sphere minus the centers for the weight {name}`TauCeti.Floer.movingEndsWeight`.

This file computes the index and the kernel of $`D_{w_R}` from those of the pieces, for every long
neck, in the namespace {name}`TauCeti.SymplecticForm`:

* *The index is additive.* If $`D_u` and $`D_v` are Fredholm, then so is $`D_{w_R}`, with
  $`\operatorname{ind}(D_{w_R}) = \operatorname{ind}(D_u) + \operatorname{ind}(D_v)`
  ({forward (full := TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_associativity)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_associativity`).
* *The dimension of the kernel is additive.* If $`u` and $`v` are regular, with finite-dimensional
  kernels, then $`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`
  ({forward (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_associativity)}`eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_associativity`).
* *The kernel is glued from the kernels of the pieces.* For regular $`u` and $`v`, pregluing
  $`(\xi_1, \xi_2) \in \ker D_u \times \ker D_v` and projecting to $`\ker D_{w_R}` along the range
  of a right inverse of bounded norm is a bijection onto $`\ker D_{w_R}`
  ({forward (full := TauCeti.SymplecticForm.eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_associativity)}`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_associativity`).
* *A rigid member and an index-one cylinder.* For a rigid regular member glued to a regular Floer
  cylinder of index one, $`\ker D_{w_R}` is the line spanned by the glued translation of the
  cylinder
  ({forward (full := TauCeti.SymplecticForm.exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_associativity)}`exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_associativity`).

Each is the corresponding statement at the output end of a sphere with moving input ends, in the
same namespace
({name (full := TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds`,
{name (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_movingEnds)}`eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_movingEnds`,
{name (full := TauCeti.SymplecticForm.eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds)}`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds`
and
{name (full := TauCeti.SymplecticForm.exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_movingEnds)}`exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_movingEnds`),
applied to the configuration at $`\tau`:

* the configuration has nonzero scales, disjoint input discs and centers in the disc
  $`|w| \le 2 \exp (2\pi)`
  ({name}`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`);
* the family is $`C^2` off the centers
  ({name}`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`);
* beyond the height $`2` of the output end it is the pair-of-pants datum whose only nonzero
  Hamiltonian is $`\mathrm{Hout}`
  ({name}`TauCeti.Floer.associativityPerturbation_eq_pairOfPantsPerturbation_single_inf`), whose end
  Hamiltonian in the positive end chart is $`H'(t, y) = -\mathrm{Hout}(-t, y)`.

The target is a symplectic vector space. The input ends of the family are treated in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.InputEnd.Kernel`.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Chapter 10,
  on the index and the kernel of the linearized operator along a pre-glued curve.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Fin 3 → ℝ → V → ℝ} {Hout G G' : ℝ → V → ℝ} {L : ℝ}

/-- *The index along the associativity family pre-glued at its output end is additive.* Let the
Hamiltonians $`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^2` of period one, let
$`L > 4`, and let $`K_{\tau}` be the associativity family at the parameter {lean}`τ`, on the sphere
minus the centers $`c_i`, with output-end chart $`\varphi'_{\infty}`. Let {lean}`J` be $`C^1` on the
sphere minus the centers jointly with the target point and equal beyond the height $`2` of
$`\varphi'_{\infty}` to the $`C^1` family $`J_{\infty}(t)`. Let {lean}`u` be $`C^1` on the sphere
minus the centers and solve the Floer equation of $`K_{\tau}` beyond the height $`2` of the output
end, and let {lean}`v` be a $`C^1` Floer cylinder for $`J_{\infty}(t)` and the end Hamiltonian
$`H'(t, y) = -\mathrm{Hout}(-t, y)`, of period one in $`t`, with bounded coefficients. Suppose that
$`u \circ \varphi'_{\infty}` converges in $`C^1` at the exponential rate $`\kappa > 0` to an orbit
{lean}`x` of $`H'` as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the coefficient
field of $`D_u` is essentially bounded. If the realizations $`D_u : W^{1,2}_0 \to L^2`, on the
sphere minus the centers for the weight {name}`TauCeti.Floer.movingEndsWeight`, and
$`D_v : W^{1,2}(\mathbb{R} \times S^1) \to L^2` are Fredholm, then for every large gluing parameter
$`R` the linearized operator $`D_{w_R}` of $`K_{\tau}` along
$`w_R = \operatorname{preglueEnd}(\infty, x, u, v, R)` is Fredholm, and
$`\operatorname{ind}(D_{w_R}) = \operatorname{ind}(D_u) + \operatorname{ind}(D_v)`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    (hDu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p y ↦ -Hout (-p.2) y) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).IsFredholm ∧
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueEnd inf x u v R)).index =
        (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦
            associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
              Complex.I)
          u).index +
          (ω.floerSobolevOperator 2
            (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p y ↦ -Hout (-p.2) y) v).index := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  simpa only [hE] using
    eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_movingEnds ω
      (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
      hcfg.1 hcfg.2.1 hcfg.2.2
      (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y Complex.I)
      (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
        (by linarith))
      (by simpa only [hE] using hx) hxp hu (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp
      (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ hux'
      (by simpa only [hE] using hdux') hvx' (by simpa only [hE] using hdvx') hM hDu
      (by simpa only [hE] using hDv)

/-- *The dimension of the kernel along the associativity family pre-glued at its output end.* Under
the hypotheses of
{name}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd_of_associativity`,
suppose that the realizations $`D_u` and $`D_v` have bounded right inverses and finite-dimensional
kernels, as for regular pieces between nondegenerate orbits. Then for every large gluing parameter
$`R` the kernel of the linearized operator $`D_{w_R}` of $`K_{\tau}` along
$`w_R = \operatorname{preglueEnd}(\infty, x, u, v, R)` is finite-dimensional, and
$`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueEnd inf x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd inf x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator
              {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
                (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
                (fun p y ↦ -Hout (-p.2) y) v).ker := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  have hE' : (fun p : ℝ × ℝ ↦ positiveEndHamiltonian (Pi.single inf Hout) inf p.2) =
      fun p y ↦ -Hout (-p.2) y := funext fun p ↦ congrFun hE p.2
  have : FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian (Pi.single inf Hout) inf p.2) v).ker := by
    rw [hE']
    infer_instance
  have h := eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_movingEnds
      ω (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
      hcfg.1 hcfg.2.1 hcfg.2.2
      (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y Complex.I)
      (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
        (by linarith))
      (by simpa only [hE] using hx) hxp hu (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp
      (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ hux'
      (by simpa only [hE] using hdux') hvx' (by simpa only [hE] using hdvx') hM hQu
      (by simpa only [hE] using hQv)
  rw [hE'] at h
  exact h

/-- *The kernel along the associativity family pre-glued at its output end is glued from the kernels
of the pieces.* Under the hypotheses of
{name}`eventually_finiteDimensional_and_finrank_ker_preglueEnd_of_associativity`, for every bound
{lean}`C₁`, every large gluing parameter $`R` and every right inverse $`Q` of the linearized
operator $`D_{w_R}` of $`K_{\tau}` along $`w_R = \operatorname{preglueEnd}(\infty, x, u, v, R)` with
$`\|Q\| \le C_1`, the map sending $`(\xi_1, \xi_2) \in \ker D_u \times \ker D_v` to
$`p - Q (D_{w_R} p)`, where
$`p = \xi_1 + \operatorname{transfer}(\beta_R \, \xi_2(\cdot - 2R, \cdot))` is their pregluing at
the output end ({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.movingEndFarTransfer` of the output end of the configuration at {lean}`τ`), is
a bijection onto $`\ker D_{w_R}`. Right inverses of norm bounded independently of $`R` exist
({forward}`TauCeti.SymplecticForm.exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_associativity`).
-/
theorem eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
        (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p y ↦ -Hout (-p.2) y) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
        (hQ : Function.RightInverse Q
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd inf x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator
              {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              u).ker ×
            (ω.floerSobolevOperator 2
              (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
              (fun p y ↦ -Hout (-p.2) y) v).ker ↦
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueEnd inf x u v R))
            |>.projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
              (movingEndFarTransfer
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).1
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).2.1
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).2.2 none)
              R (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  have hE' : (fun p : ℝ × ℝ ↦ positiveEndHamiltonian (Pi.single inf Hout) inf p.2) =
      fun p y ↦ -Hout (-p.2) y := funext fun p ↦ congrFun hE p.2
  have : FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ positiveEndHamiltonian (Pi.single inf Hout) inf p.2) v).ker := by
    rw [hE']
    infer_instance
  have h := eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_movingEnds
      ω (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
      hcfg.1 hcfg.2.1 hcfg.2.2
      (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y 1)
      (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG'
        hG's hL hz y Complex.I)
      (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
        (by linarith))
      (by simpa only [hE] using hx) hxp hu (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp
      (by simpa only [hE] using hvF) (by simpa only [hE] using hvB) hκ hux'
      (by simpa only [hE] using hdux') hvx' (by simpa only [hE] using hdvx') hM hQu
      (by simpa only [hE] using hQv) C₁
  rw [hE'] at h
  exact h

/-- *The kernel along a rigid member of the associativity family glued to an index-one cylinder at
its output end.* Let the Hamiltonians $`H(i)`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly
$`C^2` of period one, let $`L > 4`, and let $`K_{\tau}` be the associativity family at the parameter
{lean}`τ`, on the sphere minus the centers $`c_i`, with output-end chart $`\varphi'_{\infty}`. Let
{lean}`J` be $`C^1` on the sphere minus the centers jointly with the target point and equal beyond
the height $`2` of $`\varphi'_{\infty}` to the $`C^1` family $`J_{\infty}(t)`. Let {lean}`u` be
$`C^1` on the sphere minus the centers and solve the Floer equation of $`K_{\tau}` beyond the height
$`2` of the output end, and let {lean}`v` be a $`C^3` Floer cylinder for $`J_{\infty}(t)` and the
end Hamiltonian $`H'(t, y) = -\mathrm{Hout}(-t, y)`, of period one in $`t`, with bounded
coefficients. Suppose that $`u \circ \varphi'_{\infty}` converges in $`C^1` at the exponential rate
$`\kappa > 0` to an orbit {lean}`x` of $`H'` as $`s \to \infty`, and {lean}`v` as $`s \to -\infty`,
and that the coefficient field of $`D_u` is essentially bounded. Suppose that the realizations
$`D_u : W^{1,2}_0 \to L^2`, on the sphere minus the centers for the weight
{name}`TauCeti.Floer.movingEndsWeight`, and $`D_v : W^{1,2}(\mathbb{R} \times S^1) \to L^2` have
bounded right inverses, that $`D_u` has zero kernel and $`D_v` a one-dimensional kernel, that
{lean}`v` is not stationary, $`\partial s v \ne 0` somewhere, and that the jet of $`\partial s v` is
square integrable on the cylinder.

Then the class $`\xi` of the jet of $`\partial s v` is a nonzero element of $`W^{1,2}`, and for
every bound $`C_1`, every large gluing parameter $`R` and every right inverse $`Q` of the linearized
operator $`D_{w_R}` of $`K_{\tau}` along $`w_R = \operatorname{preglueEnd}(\infty, x, u, v, R)` with
$`\|Q\| \le C_1`, the kernel of $`D_{w_R}` is the line spanned by the glued translation
$`p - Q (D_{w_R} p)`, $`p = \operatorname{transfer}(\beta_R \, \xi(\cdot - 2R, \cdot))` the
pregluing of $`(0, \xi)` along the far-end transfer {name}`TauCeti.Floer.movingEndFarTransfer` of
the output end of the configuration at {lean}`τ`. -/
theorem exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Jout : ℝ → V → AlmostComplexStructure V}
    (hJout : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jout p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJoutq : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → J (positiveEndChart inf ζ) = Jout ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i})
    (hFout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ) (u (positiveEndChart inf ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (positiveEndChart inf ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p y ↦ -Hout (-p.2) y) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart inf) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart inf) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (fun y ↦ -Hout (-t) y) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p y ↦ -Hout (-p.2) y) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 StripSobolev.stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jout p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p y ↦ -Hout (-p.2) y) v).ker = 1) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}) →L[ℝ]
            ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
          (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                Complex.I)
            (preglueEnd inf x u v R))),
          ‖Q‖ ≤ C₁ →
          (ω.floerConformalSobolevOperator
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦
              associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                Complex.I)
            (preglueEnd inf x u v R)).ker =
            ℝ ∙ ((ω.floerConformalSobolevOperator
                {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦
                  associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y
                    Complex.I)
                (preglueEnd inf x u v R)).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (movingEndFarTransfer
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.1
                  (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                    (L := L) (by linarith) τ).2.2 none)
                R ((0, ()), (ξ, ()))).1 :
              ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) := by
  have hcfg := associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
    (by linarith) τ
  -- In the positive end chart the end Hamiltonian of the datum with output Hamiltonian `Hout` is
  -- `H'(t, y) = -Hout(-t, y)`.
  have hE := positiveEndHamiltonian_single_inf Hout
  exact exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_movingEnds ω
    (H := Pi.single inf Hout) (hHout.piSingle_apply inf) (by simpa using hHouts) hJout
    hcfg.1 hcfg.2.1 hcfg.2.2
    (fun z hz ↦ hJ z hz) (T₀ := 3) (by norm_num) (fun ζ hζ ↦ hJoutq ζ (by linarith))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    (fun _ hζ ↦ associativityPerturbation_components_positiveEndChart_inf (by linarith) τ hHout
        (by linarith))
    (by simpa only [hE] using hx) hxp hu
    (fun ζ hζ ↦ hFout ζ (by linarith)) hv hvp (by simpa only [hE] using hvF)
    (by simpa only [hE] using hvB) hκ hux' (by simpa only [hE] using hdux') hvx'
    (by simpa only [hE] using hdvx') hM hQu (by simpa only [hE] using hQv) hDu hj hne
    (by rw [funext fun p : ℝ × ℝ ↦ congrFun hE p.2]; exact hdim)

end TauCeti.SymplecticForm
