/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd.Kernel
import scripts.DocRoles

set_option doc.verso true

/-!
# The index and the kernel along the associativity family pre-glued at an input end

The associativity family
$`K_{\tau} = \operatorname{associativityPerturbation}(H, \mathit{Hout}, G, G', L, \tau)` lives on
spheres with three input ends at the moving punctures
$`c_i = \operatorname{associativityCenter}(f, \tau, i)`, of scales
$`a_i = \operatorname{associativityScale}(f, \tau, i)` for the plumbing factor
$`f = e^{-2\pi L} / 4`, and an output end at $`\infty`. The input end $`i` is the end $`0` of the
pair of pants moved by the affine map $`A_i(w) = c_i + a_i w`, read in the chart
$`\psi_i = A_i \circ \varphi'_0` ({forward_lean}`TauCeti.Floer.movingEndChart c a (some i)`). The
boundary of the one-dimensional moduli spaces of the family, at a fixed parameter $`\tau`, contains
configurations of a member $`u` with a Floer cylinder $`v` broken off at an orbit $`x` of the input
end $`i`. Gluing them starts from the map
$`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` pre-glued at that input end
({name}`TauCeti.Floer.preglueAffineEnd`). The linear input of the regular nonlinear gluing is the
realization $`D_{w_R} : W^{1,2}_0 \to L^2` of the linearized Floer operator of $`K_{\tau}` along the
pre-glued map $`w_R`, on the sphere minus the centers for the weight
{name}`TauCeti.Floer.movingEndsWeight`: under the hypotheses of that gluing, the index and the
kernel of $`D_{w_R}` are the expected dimension and tangent space of the glued solutions near
$`w_R`, which are not constructed here. This file computes the index and the kernel of $`D_{w_R}`
from the pieces, in the namespace {name}`TauCeti.SymplecticForm`:

* *The index is additive*: if $`D_u` and $`D_v` are Fredholm, then so is $`D_{w_R}` for every large
  $`R`, and $`\operatorname{ind}(D_{w_R}) = \operatorname{ind}(D_u) + \operatorname{ind}(D_v)`, by
  {forward (full := TauCeti.SymplecticForm.eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_associativity)}`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_associativity`.
* *The dimension of the kernel is additive* for pieces with bounded right inverses and
  finite-dimensional kernels
  ({forward (full := TauCeti.SymplecticForm.eventually_finiteDimensional_and_finrank_ker_preglueAffineEnd_of_associativity)}`eventually_finiteDimensional_and_finrank_ker_preglueAffineEnd_of_associativity`).
* *The kernel is glued from the kernels of the pieces*: pregluing $`\ker D_u \times \ker D_v` at the
  input end and projecting to the kernel along the range of any right inverse of norm at most $`C_1`
  is a bijection onto $`\ker D_{w_R}`, for every large $`R`, by
  {forward (full := TauCeti.SymplecticForm.eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_associativity)}`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_associativity`.
* *A rigid member and an index-one cylinder*: if $`D_u` is onto with zero kernel and $`D_v` is onto
  with a one-dimensional kernel, the kernel of $`D_{w_R}` is the line spanned by the glued
  translation of $`v`, by
  {forward (full := TauCeti.SymplecticForm.exists_forall_eventually_ker_preglueAffineEnd_eq_span_singleton_of_associativity)}`exists_forall_eventually_ker_preglueAffineEnd_eq_span_singleton_of_associativity`.

Each theorem is the matching statement at an input end of a sphere with moving input ends, in
{module}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd.Kernel`,
applied to the configuration at $`\tau`: it has nonzero scales, disjoint input discs and centers in
the disc $`|w| \le 2 \exp (2\pi)`
({name}`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`), the
family is $`C^2` off the centers
({name}`TauCeti.Floer.contDiffAt_uncurry_associativityPerturbation`), and beyond the height $`2` of
the input end $`i` it reads as $`H_i(t) dt`
({name}`TauCeti.Floer.associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm`). These are
the counterparts at the input ends of the results at the output end in
{module -checked}`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Kernel`.

The target is a symplectic vector space.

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

/-- *The index along the associativity family pre-glued at an input end is additive.* Let the
Hamiltonians {lean}`H i`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly $`C^2` of period one,
let $`L > 4`, and let $`K_{\tau}` be the associativity family at the parameter {lean}`τ`, on the
sphere minus the centers $`c_j`, with the chart $`\psi_i` of the input end {lean}`i`. Let {lean}`J`
be $`C^1` on the sphere minus the centers jointly with the target point and equal beyond the height
{lean}`R₁` of $`\psi_i` to the $`C^1` family $`J_i(t)`. Let {lean}`u` be $`C^1` on the sphere minus
the centers and solve the Floer equation of $`K_{\tau}` beyond the height {lean}`R₁` of the input
end, and let {lean}`v` be a $`C^1` Floer cylinder for $`J_i(t)` and $`H_i(t)`, of period one in
$`t`, with bounded coefficients. Suppose that $`u \circ \psi_i` converges in $`C^1` at the
exponential rate $`\kappa > 0` to an orbit {lean}`x` of $`H_i` as $`s \to \infty`, and {lean}`v` as
$`s \to -\infty`, and that the coefficient field of $`D_u` is essentially bounded. If the
realizations $`D_u : W^{1,2}_0 \to L^2`, on the sphere minus the centers for the weight
{name}`TauCeti.Floer.movingEndsWeight`, and $`D_v : W^{1,2}(\mathbb{R} \times S^1) \to L^2` are
Fredholm, then for every large gluing parameter $`R` the linearized operator $`D_{w_R}` of
$`K_{\tau}` along $`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` is Fredholm, and
$`\operatorname{ind}(D_{w_R}) = \operatorname{ind}(D_u) + \operatorname{ind}(D_v)`. -/
theorem
    eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    (hDu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).IsFredholm ∧
      (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).index =
        (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).index +
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).index := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`.
  exact eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hDu hDv

/-- *The dimension of the kernel along the associativity family pre-glued at an input end.* Under
the hypotheses of the right-inverse theorem
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Linearization")}`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_associativity`
suppose moreover that the kernels of $`D_u` and $`D_v` are finite-dimensional, as they are along
regular pieces between nondegenerate orbits. Then for every large gluing parameter $`R` the kernel
of the linearized operator $`D_{w_R}` of $`K_{\tau}` along
$`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` is finite-dimensional, and
$`\dim \ker D_{w_R} = \dim \ker D_u + \dim \ker D_v`. -/
theorem eventually_finiteDimensional_and_finrank_ker_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator
        {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ
          (Complex.equivRealProdCLM.symm z) y Complex.I)
        u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`.
  exact eventually_finiteDimensional_and_finrank_ker_preglueAffineEnd_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hQu hQv

/-- *The kernel along the associativity family pre-glued at an input end is glued from the kernels
of the pieces.* Under the hypotheses of
{name}`eventually_finiteDimensional_and_finrank_ker_preglueAffineEnd_of_associativity`, for every
bound {lean}`C₁`, every large gluing parameter $`R` and every right inverse $`Q` of the linearized
operator $`D_{w_R}` of $`K_{\tau}` along
$`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` with $`\|Q\| \le C_1`, the map
sending $`(\xi_1, \xi_2) \in \ker D_u \times \ker D_v` to $`p - Q (D_{w_R} p)`, where
$`p = \xi_1 + \operatorname{transfer}(\beta_R \xi_2(\cdot - 2R, \cdot))` is their pregluing at the
input end {lean}`i` ({name}`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
{name}`TauCeti.Floer.movingEndFarTransfer` of the input end {lean}`i` of the configuration at
{lean}`τ`), is a bijection onto $`\ker D_{w_R}`. Right inverses of norm bounded independently of
$`R` exist, by
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Pregluing.Linearization")}`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_associativity`
in this namespace. -/
theorem
    eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
          ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
        (hQ : Function.RightInverse Q
          (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R))),
        ‖Q‖ ≤ C₁ →
        Function.Bijective fun k : (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
            associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
          (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ associativityPerturbation H Hout G G' L τ
            (Complex.equivRealProdCLM.symm z) y Complex.I)
          u).ker ×
            (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker ↦
          (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
            (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y 1)
            (fun z y ↦ associativityPerturbation H Hout G G' L τ
              (Complex.equivRealProdCLM.symm z) y Complex.I)
            (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
              (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R))
            |>.projKerOfRightInverse Q hQ
            (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
              (movingEndFarTransfer
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).1
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).2.1
                (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                  (L := L) (by linarith) τ).2.2 (some i))
              R (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`.
  exact eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hQu hQv C₁

/-- *The kernel along a rigid member of the associativity family glued to an index-one cylinder at
an input end.* Let the Hamiltonians {lean}`H i`, {lean}`Hout`, {lean}`G` and {lean}`G'` be jointly
$`C^2` of period one, let $`L > 4`, and let $`K_{\tau}` be the associativity family at the parameter
{lean}`τ`, on the sphere minus the centers $`c_j`, with the chart $`\psi_i` of the input end
{lean}`i`. Let {lean}`J` be $`C^1` on the sphere minus the centers jointly with the target point and
equal beyond the height {lean}`R₁` of $`\psi_i` to the $`C^1` family $`J_i(t)`. Let {lean}`u` be
$`C^1` on the sphere minus the centers and solve the Floer equation of $`K_{\tau}` beyond the height
{lean}`R₁` of the input end, and let {lean}`v` be a $`C^3` Floer cylinder for $`J_i(t)` and
$`H_i(t)`, of period one in $`t`, with bounded coefficients. Suppose that $`u \circ \psi_i`
converges in $`C^1` at the exponential rate $`\kappa > 0` to an orbit {lean}`x` of $`H_i` as
$`s \to \infty`, and {lean}`v` as $`s \to -\infty`, and that the coefficient field of $`D_u` is
essentially bounded. Suppose that the realizations $`D_u : W^{1,2}_0 \to L^2`, on the sphere minus
the centers for the weight {name}`TauCeti.Floer.movingEndsWeight`, and
$`D_v : W^{1,2}(\mathbb{R} \times S^1) \to L^2` have bounded right inverses, that $`D_u` has zero
kernel and $`D_v` a one-dimensional kernel, that {lean}`v` is not stationary, $`\partial s v \ne 0`
somewhere, and that the jet of $`\partial s v` is square integrable on the cylinder.

Then the class $`\xi` of the jet of $`\partial s v` is a nonzero element of $`W^{1,2}`, and for
every bound $`C_1`, every large gluing parameter $`R` and every right inverse $`Q` of the linearized
operator $`D_{w_R}` of $`K_{\tau}` along
$`w_R = \operatorname{preglueAffineEnd}(c_i, a_i, 0, x, u, v, R)` with $`\|Q\| \le C_1`, the kernel
of $`D_{w_R}` is the line spanned by the glued translation $`p - Q (D_{w_R} p)`,
$`p = \operatorname{transfer}(\beta_R \xi(\cdot - 2R, \cdot))` the pregluing of $`(0, \xi)` along
the far-end transfer {name}`TauCeti.Floer.movingEndFarTransfer` of the input end {lean}`i` of the
configuration at {lean}`τ`. -/
theorem exists_forall_eventually_ker_preglueAffineEnd_eq_span_singleton_of_associativity
    (ω : SymplecticForm V) (hL : 4 < L) (τ : ℝ) (i : Fin 3) (hH : ∀ i, Periodic (H i) 1)
    (hHs : ∀ i, ContDiff ℝ 2 (uncurry (H i))) (hHout : Periodic Hout 1)
    (hHouts : ContDiff ℝ 2 (uncurry Hout)) (hG : Periodic G 1) (hGs : ContDiff ℝ 2 (uncurry G))
    (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z : ℝ × ℝ, (∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j) → ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {R₁ : ℝ}
    (hJiq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 →
      J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) = Ji ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H i t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j})
    (hFin : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)
        (u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ)))
      (ω.perturbedFDeriv
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) ζ) :
          ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 3 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v z = 0)
    {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
        (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i) (s, t)) - x t‖ ≤
          C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)
          (associativityScale (Real.exp (-(2 * π * L)) / 4) τ) (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H i t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦
          associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
        u) ∞ (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
          associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
        (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))}
    (hQu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦
        associativityPerturbation H Hout G G' L τ (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    (hDu : (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ associativityPerturbation H Hout G G' L τ
        (Complex.equivRealProdCLM.symm z) y Complex.I)
      u).ker = ⊥)
    (hj : MemLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) 2 StripSobolev.stripMeasure)
    (hne : ∃ z, fderiv ℝ v z (1, 0) ≠ 0)
    (hdim : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H i p.2) v).ker = 1) :
    ∃ ξ : CylinderSobolev.W1p V 2, ξ ≠ 0 ∧
      (ξ : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
        hj.toLp (StripSobolev.jet fun z ↦ fderiv ℝ v z (1, 0)) ∧
      ∀ C₁ : ℝ, ∀ᶠ R in atTop,
        ∀ (Q : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}) →L[ℝ]
            ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
              associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ)))
          (hQ : Function.RightInverse Q
            (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R))),
          ‖Q‖ ≤ C₁ →
            (ω.floerConformalSobolevOperator {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
              (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y 1)
              (fun z y ↦ associativityPerturbation H Hout G G' L τ
                (Complex.equivRealProdCLM.symm z) y Complex.I)
              (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R)).ker =
              ℝ ∙ ((ω.floerConformalSobolevOperator
                {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                  associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y 1)
                (fun z y ↦ associativityPerturbation H Hout G G' L τ
                  (Complex.equivRealProdCLM.symm z) y Complex.I)
                (preglueAffineEnd (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i)
                  (associativityScale (Real.exp (-(2 * π * L)) / 4) τ i) zero x u v R))
                  |>.projKerOfRightInverse Q hQ
                (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                  (movingEndFarTransfer
                    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                      (L := L) (by linarith) τ).1
                    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                      (L := L) (by linarith) τ).2.1
                    (associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le
                      (L := L) (by linarith) τ).2.2 (some i))
                  R ((0, ()), (ξ, ()))).1 :
                  ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠
                    associativityCenter (Real.exp (-(2 * π * L)) / 4) τ j}
                    (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))) := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L)
      (by linarith) τ
  -- Beyond the height `max R₁ 2` of the input end `i` the family reads as `H_i(t) dt`, with the
  -- structures `J_i(t)`.
  exact exists_forall_eventually_ker_preglueAffineEnd_eq_span_singleton_of_movingEnds
    ω ha hsep hout i (T₀ := max R₁ 2) (by positivity)
    (fun _ y hw ↦ associativityPerturbation_add_mul_comp_mul_eq_smul_endAngularForm (by linarith) τ
      (hH i) ((le_max_right R₁ 2).trans hw) y)
    (hH i) (hHs i) hJi (fun z hz ↦ hJ z hz) (fun ζ hζ ↦ hJiq ζ ((le_max_left _ _).trans hζ))
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y 1)
    (fun z hz y ↦ contDiffAt_uncurry_associativityPerturbation hH hHs hHout hHouts hG hGs hG' hG's
      hL hz y Complex.I)
    hx hxp hu (fun ζ hζ ↦ hFin ζ ((le_max_left _ _).trans hζ)) hv hvp hvF hvB hκ hux hdux hvx hdvx
    hM hQu hQv hDu hj hne hdim

end TauCeti.SymplecticForm
