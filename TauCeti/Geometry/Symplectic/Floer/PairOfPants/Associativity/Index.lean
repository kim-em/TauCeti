/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Index
import TauCeti.Analysis.InnerProductSpace.Calculus
import scripts.DocRoles

set_option doc.verso true

/-!
# The index along the associativity family with the quadratic model ends

The associativity of the pair-of-pants product compares the two compositions $`(x_1 x_2) x_3` and
$`x_1 (x_2 x_3)` through the one-parameter family of Floer data $`K_{\tau}`, given by
{name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`H_{out}`, $`G`, $`G'`, $`L` and
$`\tau`, $`\tau \in \mathbb{R}`, on spheres with three moving input ends, with centers $`c_{\tau}`,
given by {name}`TauCeti.Floer.associativityCenter` and scales
{name}`TauCeti.Floer.associativityScale` of plumbing factor $`e^{-2\pi L} / 4`. The index of the
linearized Floer operator along a member of the family depends only on the end data
({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity.Fredholm")}`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq_of_movingEnds_data`,
in the namespace {name}`TauCeti.SymplecticForm`, like the results below). This file computes it for
the quadratic model ends.

Let $`F` be a finite-dimensional complex inner product space with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle` ({name}`TauCeti.imInnerSymplecticForm`),
and put on the input end $`i` the Hamiltonian $`(b_i / 2) \|y\|^2` and on the output end
$`(b_{\infty} / 2) \|y\|^2`, with every slope in $`(-2\pi, 0)`. Beyond $`s = 2` on every end
$`K_{\tau}` is the datum {name}`TauCeti.Floer.puncturedSpherePerturbation` of the moving input ends
({name}`TauCeti.Floer.associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq`,
{name}`TauCeti.Floer.associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq`),
and $`K_{\tau}` is $`C^2` off the centers, for $`C^2` neck Hamiltonians. So along a map $`u`
vanishing near the ends, with almost complex structures equal to $`i` there, the realization
$`D_u : W^{1,2}_0 \to L^2` of the linearized operator of $`K_{\tau}` has index $`0`, for every
member $`\tau` and neck length $`L > 4`
({forward (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq)}`index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq`):
this is the index of the quadratic model on spheres with moving input ends
({name (full := TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq)}`index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq`).

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants product and the associativity of
  the product through families of four-punctured spheres.
-/

public section

noncomputable section

open Complex Real Function Set Filter
open scoped Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ThricePuncturedSphere ThricePuncturedSphere.Puncture

attribute [local instance] InnerProductSpace.complexToReal

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- *The index along the associativity family with the quadratic model ends is zero.* Let {lean}`F`
be a finite-dimensional complex inner product space with the symplectic form
$`\omega = \operatorname{Im} \langle \cdot, \cdot \rangle`, and let the associativity family
$`K_{\tau}`, given by {name}`TauCeti.Floer.associativityPerturbation` applied to $`H`, $`H_{out}`,
$`G`, $`G'`, $`L` and $`\tau` have the input Hamiltonians $`H(i) = (b_i / 2) \|y\|^2` and the output
Hamiltonian $`H_{out} = (b_{\infty} / 2) \|y\|^2`, with $`-2\pi < b_i < 0` and
$`-2\pi < b_{\infty} < 0`, jointly $`C^2` period-one neck Hamiltonians {lean}`G`, {lean}`G'` and
neck length $`L > 4`. Let {lean}`J` be $`\omega`-tame almost complex structures on the plane, $`C^1`
along a map {lean}`u` and $`\omega`-compatible along it off the centers $`c_{\tau}`, equal to the
complex structure $`i` beyond $`s = 2` on every end, and let {lean}`u` be $`C^1` off the centers and
vanish near every point beyond $`s = 2` of every end. Then the realization
$`D_u : W^{1,2}_0 \to L^2` of the linearized Floer operator of $`K_{\tau}` with {lean}`J` along
{lean}`u`, for the weight $`\operatorname{movingEndsWeight}(c_{\tau})`, has index $`0`. -/
theorem index_floerConformalSobolevOperator_associativityPerturbation_eq_zero_of_div_two_mul_norm_sq
    {b : Fin 3 → ℝ} {bout : ℝ} (hb₀ : ∀ i, -(2 * π) < b i) (hb : ∀ i, b i < 0)
    (hbout₀ : -(2 * π) < bout) (hbout : bout < 0) {G G' : ℝ → F → ℝ} (hG : Periodic G 1)
    (hGs : ContDiff ℝ 2 (uncurry G)) (hG' : Periodic G' 1) (hG's : ContDiff ℝ 2 (uncurry G'))
    {L : ℝ} (hL : 4 < L) (τ : ℝ) {J : ℝ × ℝ → F → AlmostComplexStructure F} {u : ℝ × ℝ → F}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × F ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hJt : ∀ z y, (imInnerSymplecticForm F).Tames (J z y))
    (hJc : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
        associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) →
      (imInnerSymplecticForm F).Compatible (J z (u z)))
    (hJeq : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      J (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ) =
        fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hJout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 →
      J (positiveEndChart inf ζ) = fun _ ↦ AlmostComplexStructure.ofComplexModule F)
    (hu : ∀ z : ℝ × ℝ, (∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) → ContDiffAt ℝ 1 u z)
    (hur : ∀ i (ζ : ℝ × ℝ), 2 < ζ.1 →
      u =ᶠ[𝓝 (realChart (fun z ↦ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i +
        associativityScale (Real.exp (-(2 * π * L)) / 4) τ i * zero.cylindricalEndLift z) ζ)]
        fun _ ↦ 0)
    (hurout : ∀ ζ : ℝ × ℝ, 2 < ζ.1 → u =ᶠ[𝓝 (positiveEndChart inf ζ)] fun _ ↦ 0) :
    ((imInnerSymplecticForm F).floerConformalSobolevOperator
      {z | ∀ i, equivRealProdCLM.symm z ≠ associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i}
      (movingEndsWeight (associativityCenter (Real.exp (-(2 * π * L)) / 4) τ))
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ associativityPerturbation (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) G G' L τ (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ associativityPerturbation (fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
        (fun _ y ↦ bout / 2 * ‖y‖ ^ 2) G G' L τ (equivRealProdCLM.symm z) x I) u).index = 0 := by
  obtain ⟨ha, hsep, hout⟩ :=
    associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le (L := L) (by linarith) τ
  have hHs (k : ℝ) : ContDiff ℝ 2 (uncurry fun (_ : ℝ) (y : F) ↦ k / 2 * ‖y‖ ^ 2) :=
    contDiff_uncurry_div_two_mul_norm_sq ℂ (c := fun _ : ℝ ↦ k) contDiff_const
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠
      associativityCenter (Real.exp (-(2 * π * L)) / 4) τ i) :=
    contDiffAt_uncurry_associativityPerturbation (n := 2) (H := fun i _ y ↦ b i / 2 * ‖y‖ ^ 2)
      (Hout := fun _ y ↦ bout / 2 * ‖y‖ ^ 2) (fun _ _ ↦ rfl) (fun i ↦ hHs (b i)) (fun _ ↦ rfl)
      (hHs bout) hG hGs hG' hG's hL hz (u z) v
  -- Beyond `s = 2` on every end the family is the datum of the moving input ends.
  exact index_floerConformalSobolevOperator_eq_zero_of_movingEnds_div_two_mul_norm_sq ha hsep hout
    hb₀ hb hbout₀ hbout hJ hJt hJc hJeq hJout hu hur hurout (fun _ hz ↦ hK 1 hz)
    (fun _ hz ↦ hK I hz)
    (fun i _ hζ ↦ associativityPerturbation_realChart_apply_one_eq_and_apply_I_eq (by linarith)
      (fun _ _ ↦ rfl) i (by linarith))
    (fun _ hζ ↦ associativityPerturbation_positiveEndChart_inf_apply_one_eq_and_apply_I_eq
      (by linarith) (fun _ ↦ rfl) (by linarith))

end TauCeti.SymplecticForm
