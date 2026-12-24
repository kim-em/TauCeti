/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Chart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import scripts.DocRoles

set_option doc.verso true

/-!
# An $`L^2` estimate on a truncation kills the cokernel on spheres with moving input ends

The associativity of the pair-of-pants product is proved through a family of spheres with finitely
many moving input ends, with centers $`c(i)` and nonzero scales $`a(i)`, and an output end at
$`\infty`. The sphere minus its input punctures is the plane minus the centers,
$`U = \mathbb{C} \setminus \{c(i)\}`, in the real coordinates
$`\mathbb{R} \times \mathbb{R} \simeq \mathbb{C}`. Let $`u` be a map from $`U` to a
finite-dimensional real inner product space $`V` with a symplectic form $`\omega`, and let
$`D_u : W^{1,2}_0(U, V) \to L^2(U, V)` be the realization of the linearized Floer operator for the
cylindrical weight $`\rho` = {name}`TauCeti.Floer.movingEndsWeight` $`c`
({name}`TauCeti.SymplecticForm.floerConformalSobolevOperator`), with formal adjoint $`D_u^*`
({name}`TauCeti.SymplecticForm.floerLinearizationAdjoint`).

This file proves that a bound $`\int_{\Sigma_T} \|\eta\|^2 \le C \int \rho^{-1} \|D_u^* \eta\|^2` of
the $`L^2` norm on a single truncation $`\Sigma_T`
({name}`TauCeti.ThricePuncturedSphere.puncturedSphereTruncation`), for every $`C^2` covector field
$`\eta` with compact support in $`U`, already forces the cokernel of $`D_u` to vanish. This
hypothesis is weaker than the full injectivity estimate
$`\operatorname{adjointEnergy}(\operatorname{movingEndChart}(c, a), \Sigma_T, \ldots, \eta) \le C \int \rho^{-1} \|D_u^* \eta\|^2`
({name}`TauCeti.SymplecticForm.adjointEnergy`) used by
{name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Fredholm")}`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot`,
since only the $`L^2` norm on the truncation enters.

The proof applies the general criterion
{name (full := TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le)}`orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le`,
in the namespace {name}`TauCeti.SymplecticForm`: an injectivity estimate on a nonempty open subset
of a connected open set kills the cokernel, by unique continuation for the formal adjoint. Its
inputs on $`U` are:

* *connectedness*: the plane minus finitely many points is connected
  ({name}`TauCeti.isConnected_setOf_forall_equivRealProdCLM_symm_ne`);
* *cutoffs*: the cutoffs {name}`TauCeti.exists_cutoff_puncturedPlaneHeight` of the plane minus the
  distinct centers, for the height $`|w| + \sum_i 2 / |w - c(i)|`
  ({name}`TauCeti.puncturedPlaneHeight`);
* *an open set in the truncation*: for $`T \ge 1` the truncation $`\Sigma_T` has nonempty interior
  ({name}`TauCeti.ThricePuncturedSphere.nonempty_interior_puncturedSphereTruncation`), when the
  discs $`\|w - c i\| < \|a i\| / 2` are pairwise disjoint and lie in the disc
  $`\|w\| \le 2 \exp (2\pi)`, as along the associativity family
  ({name (scope := "TauCeti.Geometry.Symplectic.Floer.PairOfPants.Associativity")}`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`).

## Main results

In the namespace {name}`TauCeti.SymplecticForm`:

* {forward (full := TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot_of_setIntegral_norm_sq_le)}`orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot_of_setIntegral_norm_sq_le`:
  a bound of the $`L^2` norm on the truncation $`\Sigma_T` by $`C \int \rho^{-1} \|D_u^* \eta\|^2`
  kills the cokernel.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint and
  the surjectivity of real Cauchy–Riemann operators.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-- *An injectivity estimate on a truncation kills the cokernel on spheres with moving input ends.*
Let the discs $`\|w - c i\| < \|a i\| / 2` of the input ends be pairwise disjoint and lie in the
disc $`\|w\| \le 2 \exp (2\pi)`, with nonzero scales. Let {lean}`J` be $`C^3` and $`K_s`, $`K_t` be
$`C^4` at the points $`(z, u(z))` along a map {lean}`u` that is $`C^3` on the plane minus the
centers, and let the coefficient field of the linearized Floer operator $`D_u` on the conformal jets
of the cylindrical weight $`\rho` = {name}`TauCeti.Floer.movingEndsWeight` $`c` be essentially
bounded there. Suppose that for some $`T \ge 1` the formal adjoint bounds the $`L^2` norm on the
truncation $`\Sigma_T`, $`\int_{\Sigma_T} \|\eta\|^2 \le C \int \rho^{-1} \|D_u^* \eta\|^2`, for
every $`C^2` covector field $`\eta` with compact support in the plane minus the centers. Then the
orthogonal complement of the range of the realization
$`D_u : W^{1,2}_0(\mathbb{C} \setminus \{c(i)\}, V) \to L^2(\mathbb{C} \setminus \{c(i)\}, V)` is
zero. -/
theorem
  orthogonal_range_floerConformalSobolevOperator_movingEnds_eq_bot_of_setIntegral_norm_sq_le
    (ω : SymplecticForm V) (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) →
      ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z : ℝ × ℝ, (∀ i, Complex.equivRealProdCLM.symm z ≠ c i) → ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}))
    {T C : ℝ} (hT : 1 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} →
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T, ‖η z‖ ^ 2 ≤
        C * ∫ z, (movingEndsWeight c z)⁻¹ * ‖ω.floerLinearizationAdjoint
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator {z | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).rangeᗮ = ⊥ := by
  -- The cutoffs of the plane minus the distinct centers.
  obtain ⟨M, hcut⟩ := TauCeti.exists_cutoff_puncturedPlaneHeight
    (injective_of_pairwise_add_le_norm_sub ha hsep)
    (inv_sqrt_movingEndsWeight_le c) fun z i hz ↦ inv_sqrt_movingEndsWeight_le_norm_sub i hz
  -- The interior of the truncation `Σ_T`, a nonempty open set, in real coordinates.
  set W := Complex.equivRealProdCLM.symm ⁻¹' interior (puncturedSphereTruncation c a T)
  have hW : IsOpen W := isOpen_interior.preimage Complex.equivRealProdCLM.symm.continuous
  have hWne : W.Nonempty := by
    obtain ⟨w, hw⟩ := nonempty_interior_puncturedSphereTruncation ha hsep hout hT
    refine ⟨Complex.equivRealProdCLM w, ?_⟩
    rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply]
  have hWT : W ⊆ Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a T :=
    preimage_mono interior_subset
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_le
    (isConnected_setOf_forall_equivRealProdCLM_symm_ne c).isPreconnected
    (isWeight_movingEndsWeight c) hJ hKs hKt hu hM
    (TauCeti.measurable_puncturedPlaneHeight c)
    (hcut.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩) hW hWne
    (hWT.trans (preimage_puncturedSphereTruncation_subset ha T)) (le_max_right C 0)
    fun η hη hηc hηS ↦ ?_
  -- The estimate on `Σ_T` restricts to `W`, and its constant may be taken nonnegative.
  refine (setIntegral_mono_set
    ((hη.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_preimage_puncturedSphereTruncation c a T))
    (ae_of_all _ fun z ↦ sq_nonneg ‖η z‖) (ae_of_all _ fun z hz ↦ hWT hz)).trans
    ((hest hη hηc hηS).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) ?_))
  exact integral_nonneg fun z ↦ mul_nonneg (inv_nonneg.2 (movingEndsWeight_pos c z).le)
    (sq_nonneg _)

end TauCeti.SymplecticForm
