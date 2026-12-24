/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.EndLinearization
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Algebra.Ring.Periodic
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.Topology.Instances.Real.TSupport
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import scripts.DocRoles

set_option doc.verso true

/-!
# The end estimate of the linearized Floer operator in a holomorphic end chart

Let $`(V, \omega)` be a finite-dimensional symplectic vector space and let $`D_u` be the linearized
Floer operator ({name}`TauCeti.SymplecticForm.floerLinearization`) of Floer data $`(J, K_s, K_t)`
along a map $`u`, written in real coordinates $`\mathbb{R} \times \mathbb{R}` of a punctured Riemann
surface. A cylindrical end of the surface is read in a chart
$`\psi : \mathbb{R} \times \mathbb{R} \to \mathbb{R} \times \mathbb{R}`, holomorphic, of period one
in $`t` and injective on $`(R_1, \infty) \times (0, 1)`, in which the end is the half-cylinder
$`s > R_1`. Suppose that beyond $`R_1` the pulled-back perturbation $`\psi^* K`
({name}`TauCeti.Floer.perturbationPullback`) is $`H_e(t) dt`, the structures are $`J_e(t)`, and $`u`
solves the Floer equation, its loops converging to a nondegenerate orbit $`x` of $`H_e`. Then the
$`W^{1,2}` energy of a section $`\xi` supported far out on the end, read in the chart, is controlled
by the $`L^2` norm of $`D_u \xi` on the whole surface
({forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_comp_le_mul_integral_floerLinearization_of_chart)}`exists_forall_setIntegral_comp_le_mul_integral_floerLinearization_of_chart`,
in the namespace {name}`TauCeti.SymplecticForm`):

$`\int_{(R_1, \infty) \times [0, 1]} (\|\partial s (\xi \circ \psi)\|^2 + \|\partial t (\xi \circ \psi)\|^2 + \|\xi \circ \psi\|^2) \le C \int \|D_u \xi\|^2`.

This is the end ingredient of the semi-Fredholm estimate of $`D_u` on a surface with cylindrical
ends, for any family of end charts: the ends of the pair of pants, recentred ends, and the moving
ends of the four-punctured spheres along which the associativity of the pair-of-pants product is
proved.

The proof reads the operator in the chart. Beyond $`R_1` the operator of the pulled-back data along
$`u \circ \psi` is the operator of the cylindrical datum $`(J_e, 0, H_e)`, for which the end
estimate on a half-cylinder holds
({name (full := TauCeti.SymplecticForm.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq)}`exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq`
in the namespace {name}`TauCeti.SymplecticForm`). Since $`\psi` is holomorphic, the operator of the
pulled-back data is $`a - b J` times $`D_u \xi` at $`\psi` for the complex derivative $`a + i b` of
$`\psi`, and changing variables along $`\psi` bounds its $`L^2` norm by $`1 + B^2` times that of
$`D_u \xi`, where $`B` bounds $`J` along $`u`
({name}`TauCeti.SymplecticForm.setIntegral_norm_floerLinearization_perturbationPullback_sq_le`). The
transformation law needs the components of $`K` at the points of the end to be differentiable in the
target point; they are multiples of $`H_e(t)`, since $`d\psi` is invertible.

The same holds for the formal adjoint $`D_u^*`
({name}`TauCeti.SymplecticForm.floerLinearizationAdjoint`) on covector fields $`\eta`, whose kernel
is the cokernel of $`D_u`
({forward (full := TauCeti.SymplecticForm.exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart)}`exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart`,
in the namespace {name}`TauCeti.SymplecticForm`). A covector field is read in the chart as the
$`(0, 1)`-form $`\eta' = \eta (\psi \cdot) \circ (a + b J)`
({name}`TauCeti.Floer.covectorPullback`), on which the adjoint of the pulled-back data is the
Jacobian $`\det d\psi = a^2 + b^2` times $`D_u^* \eta` at $`\psi`
({name}`TauCeti.SymplecticForm.floerLinearizationAdjoint_perturbationPullback`). The end estimate of
the adjoint on a half-cylinder
({name (full := TauCeti.SymplecticForm.exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint)}`exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint`
in the namespace {name}`TauCeti.SymplecticForm`) then bounds the energy of $`\eta'` by
$`\int w \|D_u^* \eta\|^2` for any weight $`w` with $`\det d\psi \le w \circ \psi` on the end: of
the two factors of the Jacobian in the square norm, one is bounded by $`w` and the other is absorbed
by the change of variables. The natural weight is thus the Jacobian of the chart, read on the
surface, which is comparable to the inverse of the conformal factor of a metric that is cylindrical
on the end. Since the half-cylinder estimate is stated for $`C^2` fields, $`\psi` is assumed $`C^3`
and $`J` and $`u` $`C^2` far out on the end, so that $`\eta'` is $`C^2`.

Off solutions, the Floer operator of the cylindrical datum along $`u \circ \psi` is
$`a F(u) - b J F(u)` for the Floer operator $`F(u)` on the surface
({forward (full := TauCeti.SymplecticForm.floerOperator_comp_of_chart)}`floerOperator_comp_of_chart`),
the zeroth-order part of the linearized operator acquires the correction $`-b (dJ(\cdot)) F(u)`
({forward (full := TauCeti.SymplecticForm.floerLinearizationCoeff_comp_of_chart_eq_sub)}`floerLinearizationCoeff_comp_of_chart_eq_sub`),
and the adjoint of the pulled-back data acquires the correction $`-b \eta' \circ (dJ(\cdot)) F(u)`
({forward (full := TauCeti.SymplecticForm.floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub)}`floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub`).
This is the form in which the transformation laws apply to approximate solutions, such as pre-glued
maps.

## References

* M. Schwarz, _Cohomology operations from S¹-cobordisms in Floer homology_, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of Floer operators on surfaces with cylindrical ends.
* D. McDuff and D. Salamon, _J-holomorphic curves and symplectic topology_, 2nd ed., Section 3.1,
  on the semi-Fredholm estimate on punctured Riemann surfaces with cylindrical ends.
-/

public section

open Filter Function Set MeasureTheory
open scoped Topology NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Where the pullback of $`(K_s, K_t)` along a chart with nonzero complex-linear derivative is
$`H(t) dt` for a $`C^2` Hamiltonian $`H(t)`, the components of $`K` and their Hamiltonian vector
fields are differentiable in the target point. -/
private theorem differentiableAt_of_perturbationPullback (ω : SymplecticForm V) {h : V → ℝ}
    (hh : ContDiff ℝ 2 h) {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ}
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ ζ ≠ 0) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = h) :
    (∀ y, DifferentiableAt ℝ (Ks (ψ ζ)) y) ∧ (∀ y, DifferentiableAt ℝ (Kt (ψ ζ)) y) ∧
      (∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Ks (ψ ζ))) y) ∧
      ∀ y, DifferentiableAt ℝ (ω.hamiltonianVectorField (Kt (ψ ζ))) y := by
  obtain ⟨c₁, c₂, h₁, h₂⟩ := exists_eq_mul_of_perturbationPullback hψJ hψ₀ hKs hKt
  have hXh : Differentiable ℝ (ω.hamiltonianVectorField h) :=
    (ω.contDiff_hamiltonianVectorField (n := 1) hh).differentiable one_ne_zero
  rw [h₁, h₂, ω.hamiltonianVectorField_const_mul', ω.hamiltonianVectorField_const_mul']
  exact ⟨fun y ↦ ((hh.differentiable two_ne_zero) y).const_mul c₁,
    fun y ↦ ((hh.differentiable two_ne_zero) y).const_mul c₂, fun y ↦ (hXh y).const_smul c₁,
    fun y ↦ (hXh y).const_smul c₂⟩

/-- *The operator of an end, read in a holomorphic chart.* Beyond the height {lean}`R₁` of the chart
{lean}`ψ`, where the structures are $`J_e(t)`, bounded by {lean}`B` along {lean}`u`, the pulled-back
perturbation is $`H_e(t) dt` and {lean}`u` solves the Floer equation, the $`L^2` norm over a band
$`[a, b] \times [0, 1]` of the operator of the cylindrical datum $`(J_e, 0, H_e)` along
$`u \circ \psi` on $`\xi \circ \psi` is at most $`1 + B^2` times the $`L^2` norm of $`D_u \xi`. -/
private theorem setIntegral_norm_floerLinearization_comp_sq_le_of_chart (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ} (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → DifferentiableAt ℝ ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V} (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → DifferentiableAt ℝ u (ψ ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ψ ζ) (u (ψ ζ))) (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) {a b B : ℝ}
    (ha : R₁ < a) (hB : ∀ ζ : ℝ × ℝ, a ≤ ζ.1 → ζ.2 ∈ Icc (0 : ℝ) 1 →
      ‖(Je ζ.2 (u (ψ ζ))).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) (hint : Integrable (fun z ↦ ‖ω.floerLinearization
      (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2)) :
    ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
        (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ He w.2) (u ∘ ψ) (ξ ∘ ψ) ζ‖ ^ 2 ≤
      (1 + B ^ 2) * ∫ z, ‖ω.floerLinearization
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2 := by
  have hpos {ζ : ℝ × ℝ} (hζ : ζ ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1) : R₁ < ζ.1 := ha.trans hζ.1.1
  have hKd (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) :=
    ω.differentiableAt_of_perturbationPullback (hHe.comp (contDiff_const.prodMk contDiff_id))
      (hψJ ζ hζ) (hψ₀ ζ hζ) (hKs ζ hζ) (hKt ζ hζ)
  -- The boundary of the band is negligible, and inside it the operator of the end data is the
  -- operator of the pulled-back data.
  rw [setIntegral_congr_set (s := Icc a b ×ˢ Icc (0 : ℝ) 1) (t := Ioo a b ×ˢ Ioo (0 : ℝ) 1) (by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm Ioo_ae_eq_Icc.symm)]
  rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ζ hζ ↦ by
    rw [ω.floerLinearization_congr_data (u ∘ ψ) (ξ ∘ ψ)
      (J' := fun w y ↦ (J (ψ w) y).toLinearMap.toContinuousLinearMap)
      (by simp only [hJeq ζ (hpos hζ)]) (hKs ζ (hpos hζ)).symm (hKt ζ (hpos hζ)).symm]]
  -- Changing variables along `ψ` costs the factor `1 + B²`.
  refine (ω.setIntegral_norm_floerLinearization_perturbationPullback_sq_le (M := B)
    (measurableSet_Ioo.prod measurableSet_Ioo)
    (hψinj.mono (prod_mono (fun s hs ↦ ha.trans hs.1) subset_rfl))
    (fun w hw ↦ hψ w (hpos hw)) (fun w hw ↦ hψJ w (hpos hw)) (fun w hw ↦ hu w (hpos hw))
    (fun w _ ↦ hξ _) (fun w hw ↦ .of_forall (hKd w (hpos hw)).1)
    (fun w hw ↦ .of_forall (hKd w (hpos hw)).2.1)
    (fun w hw ↦ (hKd w (hpos hw)).2.2.1 _) (fun w hw ↦ (hKd w (hpos hw)).2.2.2 _)
    (fun w hw ↦ (floerOperator_eq_zero_iff ω J Ks Kt u (ψ w)).2 (hF w (hpos hw)))
    (fun w hw ↦ ?_) hint.integrableOn).trans ?_
  · rw [hJeq w (hpos hw)]
    exact hB w hw.1.1.le (Ioo_subset_Icc_self hw.2)
  · exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
      (ae_of_all _ fun _ ↦ sq_nonneg _)) (by positivity)

/-- *The end estimate in a holomorphic end chart.* Let {lean}`x` be an orbit of a jointly $`C^2`
Hamiltonian $`H_e` whose suspended vector field is globally Lipschitz, with $`x(0)` a nondegenerate
fixed point of the time-one map, and let $`J_e(t)` be a $`C^1` family of almost complex structures
compatible along {lean}`x`. Let {lean}`ψ` be a chart of a cylindrical end, of period one in $`t`,
injective on $`(R_1, \infty) \times (0, 1)` and $`C^2` with nonzero complex-linear derivative beyond
{lean}`R₁`. Let $`(J, K_s, K_t)` be Floer data whose structures are $`J_e(t)` and whose pulled-back
perturbation $`\psi^* K` is $`H_e(t) dt` beyond {lean}`R₁` in the chart, and let {lean}`u` be $`C^1`
and solve the Floer equation there, its loops converging uniformly to {lean}`x` while the slice
defect $`\partial t (u \circ \psi) - X_{H_e}` tends uniformly to zero. Then there are $`C` and
$`R > R_1` such that every $`C^2` section $`\xi` with $`\xi \circ \psi` vanishing outside a band
$`(R, b) \times \mathbb{R}`, and with $`\|D_u \xi\|^2` integrable, satisfies

$`\int_{(R_1, \infty) \times [0, 1]} (\|\partial s (\xi \circ \psi)\|^2 + \|\partial t (\xi \circ \psi)\|^2 + \|\xi \circ \psi\|^2) \le C \int \|D_u \xi\|^2`

for the linearized Floer operator $`D_u` of the data $`(J, K_s, K_t)`. -/
theorem exists_forall_setIntegral_comp_le_mul_integral_floerLinearization_of_chart
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {L : ℝ≥0}
    (hX : LipschitzWith L (ω.timeDependentHamiltonianSuspension He))
    (hHe : ContDiff ℝ 2 (uncurry He)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow He hX 0 1) (x 0))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ t, ω.Compatible (Je t (x t))) {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ}
    (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) (hψper : ∀ s t, ψ (s, t + 1) = ψ (s, t))
    (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V} (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 1 u (ψ ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ψ ζ) (u (ψ ζ))) (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (ψ (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (He t)) (u ∘ ψ) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ C R : ℝ, R₁ < R ∧ ∀ ⦃ξ : ℝ × ℝ → V⦄, ContDiff ℝ 2 ξ → ∀ ⦃b : ℝ⦄,
      (∀ s t, s ∉ Ioo R b → ξ (ψ (s, t)) = 0) →
      Integrable (fun z ↦ ‖ω.floerLinearization
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) →
      ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ ψ) ζ ≤
        C * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2 := by
  -- The end estimate on the half-cylinder, and a bound for `J` far out on the end.
  have huψ : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 (u ∘ ψ) (s, t) :=
    (eventually_gt_atTop R₁).mono fun s hs t _ ↦
      (hu (s, t) hs).comp (s, t) ((hψ (s, t) hs).of_le one_le_two)
  obtain ⟨C₁, -, U, hU, hest⟩ :=
    ω.exists_mem_forall_setIntegral_le_mul_setIntegral_norm_floerLinearization_sq hX hHe hx hnd
      hJe hJex huψ hux hδ
  obtain ⟨R₂, hR₂⟩ := mem_atTop_sets.1 hU
  obtain ⟨B, R₃, hR₃⟩ := (isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    (fun t _ ↦ (hx t).continuousAt.continuousWithinAt) hJe.continuous hux).imp
      fun _ ↦ eventually_atTop.1
  set R := max (max R₂ R₃) (R₁ + 1)
  have hRR₁ : R₁ < R := lt_max_of_lt_right (lt_add_one R₁)
  have hR₂R : R₂ ≤ R := (le_max_left R₂ R₃).trans (le_max_left _ _)
  have hR₃R : R₃ ≤ R := (le_max_right R₂ R₃).trans (le_max_left _ _)
  refine ⟨max C₁ 0 * (1 + B ^ 2), R, hRR₁, fun ξ hξ b hξb hint ↦ ?_⟩
  set b' := max b (R + 1) -- the band `(R, b')` is nonempty
  have hRb : R ≤ b' := by linarith [le_max_right b (R + 1)]
  have hvan (s t : ℝ) (hs : s ∉ Ioo R b') : (ξ ∘ ψ) (s, t) = 0 :=
    hξb s t fun h ↦ hs ⟨h.1, h.2.trans_le (le_max_left _ _)⟩
  calc ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ ψ) ζ
      = ∫ ζ in Icc R b' ×ˢ Icc (0 : ℝ) 1, sobolevDensity (ξ ∘ ψ) ζ :=
        setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo hRR₁ hvan
    -- The end estimate on the half-cylinder `hest` is stated with the density written out.
    _ ≤ max C₁ 0 * ∫ ζ in Icc R b' ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearization
          (fun w y ↦ (Je w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun w ↦ He w.2) (u ∘ ψ) (ξ ∘ ψ) ζ‖ ^ 2 := by
        simp only [funext (sobolevDensity_apply (ξ ∘ ψ))]
        -- The section read in the chart is `C²`: beyond `R₁` the chart is, and it vanishes
        -- before `R`.
        refine (hest (contDiff_iff_contDiffAt.2 fun ζ ↦ ?_)
          (fun s t ↦ by simp only [comp_apply, hψper]) hRb
          (fun s hs ↦ hR₂ s (hR₂R.trans hs.1)) (fun t ↦ hvan R t fun h ↦ lt_irrefl _ h.1)
          (fun t ↦ hvan b' t fun h ↦ lt_irrefl _ h.2)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (setIntegral_nonneg
            (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ sq_nonneg _))
        rcases lt_or_ge R₁ ζ.1 with hζ | hζ
        · exact hξ.contDiffAt.comp ζ (hψ ζ hζ)
        · exact (contDiff_const (c := (0 : V))).contDiffAt.congr_of_eventuallyEq
            (eventuallyEq_zero_of_forall_notMem_Ioo_of_fst_notMem_Icc hvan
              fun h ↦ (lt_irrefl _ ((hζ.trans_lt hRR₁).trans_le h.1)))
    _ ≤ max C₁ 0 * ((1 + B ^ 2) * ∫ z, ‖ω.floerLinearization
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u ξ z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (ω.setIntegral_norm_floerLinearization_comp_sq_le_of_chart hHe
          (fun ζ hζ ↦ (hψ ζ hζ).differentiableAt two_ne_zero) hψJ hψ₀ hψinj hJeq hKs hKt
          (fun ζ hζ ↦ (hu ζ hζ).differentiableAt one_ne_zero) hF hRR₁
          (fun ζ hζ ht ↦ hR₃ ζ.1 (hR₃R.trans hζ) ζ.2 ht) (hξ.differentiable two_ne_zero) hint)
          (le_max_right _ _)
    _ = _ := by ring

/-! ### The formal adjoint -/

/-- *The Floer operator of an end, read in a holomorphic chart.* At a point {lean}`ζ` where
$`d\psi_\zeta` is complex linear and nonzero, $`J(\psi(\zeta)) = J_e(\zeta_2)` and the pulled-back
perturbation is $`H_e(\zeta_2) dt`, the Floer operator of the cylindrical datum $`(J_e, 0, H_e)`
along $`u \circ \psi` at {lean}`ζ` is $`a F(u) - b J F(u)` for the Floer operator $`F(u)` at
{lean}`ψ ζ` and $`(a, b) = d\psi_\zeta(1, 0)`. -/
theorem floerOperator_comp_of_chart (ω : SymplecticForm V) {He : ℝ → V → ℝ}
    (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (ψ ζ)) :
    ω.floerOperator (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun z ↦ He z.2) (u ∘ ψ) ζ =
      (fderiv ℝ ψ ζ stdComplexLineReal).1 •
          ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ ζ) -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 • J (ψ ζ) (u (ψ ζ))
          (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
            (ψ ζ)) := by
  obtain ⟨hKsd, hKtd, -, -⟩ := ω.differentiableAt_of_perturbationPullback
    (hHe.comp (contDiff_const.prodMk contDiff_id)) hψJ hψ₀ hKs hKt
  refine Eq.trans ?_ (ω.floerOperator_perturbationPullback hψ hψJ hu (hKsd _) (hKtd _))
  -- The Floer operator at `ζ` sees the structures and the perturbation only at `ζ`.
  simp only [floerOperator_def, hJeq, hKs, hKt, Pi.zero_def]

/-- *The zeroth-order part of the linearized operator of an end, read in a holomorphic chart, off
solutions.* At a point {lean}`ζ` where $`d\psi_\zeta` is complex linear and nonzero,
$`J(\psi(\zeta)) = J_e(\zeta_2)` and the pulled-back perturbation is $`H_e(\zeta_2) dt`, the
zeroth-order part of the linearized operator of the cylindrical datum $`(J_e, 0, H_e)` along
$`u \circ \psi` at {lean}`ζ` is $`a C - b J C - b (dJ(\cdot)) F(u)`, for the zeroth-order part $`C`
and the Floer operator $`F(u)` at {lean}`ψ ζ`, $`J = J(\psi(\zeta), u(\psi(\zeta)))`, the target
derivative $`dJ` of $`J(\psi \zeta, \cdot)` and $`(a, b) = d\psi_\zeta(1, 0)`. -/
theorem floerLinearizationCoeff_comp_of_chart_eq_sub (ω : SymplecticForm V) {He : ℝ → V → ℝ}
    (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {ζ : ℝ × ℝ} (hψ : DifferentiableAt ℝ ψ ζ)
    (hψJ : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2) {u : ℝ × ℝ → V}
    (hu : DifferentiableAt ℝ u (ψ ζ)) :
    ω.floerLinearizationCoeff (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun z ↦ He z.2) (u ∘ ψ) ζ =
      (fderiv ℝ ψ ζ stdComplexLineReal).1 • ω.floerLinearizationCoeff
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u (ψ ζ) -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 •
          ((J (ψ ζ) (u (ψ ζ))).toLinearMap.toContinuousLinearMap.comp
            (ω.floerLinearizationCoeff (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
              Ks Kt u (ψ ζ))) -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 •
          (fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap) (u (ψ ζ))).flip
            (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
              (ψ ζ)) := by
  obtain ⟨hKsd, hKtd, hXs, hXt⟩ := ω.differentiableAt_of_perturbationPullback
    (hHe.comp (contDiff_const.prodMk contDiff_id)) hψJ hψ₀ hKs hKt
  refine Eq.trans ?_ (ω.floerLinearizationCoeff_perturbationPullback_eq_sub hψ hψJ hu
    (.of_forall hKsd) (.of_forall hKtd) (hXs _) (hXt _))
  -- The zeroth-order part at `ζ` sees the structures and the perturbation only at `ζ`.
  exact ω.floerLinearizationCoeff_congr_data _ (by simp only [hJeq]) hKs.symm hKt.symm

/-- *The adjoint of an end, read in a holomorphic chart, off solutions.* Beyond the height
{lean}`R₁` of the chart {lean}`ψ`, where the structures are $`J_e(t)` and the pulled-back
perturbation is $`H_e(t) dt`, the formal adjoint of the cylindrical datum $`(J_e, 0, H_e)` along
$`u \circ \psi` on the pulled-back form $`\eta' = \eta (\psi \cdot) \circ (a + b J)` at {lean}`ζ` is
the Jacobian of {lean}`ψ` times $`D_u^* \eta` at {lean}`ψ ζ`, minus
$`b \eta'(\zeta) \circ (dJ(\cdot)) F(u)`, for $`(a, b) = d\psi_\zeta(1, 0)`, the target derivative
$`dJ` of $`J(\psi \zeta, \cdot)` at {lean}`u (ψ ζ)` and the Floer operator $`F(u)` at {lean}`ψ ζ`.
The correction is small where {lean}`u` is an approximate solution. -/
theorem floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ} (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {ζ : ℝ × ℝ} (hζ : R₁ < ζ.1)
    (hu : DifferentiableAt ℝ u (ψ ζ)) (hη : DifferentiableAt ℝ η (ψ ζ))
    (hJu : DifferentiableAt ℝ (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) (ψ ζ)) :
    ω.floerLinearizationAdjoint (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun z ↦ He z.2) (u ∘ ψ)
        (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ =
      (fderiv ℝ ψ ζ).det • ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η (ψ ζ) -
        (fderiv ℝ ψ ζ stdComplexLineReal).2 •
          (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η ζ).comp
            ((fderiv ℝ (fun y ↦ (J (ψ ζ) y).toLinearMap.toContinuousLinearMap) (u (ψ ζ))).flip
              (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
                (ψ ζ))) := by
  have hU : {ζ' : ℝ × ℝ | R₁ < ζ'.1} ∈ 𝓝 ζ :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds hζ
  obtain ⟨hKsd, hKtd, hXs, hXt⟩ := ω.differentiableAt_of_perturbationPullback
    (hHe.comp (contDiff_const.prodMk contDiff_id)) (hψJ ζ hζ) (hψ₀ ζ hζ) (hKs ζ hζ) (hKt ζ hζ)
  refine Eq.trans ?_ (ω.floerLinearizationAdjoint_perturbationPullback_eq_sub (hψ ζ hζ)
    (Filter.mem_of_superset hU fun ζ' hζ' ↦ hψJ ζ' hζ') hu (.of_forall hKsd) (.of_forall hKtd)
    (hXs _) (hXt _) hη hJu)
  -- The pulled-back data near `ζ` are the cylindrical datum, and the adjoint at `ζ` sees the
  -- perturbation only at `ζ`.
  refine ω.floerLinearizationAdjoint_congr_data _ _ ?_ (hKs ζ hζ).symm (hKt ζ hζ).symm
  filter_upwards [hU] with ζ' hζ'
  simp only [hJeq ζ' hζ']

/-- *The adjoint of an end, read in a holomorphic chart.* Beyond the height {lean}`R₁` of the chart
{lean}`ψ`, where the structures are $`J_e(t)`, the pulled-back perturbation is $`H_e(t) dt` and
{lean}`u` solves the Floer equation, the formal adjoint of the cylindrical datum $`(J_e, 0, H_e)`
along $`u \circ \psi` on the pulled-back form $`\eta (\psi \cdot) \circ (a + b J)` is the Jacobian
of {lean}`ψ` times $`D_u^* \eta` at {lean}`ψ ζ`. -/
theorem floerLinearizationAdjoint_covectorPullback_of_chart (ω : SymplecticForm V)
    {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He)) {Je : ℝ → V → AlmostComplexStructure V}
    {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ} (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V} {η : ℝ × ℝ → V →L[ℝ] ℝ} {ζ : ℝ × ℝ} (hζ : R₁ < ζ.1)
    (hu : DifferentiableAt ℝ u (ψ ζ)) (hη : DifferentiableAt ℝ η (ψ ζ))
    (hJu : DifferentiableAt ℝ (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) (ψ ζ))
    (hF : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (ψ ζ) (u (ψ ζ)))
      (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V)) :
    ω.floerLinearizationAdjoint (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun z ↦ He z.2) (u ∘ ψ)
        (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ =
      (fderiv ℝ ψ ζ).det • ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η (ψ ζ) := by
  rw [ω.floerLinearizationAdjoint_covectorPullback_of_chart_eq_sub hHe hψ hψJ hψ₀ hJeq hKs hKt hζ
    hu hη hJu, (floerOperator_eq_zero_iff ω J Ks Kt u (ψ ζ)).2 hF, map_zero,
    ContinuousLinearMap.comp_zero, smul_zero, sub_zero]

/-- *The adjoint of an end, read in a holomorphic chart, in $`L^2`.* Beyond the height {lean}`R₁` of
the chart {lean}`ψ`, where the structures are $`J_e(t)`, the pulled-back perturbation is
$`H_e(t) dt` and {lean}`u` solves the Floer equation, let $`w \ge 0` be a weight with
$`\det d\psi \le w \circ \psi`. Then the $`L^2` norm over a band $`[a, b] \times [0, 1]` of the
adjoint of the cylindrical datum $`(J_e, 0, H_e)` along $`u \circ \psi` on the pulled-back form
$`\eta (\psi \cdot) \circ (a + b J)` is at most the integral of $`w \|D_u^* \eta\|^2`: of the two
factors of the Jacobian in the square norm, one is bounded by {lean}`w` and the other is absorbed by
the change of variables. -/
private theorem setIntegral_norm_floerLinearizationAdjoint_covectorPullback_sq_le_of_chart
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} (hHe : ContDiff ℝ 2 (uncurry He))
    {Je : ℝ → V → AlmostComplexStructure V} {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ}
    (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V} (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → DifferentiableAt ℝ u (ψ ζ))
    (hJu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 →
      DifferentiableAt ℝ (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) (ψ ζ))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ψ ζ) (u (ψ ζ))) (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    {w : ℝ × ℝ → ℝ} (hw₀ : ∀ z, 0 ≤ w z)
    (hw : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (fderiv ℝ ψ ζ).det ≤ w (ψ ζ)) {η : ℝ × ℝ → V →L[ℝ] ℝ}
    (hη : Differentiable ℝ η) (hint : Integrable fun z ↦ w z * ‖ω.floerLinearizationAdjoint
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2)
    {a b : ℝ} (ha : R₁ < a) :
    ∫ ζ in Icc a b ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun z ↦ He z.2) (u ∘ ψ)
        (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ‖ ^ 2 ≤
      ∫ z, w z * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2 := by
  have hpos {ζ : ℝ × ℝ} (hζ : ζ ∈ Ioo a b ×ˢ Ioo (0 : ℝ) 1) : R₁ < ζ.1 := ha.trans hζ.1.1
  have hdet (ζ : ℝ × ℝ) (hζ : R₁ < ζ.1) : 0 ≤ (fderiv ℝ ψ ζ).det := by
    rw [ContinuousLinearMap.det, (hψJ ζ hζ).det_eq_sq_add_sq]
    positivity
  -- On the band the adjoint on the pulled-back form is `det (dψ)` times `D_u^* η` at `ψ ζ`.
  refine (setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun ζ hζ ↦ ?_).trans_le
    (setIntegral_Icc_prod_Icc_det_mul_norm_comp_sq_le_integral
      (hψinj.mono (prod_mono (fun s hs ↦ ha.trans hs.1) subset_rfl))
      (fun ζ hζ ↦ (hψ ζ (hpos hζ)).differentiableAt two_ne_zero) (fun ζ hζ ↦ hdet ζ (hpos hζ))
      (fun ζ hζ ↦ hw ζ (hpos hζ)) hw₀ hint)
  have hζ' : R₁ < ζ.1 := ha.trans_le hζ.1.1
  rw [floerLinearizationAdjoint_covectorPullback_of_chart ω hHe hψ hψJ hψ₀ hJeq hKs hKt hζ'
    (hu ζ hζ') (hη _) (hJu ζ hζ') (hF ζ hζ'), norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (hdet ζ hζ')]

/-- *The end estimate of the formal adjoint in a holomorphic end chart.* Let {lean}`x` be an orbit
of a jointly $`C^2` Hamiltonian $`H_e` whose suspended vector field is globally Lipschitz, with
$`x(0)` a nondegenerate fixed point of the time-one map, and let $`J_e(t)` be a $`C^2` family of
almost complex structures compatible along {lean}`x`. Let {lean}`ψ` be a chart of a cylindrical end,
of period one in $`t`, injective on $`(R_1, \infty) \times (0, 1)` and $`C^3` with nonzero
complex-linear derivative beyond {lean}`R₁`. Let $`(J, K_s, K_t)` be Floer data whose structures are
$`J_e(t)` and whose pulled-back perturbation $`\psi^* K` is $`H_e(t) dt` beyond {lean}`R₁` in the
chart, with {lean}`J` $`C^1` and compatible along {lean}`u` there, and let {lean}`u` be $`C^2` and
solve the Floer equation there, its loops converging uniformly to {lean}`x` while the slice defect
$`\partial t (u \circ \psi) - X_{H_e}` tends uniformly to zero. Let $`w \ge 0` be a weight
dominating the Jacobian of the chart: $`\det d\psi \le w \circ \psi` beyond {lean}`R₁`. Then there
are $`C` and $`R > R_1` such that every $`C^2` covector field $`\eta` with $`\eta \circ \psi`
vanishing outside a band $`(R, b) \times \mathbb{R}`, and with $`w \|D_u^* \eta\|^2` integrable,
satisfies

$`\int_{(R_1, \infty) \times [0, 1]} (\|\partial s \eta'\|^2 + \|\partial t \eta'\|^2 + \|\eta'\|^2) \le C \int w \|D_u^* \eta\|^2`

for the formal adjoint $`D_u^*` of the linearized Floer operator of the data $`(J, K_s, K_t)`, where
$`\eta' = \eta (\psi \cdot) \circ (a + b J)` is $`\eta` read in the chart as a $`(0, 1)`-form
({name}`TauCeti.Floer.covectorPullback`).

The adjoint of the cylindrical datum on $`\eta'` is the Jacobian of {lean}`ψ` times $`D_u^* \eta`
({name}`TauCeti.SymplecticForm.floerLinearizationAdjoint_perturbationPullback`), and one factor of
the Jacobian is absorbed by the change of variables, so the natural weight is the Jacobian itself,
read on the surface. The form $`\eta'` is $`C^2` because {lean}`ψ` is $`C^3` and {lean}`J` and
{lean}`u` are $`C^2` far out on the end. -/
theorem
exists_forall_setIntegral_covectorPullback_le_mul_integral_floerLinearizationAdjoint_of_chart
    (ω : SymplecticForm V) {He : ℝ → V → ℝ} {L : ℝ≥0}
    (hX : LipschitzWith L (ω.timeDependentHamiltonianSuspension He))
    (hHe : ContDiff ℝ 2 (uncurry He)) {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (He t) (x t)) t)
    (hnd : IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow He hX 0 1) (x 0))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 2 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ t, ω.Compatible (Je t (x t))) {ψ : ℝ × ℝ → ℝ × ℝ} {R₁ : ℝ}
    (hψ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 3 ψ ζ)
    (hψJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (AlmostComplexStructure.product ℝ) (fderiv ℝ ψ ζ : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
    (hψ₀ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → fderiv ℝ ψ ζ ≠ 0) (hψper : ∀ s t, ψ (s, t + 1) = ψ (s, t))
    (hψinj : InjOn ψ (Ioi R₁ ×ˢ Ioo 0 1)) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → J (ψ ζ) = Je ζ.2) {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineReal ζ = 0)
    (hKt : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → perturbationPullback ψ Ks Kt stdComplexLineImag ζ = He ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (ψ ζ, u (ψ ζ)))
    (hu : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ContDiffAt ℝ 2 u (ψ ζ))
    (hc : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → ω.Compatible (J (ψ ζ) (u (ψ ζ))))
    (hF : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (ψ ζ) (u (ψ ζ))) (ω.perturbedFDeriv Ks Kt u (ψ ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (ψ (s, t))) x atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (He t)) (u ∘ ψ) (s, t)) 0 atTop (Icc 0 1))
    {w : ℝ × ℝ → ℝ} (hw₀ : ∀ z, 0 ≤ w z)
    (hw : ∀ ζ : ℝ × ℝ, R₁ < ζ.1 → (fderiv ℝ ψ ζ).det ≤ w (ψ ζ)) :
    ∃ C R : ℝ, R₁ < R ∧ ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → ∀ ⦃b : ℝ⦄,
      (∀ s t, s ∉ Ioo R b → η (ψ (s, t)) = 0) →
      Integrable (fun z ↦ w z * ‖ω.floerLinearizationAdjoint
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) →
      ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity
          (covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η) ζ ≤
        C * ∫ z, w z * ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2 := by
  -- The end estimate of the adjoint on the half-cylinder of the end data, whose structure has
  -- period one and is compatible along `u ∘ ψ`.
  have hJ1 : Je 1 = Je 0 :=
    (periodic_of_forall_comp_eq (fun t ↦ hψper (R₁ + 1) t)
      fun t ↦ hJeq (R₁ + 1, t) (lt_add_one R₁)).eq
  obtain ⟨C₁, -, R₂, hest⟩ :=
    ω.exists_forall_setIntegral_le_mul_setIntegral_floerLinearizationAdjoint hX hHe hx hnd
      (hJe.of_le one_le_two) hJ1 hJex (u := u ∘ ψ)
      ((eventually_gt_atTop R₁).mono fun s hs t ↦
        ((hu (s, t) hs).of_le one_le_two).comp (s, t) ((hψ (s, t) hs).of_le (by norm_num)))
      ((eventually_gt_atTop R₁).mono fun s hs t ↦ by
        have h := hc (s, t) hs
        rw [hJeq (s, t) hs] at h
        exact h)
      hux hδ
  set R := max R₂ (R₁ + 1)
  have hRR₁ : R₁ < R := lt_max_of_lt_right (lt_add_one R₁)
  have hR₂R : R₂ ≤ R := le_max_left _ _
  refine ⟨max C₁ 0, R, hRR₁, fun η hη b hηb hint ↦ ?_⟩
  set b' := max b (R + 1) -- the band `(R, b')` is nonempty
  have hRb : R ≤ b' := by linarith [le_max_right b (R + 1)]
  set η' := covectorPullback ψ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) u η
  have hvan (s t : ℝ) (hs : s ∉ Ioo R b') : η (ψ (s, t)) = 0 :=
    hηb s t fun h ↦ hs ⟨h.1, h.2.trans_le (le_max_left _ _)⟩
  have hvan' (s t : ℝ) (hs : s ∉ Ioo R b') : η' (s, t) = 0 :=
    covectorPullback_eq_zero_of_apply_eq_zero _ _ u (hvan s t hs)
  have hη' : ContDiff ℝ 2 η' := contDiff_covectorPullback_of_chart hJe hψ hJeq hu hη hRR₁ hvan
  calc ∫ ζ in Ioi R₁ ×ˢ Icc (0 : ℝ) 1, sobolevDensity η' ζ
      = ∫ ζ in Icc R b' ×ˢ Icc (0 : ℝ) 1, sobolevDensity η' ζ :=
        setIntegral_sobolevDensity_eq_of_forall_notMem_Ioo hRR₁ hvan'
    -- The end estimate on the half-cylinder `hest` is stated with the density written out.
    _ ≤ max C₁ 0 * ∫ ζ in Icc R b' ×ˢ Icc (0 : ℝ) 1, ‖ω.floerLinearizationAdjoint
          (fun z y ↦ (Je z.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun z ↦ He z.2) (u ∘ ψ) η' ζ‖ ^ 2 := by
        simp only [funext (sobolevDensity_apply η')]
        exact (hest hη' (covectorPullback_add_snd_of_periodic_snd hψper _ u η) hRb hR₂R
          hvan').trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (setIntegral_nonneg
            (measurableSet_Icc.prod measurableSet_Icc) fun _ _ ↦ sq_nonneg _))
    _ ≤ _ :=
        mul_le_mul_of_nonneg_left
          (ω.setIntegral_norm_floerLinearizationAdjoint_covectorPullback_sq_le_of_chart hHe
            (fun ζ hζ ↦ (hψ ζ hζ).of_le (by norm_num)) hψJ hψ₀ hψinj hJeq hKs hKt
            (fun ζ hζ ↦ (hu ζ hζ).differentiableAt two_ne_zero)
            (fun ζ hζ ↦ ((hJ ζ hζ).differentiableAt one_ne_zero).comp (f := fun z ↦ (z, u z)) _
              (differentiableAt_id.prodMk ((hu ζ hζ).differentiableAt two_ne_zero)))
            hF hw₀ hw (hη.differentiable two_ne_zero) hint hRR₁)
          (le_max_right _ _)

end TauCeti.SymplecticForm
