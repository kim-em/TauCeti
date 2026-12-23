/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Prod
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ChartQuantization
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Principal symbols of the product-chart approximations of $`P \otimes 1` and $`1 \otimes Q`

Let $`M` and $`N` be manifolds modelled on $`\mathbb{R}^n` and $`\mathbb{R}^{n'}`, charted together
on $`\mathbb{R}^{n+n'}` by the product charts $`c` given by
{name}`OpenPartialHomeomorph.prodEuclidean` of $`e` and $`e'`
({name}`TauCeti.prodEuclideanChartedSpace`). A chart term $`\operatorname{Op}_e(a)` of an operator
$`P : \Gamma(E_0) \to \Gamma(E_1)` on $`M`, localized on $`N` by a cutoff $`\theta` in a chart
$`e'`, acts on sections of the external tensor products $`E_0 \boxtimes F \to E_1 \boxtimes F` over
$`M \times N`. Its classical approximation $`Q_{\varepsilon}` is the chart quantization in $`c`, in
the frames $`t_0 \boxtimes \tau`, $`t_1 \boxtimes \tau` and with the product cutoffs
$`\varphi \boxtimes \theta`, $`\psi \boxtimes \theta'`, of the lift of $`a \otimes 1` along the
first coordinate $`P_1` of $`\mathbb{R}^{n+n'}`, cut off near the axis $`P_1 \zeta = 0`
({name}`TauCeti.ClassicalSymbol.conicLift`). By
{name}`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`,
$`Q_{\varepsilon}` is $`O(\varepsilon^m)` close to the chart term on pure tensors.

This file computes the principal symbol of $`Q_{\varepsilon}`. At a covector $`\zeta` of
$`M \times N` at $`p = (x, y)`, with components $`\xi` on $`M` and $`\eta` on $`N`
({name}`TauCeti.prodCotangentFst`, {name}`TauCeti.prodCotangentSnd`) and frequencies $`\xi_e` and
$`\eta_e'` in the charts $`e` and $`e'`,

$`\sigma_m(Q_{\varepsilon})(p, \zeta) = \theta(y) \theta'(y) \chi\left(\|\xi_e\|^2 / (\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2))\right) \cdot \sigma_m(\operatorname{Op}_e(a))(x, \xi) \otimes 1`

({forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`),
where $`\theta` and $`\theta'` are read on $`N` and vanish off the chart source of $`e'`. So the
principal symbol of the approximation is the principal symbol of the chart term lifted to
$`M \times N` ({name}`TauCeti.sectionLiftFstCotangentSymbol`), times a real scalar: the conic cutoff
in the chart frequencies, which vanishes where
$`\|\xi_e\|^2 \le \varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2) / 4`, near the covectors with
$`\xi = 0`
({forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero`);
the principal symbol is the uncut lift
$`\theta(y) \theta'(y) \cdot \sigma_m(\operatorname{Op}_e(a))(x, \xi) \otimes 1` on the cone
$`\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2) \le 2 \|\xi_e\|^2` with $`\xi \ne 0`
({forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le`).
The same holds for the chart terms of $`1 \otimes Q`, with the lift from the second factor and the
cutoff in $`\|\eta_{e'}\|^2 / (\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2))`
({forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`).

Summing over the charts $`e_i` of $`P` and cutoffs $`\theta_j` in charts of $`N`: if the principal
symbol of each chart term is a real multiple $`\rho_i(x) s(x, \xi)` of one function $`s`, then the
sum of the approximations has principal symbol $`c(p, \zeta) \cdot s(x, \xi) \otimes 1` with the
real scalar $`c = \sum_i \sum_j \rho_i \theta_j \theta'_j \chi(\ldots)`
({forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
and
{forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`
for $`1 \otimes Q`). For nonnegative $`\rho_i` and $`\theta_j \theta'_j` the scalar is nonnegative,
since $`\chi \ge 0`. Blocks of $`c_1 \sigma_P` and $`c_2 \sigma_Q` with nonnegative scalars are the
form to which the positivity of rescaled external product blocks relative to the uncut block applies
({name}`ContinuousLinearMap.re_inner_externalProductBlock_ofReal_smul_apply_pos_of_left`).

The frequencies of a covector in a product chart are the blocks of its frequency in $`c`
({name}`TauCeti.finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean`), so the conic
cutoff of {name}`TauCeti.HomogeneousSymbol.conicLift` reads
$`\chi\left(\|\xi_e\|^2 / (\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2))\right)`, and the frames
$`t_0 \boxtimes \tau`, $`t_1 \boxtimes \tau` read $`\sigma(a) \otimes 1` between pure tensors as
$`t_1^{-1} \sigma(a) t_0 \otimes \tau^{-1} \tau`.

## Main results

* {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor`,
  {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor`: the
  principal symbol of one product-chart approximation.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le`,
  {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_le`:
  on the cone where the conic cutoff is $`1`, they are the uncut lifts of the principal symbols of
  the chart terms.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero`,
  {forward}`TauCeti.sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_eq_zero`:
  they vanish on the cone around the axis.
* {forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor`,
  {forward}`TauCeti.sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor`:
  the principal symbol of a sum of them, a real multiple of a lifted symbol.

## References

* M. F. Atiyah, I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators $`P \otimes 1` and $`1 \otimes Q` on a product).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, §18.1 (principal
  symbols of operators between bundles as functions on the cotangent bundle).
-/

public section

noncomputable section

open Bundle Set Function
open Bundle.Trivialization (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor)
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

section ProductChart

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, AddCommGroup (F y)]
  [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)] [FiberBundle G F] [VectorBundle ℂ G F]
  {m : ℝ}

omit [T2Space M] [T2Space N] [∀ x, Module ℝ (E₀ x)] [VectorBundle ℝ V₀ E₀] [∀ x, Module ℝ (E₁ x)]
  [VectorBundle ℝ V₁ E₁] in
/-- Over the base sets, the frames $`t_0 \boxtimes \tau` and $`t_1 \boxtimes \tau` read the operator
$`r (A \otimes 1)` of the model fibres as $`r t_1^{-1} A t_0 \otimes 1` on pure tensors. -/
private theorem externalTensor_symm_smul_mapL_id_continuousLinearMapAt_tmul
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ] {p : M × N}
    (hx₀ : p.1 ∈ t₀.baseSet) (hx₁ : p.1 ∈ t₁.baseSet) (hy : p.2 ∈ τ.baseSet) (r : ℝ)
    (A : V₀ →L[ℂ] V₁) (v : E₀ p.1) (w : F p.2) :
    (t₁.externalTensor ℂ τ).symm p ((r • ProjectiveTensor.mapL A (ContinuousLinearMap.id ℂ G))
        ((t₀.externalTensor ℂ τ).continuousLinearMapAt ℂ p
          (v ⊗ₜ[ℂ] w : ExternalTensor ℂ E₀ F p))) =
      (((r : ℂ) • t₁.symm p.1 (A (t₀.continuousLinearMapAt ℂ p.1 v))) ⊗ₜ[ℂ] w :
        ExternalTensor ℂ E₁ F p) := by
  have hp : p ∈ (t₁.externalTensor ℂ τ).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hx₁, hy⟩
  rw [smul_apply, ← (t₁.externalTensor ℂ τ).symmL_apply (R := ℂ) hp, ← Complex.coe_smul,
    map_smul, (t₁.externalTensor ℂ τ).symmL_apply hp,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx₀, hy⟩,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hx₁, hy⟩, ← τ.symmL_apply (R := ℂ) hy,
    τ.symmL_continuousLinearMapAt hy, ExternalTensor.smul_tmul']

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]

/-- *The principal symbol of the product-chart approximation of a chart term of $`P \otimes 1`.* Let
$`Q_{\varepsilon}` be the chart quantization in the product chart {lean}`e.prodEuclidean e'` and the
frames $`t_0 \boxtimes \tau`, $`t_1 \boxtimes \tau`, with cutoffs $`\varphi \boxtimes \theta` and
$`\psi \boxtimes \theta'`, of the lift of $`a \otimes 1` along the first coordinate, cut off near
the axis ({name}`TauCeti.ClassicalSymbol.conicLift`). At a covector {lean}`ζ` of $`M \times N` at
{lean}`p`, with components $`\xi` and $`\eta` and frequencies $`\xi_e` and $`\eta_e'` in the charts
{lean}`e` and {lean}`e'`,

$`\sigma_m(Q_{\varepsilon})(p, \zeta) = \theta(p_2) \theta'(p_2) \chi\left(\|\xi_e\|^2 / (\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2))\right) \cdot \sigma_m(\operatorname{Op}_e(a))(p_1, \xi) \otimes 1`,

where {lean}`θ`, {lean}`θ'` are read on {lean}`N` ({name}`OpenPartialHomeomorph.cutoffPullback`) and
$`\operatorname{Op}_e(a)` is the chart quantization of {lean}`a` on {lean}`M` with cutoffs
{lean}`φ`, {lean}`ψ`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) (θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (hΦ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' φ θ) ⊆
      (t₁.externalTensor ℂ τ).baseSet)
    (hΨ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' ψ θ') ⊆
      (t₀.externalTensor ℂ τ).baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        hΦ hΨ
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e'.cutoffPullback he' θ 1 p.2 * e'.cutoffPullback he' θ' 1 p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F
          (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul]
  by_cases hp : p ∈ (e.prodEuclidean e').source
  swap
  · -- Off the product chart source both sides vanish.
    rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
      _ _ _ _ _ _ _ _ hp]
    simp only [OpenPartialHomeomorph.prodEuclidean_source, mem_prod, not_and_or] at hp
    rcases hp with hx | hy
    · simp [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
        he _ _ _ _ _ _ _ hx]
    · simp [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem he' _ _ hy]
  have hx : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- Read both principal symbols in the charts; the frequency in the product chart has the
  -- frequencies of `ξ` and `η` as its blocks.
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
      hp,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he _ _ _ _ _ _ _
      hx.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hx.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hx.2,
    ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_rTensor,
    EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.fstL_apply,
    EuclideanSpace.fst_finAddLinearIsometryEquivProd,
    finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  by_cases h0 : φ (e p.1) * ψ (e p.1) * (θ (e' p.2) * θ' (e' p.2)) = 0
  · rw [show φ (e p.1) * θ (e' p.2) * (ψ (e p.1) * θ' (e' p.2)) = 0 by linear_combination h0]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  -- Where the cutoffs do not vanish, `p` lies over the base sets of the frames.
  have hx₁ : p.1 ∈ t₁.baseSet :=
    hφ ⟨e p.1, subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)), e.left_inv hx.1⟩
  have hy : p.2 ∈ τ.baseSet := by
    have := OpenPartialHomeomorph.mem_of_prodEuclideanCutoff_ne_zero hΦ hp
      (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h0))
        (left_ne_zero_of_mul (right_ne_zero_of_mul h0)))
    rw [Trivialization.baseSet_externalTensor] at this
    exact this.2
  rw [externalTensor_symm_smul_mapL_id_continuousLinearMapAt_tmul t₀ t₁ τ
      (hψ ⟨e p.1, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)),
        e.left_inv hx.1⟩) hx₁ hy,
    ← ExternalTensor.smul_tmul', ← ExternalTensor.smul_tmul', smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- *Away from the axis, the approximation of a chart term of $`P \otimes 1` has the uncut principal
symbol.* At a point $`p = (x, y)` of the source of the product chart, on the cone
$`\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2) \le 2 \|\xi_e\|^2` of covectors {lean}`ζ` whose
component $`\xi` on {lean}`M` is nonzero, the principal symbol of $`Q_{\varepsilon}` is
$`\theta(e' y) \theta'(e' y) \sigma_m(\operatorname{Op}_e(a))(x, \xi) \otimes 1`. For
$`\varepsilon^2 \le 1` this cone contains the covectors with $`\|\eta_e'\| \le \|\xi_e\|`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_of_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hξ : prodCotangentFst p ζ ≠ 0)
    (hle : ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) ≤
      2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e' p.2) * θ' (e' p.2) : ℝ) : ℂ) • sectionLiftFstCotangentSymbol F
        (sectionClassicalPrincipalSymbol m (e.sectionChartQuantization he t₀ t₁ φ ψ hφ hψ a)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hξ' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he) hp'.1 hξ)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') a χ f hε hR p ζ,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hp'.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he' _ hp'.2,
    χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- *Near the axis, the approximation of a chart term of $`P \otimes 1` has principal symbol $`0`.*
On the cone $`4 \|\xi_e\|^2 \le \varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2)` around the covectors
with $`\xi = 0`, the principal symbol of $`Q_{\varepsilon}` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor_eq_zero
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : Trivialization V₀ (π V₀ E₀)) [MemTrivializationAtlas t₀]
    (t₁ : Trivialization V₁ (π V₁ E₁)) [MemTrivializationAtlas t₁]
    (τ : Trivialization G (π G F)) [MemTrivializationAtlas τ]
    {φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφ : e.symm '' tsupport φ ⊆ t₁.baseSet)
    (hψ : e.symm '' tsupport ψ ⊆ t₀.baseSet) {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)}
    (hθ : e'.symm '' tsupport θ ⊆ τ.baseSet) (hθ' : e'.symm '' tsupport θ' ⊆ τ.baseSet)
    (a : ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : 4 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 ≤
      ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t₀.externalTensor ℂ τ)
        (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ) (e.prodEuclideanCutoff e' ψ θ')
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ')
        ((a.rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor
    he he' t₀ t₁ τ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hφ hθ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hψ hθ') a χ f hε hR p ζ,
    χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

/-- *The principal symbol of the sum of the product-chart approximations of $`P \otimes 1`.* Let
$`\sum_i \operatorname{Op}_{e_i}(a_i)` be a finite sum of chart quantizations on {lean}`M` whose
principal symbols are real multiples $`\rho_i(x) s(x, \xi)` of one function {lean}`s` on the
cotangent bundle of {lean}`M`, and let $`\theta_j`, $`\theta'_j` be cutoffs in charts $`e'_j` of
{lean}`N`. Then the sum over $`i` and $`j` of the product-chart approximations $`Q_{\varepsilon,ij}`
of the chart terms $`\operatorname{Op}_{e_i}(a_i) \otimes \theta_j` has principal symbol

$`\sigma_m\left(\sum_i \sum_j Q_{\varepsilon,ij}\right)(p, \zeta) = c(p, \zeta) \cdot s(p_1, \xi) \otimes 1`,
$`c = \sum_i \sum_j \rho_i(p_1) \theta_j(p_2) \theta'_j(p_2) \chi\left(\|\xi_{e_i}\|^2 / (\varepsilon^2 (\|\xi_{e_i}\|^2 + \|\eta_{e'_j}\|^2))\right)`,

a real multiple of the lift of {lean}`s` ({name}`TauCeti.sectionLiftFstCotangentSymbol`). For
$`\rho_i \ge 0` and $`\theta_j \theta'_j \ge 0` the scalar $`c` is nonnegative. -/
theorem sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_rTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t₀ : ι → Trivialization V₀ (π V₀ E₀)) [∀ i, MemTrivializationAtlas (t₀ i)]
    (t₁ : ι → Trivialization V₁ (π V₁ E₁)) [∀ i, MemTrivializationAtlas (t₁ i)]
    (τ : κ → Trivialization G (π G F)) [∀ j, MemTrivializationAtlas (τ j)]
    {φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ i, (e i).symm '' tsupport (φ i) ⊆ (t₁ i).baseSet)
    (hψ : ∀ i, (e i).symm '' tsupport (ψ i) ⊆ (t₀ i).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ j, (e' j).symm '' tsupport (θ j) ⊆ (τ j).baseSet)
    (hθ' : ∀ j, (e' j).symm '' tsupport (θ' j) ⊆ (τ j).baseSet)
    (a : ι → ClassicalSymbol n V₀ V₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {s : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {ρ : ι → M → ℝ}
    (hs : ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i) (t₀ i)
      (t₁ i) (φ i) (ψ i) (hφ i) (hψ i) (a i)) x ξ = (ρ i x : ℂ) • s x ξ)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
      ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
        ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
        ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hφ i) (hθ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hψ i) (hθ' j))
        (((a i).rTensor G).conicLift ((WithLp.fstL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((∑ i, ∑ j, ρ i p.1 * ((e' j).cutoffPullback (he' j) (θ j) 1 p.2 *
          (e' j).cutoffPullback (he' j) (θ' j) 1 p.2 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) : ℝ) : ℂ) •
        sectionLiftFstCotangentSymbol F s p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  rw [sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_rTensor (he i) (he' j)
    (t₀ i) (t₁ i) (τ j) (hφ i) (hψ i) (θ j) (θ' j)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hφ i) (hθ j))
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hψ i) (hθ' j))]
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sectionLiftFstCotangentSymbol_tmul,
    sectionLiftFstCotangentSymbol_tmul, hs, LinearMap.smul_apply, ← ExternalTensor.smul_tmul',
    smul_smul]
  congr 1
  push_cast
  ring

end ProductChart

section Snd

attribute [local instance] prodEuclideanChartedSpace

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℝ (F₁ y)] [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)]
  [FiberBundle G₁ F₁] [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}

omit [T2Space M] [T2Space N] [∀ y, Module ℝ (F₀ y)] [VectorBundle ℝ G₀ F₀] [∀ y, Module ℝ (F₁ y)]
  [VectorBundle ℝ G₁ F₁] in
/-- Over the base sets, the frames $`t \boxtimes \tau_0` and $`t \boxtimes \tau_1` read the operator
$`r (1 \otimes B)` of the model fibres as $`1 \otimes r \tau_1^{-1} B \tau_0` on pure tensors. -/
private theorem externalTensor_symm_smul_mapL_id_left_continuousLinearMapAt_tmul
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁] {p : M × N}
    (hx : p.1 ∈ t.baseSet) (hy₀ : p.2 ∈ τ₀.baseSet) (hy₁ : p.2 ∈ τ₁.baseSet) (r : ℝ)
    (B : G₀ →L[ℂ] G₁) (v : E p.1) (w : F₀ p.2) :
    (t.externalTensor ℂ τ₁).symm p ((r • ProjectiveTensor.mapL (ContinuousLinearMap.id ℂ V) B)
        ((t.externalTensor ℂ τ₀).continuousLinearMapAt ℂ p
          (v ⊗ₜ[ℂ] w : ExternalTensor ℂ E F₀ p))) =
      (v ⊗ₜ[ℂ] ((r : ℂ) • τ₁.symm p.2 (B (τ₀.continuousLinearMapAt ℂ p.2 w))) :
        ExternalTensor ℂ E F₁ p) := by
  have hp : p ∈ (t.externalTensor ℂ τ₁).baseSet := by
    rw [Trivialization.baseSet_externalTensor]
    exact ⟨hx, hy₁⟩
  rw [smul_apply, ← (t.externalTensor ℂ τ₁).symmL_apply (R := ℂ) hp, ← Complex.coe_smul,
    map_smul, (t.externalTensor ℂ τ₁).symmL_apply hp,
    Trivialization.continuousLinearMapAt_externalTensor_tmul ⟨hx, hy₀⟩,
    ProjectiveTensor.mapL_tmul, ContinuousLinearMap.id_apply,
    Trivialization.externalTensor_symm_apply_tmul ⟨hx, hy₁⟩, ← t.symmL_apply (R := ℂ) hx,
    t.symmL_continuousLinearMapAt hx, ExternalTensor.tmul_smul]

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]

/-- *The principal symbol of the product-chart approximation of a chart term of $`1 \otimes Q`.* Let
$`Q_{\varepsilon}` be the chart quantization in the product chart {lean}`e.prodEuclidean e'` and the
frames $`t \boxtimes \tau_0`, $`t \boxtimes \tau_1`, with cutoffs $`\theta \boxtimes \varphi` and
$`\theta' \boxtimes \psi`, of the lift of $`1 \otimes b` along the second coordinate, cut off near
the axis ({name}`TauCeti.ClassicalSymbol.conicLift`). At a covector {lean}`ζ` of $`M \times N` at
{lean}`p`, with components $`\xi` and $`\eta` and frequencies $`\xi_e` and $`\eta_e'` in the charts
{lean}`e` and {lean}`e'`,

$`\sigma_m(Q_{\varepsilon})(p, \zeta) = \theta(p_1) \theta'(p_1) \chi\left(\|\eta_{e'}\|^2 / (\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2))\right) \cdot 1 \otimes \sigma_m(\operatorname{Op}_{e'}(b))(p_2, \eta)`,

where {lean}`θ`, {lean}`θ'` are read on {lean}`M` ({name}`OpenPartialHomeomorph.cutoffPullback`) and
$`\operatorname{Op}_e'(b)` is the chart quantization of {lean}`b` on {lean}`N` with cutoffs
{lean}`φ`, {lean}`ψ`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) (θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    (hΦ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' θ φ) ⊆
      (t.externalTensor ℂ τ₁).baseSet)
    (hΨ : (e.prodEuclidean e').symm '' tsupport (e.prodEuclideanCutoff e' θ' ψ) ⊆
      (t.externalTensor ℂ τ₀).baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        hΦ hΨ
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((e.cutoffPullback he θ 1 p.1 * e.cutoffPullback he θ' 1 p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E
          (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b))
          p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul]
  by_cases hp : p ∈ (e.prodEuclidean e').source
  swap
  · -- Off the product chart source both sides vanish.
    rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
      _ _ _ _ _ _ _ _ hp]
    simp only [OpenPartialHomeomorph.prodEuclidean_source, mem_prod, not_and_or] at hp
    rcases hp with hx | hy
    · simp [OpenPartialHomeomorph.cutoffPullback_apply_of_notMem he _ _ hx]
    · simp [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization_of_notMem
        he' _ _ _ _ _ _ _ hy]
  have hx : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  -- Read both principal symbols in the charts; the frequency in the product chart has the
  -- frequencies of `ξ` and `η` as its blocks.
  rw [OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization _ _ _ _ _ _ _ _
      hp,
    OpenPartialHomeomorph.sectionClassicalPrincipalSymbol_sectionChartQuantization he' _ _ _ _ _ _ _
      hx.2,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hx.1,
    ClassicalSymbol.principal_conicLift, HomogeneousSymbol.coefficient_conicLift,
    ClassicalSymbol.coefficient_principal_lTensor,
    EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, WithLp.sndL_apply,
    EuclideanSpace.snd_finAddLinearIsometryEquivProd,
    finAddEquivProd_toDual_symm_comp_inverse_mvfderiv_prodEuclidean
      (IsManifold.maximalAtlas_subset_of_le (by simp) he)
      (IsManifold.maximalAtlas_subset_of_le (by simp) he') hp ζ,
    OpenPartialHomeomorph.prodEuclideanCutoff_apply, OpenPartialHomeomorph.prodEuclidean_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  by_cases h0 : φ (e' p.2) * ψ (e' p.2) * (θ (e p.1) * θ' (e p.1)) = 0
  · rw [show θ (e p.1) * φ (e' p.2) * (θ' (e p.1) * ψ (e' p.2)) = 0 by linear_combination h0]
    rcases mul_eq_zero.1 h0 with h | h <;> simp [h]
  -- Where the cutoffs do not vanish, `p` lies over the base sets of the frames.
  have hx₀ : p.1 ∈ t.baseSet := by
    have := OpenPartialHomeomorph.mem_of_prodEuclideanCutoff_ne_zero hΦ hp
      (mul_ne_zero (left_ne_zero_of_mul (right_ne_zero_of_mul h0))
        (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    rw [Trivialization.baseSet_externalTensor] at this
    exact this.1
  have hy₁ : p.2 ∈ τ₁.baseSet :=
    hφ ⟨e' p.2, subset_tsupport _ (left_ne_zero_of_mul (left_ne_zero_of_mul h0)),
      e'.left_inv hx.2⟩
  rw [externalTensor_symm_smul_mapL_id_left_continuousLinearMapAt_tmul t τ₀ τ₁ hx₀
      (hψ ⟨e' p.2, subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0)),
        e'.left_inv hx.2⟩) hy₁,
    ExternalTensor.tmul_smul, ExternalTensor.tmul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  ring

/-- *Away from the axis, the approximation of a chart term of $`1 \otimes Q` has the uncut principal
symbol.* At a point $`p = (x, y)` of the source of the product chart, on the cone
$`\varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2) \le 2 \|\eta_{e'}\|^2` of covectors {lean}`ζ` whose
component $`\eta` on {lean}`N` is nonzero, the principal symbol of $`Q_{\varepsilon}` is
$`\theta(e x) \theta'(e x) 1 \otimes \sigma_m(\operatorname{Op}_e'(b))(y, \eta)`. For
$`\varepsilon^2 \le 1` this cone contains the covectors with $`\|\xi_e\| \le \|\eta_e'\|`. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_of_le
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} (hp : p ∈ (e.prodEuclidean e').source)
    {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ} (hη : prodCotangentSnd p ζ ≠ 0)
    (hle : ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) ≤
      2 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((θ (e p.1) * θ' (e p.1) : ℝ) : ℂ) • sectionLiftSndCotangentSymbol E
        (sectionClassicalPrincipalSymbol m (e'.sectionChartQuantization he' τ₀ τ₁ φ ψ hφ hψ b)) p
          ζ := by
  have hp' : p.1 ∈ e.source ∧ p.2 ∈ e'.source := by simpa using hp
  have hη' := norm_pos_iff.2 (toDual_symm_comp_inverse_mvfderiv_ne_zero
    (IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by simp) he') hp'.2 hη)
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) b χ f hε hR p ζ,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hp'.1,
    OpenPartialHomeomorph.cutoffPullback_one_apply_of_mem he _ hp'.1,
    χ.apply_eq_one_of_one_div_two_le, mul_one]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- *Near the axis, the approximation of a chart term of $`1 \otimes Q` has principal symbol $`0`.*
On the cone $`4 \|\eta_{e'}\|^2 \le \varepsilon^2 (\|\xi_e\|^2 + \|\eta_{e'}\|^2)` around the
covectors with $`\eta = 0`, the principal symbol of $`Q_{\varepsilon}` vanishes. -/
theorem sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor_eq_zero
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (τ₀ : Trivialization G₀ (π G₀ F₀)) [MemTrivializationAtlas τ₀]
    (τ₁ : Trivialization G₁ (π G₁ F₁)) [MemTrivializationAtlas τ₁]
    {φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hφ : e'.symm '' tsupport φ ⊆ τ₁.baseSet)
    (hψ : e'.symm '' tsupport ψ ⊆ τ₀.baseSet) {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)}
    (hθ : e.symm '' tsupport θ ⊆ t.baseSet) (hθ' : e.symm '' tsupport θ' ⊆ t.baseSet)
    (b : ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {p : M × N} {ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ}
    (hle : 4 * ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2 ≤
      ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
          ((prodCotangentFst p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n) e p.1).inverse)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
          ((prodCotangentSnd p ζ).comp (mvfderiv 𝓘(ℝ, CoordinateSpace n') e' p.2).inverse)‖ ^ 2)) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m ((e.prodEuclidean e').sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he') (t.externalTensor ℂ τ₀)
        (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ) (e.prodEuclideanCutoff e' θ' ψ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ)
        ((b.lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ = 0 := by
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor
    he he' t τ₀ τ₁ hφ hψ θ θ'
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ hφ)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor hθ' hψ) b χ f hε hR p ζ,
    χ.apply_eq_zero_of_le_one_div_four
      (div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)), mul_zero,
    Complex.ofReal_zero, zero_smul]

/-- *The principal symbol of the sum of the product-chart approximations of $`1 \otimes Q`.* Let
$`\sum_j \operatorname{Op}_{e'_j}(b_j)` be a finite sum of chart quantizations on {lean}`N` whose
principal symbols are real multiples $`\rho_j(y) s(y, \eta)` of one function {lean}`s` on the
cotangent bundle of {lean}`N`, and let $`\theta_i`, $`\theta'_i` be cutoffs in charts $`e_i` of
{lean}`M`. Then the sum over $`i` and $`j` of the product-chart approximations $`Q_{\varepsilon,ij}`
of the chart terms $`\theta_i \otimes \operatorname{Op}_{e'_j}(b_j)` has principal symbol

$`\sigma_m\left(\sum_i \sum_j Q_{\varepsilon,ij}\right)(p, \zeta) = c(p, \zeta) \cdot 1 \otimes s(p_2, \eta)`,
$`c = \sum_i \sum_j \theta_i(p_1) \theta'_i(p_1) \rho_j(p_2) \chi\left(\|\eta_{e'_j}\|^2 / (\varepsilon^2 (\|\xi_{e_i}\|^2 + \|\eta_{e'_j}\|^2))\right)`,

a real multiple of the lift of {lean}`s` ({name}`TauCeti.sectionLiftSndCotangentSymbol`). For
$`\rho_j \ge 0` and $`\theta_i \theta'_i \ge 0` the scalar $`c` is nonnegative. -/
theorem sectionClassicalPrincipalSymbol_sum_sum_sectionChartQuantization_conicLift_lTensor
    {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    {e' : κ → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (τ₀ : κ → Trivialization G₀ (π G₀ F₀)) [∀ j, MemTrivializationAtlas (τ₀ j)]
    (τ₁ : κ → Trivialization G₁ (π G₁ F₁)) [∀ j, MemTrivializationAtlas (τ₁ j)]
    {φ ψ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hφ : ∀ j, (e' j).symm '' tsupport (φ j) ⊆ (τ₁ j).baseSet)
    (hψ : ∀ j, (e' j).symm '' tsupport (ψ j) ⊆ (τ₀ j).baseSet)
    {θ θ' : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hθ : ∀ i, (e i).symm '' tsupport (θ i) ⊆ (t i).baseSet)
    (hθ' : ∀ i, (e i).symm '' tsupport (θ' i) ⊆ (t i).baseSet)
    (b : κ → ClassicalSymbol n' G₀ G₁ m) (χ : ConicCutoff)
    (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ} (hε : ε ≠ 0) (hR : 1 ≤ R)
    {s : (y : N) → (TangentSpace 𝓘(ℝ, CoordinateSpace n') y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    {ρ : κ → N → ℝ}
    (hs : ∀ j y η, sectionClassicalPrincipalSymbol m ((e' j).sectionChartQuantization (he' j)
      (τ₀ j) (τ₁ j) (φ j) (ψ j) (hφ j) (hψ j) (b j)) y η = (ρ j y : ℂ) • s y η)
    (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ) :
    haveI := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
    sectionClassicalPrincipalSymbol m (∑ i, ∑ j,
      ((e i).prodEuclidean (e' j)).sectionChartQuantization
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
        ((t i).externalTensor ℂ (τ₀ j)) ((t i).externalTensor ℂ (τ₁ j))
        ((e i).prodEuclideanCutoff (e' j) (θ i) (φ j))
        ((e i).prodEuclideanCutoff (e' j) (θ' i) (ψ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ i) (hφ j))
        (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ' i) (hψ j))
        (((b j).lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
          (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
            ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε hR)) p ζ =
      ((∑ i, ∑ j, ρ j p.2 * ((e i).cutoffPullback (he i) (θ i) 1 p.1 *
          (e i).cutoffPullback (he i) (θ' i) 1 p.1 *
          χ (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
              ((prodCotangentSnd p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2 /
            (ε ^ 2 * (‖(InnerProductSpace.toDual ℝ (CoordinateSpace n)).symm
              ((prodCotangentFst p ζ).comp
                (mvfderiv 𝓘(ℝ, CoordinateSpace n) (e i) p.1).inverse)‖ ^ 2 +
              ‖(InnerProductSpace.toDual ℝ (CoordinateSpace n')).symm
                ((prodCotangentSnd p ζ).comp
                  (mvfderiv 𝓘(ℝ, CoordinateSpace n') (e' j) p.2).inverse)‖ ^ 2)))) : ℝ) : ℂ) •
        sectionLiftSndCotangentSymbol E s p ζ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  rw [sectionClassicalPrincipalSymbol_sum _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sum _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sectionClassicalPrincipalSymbol_sectionChartQuantization_conicLift_lTensor (he i) (he' j)
    (t i) (τ₀ j) (τ₁ j) (hφ j) (hψ j) (θ i) (θ' i)
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ i) (hφ j))
    (symm_image_tsupport_prodEuclideanCutoff_subset_baseSet_externalTensor (hθ' i) (hψ j))]
  refine ExternalTensor.linearMap_ext fun v w ↦ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sectionLiftSndCotangentSymbol_tmul,
    sectionLiftSndCotangentSymbol_tmul, hs, LinearMap.smul_apply, ExternalTensor.tmul_smul,
    smul_smul]
  congr 1
  push_cast
  ring

end Snd

end TauCeti
