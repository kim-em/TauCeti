/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.DifferentialOperator.LaplaceType.Section
public import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Energy
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.Commutator
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.ChartGram
import scripts.DocRoles

set_option doc.verso true

/-!
# The rough Laplacian as a differential operator on smooth sections

Let $`\nabla` be a smooth connection on a smooth vector bundle $`V` over a manifold $`M` with a
smooth Riemannian metric, and $`\nabla^T` a smooth connection on the tangent bundle. The rough
Laplacian $`\nabla^*\nabla \sigma = -\operatorname{tr}_g \nabla^2\sigma`
({name}`CovariantDerivative.roughLaplacian`) of a smooth section $`\sigma` is again a smooth section
({forward}`CovariantDerivative.contMDiff_roughLaplacian`): near a point $`x` it is the finite sum
$`-\sum_i \nabla^2\sigma(F_i, D_i)` over the chart frame $`F_i` and its metric-dual frame $`D_i`,
which depend smoothly on the point. So $`\nabla^*\nabla` is a real-linear endomorphism of the smooth
sections ({forward}`CovariantDerivative.smoothRoughLaplacian`), the operator on the carrier
$`\Gamma(V) \to_{\mathbb{R}} \Gamma(V)` of differential operators between sections,
principal symbols and formal adjoints.

On this carrier it is a differential operator of order at most two in Grothendieck's sense
({name}`TauCeti.differentialOperators`): its double commutators with multiplication by smooth
functions $`f` and $`g` are multiplication by
$`-2 \langle \operatorname{grad} f, \operatorname{grad} g\rangle`
({name}`CovariantDerivative.roughLaplacian_smul_smul_sub`), an operator of order zero. Hence its
geometric principal symbol ({name}`TauCeti.sectionPrincipalSymbol`) is

$`\sigma_{\mathrm{geom}}(\nabla^*\nabla)(\xi) = -\|\xi\|^2 \operatorname{Id}`,

equivalently $`\sigma_F(\nabla^*\nabla)(\xi) = \|\xi\|^2 \operatorname{Id}` in the Fourier
convention, where $`\partial_j` has symbol $`i \xi_j`. This is the symbol of an operator of Laplace
type with constant $`1` ({forward}`CovariantDerivative.isSectionLaplaceType_smoothRoughLaplacian`).
For a metric connection $`\nabla`, the Levi-Civita connection $`\nabla^T` and a manifold without
boundary, the energy identity makes $`\nabla^*\nabla` its own formal adjoint for the Riemannian
volume ({forward}`CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothRoughLaplacian`).

## Main definitions and results

* {forward}`CovariantDerivative.contMDiff_roughLaplacian`: the rough Laplacian of every section is
  smooth.
* {forward}`CovariantDerivative.smoothRoughLaplacian`: the rough Laplacian as a real-linear
  endomorphism of the smooth sections.
* {forward}`CovariantDerivative.smulCommutator_smoothRoughLaplacian_apply`: with the Levi-Civita
  connection on the tangent bundle, the commutators
  $`[\nabla^*\nabla, f] \sigma = -2 \nabla_{\operatorname{grad} f} \sigma - (\Delta f) \sigma`.
* {forward}`CovariantDerivative.smulCommutator_smulCommutator_smoothRoughLaplacian_apply`: the
  double commutators
  $`[[\nabla^*\nabla, f], g] \sigma = -2 \langle \operatorname{grad} f, \operatorname{grad} g\rangle \sigma`.
* {forward}`CovariantDerivative.smoothRoughLaplacian_mem_differentialOperators_two`:
  $`\nabla^*\nabla` has order at most two.
* {forward}`CovariantDerivative.sectionPrincipalSymbol_smoothRoughLaplacian`: its geometric
  principal symbol is $`\xi \mapsto -\|\xi\|^2 \operatorname{Id}`.
* {forward}`CovariantDerivative.isSectionLaplaceType_smoothRoughLaplacian`: $`\nabla^*\nabla` is of
  Laplace type with constant $`1`.
* {forward}`CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothRoughLaplacian`: for a
  metric connection, $`\nabla^*\nabla` is formally self-adjoint for the Riemannian volume.

## References

* P. B. Gilkey, _The spectral geometry of operators of Dirac and Laplace type_, in Handbook of
  Global Analysis, Elsevier, 2008, §2 (the rough Laplacian is of Laplace type).
* N. Berline, E. Getzler, M. Vergne, _Heat Kernels and Dirac Operators_, Springer, 1992, §2.1
  (generalized Laplacians and connection Laplacians).
-/

public section

open Bundle FiberBundle MeasureTheory Riemannian.Tensor TauCeti
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

section Operator

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
  [ContMDiffCovariantDerivative covT ∞]

/-- *The rough Laplacian is smooth.* For a smooth connection $`\nabla` on {lean}`V`, a smooth
connection $`\nabla^T` on the tangent bundle and a smooth metric, the rough Laplacian
$`\nabla\cdot\nabla \sigma` of every section {lean}`σ` is a smooth section; it is zero when
{lean}`σ` is not smooth. -/
theorem contMDiff_roughLaplacian (σ : Π y : M, V y) :
    CMDiff ∞ (T% (cov.roughLaplacian covT σ)) := by
  by_cases hσ : CMDiff ∞ (T% σ)
  swap
  · have h0 : cov.roughLaplacian covT σ = 0 :=
      funext (roughLaplacian_of_not_contMDiff cov covT hσ)
    rw [h0]
    exact contMDiff_zeroSection ℝ V
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  intro x
  set Fr := chartLocalFrame (I := I) x
  set D := chartDualFrame (I := I) x
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E _ x
  have hF (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (Fr i)) x :=
    contMDiffAt_chartLocalFrame (n := ∞) x i
  have hD (i : Fin (Module.finrank ℝ E)) : CMDiffAt ∞ (T% (D i)) x :=
    contMDiffAt_chartDualFrame (n := ∞) x hx i
  have h2 := contMDiff_hom_covariantDerivative cov (covT := covT) hσ x
  -- Near `x`, `∇*∇ σ = -∑ᵢ ∇²σ(Fᵢ, Dᵢ)` with smooth frames `Fᵢ` and `Dᵢ`.
  have hsum : CMDiffAt ∞
      (T% (-fun y ↦ ∑ i, covT.hom cov (cov σ) y (Fr i y) (D i y))) x :=
    (ContMDiffAt.sum_section fun i _ ↦
      (h2.clm_bundle_apply (hF i)).clm_bundle_apply (hD i)).neg_section
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx] with y hy
  rw [roughLaplacian_eq_neg_sum_chartDualFrame cov covT x (by simpa using hy)]
  simp [secondCovariantDerivative_eq_hom_apply cov covT hσ, Fr, D]

/-- The rough Laplacian $`\nabla^*\nabla \sigma = -\operatorname{tr}_g \nabla^2\sigma`
({name}`CovariantDerivative.roughLaplacian`) of a smooth connection $`\nabla` on {lean}`V`, built
with a smooth connection $`\nabla^T` on the tangent bundle, as a real-linear endomorphism of the
smooth sections of {lean}`V`. -/
def smoothRoughLaplacian : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun σ := ⟨cov.roughLaplacian covT σ, cov.contMDiff_roughLaplacian covT σ⟩
  map_add' σ τ := ContMDiffSection.ext fun x ↦ by
    simpa using cov.roughLaplacian_add covT σ.contMDiff τ.contMDiff x
  map_smul' c σ := ContMDiffSection.ext fun x ↦ by simp

@[simp]
theorem smoothRoughLaplacian_apply (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    cov.smoothRoughLaplacian covT σ x = cov.roughLaplacian covT σ x :=
  (rfl)

/-- *The commutator of the rough Laplacian with multiplication.* With the Levi-Civita connection on
the tangent bundle,
$`[\nabla^*\nabla, f] \sigma = \nabla^*\nabla(f \sigma) - f \nabla^*\nabla \sigma = -2 \nabla_{\operatorname{grad} f} \sigma - (\Delta f) \sigma`,
where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is the Laplace–Beltrami operator. The
leading part $`-2 \nabla_{\operatorname{grad} f}` of this first-order operator is where the
connection $`\nabla` enters. -/
theorem smulCommutator_smoothRoughLaplacian_apply (f : C^∞⟮I, M; ℝ⟯) (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    smulCommutator ℝ f (cov.smoothRoughLaplacian (leviCivitaConnection I M)) σ x =
      -(2 : ℝ) • cov σ x (TauCeti.Manifold.mgradient I f x) -
        TauCeti.Manifold.laplaceBeltrami I f x • σ x := by
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    smoothRoughLaplacian_apply, ContMDiffSection.coe_smul_contMDiffMap, Pi.smul_apply',
    roughLaplacian_smul cov f.contMDiff σ.contMDiff x]
  module

/-- The double commutator of the rough Laplacian with multiplication by smooth functions is
multiplication by $`-2` times the inner product of their gradients:
$`[[\nabla^*\nabla, f], g] \sigma = -2 \langle \operatorname{grad} f, \operatorname{grad} g\rangle \sigma`.
-/
theorem smulCommutator_smulCommutator_smoothRoughLaplacian_apply (f g : C^∞⟮I, M; ℝ⟯)
    (σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    smulCommutator ℝ g (smulCommutator ℝ f (cov.smoothRoughLaplacian covT)) σ x =
      -(2 * ⟪TauCeti.Manifold.mgradient I f x, TauCeti.Manifold.mgradient I g x⟫) • σ x := by
  rw [← roughLaplacian_smul_smul_sub cov covT f.contMDiff g.contMDiff σ.contMDiff x]
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub,
    ContMDiffSection.coe_smul_contMDiffMap, Pi.sub_apply, Pi.smul_apply',
    smoothRoughLaplacian_apply]
  module

/-- The rough Laplacian is a differential operator of order at most two on the smooth sections. -/
theorem smoothRoughLaplacian_mem_differentialOperators_two :
    cov.smoothRoughLaplacian covT ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ 2 :=
  mem_differentialOperators_two_of_smulCommutator_smulCommutator
    (cov.smulCommutator_smulCommutator_smoothRoughLaplacian_apply covT)

/-- *The principal symbol of the rough Laplacian.* The geometric principal symbol of
$`\nabla^*\nabla` is $`\xi \mapsto -\|\xi\|^2 \operatorname{Id}`, the norm being the one the metric
induces on $`T_x\cdot M`; in the Fourier convention it is $`\|\xi\|^2 \operatorname{Id}`, the symbol
of an operator of Laplace type with constant $`1`. -/
@[simp]
theorem sectionPrincipalSymbol_smoothRoughLaplacian [FiniteDimensional ℝ F] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) :
    sectionPrincipalSymbol I hx
      ⟨cov.smoothRoughLaplacian covT, cov.smoothRoughLaplacian_mem_differentialOperators_two covT⟩
        ξ = -(‖ξ‖ ^ 2) • LinearMap.id :=
  sectionPrincipalSymbol_of_smulCommutator_smulCommutator
    (cov.smulCommutator_smulCommutator_smoothRoughLaplacian_apply covT) hx ξ

/-- *The rough Laplacian is of Laplace type* with constant $`1`: its geometric principal symbol is
$`-\|\xi\|^2 \operatorname{Id}`. In particular it is elliptic
({name (scope := "TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic")}`TauCeti.IsSectionLaplaceType.isSectionElliptic`).
-/
theorem isSectionLaplaceType_smoothRoughLaplacian [FiniteDimensional ℝ F] :
    TauCeti.IsSectionLaplaceType
      ⟨cov.smoothRoughLaplacian covT, cov.smoothRoughLaplacian_mem_differentialOperators_two covT⟩
        1 :=
  isSectionLaplaceType_of_smulCommutator_smulCommutator
    (cov.smulCommutator_smulCommutator_smoothRoughLaplacian_apply covT)

end Operator

/-! ### Formal self-adjointness -/

section FormalAdjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacian :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *The rough Laplacian is formally self-adjoint.* For a metric connection $`\nabla` on a
Riemannian vector bundle over a Riemannian manifold without boundary, with the Levi-Civita
connection on the tangent bundle, $`\nabla^*\nabla` is its own formal adjoint for the Riemannian
volume:
$`\int \langle \nabla^*\nabla \sigma, \tau\rangle \, dV = \int \langle \sigma, \nabla^*\nabla \tau\rangle \, dV`
whenever $`\sigma` or $`\tau` has compact support. -/
theorem IsMetricCompatible.isFormalAdjoint_smoothRoughLaplacian (hcov : cov.IsMetricCompatible) :
    (cov.smoothRoughLaplacian (leviCivitaConnection I M)).IsFormalAdjoint
      (cov.smoothRoughLaplacian (leviCivitaConnection I M)) (riemannianVolume I M) := by
  refine LinearMap.isFormalAdjoint_iff.2 fun σ τ hστ ↦ ?_
  simp only [smoothRoughLaplacian_apply, ContMDiffSection.tsupport_def] at hστ ⊢
  rcases hστ with hσc | hτc
  · rw [integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _),
      ← hcov.integral_inner_roughLaplacian_left_eq_right τ.contMDiff σ.contMDiff hσc]
    exact integral_congr_ae (.of_forall fun x ↦ real_inner_comm _ _)
  · exact hcov.integral_inner_roughLaplacian_left_eq_right σ.contMDiff τ.contMDiff hτc

end FormalAdjoint

end CovariantDerivative
