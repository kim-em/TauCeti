/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.FormalAdjoint.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.WithFiberMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The formal adjoint of a connection as an operator on smooth sections

Let $`\nabla` be a smooth connection on a vector bundle $`V` over a manifold $`M` with a smooth
Riemannian metric, and $`\nabla^T` a smooth connection on the tangent bundle. The connection is a
first-order operator $`\nabla : \Gamma(V) \to \Gamma(T\cdot M \otimes V)` on smooth sections
({name}`CovariantDerivative.smoothCovariantDerivative`), with values in the sections of the bundle
$`\operatorname{Hom}(TM, V)` of $`V`-valued one-forms, and the negative metric trace
$`\nabla\cdot\alpha = -tr_g \nabla\alpha` ({name}`CovariantDerivative.formalAdjoint`) is an operator
$`\nabla\cdot : \Gamma(T\cdot M \otimes V) \to \Gamma(V)`
({forward}`CovariantDerivative.smoothFormalAdjoint`). The rough Laplacian is their composite,
$`\nabla^*\nabla = \nabla^* \circ \nabla`
({forward}`CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp`).

The operator $`\nabla^*` is again of order at most one: its commutator with multiplication by a
function $`f` is $`\alpha \mapsto -\alpha(\operatorname{grad} f)`, so its geometric principal symbol
is $`\sigma_{\mathrm{geom}}(\nabla^*)(\xi)\,\alpha = -\alpha(\xi^\sharp)`, where $`\xi^\sharp` is
the tangent vector metric-dual to $`\xi`
({forward}`CovariantDerivative.sectionPrincipalSymbol_smoothFormalAdjoint_apply`). It is minus the
adjoint of $`\sigma_{\mathrm{geom}}(\nabla)(\xi)\,v = \xi \otimes v` for the Hilbert–Schmidt inner
product, as the sign $`(-1)^m \sigma_{\mathrm{geom}}(P)^*` of the formal adjoint of an operator of
order $`m` requires.

When $`V` carries a fibre metric, the bundle $`T\cdot M \otimes V` carries the metric induced by
those of $`TM` and $`V`, the Hilbert–Schmidt inner product
$`\langle A, B \rangle = \sum_i \langle A e_i, B e_i \rangle`
({name}`TauCeti.hilbertSchmidtMetric`), and its copy carrying this metric
({name}`TauCeti.WithFiberMetric`) is a Riemannian bundle, for which formal adjoints with respect to
the Riemannian volume are defined ({name}`LinearMap.IsFormalAdjoint`) and unique
({name}`LinearMap.formalAdjoint`). For a metric connection $`\nabla` and the Levi-Civita connection
on the tangent bundle of a manifold without boundary, the integration by parts
$`\int \langle \nabla\sigma, \alpha \rangle \, dV = \int \langle \sigma, \nabla^*\alpha \rangle \, dV`
({name}`CovariantDerivative.IsMetricCompatible.integral_inner_formalAdjoint`) says that $`\nabla^*`
is the formal adjoint of $`\nabla` for these metrics and the Riemannian volume
({forward}`CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothCovariantDerivative`,
{forward}`CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothCovariantDerivative`). Hence
the rough Laplacian is the composite $`\nabla^\dagger \nabla` of the connection with its formal
adjoint $`\nabla^\dagger`, which the general theory of formal adjoints attaches to $`\nabla`
({forward}`CovariantDerivative.IsMetricCompatible.smoothRoughLaplacian_eq_formalAdjoint_comp`).

## Main definitions

* {forward}`CovariantDerivative.smoothFormalAdjoint`: the formal adjoint $`\nabla^*` as a linear
  operator from smooth $`V`-valued one-forms to smooth sections of $`V`.

## Main results

* {forward}`CovariantDerivative.smoothRoughLaplacian_eq_smoothFormalAdjoint_comp`:
  $`\nabla^*\nabla = \nabla^* \circ \nabla` on smooth sections.
* {forward}`CovariantDerivative.smoothFormalAdjoint_mem_differentialOperators_one`: $`\nabla^*` has
  order at most one, and {forward}`CovariantDerivative.tsupport_smoothFormalAdjoint_apply_subset`:
  it does not enlarge supports.
* {forward}`CovariantDerivative.sectionPrincipalSymbol_smoothFormalAdjoint_apply`: its principal
  symbol is $`\sigma_{\mathrm{geom}}(\nabla^*)(\xi)\,\alpha = -\alpha(\xi^\sharp)`.
* {forward}`CovariantDerivative.IsMetricCompatible.isFormalAdjoint_smoothCovariantDerivative`: for a
  metric connection, $`\nabla^*` is a formal adjoint of $`\nabla` for the Hilbert–Schmidt metric on
  $`T\cdot M \otimes V` and the Riemannian volume.
* {forward}`CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothCovariantDerivative`,
  {forward}`CovariantDerivative.IsMetricCompatible.formalAdjoint_smoothFormalAdjoint`: the formal
  adjoint of $`\nabla` is $`\nabla^*`, and that of $`\nabla^*` is $`\nabla`.
* {forward}`CovariantDerivative.IsMetricCompatible.smoothRoughLaplacian_eq_formalAdjoint_comp`: the
  rough Laplacian is the composite of $`\nabla` with its formal adjoint.

## References

* H. B. Lawson and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press (1989), Chapter II,
  §8 (the connection Laplacian $`\nabla^*\nabla` as the composite of $`\nabla` and its adjoint).
* P. Gilkey, _The spectral geometry of operators of Dirac and Laplace type_, in Handbook of Global
  Analysis, Elsevier (2008), §2.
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

/-- The formal adjoint $`\nabla\cdot\alpha = -tr_g \nabla\alpha`
({name}`CovariantDerivative.formalAdjoint`) of a smooth connection $`\nabla` on {lean}`V`, built
with a smooth connection $`\nabla^T` on the tangent bundle, as a real-linear operator from the
smooth sections of the bundle $`\operatorname{Hom}(TM, V)` of {lean}`V`-valued one-forms to the
smooth sections of {lean}`V`. -/
def smoothFormalAdjoint :
    Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯ where
  toFun α := ⟨cov.formalAdjoint covT α, cov.contMDiff_formalAdjoint covT α.contMDiff⟩
  map_add' α β := ContMDiffSection.ext fun x ↦ by
    simpa using cov.formalAdjoint_add covT α.mdifferentiableAt β.mdifferentiableAt
  map_smul' c α := ContMDiffSection.ext fun x ↦ by simp

@[simp]
theorem coe_smoothFormalAdjoint
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    ⇑(cov.smoothFormalAdjoint covT α) = cov.formalAdjoint covT α :=
  (rfl)

theorem smoothFormalAdjoint_apply
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M) :
    cov.smoothFormalAdjoint covT α x = cov.formalAdjoint covT α x :=
  (rfl)

/-- *The Leibniz rule for $`\nabla^*`* on smooth one-forms:
$`\nabla\cdot(f(\alpha)) = f \nabla\cdot\alpha - \alpha(\operatorname{grad}(f))` for a smooth
function {lean}`f`. -/
theorem smoothFormalAdjoint_smul (f : C^∞⟮I, M; ℝ⟯)
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) (x : M) :
    cov.smoothFormalAdjoint covT (f • α) x =
      f x • cov.smoothFormalAdjoint covT α x - α x (TauCeti.Manifold.mgradient I f x) := by
  rw [smoothFormalAdjoint_apply, smoothFormalAdjoint_apply, ContMDiffSection.coe_smul_contMDiffMap,
    cov.formalAdjoint_smul covT (f.contMDiff.mdifferentiableAt (by simp)) α.mdifferentiableAt]

/-- *The rough Laplacian is the composite of the connection and its formal adjoint*:
$`\nabla^*\nabla = \nabla^* \circ \nabla` as operators on the smooth sections of {lean}`V`. -/
theorem smoothRoughLaplacian_eq_smoothFormalAdjoint_comp :
    cov.smoothRoughLaplacian covT =
      cov.smoothFormalAdjoint covT ∘ₗ cov.smoothCovariantDerivative :=
  LinearMap.ext fun σ ↦ ContMDiffSection.ext fun x ↦ by
    simp [roughLaplacian_eq_formalAdjoint cov covT σ.contMDiff]

/-- The formal adjoint $`\nabla^*` is a differential operator of order at most one: by the Leibniz
rule $`\nabla\cdot(f(\alpha)) = f \nabla\cdot\alpha - \alpha(\operatorname{grad}(f))`, its
commutator with multiplication by $`f` is $`\alpha \mapsto -\alpha(\operatorname{grad} f)`. -/
theorem smoothFormalAdjoint_mem_differentialOperators_one :
    cov.smoothFormalAdjoint covT ∈
      differentialOperators ℝ C^∞⟮I, M; ℝ⟯
        Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯ Cₛ^∞⟮I; F, V⟯ 1 := by
  refine mem_differentialOperators_succ_iff.2 fun a ↦
    mem_differentialOperators_zero_iff.2 fun b α ↦ ContMDiffSection.ext fun x ↦ ?_
  simp only [smulCommutator_apply_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.smul_apply, smoothFormalAdjoint_smul, smul_apply]
  module

/-- The formal adjoint $`\nabla^*` does not enlarge supports. -/
theorem tsupport_smoothFormalAdjoint_apply_subset
    (α : Cₛ^∞⟮I; E →L[ℝ] F, fun x : M ↦ TangentSpace I x →L[ℝ] V x⟯) :
    (cov.smoothFormalAdjoint covT α).tsupport ⊆ α.tsupport :=
  tsupport_differentialOperators_section_apply_subset
    (cov.smoothFormalAdjoint_mem_differentialOperators_one covT) α

/-- *The principal symbol of $`\nabla^*`.* The geometric principal symbol of the formal adjoint
$`\nabla^* : \Gamma(\operatorname{Hom}(TM, V)) \to \Gamma(V)` is
$`\sigma_{\mathrm{geom}}(\nabla^*)(\xi)\,\alpha = -\alpha(\xi^\sharp)`, where $`\xi^\sharp` is the
tangent vector metric-dual to {lean}`ξ`. It does not depend on the connections. -/
@[simp]
theorem sectionPrincipalSymbol_smoothFormalAdjoint_apply [FiniteDimensional ℝ F] {x : M}
    (hx : I.IsInteriorPoint x) (ξ : TangentSpace I x →L[ℝ] ℝ) (A : TangentSpace I x →L[ℝ] V x) :
    sectionPrincipalSymbol I hx
        ⟨cov.smoothFormalAdjoint covT, cov.smoothFormalAdjoint_mem_differentialOperators_one covT⟩
        ξ A = -A (rieszDual x ξ) := by
  obtain ⟨f, rfl⟩ : ∃ f : C^∞⟮I, M; ℝ⟯, mvfderiv I f x = ξ := ⟨_, mvfderiv_covectorLift hx ξ⟩
  obtain ⟨α, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := E →L[ℝ] F)
    (V := fun x : M ↦ TangentSpace I x →L[ℝ] V x) ∞ x A
  rw [ContMDiffSection.evalLinearMap_apply, sectionPrincipalSymbol_mvfderiv_of_order_one,
    smoothFormalAdjoint_smul, TauCeti.Manifold.mgradient_def]
  abel

end Operator

/-! ### The formal adjoint for the Hilbert–Schmidt metric -/

section FormalAdjoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  [I.Boundaryless] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

local instance instIsContinuousRiemannianBundleTangentSpaceFormalAdjointSection :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

namespace IsMetricCompatible

/-- *The formal adjoint of a connection.* For a metric connection $`\nabla` on a Riemannian vector
bundle {lean}`V` over a Riemannian manifold without boundary, with the Levi-Civita connection on the
tangent bundle, $`\nabla^*` is a formal adjoint of $`\nabla` for the Riemannian volume:
$`\int \langle \nabla\sigma, \alpha \rangle \, dV = \int \langle \sigma, \nabla^*\alpha \rangle \, dV`
for smooth sections $`\sigma` of {lean}`V` and smooth {lean}`V`-valued one-forms $`\alpha`, one of
them compactly supported. Here the one-forms carry the Hilbert–Schmidt inner product induced by the
metrics of $`TM` and {lean}`V` ({name}`TauCeti.hilbertSchmidtMetric`). -/
theorem isFormalAdjoint_smoothCovariantDerivative (hcov : cov.IsMetricCompatible) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative).IsFormalAdjoint
      (cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap)
      (riemannianVolume I M) := by
  refine LinearMap.isFormalAdjoint_iff.2 fun σ α hσα ↦ ?_
  obtain ⟨α, rfl⟩ := (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
    (hilbertSchmidtMetric I M F V)).surjective α
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    WithFiberMetric.contMDiffSectionEquiv_apply, WithFiberMetric.inner_toWithFiberMetric,
    coe_smoothCovariantDerivative, coe_smoothFormalAdjoint,
    ContMDiffSection.tsupport_def, EmbeddingLike.map_ne_zero_iff] at hσα ⊢
  -- The copy's inner product is the Hilbert–Schmidt pairing of `∇σ` and `α`.
  have hHS (x : M) : (hilbertSchmidtMetric I M F V).inner x (cov σ x) (α x) =
      (α x).hilbertSchmidtInner (cov σ x) := by
    rw [hilbertSchmidtMetric_inner, ContinuousLinearMap.hilbertSchmidtInner_comm]
  simp_rw [hHS, real_inner_comm _ (σ _)]
  rcases hσα with hσc | hαc
  · exact (hcov.integral_inner_formalAdjoint α.contMDiff σ.contMDiff hσc).symm
  · exact (hcov.integral_inner_formalAdjoint_of_isCompact_left α.contMDiff σ.contMDiff hαc).symm

/-- *The formal adjoint of a connection is $`\nabla^*`*: for a metric connection on a Riemannian
vector bundle over a Riemannian manifold without boundary, the formal adjoint of
$`\nabla : \Gamma(V) \to \Gamma(T\cdot M \otimes V)`, for the Hilbert–Schmidt metric on
$`T\cdot M \otimes V` and the Riemannian volume, is the negative metric trace $`\nabla^*` built with
the Levi-Civita connection. -/
theorem formalAdjoint_smoothCovariantDerivative (hcov : cov.IsMetricCompatible) :
    ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative).formalAdjoint (riemannianVolume I M) =
      cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap :=
  hcov.isFormalAdjoint_smoothCovariantDerivative.formalAdjoint_eq

/-- *The formal adjoint of $`\nabla^*` is $`\nabla`*: for a metric connection on a Riemannian vector
bundle over a Riemannian manifold without boundary, the formal adjoint of
$`\nabla\cdot : \Gamma(T\cdot M \otimes V) \to \Gamma(V)`, for the Hilbert–Schmidt metric on
$`T\cdot M \otimes V` and the Riemannian volume, is the connection $`\nabla`. -/
theorem formalAdjoint_smoothFormalAdjoint (hcov : cov.IsMetricCompatible) :
    (cov.smoothFormalAdjoint (leviCivitaConnection I M) ∘ₗ
        (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).symm.toLinearMap
      ).formalAdjoint (riemannianVolume I M) =
      (WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
        (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
      cov.smoothCovariantDerivative :=
  hcov.isFormalAdjoint_smoothCovariantDerivative.symm.formalAdjoint_eq

/-- *The rough Laplacian is $`\nabla^\dagger \nabla`.* For a metric connection $`\nabla` on a
Riemannian vector bundle over a Riemannian manifold without boundary, the rough Laplacian
$`\nabla^*\nabla = -\operatorname{tr}_g \nabla^2`, built with the Levi-Civita connection, is the
composite of $`\nabla : \Gamma(V) \to \Gamma(T\cdot M \otimes V)` with its formal adjoint
$`\nabla^\dagger` for the Hilbert–Schmidt metric on $`T\cdot M \otimes V` and the Riemannian volume.
-/
theorem smoothRoughLaplacian_eq_formalAdjoint_comp (hcov : cov.IsMetricCompatible) :
    cov.smoothRoughLaplacian (leviCivitaConnection I M) =
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
        cov.smoothCovariantDerivative).formalAdjoint (riemannianVolume I M) ∘ₗ
      ((WithFiberMetric.contMDiffSectionEquiv (IB := I) (n := ∞)
          (hilbertSchmidtMetric I M F V)).toLinearMap ∘ₗ
        cov.smoothCovariantDerivative) := by
  rw [hcov.formalAdjoint_smoothCovariantDerivative,
    smoothRoughLaplacian_eq_smoothFormalAdjoint_comp]
  ext σ : 1
  simp

end IsMetricCompatible

end FormalAdjoint

end CovariantDerivative
