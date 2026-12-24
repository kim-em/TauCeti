/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1.Rellich
import scripts.DocRoles

set_option doc.verso true

/-!
# The eigensection expansion of the rough Laplacian

Let $`V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold $`M` without boundary with a smooth Riemannian metric, and let $`\nabla` be a smooth
connection on $`V` compatible with the metric. The rough Laplacian $`\nabla^*\nabla` is realized on
$`L^2(V)` as the operator of the energy form on the Sobolev space $`H^1(V)`
({name}`CovariantDerivative.SobolevH1.roughLaplacian`). Since the value map $`H^1(V) \to L^2(V)` is
compact ({name}`CovariantDerivative.SobolevH1.isCompactOperator_toLp`), this file proves the
spectral theorem for $`\nabla^*\nabla`:

* it has compact resolvent
  ({forward}`CovariantDerivative.SobolevH1.hasCompactResolvent_roughLaplacian`);
* $`L^2(V)` has a Hilbert basis of eigensections of $`\nabla^*\nabla`, the values of weak
  eigensections in $`H^1(V)`, with nonnegative eigenvalues, only finitely many below any bound
  ({forward}`CovariantDerivative.SobolevH1.exists_hilbertBasis_roughLaplacian_apply_eq_smul`).

Every Hilbert basis $`b` of $`L^2(V)` made of the values $`b_i = J u_i` of weak eigensections
$`u_i \in H^1(V)`, $`Q(u_i, v) = \mu_i \langle J u_i, J v\rangle_{L^2}` for the energy form $`Q` and
the value map $`J`, describes $`H^1(V)` in coordinates $`c_i = \langle b_i, f\rangle_{L^2}`:

* $`f \in L^2(V)` is the value of a section in $`H^1(V)` exactly when
  $`\sum_i (\mu_i + 1) c_i^2 < \infty`
  ({forward}`CovariantDerivative.SobolevH1.mem_range_toLp_iff_summable`);
* the expansion $`w = \sum_i c_i u_i` of $`w \in H^1(V)` converges in $`H^1(V)`, and
  $`\|w\|^2_{H^1} = \sum_i (\mu_i + 1) c_i^2`
  ({forward}`CovariantDerivative.SobolevH1.hasSum_inner_toLp_smul`,
  {forward}`CovariantDerivative.SobolevH1.hasSum_norm_sq`);
* in any orthonormal family of weak eigensections only finitely many eigenvalues lie below a
  given bound ({forward}`CovariantDerivative.SobolevH1.finite_setOf_le_of_orthonormal`).

A smooth section $`\sigma` with $`\nabla\cdot\nabla \sigma = \mu(\sigma)` is such a weak
eigensection, by Green's identity
({forward}`CovariantDerivative.SobolevH1.energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul`).

So $`H^1(V)` is the form domain of $`\nabla^*\nabla`, with the $`H^1` norm the graph norm of
$`(1 + \nabla\cdot\nabla)^{1/2}` in the eigenbasis. These are the bundle versions of
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian")}`TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian`,
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis")}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`,
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis")}`TauCeti.Manifold.SobolevH1.mem_range_toLp_iff_summable`
and
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis")}`TauCeti.Manifold.SobolevH1.hasSum_norm_sq`
for functions. The eigensection expansions of the rough Laplacians of two bundles $`V \to M` and
$`W \to N` are the input for comparing the Sobolev space of the external tensor product
$`V \boxtimes W` with completed tensor products of the Sobolev spaces of the factors.

## References

* H. B. Lawson, Jr. and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, §5 (the spectral decomposition of a self-adjoint elliptic operator on a
  compact manifold).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacianSpectrum :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- *The rough Laplacian has compact resolvent*, by the Rellich–Kondrachov theorem for sections.
-/
theorem hasCompactResolvent_roughLaplacian (hcov : cov.IsMetricCompatible) :
    (roughLaplacian cov).HasCompactResolvent := by
  rw [roughLaplacian_def]
  exact isCoercive_innerSL.hasCompactResolvent_formOperator (isCompactOperator_toLp hcov)
    denseRange_toLp

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- The eigenvalue of a weak eigensection of $`\nabla^*\nabla` with nonzero value in $`L^2(V)` is
nonnegative.
-/
theorem nonneg_of_forall_energyForm_eq {w : cov.SobolevH1} {μ : ℝ}
    (hw : ∀ v, energyForm w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ) (hw₀ : toLp cov w ≠ 0) :
    0 ≤ μ := by
  have h := energyForm_self_nonneg w
  rw [hw, real_inner_self_eq_norm_sq] at h
  exact nonneg_of_mul_nonneg_left h (by positivity)

/-- *The eigensection expansion of the rough Laplacian.* For a metric connection on a bundle over a
closed manifold, $`L^2(V)` has a Hilbert basis consisting of eigensections of $`\nabla^*\nabla`:
every basis vector $`x` is the value of a weak eigensection $`u x \in H^1(V)`, with
$`Q(u(x), v) = \mu(x) \langle x, J v\rangle_{L^2}` for every $`v \in H^1(V)`, so it lies in the
domain with $`\nabla\cdot\nabla x = \mu(x) \cdot x`. The eigenvalues $`\mu x` are nonnegative, and
only finitely many basis vectors have eigenvalue below any given bound. As in
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis")}`TauCeti.Manifold.SobolevH1.exists_hilbertBasis_mem_weakEigenspace`,
$`L^2(V)` is not assumed separable and the basis is indexed by a set of vectors of $`L^2(V)`. -/
theorem exists_hilbertBasis_roughLaplacian_apply_eq_smul (hcov : cov.IsMetricCompatible) :
    ∃ (s : Set (LpSection ℝ F V 2 (riemannianVolume I M)))
      (b : HilbertBasis s ℝ (LpSection ℝ F V 2 (riemannianVolume I M))) (μ : s → ℝ)
      (u : s → cov.SobolevH1),
      ⇑b = ((↑) : s → LpSection ℝ F V 2 (riemannianVolume I M)) ∧ (∀ x, 0 ≤ μ x) ∧
        (∀ x, toLp cov (u x) = x) ∧
        (∀ x v, energyForm (u x) v = μ x * ⟪toLp cov (u x), toLp cov v⟫_ℝ) ∧
        (∀ x : s,
          ∃ hx : (x : LpSection ℝ F V 2 (riemannianVolume I M)) ∈ (roughLaplacian cov).domain,
          roughLaplacian cov ⟨x, hx⟩ = μ x • (x : LpSection ℝ F V 2 (riemannianVolume I M))) ∧
        ∀ C : ℝ, {x : s | μ x ≤ C}.Finite := by
  rw [roughLaplacian_def]
  obtain ⟨s, b, μ, u, hb, -, hJu, hQ, hdom, hfin⟩ :=
    isCoercive_innerSL.exists_hilbertBasis_formOperator (isCompactOperator_toLp hcov)
      denseRange_toLp inner_eq_energyForm_add energyForm_comm
  refine ⟨s, b, μ, u, hb, fun x ↦ nonneg_of_forall_energyForm_eq (hQ x) ?_, hJu, hQ, hdom, hfin⟩
  rw [hJu x, ← congrFun hb x]
  exact b.orthonormal.ne_zero x

/-! ### $`H^1(V)` in an eigenbasis -/

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- A weak eigensection $`w \in H^1(V)` of $`\nabla^*\nabla`, with
$`Q(w, v) = \mu \langle J w, J v\rangle_{L^2}` for every $`v \in H^1(V)`, is an eigenvector of the
$`H^1` inner product relative to the $`L^2` inner product, with eigenvalue $`\mu + 1`:
$`\langle w, v\rangle_{H^1} = (\mu + 1) \langle J w, J v\rangle_{L^2}`. -/
theorem inner_eq_add_one_mul_inner_toLp {w : cov.SobolevH1} {μ : ℝ}
    (hw : ∀ v, energyForm w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ) (v : cov.SobolevH1) :
    ⟪w, v⟫_ℝ = (μ + 1) * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  have h := hw v
  rw [energyForm_apply] at h
  linear_combination h

/-- *Smooth eigensections are weak eigensections.* For a metric connection on a bundle over a closed
manifold, a smooth section {lean}`σ` with $`\nabla\cdot\nabla \sigma = \mu(\sigma)`, for the rough
Laplacian built with the Levi-Civita connection, satisfies
$`Q(\sigma, v) = \mu \langle J \sigma, J v\rangle_{L^2}` for every $`v \in H^1(V)`. -/
theorem energyForm_ofSmooth_eq_mul_inner_of_smoothRoughLaplacian_eq_smul
    (hcov : cov.IsMetricCompatible) {σ : Cₛ^∞⟮I; F, V⟯} {μ : ℝ}
    (hσ : cov.smoothRoughLaplacian (leviCivitaConnection I M) σ = μ • σ) (v : cov.SobolevH1) :
    energyForm (ofSmooth cov σ) v = μ * ⟪toLp cov (ofSmooth cov σ), toLp cov v⟫_ℝ := by
  rw [energyForm_comm, energyForm_ofSmooth_right hcov, hσ, map_smul, map_smul,
    real_inner_smul_right, real_inner_comm]

variable {ι : Type*} {u : ι → cov.SobolevH1} {μ : ι → ℝ}

/-- *Finitely many eigenvalues below any bound.* For a metric connection, in an orthonormal family
of values of weak eigensections $`u_i` of $`\nabla^*\nabla` only finitely many eigenvalues $`\mu_i`
are at most {lean}`C`. This is the Rellich–Kondrachov theorem: the family is bounded in $`H^1(V)`
below any eigenvalue bound. -/
theorem finite_setOf_le_of_orthonormal (hcov : cov.IsMetricCompatible)
    (hu : Orthonormal ℝ (toLp cov ∘ u))
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (C : ℝ) :
    {i | μ i ≤ C}.Finite := by
  have h := isCoercive_innerSL.finite_setOf_le_of_orthonormal (isCompactOperator_toLp hcov) hu
    (κ := fun i ↦ μ i + 1)
    (fun i ↦ by linarith [nonneg_of_forall_energyForm_eq (hμ i) (hu.ne_zero i)]) (fun _ ↦ rfl)
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v))
    (C + 1)
  simpa only [add_le_add_iff_right] using h

variable {b : HilbertBasis ι ℝ (LpSection ℝ F V 2 (riemannianVolume I M))}

omit [I.Boundaryless] [T2Space M] [ContMDiffVectorBundle ∞ F V I] in
/-- *$`H^1(V)` in an eigenbasis.* If a Hilbert basis {lean}`b` of $`L^2(V)` consists of the values
of weak eigensections $`u_i` of $`\nabla^*\nabla` with eigenvalues $`\mu_i`, then $`f \in L^2(V)` is
the value of some $`w \in H^1(V)` if and only if its coordinates satisfy
$`\sum_i (\mu_i + 1) \langle b_i, f\rangle^2 < \infty`. -/
theorem mem_range_toLp_iff_summable (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ)
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    f ∈ Set.range (toLp cov) ↔ Summable fun i ↦ (μ i + 1) * ⟪b i, f⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v) hu
    fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v)

/-- *The eigensection expansion converges in $`H^1(V)`.* For a metric connection, if a Hilbert basis
{lean}`b` of $`L^2(V)` consists of the values of weak eigensections $`u_i` of $`\nabla^*\nabla`,
then every $`w \in H^1(V)` is the sum $`\sum_i \langle b_i, J w\rangle_{L^2} u_i`, converging in
$`H^1(V)`. -/
theorem hasSum_inner_toLp_smul (hcov : cov.IsMetricCompatible) (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (w : cov.SobolevH1) :
    HasSum (fun i ↦ ⟪b i, toLp cov w⟫_ℝ • u i) w :=
  isCoercive_innerSL.hasSum_inner_smul (fun v w ↦ real_inner_comm w v) (toLp_injective hcov) hu
    (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans (inner_eq_add_one_mul_inner_toLp (hμ i) v)) w

/-- *The $`H^1` norm in an eigenbasis.* For a metric connection, if a Hilbert basis {lean}`b` of
$`L^2(V)` consists of the values of weak eigensections $`u_i` of $`\nabla^*\nabla` with eigenvalues
$`\mu_i`, then $`\|w\|^2_{H^1} = \sum_i (\mu_i + 1) \langle b_i, J w\rangle^2_{L^2}` for every
$`w \in H^1(V)`. -/
theorem hasSum_norm_sq (hcov : cov.IsMetricCompatible) (hu : ∀ i, toLp cov (u i) = b i)
    (hμ : ∀ i v, energyForm (u i) v = μ i * ⟪toLp cov (u i), toLp cov v⟫_ℝ) (w : cov.SobolevH1) :
    HasSum (fun i ↦ (μ i + 1) * ⟪b i, toLp cov w⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (toLp_injective hcov) hu (fun i v ↦ (innerSL_apply_apply ℝ _ _).trans
      (inner_eq_add_one_mul_inner_toLp (hμ i) v)) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

end CovariantDerivative.SobolevH1
