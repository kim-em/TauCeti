/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.LinearAlgebra.LinearPMap.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The rough Laplacian as a self-adjoint operator on $`L^2` sections

Let $`V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold $`M` with a smooth Riemannian metric, and let $`\nabla` be a smooth connection on $`V`,
with the Sobolev space $`H^1(V)` of $`\nabla` ({name}`CovariantDerivative.SobolevH1`), its value map
$`J : H^1(V) \to L^2(V)` and its energy form $`Q`, the continuous extension of
$`\int \langle \nabla\sigma, \nabla\tau \rangle \, dV` from smooth sections. This file realizes the
rough Laplacian $`\nabla^*\nabla` as an unbounded operator on $`L^2(V)`, the partial linear map
{forward}`CovariantDerivative.SobolevH1.roughLaplacian` of $`\nabla`. A pair $`(f, g)` lies on its
graph exactly when

$`f = J(w)` for some $`w \in H^1(V)` with $`Q(w, v) = \langle g, J(v) \rangle_{L^2}` for every
$`v \in H^1(V)`,

that is, when $`\nabla\cdot\nabla f = g` weakly
({forward}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_iff`). It is the operator of the
form $`Q` ({name}`IsCoercive.formOperator`): the $`H^1` inner product is the shifted form
$`Q + \langle J(\cdot), J(\cdot) \rangle_{L^2}`, which is coercive, so $`1 + \nabla\cdot\nabla` is
the inverse of its Lax–Milgram solution operator.

* $`\nabla^*\nabla` is self-adjoint
  ({forward}`CovariantDerivative.SobolevH1.isSelfAdjoint_roughLaplacian`) and nonnegative
  ({forward}`CovariantDerivative.SobolevH1.inner_roughLaplacian_self_nonneg`), since $`Q` is
  symmetric and nonnegative, and $`-1` lies in its resolvent set
  ({forward}`CovariantDerivative.SobolevH1.neg_one_mem_continuousResolventSet_roughLaplacian`): the
  operator $`1 + \nabla\cdot\nabla` is invertible on $`L^2(V)`.
* Its eigenvectors are the values of the weak eigensections
  ({forward}`CovariantDerivative.SobolevH1.exists_roughLaplacian_apply_eq_smul_iff`), and its
  eigenvalues are nonnegative
  ({forward}`CovariantDerivative.SobolevH1.nonneg_of_roughLaplacian_apply_eq_smul`).
* The domain is the maximal weak domain
  $`\{ J(w) \mid v \mapsto Q(w, v) \text{ is } L^2\text{-bounded} \}`
  ({forward}`CovariantDerivative.SobolevH1.mem_domain_roughLaplacian_iff`).
* When $`M` has no boundary and $`\nabla` is compatible with the metric, the smooth sections lie in
  the domain, where the operator is the rough Laplacian $`-\operatorname{tr}_g \nabla^2` built with
  the Levi-Civita connection
  ({forward}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_toLp_ofSmooth`,
  {forward}`CovariantDerivative.SobolevH1.roughLaplacian_toLp_ofSmooth`). So this operator is a
  self-adjoint extension of the formally self-adjoint operator $`\nabla^*\nabla` on smooth sections.

Here $`\nabla^*` is the adjoint of $`\nabla` for the fibre metrics and the Riemannian volume, so the
operator is defined for every smooth connection; for a metric connection, when $`M` has no boundary,
it agrees on smooth sections with the negative trace $`-\operatorname{tr}_g \nabla^2` of
{name}`CovariantDerivative.roughLaplacian`. It is the analogue for sections of a bundle of the
scalar operator
{name (scope := "TauCeti.Geometry.Manifold.Riemannian.Sobolev.Laplacian")}`TauCeti.Manifold.SobolevH1.negLaplacian`.

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Chapter VI, §2 (the representation
  theorems for closed semibounded forms).
* H. B. Lawson, Jr. and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections defined through a connection).
-/

public section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] [IsContinuousRiemannianBundle F V]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRoughLaplacianSelfAdjoint :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

variable (cov) in
/-- *The rough Laplacian* $`\nabla^*\nabla` of a smooth connection $`\nabla` on a bundle over a
compact manifold, as an unbounded operator on $`L^2(V)`: the operator of the energy form $`Q` along
the value map $`H^1(V) \to L^2(V)`. Its graph consists of the pairs $`(J(w), g)` with
$`Q(w, v) = \langle g, J(v) \rangle_{L^2}` for every $`v \in H^1(V)`
({forward}`CovariantDerivative.SobolevH1.mem_graph_roughLaplacian_iff`). For a metric connection on
a bundle over a closed manifold ({lean}`[I.Boundaryless]`) it extends
{name}`CovariantDerivative.smoothRoughLaplacian` with the Levi-Civita connection
({forward}`CovariantDerivative.SobolevH1.roughLaplacian_toLp_ofSmooth`). -/
def roughLaplacian :
    LpSection ℝ F V 2 (riemannianVolume I M) →ₗ.[ℝ] LpSection ℝ F V 2 (riemannianVolume I M) :=
  isCoercive_innerSL.formOperator (toLp cov) 1

variable (cov) in
/-- The rough Laplacian is the operator of the form $`Q` along the value map $`H^1(V) \to L^2(V)`,
for which the $`H^1` inner product is the shifted form
$`Q + \langle J(\cdot), J(\cdot) \rangle_{L^2}`. -/
theorem roughLaplacian_def :
    roughLaplacian cov = isCoercive_innerSL.formOperator (toLp cov) 1 :=
  (rfl)

/-- The $`H^1` inner product is the energy form shifted by the $`L^2` inner product. -/
theorem inner_eq_energyForm_add (w v : cov.SobolevH1) :
    innerSL ℝ w v = energyForm w v + 1 * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  rw [energyForm_apply, innerSL_apply_apply]
  ring

variable [T2Space M] [ContMDiffVectorBundle ∞ F V I]

/-- *The graph of the rough Laplacian.* $`(f, g)` lies on the graph of $`\nabla^*\nabla` exactly
when {lean}`f` is the value of some $`w \in H^1(V)` with $`Q(w, v) = \langle g, J(v) \rangle_{L^2}`
for every $`v \in H^1(V)`, that is, when $`\nabla\cdot\nabla f = g` weakly. -/
theorem mem_graph_roughLaplacian_iff {f g : LpSection ℝ F V 2 (riemannianVolume I M)} :
    (f, g) ∈ (roughLaplacian cov).graph ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧ ∀ v, energyForm w v = ⟪g, toLp cov v⟫_ℝ :=
  isCoercive_innerSL.mem_graph_formOperator_iff denseRange_toLp inner_eq_energyForm_add

/-- *The domain of the rough Laplacian* is the maximal weak domain: {lean}`f` lies in it exactly
when {lean}`f` is the value of some $`w \in H^1(V)` for which $`v \mapsto Q(w, v)` is bounded by a
multiple of the $`L^2` norm of $`v`. -/
theorem mem_domain_roughLaplacian_iff {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    f ∈ (roughLaplacian cov).domain ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧ ∃ C : ℝ, ∀ v, |energyForm w v| ≤ C * ‖toLp cov v‖ :=
  isCoercive_innerSL.mem_domain_formOperator_iff denseRange_toLp inner_eq_energyForm_add

/-- Every element {lean}`f` of the domain is the value of some $`w \in H^1(V)` with
$`Q(w, v) = \langle \nabla^*\nabla f, J(v) \rangle_{L^2}` for every $`v \in H^1(V)`. -/
theorem exists_energyForm_eq_inner_roughLaplacian (f : (roughLaplacian cov).domain) :
    ∃ w : cov.SobolevH1, toLp cov w = f ∧
      ∀ v, energyForm w v = ⟪roughLaplacian cov f, toLp cov v⟫_ℝ :=
  mem_graph_roughLaplacian_iff.1 ((roughLaplacian cov).mem_graph f)

/-- *The rough Laplacian is self-adjoint.* -/
theorem isSelfAdjoint_roughLaplacian : IsSelfAdjoint (roughLaplacian cov) :=
  isCoercive_innerSL.isSelfAdjoint_formOperator denseRange_toLp inner_eq_energyForm_add
    energyForm_comm

/-- *The rough Laplacian is nonnegative*: $`\langle \nabla^*\nabla f, f \rangle_{L^2} \ge 0` for
every {lean}`f` in its domain.
-/
theorem inner_roughLaplacian_self_nonneg (f : (roughLaplacian cov).domain) :
    0 ≤ ⟪roughLaplacian cov f, (f : LpSection ℝ F V 2 (riemannianVolume I M))⟫_ℝ := by
  obtain ⟨w, hw, hQ⟩ := exists_energyForm_eq_inner_roughLaplacian f
  rw [← hw, ← hQ]
  exact energyForm_self_nonneg w

/-- *The eigenvalues of the rough Laplacian are nonnegative*: if $`f \ne 0` lies in the domain with
$`\nabla\cdot\nabla f = \mu(f)`, then $`0 \le \mu`. -/
theorem nonneg_of_roughLaplacian_apply_eq_smul {μ : ℝ}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} (hf : f ∈ (roughLaplacian cov).domain)
    (h : roughLaplacian cov ⟨f, hf⟩ = μ • f) (hf₀ : f ≠ 0) : 0 ≤ μ := by
  have h' := inner_roughLaplacian_self_nonneg ⟨f, hf⟩
  rw [h, Submodule.coe_mk, real_inner_smul_left, real_inner_self_eq_norm_sq] at h'
  exact nonneg_of_mul_nonneg_left h' (pow_pos (norm_pos_iff.2 hf₀) 2)

/-- *$`1 + \nabla\cdot\nabla` is invertible*: $`-1` lies in the resolvent set of the rough
Laplacian. -/
theorem neg_one_mem_continuousResolventSet_roughLaplacian :
    -1 ∈ (roughLaplacian cov).continuousResolventSet :=
  isCoercive_innerSL.neg_mem_continuousResolventSet_formOperator denseRange_toLp

/-- *The eigenvectors of the rough Laplacian are the weak eigensections.* {lean}`f` lies in the
domain of $`\nabla^*\nabla` with $`\nabla\cdot\nabla f = \mu(f)` exactly when {lean}`f` is the value
of some $`w \in H^1(V)` with $`Q(w, v) = \mu \langle J(w), J(v) \rangle_{L^2}` for every
$`v \in H^1(V)`. -/
theorem exists_roughLaplacian_apply_eq_smul_iff {μ : ℝ}
    {f : LpSection ℝ F V 2 (riemannianVolume I M)} :
    (∃ hf : f ∈ (roughLaplacian cov).domain, roughLaplacian cov ⟨f, hf⟩ = μ • f) ↔
      ∃ w : cov.SobolevH1, toLp cov w = f ∧
        ∀ v, energyForm w v = μ * ⟪toLp cov w, toLp cov v⟫_ℝ := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph, mem_graph_roughLaplacian_iff]
  refine exists_congr fun w ↦ and_congr_right fun hw ↦ forall_congr' fun v ↦ ?_
  rw [hw, real_inner_smul_left]

/-! ### Smooth sections -/

section Smooth

variable [I.Boundaryless]

/-- *The rough Laplacian on smooth sections.* For a metric connection $`\nabla` on a bundle over a
closed manifold, the value of every smooth section {lean}`u` lies in the domain of the rough
Laplacian, where its image is the value of $`\nabla^*\nabla u = -\operatorname{tr}_g \nabla^2 u`,
built with the Levi-Civita connection. -/
theorem mem_graph_roughLaplacian_toLp_ofSmooth (hcov : cov.IsMetricCompatible)
    (u : Cₛ^∞⟮I; F, V⟯) :
    (toLp cov (ofSmooth cov u),
        toLp cov (ofSmooth cov (cov.smoothRoughLaplacian (leviCivitaConnection I M) u))) ∈
      (roughLaplacian cov).graph := by
  refine mem_graph_roughLaplacian_iff.2 ⟨ofSmooth cov u, rfl, fun v ↦ ?_⟩
  rw [energyForm_comm, energyForm_ofSmooth_right hcov, real_inner_comm]

/-- For a metric connection on a bundle over a closed manifold, the value of every smooth section
lies in the domain of the rough Laplacian. -/
theorem toLp_ofSmooth_mem_domain_roughLaplacian (hcov : cov.IsMetricCompatible)
    (u : Cₛ^∞⟮I; F, V⟯) : toLp cov (ofSmooth cov u) ∈ (roughLaplacian cov).domain :=
  LinearPMap.mem_domain_of_mem_graph (mem_graph_roughLaplacian_toLp_ofSmooth hcov u)

/-- For a metric connection on a bundle over a closed manifold, the rough Laplacian of the value of
a smooth section {lean}`u` is the value of $`\nabla\cdot\nabla u`, built with the Levi-Civita
connection. -/
theorem roughLaplacian_toLp_ofSmooth (hcov : cov.IsMetricCompatible) (u : Cₛ^∞⟮I; F, V⟯) :
    roughLaplacian cov
        ⟨toLp cov (ofSmooth cov u), toLp_ofSmooth_mem_domain_roughLaplacian hcov u⟩ =
      toLp cov (ofSmooth cov (cov.smoothRoughLaplacian (leviCivitaConnection I M) u)) :=
  (roughLaplacian cov).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (mem_graph_roughLaplacian_toLp_ofSmooth hcov u) rfl

end Smooth

end CovariantDerivative.SobolevH1
