/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Variational.Form.Operator
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenspace
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Isometry
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.H2
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Resolvent
public import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import TauCeti.LinearAlgebra.LinearPMap.Basic
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Laplacian of a closed manifold as a self-adjoint operator on $`L^2`

Let $`M` be a closed manifold with a Riemannian metric, its Riemannian volume $`dV`, the Sobolev
space $`H^1(M)` ({name}`TauCeti.Manifold.SobolevH1`) with its value map $`J : H^1(M) \to L^2(M)` and
its Dirichlet form $`D`, the continuous extension of
$`\int \langle \nabla u, \nabla v \rangle \, dV` from smooth functions. This file realizes the
negative Laplacian $`\Delta^+ = -\operatorname{div} \operatorname{grad}`, a nonnegative operator, as
an unbounded operator on $`L^2(M)`, the partial linear map
{forward}`TauCeti.Manifold.SobolevH1.negLaplacian`. A pair $`(f, g)` lies on its graph exactly when

$`f = J(w)` for some $`w \in H^1(M)` with $`D(w, v) = \langle g, J(v) \rangle_{L^2}` for every
$`v \in H^1(M)`,

that is, when $`\Delta^+ f = g` weakly
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff`). It is the operator of the form
$`D` ({name}`IsCoercive.formOperator`): the $`H^1` inner product is the shifted form
$`D + \langle J \cdot, J \cdot \rangle_{L^2}`, which is coercive, so $`\Delta^+ + 1` is the inverse
of its Lax–Milgram solution operator. More generally, for $`t > 0` the value of the resolvent
$`(\Delta^+ + t)^{-1} : L^2(M) \to H^1(M)` ({name}`TauCeti.Manifold.SobolevH1.resolvent`) inverts
$`\Delta^+ + t` on both sides: $`\Delta^+ f = g` exactly when $`f` is the value of
$`(\Delta^+ + t)^{-1} (g + t f)`
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff_toLp_resolvent`), so its negative
is the resolvent of $`\Delta^+` at $`-t`
({forward}`TauCeti.Manifold.SobolevH1.isResolventAt_negLaplacian`).

* $`\Delta^+` is self-adjoint ({forward}`TauCeti.Manifold.SobolevH1.isSelfAdjoint_negLaplacian`) and
  nonnegative ({forward}`TauCeti.Manifold.SobolevH1.inner_negLaplacian_self_nonneg`), since $`D` is
  symmetric and nonnegative.
* Its resolvent is compact ({forward}`TauCeti.Manifold.SobolevH1.hasCompactResolvent_negLaplacian`),
  by the Rellich–Kondrachov theorem.
* Its eigenvectors are the values of the weak eigenfunctions
  ({forward}`TauCeti.Manifold.SobolevH1.exists_negLaplacian_apply_eq_smul_iff`), so the
  eigenfunction expansion of
  {module -checked}`TauCeti.Geometry.Manifold.Riemannian.Sobolev.Eigenbasis` is an orthonormal
  eigenbasis of $`\Delta^+`, with finite multiplicities.
* On a connected manifold its kernel consists of the constants
  ({forward}`TauCeti.Manifold.SobolevH1.exists_negLaplacian_apply_eq_zero_iff`) and its range of the
  functions of integral zero ({forward}`TauCeti.Manifold.SobolevH1.mem_range_negLaplacian_iff`), by
  the weak Poisson theory of {module}`TauCeti.Geometry.Manifold.Riemannian.Poisson`. For instance on
  the circle $`\Delta^+ f = 1` has no solution, since $`1` does not have integral zero.
* For a $`C^1` metric, if $`f = J(w)` lies in the domain then
  $`D(w, v) = \langle \Delta^+ f, J(v) \rangle_{L^2}`
  ({forward}`TauCeti.Manifold.SobolevH1.dirichletForm_eq_inner_negLaplacian`). For a smooth metric,
  the smooth functions lie in the domain, where $`\Delta^+` is minus the Laplace–Beltrami operator
  ({forward}`TauCeti.Manifold.SobolevH1.toLp_ofSmooth_mem_domain_negLaplacian`,
  {forward}`TauCeti.Manifold.SobolevH1.negLaplacian_toLp_ofSmooth`).
* $`\Delta^+` is natural under Riemannian isometries $`\Phi : M \to N`: composition with $`\Phi`
  maps the graph of $`\Delta^+` on $`N` onto that on $`M`
  ({forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_compMeasurePreserving_iff`), so it
  preserves the domain and commutes with $`\Delta^+`
  ({forward}`TauCeti.Manifold.SobolevH1.negLaplacian_compMeasurePreserving`). In particular a group
  acting by isometries acts on $`L^2(M)` by unitaries preserving the domain of $`\Delta^+` and
  commuting with it, and an isometry fixing an element of the domain fixes its Laplacian
  ({forward}`TauCeti.Manifold.SobolevH1.compMeasurePreserving_negLaplacian_eq_self`).

The domain is the maximal weak domain
$`\{J(w) \mid v \mapsto D(w, v) \text{ is } L^2\text{-bounded}\}`
({forward}`TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff`). For a smooth metric it is
exactly $`H^2`: $`f` lies in the domain if and only if $`f = J(w)` for some $`w \in H^1(M)` whose
reading in a chart near every point has square-integrable second weak derivatives
({forward}`TauCeti.Manifold.SobolevH1.mem_domain_negLaplacian_iff_exists_wkp`). One inclusion is
interior elliptic regularity
({forward}`TauCeti.Manifold.SobolevH1.exists_wkp_ae_eq_of_mem_domain_negLaplacian`). For the other,
integration by parts in a chart bounds $`D(w, \Phi)` by $`\|\Phi\|_{L^2}` for smooth $`\Phi`
supported near a point
({name}`TauCeti.Manifold.SobolevH1.exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq`), and a
partition of unity and the density of smooth functions in $`H^1(M)` make this global
({forward}`TauCeti.Manifold.SobolevH1.toLp_mem_domain_negLaplacian_of_forall_exists_wkp`).

## References

* T. Kato, _Perturbation Theory for Linear Operators_, Chapter VI, §2 (the representation
  theorems for closed semibounded forms).
* I. Chavel, _Eigenvalues in Riemannian Geometry_, Academic Press, 1984, Chapter I (the
  Laplacian of a closed manifold and its discrete spectrum).
* P. Bérard, _Transplantation et isospectralité. I_, Math. Ann. 292 (1992), §II (isometry
  invariance of the Laplacian).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold InnerProductSpace

noncomputable section

namespace TauCeti.Manifold.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

variable (I M) in
/-- *The negative Laplacian* $`\Delta^+ = -\operatorname{div} \operatorname{grad}` of a closed
manifold, as an unbounded operator on $`L^2(M)`: the operator of the Dirichlet form $`D` along the
value map $`H^1(M) \to L^2(M)`. Its graph consists of the pairs $`(J(w), g)` with
$`D(w, v) = \langle g, J(v) \rangle_{L^2}` for every $`v \in H^1(M)`
({forward}`TauCeti.Manifold.SobolevH1.mem_graph_negLaplacian_iff`). -/
def negLaplacian : Lp ℝ 2 (riemannianVolume I M) →ₗ.[ℝ] Lp ℝ 2 (riemannianVolume I M) :=
  isCoercive_innerSL.formOperator toLp 1

/-- The Laplacian is the operator of the Dirichlet form along the value map
$`J : H^1(M) \to L^2(M)`, shifted by $`1`. -/
theorem negLaplacian_def : negLaplacian I M = isCoercive_innerSL.formOperator toLp 1 :=
  (rfl)

/-- The $`H^1` inner product is the Dirichlet form shifted by the $`L^2` inner product. -/
theorem inner_eq_dirichletForm_add (w v : SobolevH1 I M) :
    innerSL ℝ w v = dirichletForm w v + 1 * ⟪toLp w, toLp v⟫_ℝ := by
  rw [dirichletForm_apply, innerSL_apply_apply]
  ring

section Closed

variable [IsManifold I ∞ M] [T2Space M]

/-- *The graph of the Laplacian.* $`(f, g)` lies on the graph of $`\Delta^+` exactly when {lean}`f`
is the value of some $`w \in H^1(M)` with $`D(w, v) = \langle g, J(v) \rangle_{L^2}` for every
$`v \in H^1(M)`, that is, when $`\Delta^+ f = g` weakly. -/
theorem mem_graph_negLaplacian_iff {f g : Lp ℝ 2 (riemannianVolume I M)} :
    (f, g) ∈ (negLaplacian I M).graph ↔
      ∃ w : SobolevH1 I M, toLp w = f ∧ ∀ v, dirichletForm w v = ⟪g, toLp v⟫_ℝ :=
  isCoercive_innerSL.mem_graph_formOperator_iff denseRange_toLp inner_eq_dirichletForm_add

/-- *The domain of the Laplacian* is the maximal weak domain: {lean}`f` lies in it exactly when
{lean}`f` is the value of some $`w \in H^1(M)` for which $`v \mapsto D(w, v)` is bounded by a
multiple of the $`L^2` norm of $`v`. -/
theorem mem_domain_negLaplacian_iff {f : Lp ℝ 2 (riemannianVolume I M)} :
    f ∈ (negLaplacian I M).domain ↔
      ∃ w : SobolevH1 I M, toLp w = f ∧ ∃ C : ℝ, ∀ v, |dirichletForm w v| ≤ C * ‖toLp v‖ :=
  isCoercive_innerSL.mem_domain_formOperator_iff denseRange_toLp inner_eq_dirichletForm_add

/-- *The graph of the Laplacian through its resolvent.* For $`t > 0`, $`(f, g)` lies on the graph of
$`\Delta^+` exactly when {lean}`f` is the value of $`(\Delta^+ + t)^{-1} (g + t f)`, that is, when
$`(\Delta^+ + t) f = g + t f`. -/
theorem mem_graph_negLaplacian_iff_toLp_resolvent {t : ℝ} (ht : 0 < t)
    {f g : Lp ℝ 2 (riemannianVolume I M)} :
    (f, g) ∈ (negLaplacian I M).graph ↔ toLp (resolvent I M ht (g + t • f)) = f := by
  rw [mem_graph_negLaplacian_iff]
  refine ⟨fun ⟨w, hw, hD⟩ ↦ ?_, fun h ↦ ⟨_, h, fun v ↦ ?_⟩⟩
  · subst hw
    rw [← eq_resolvent ht fun v ↦ by rw [hD, inner_add_left, real_inner_smul_left]]
  · have hR := dirichletForm_resolvent_add ht (g + t • f) v
    rw [h, inner_add_left, real_inner_smul_left] at hR
    linarith

/-- *The resolvent of the Laplacian.* For $`t > 0`, $`-(\Delta^+ + t)^{-1}`, read in $`L^2(M)`
through the value map, is the resolvent of $`\Delta^+` at $`-t` in the sense of
{name}`LinearPMap.IsResolventAt`: it maps into the domain of $`\Delta^+` and inverts
$`(-t) \cdot I - \Delta^+` on both sides. -/
theorem isResolventAt_negLaplacian {t : ℝ} (ht : 0 < t) :
    (negLaplacian I M).IsResolventAt (-t) (-(toLp ∘L resolvent I M ht)) := by
  refine LinearPMap.isResolventAt_iff_forall_mem_graph.2 ⟨fun h ↦ ?_, fun ⟨f, g⟩ hp ↦ ?_⟩
  · refine (mem_graph_negLaplacian_iff_toLp_resolvent ht).2 ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply]
    rw [show (-t) • -toLp (resolvent I M ht h) - h + t • -toLp (resolvent I M ht h) = -h by
      module, map_neg, map_neg]
  · simp only [neg_apply, ContinuousLinearMap.comp_apply]
    rw [show (-t) • f - g = -(g + t • f) by module, map_neg, map_neg, neg_neg]
    exact (mem_graph_negLaplacian_iff_toLp_resolvent ht).1 hp

/-- Every element {lean}`f` of the domain is the value of some $`w \in H^1(M)` with
$`D(w, v) = \langle \Delta^+ f, J(v) \rangle_{L^2}` for every $`v \in H^1(M)`. -/
theorem exists_dirichletForm_eq_inner_negLaplacian (f : (negLaplacian I M).domain) :
    ∃ w : SobolevH1 I M, toLp w = f ∧
      ∀ v, dirichletForm w v = ⟪negLaplacian I M f, toLp v⟫_ℝ :=
  mem_graph_negLaplacian_iff.1 ((negLaplacian I M).mem_graph f)

/-- *The Laplacian is self-adjoint.* -/
theorem isSelfAdjoint_negLaplacian : IsSelfAdjoint (negLaplacian I M) :=
  isCoercive_innerSL.isSelfAdjoint_formOperator denseRange_toLp inner_eq_dirichletForm_add
    dirichletForm_comm

/-- *The Laplacian is nonnegative*: $`\langle \Delta^+ f, f \rangle_{L^2} \ge 0` for every {lean}`f`
in its domain. -/
theorem inner_negLaplacian_self_nonneg (f : (negLaplacian I M).domain) :
    0 ≤ ⟪negLaplacian I M f, (f : Lp ℝ 2 (riemannianVolume I M))⟫_ℝ := by
  obtain ⟨w, hw, hD⟩ := exists_dirichletForm_eq_inner_negLaplacian f
  rw [← hw, ← hD]
  exact dirichletForm_self_nonneg w

/-- *The eigenvectors of the Laplacian are the weak eigenfunctions.* {lean}`f` lies in the domain of
$`\Delta^+` with $`\Delta^+ f = \mu f` exactly when {lean}`f` is the value of a weak
{lean}`μ`-eigenfunction $`w \in H^1(M)`. -/
theorem exists_negLaplacian_apply_eq_smul_iff {μ : ℝ} {f : Lp ℝ 2 (riemannianVolume I M)} :
    (∃ hf : f ∈ (negLaplacian I M).domain, negLaplacian I M ⟨f, hf⟩ = μ • f) ↔
      ∃ w ∈ weakEigenspace I M μ, toLp w = f := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph, mem_graph_negLaplacian_iff]
  refine exists_congr fun w ↦ ⟨fun ⟨hw, hD⟩ ↦ ⟨mem_weakEigenspace_iff.2 fun v ↦ ?_, hw⟩,
    fun ⟨hμ, hw⟩ ↦ ⟨hw, fun v ↦ ?_⟩⟩
  · rw [hD, ← hw, real_inner_smul_left]
  · rw [mem_weakEigenspace_iff.1 hμ, ← hw, real_inner_smul_left]

/-- The constant functions lie in the kernel of the Laplacian. -/
theorem mem_graph_negLaplacian_smul_toLp_ofSmooth_one (c : ℝ) :
    (c • toLp (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)), 0) ∈ (negLaplacian I M).graph := by
  refine mem_graph_negLaplacian_iff.2 ⟨c • ofSmooth 1, by rw [map_smul], fun v ↦ ?_⟩
  rw [inner_zero_left, map_smul]
  simp [dirichletForm_comm (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) v]

section Boundaryless

variable [I.Boundaryless]

/-- *The Laplacian has compact resolvent*, by the Rellich–Kondrachov theorem. -/
theorem hasCompactResolvent_negLaplacian : (negLaplacian I M).HasCompactResolvent :=
  isCoercive_innerSL.hasCompactResolvent_formOperator isCompactOperator_toLp denseRange_toLp

section Connected

variable [PreconnectedSpace M]

/-- *The kernel of the Laplacian consists of the constants.* On a closed connected manifold,
{lean}`f` lies in the domain of $`\Delta^+` with $`\Delta^+ f = 0` exactly when {lean}`f` is the
value of a constant function. -/
theorem exists_negLaplacian_apply_eq_zero_iff {f : Lp ℝ 2 (riemannianVolume I M)} :
    (∃ hf : f ∈ (negLaplacian I M).domain, negLaplacian I M ⟨f, hf⟩ = 0) ↔
      ∃ c : ℝ, c • toLp (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) = f := by
  rw [LinearPMap.exists_apply_eq_iff_mem_graph]
  refine ⟨fun h ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ mem_graph_negLaplacian_smul_toLp_ofSmooth_one c⟩
  obtain ⟨w, rfl, hD⟩ := mem_graph_negLaplacian_iff.1 h
  -- Subtract from `w` its mean value `c`; the difference is a weak solution of `Δ⁺ w' = 0` of
  -- integral zero, hence zero by uniqueness of the weak Poisson problem.
  set e := toLp (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) with he_def
  set c := ⟪toLp w, e⟫_ℝ / ‖e‖ ^ 2
  have hmean : ∫ x, toLp (w - c • ofSmooth 1) x ∂riemannianVolume I M = 0 := by
    rw [integral_toLp_eq_inner_toLp_ofSmooth_one]
    rcases eq_or_ne e 0 with he | he
    · simp [← he_def, he]
    · simp [← he_def, he, inner_sub_left, real_inner_smul_left, c]
  have hharm (v : SobolevH1 I M) : dirichletForm (w - c • ofSmooth 1) v =
      ∫ x, (0 : Lp ℝ 2 (riemannianVolume I M)) x * toLp v x ∂riemannianVolume I M := by
    rw [Lp.integral_zero_mul]
    simp [hD, dirichletForm_comm (ofSmooth (1 : C^∞⟮I, M; ℝ⟯)) v]
  have hzero : w - c • ofSmooth (1 : C^∞⟮I, M; ℝ⟯) = 0 :=
    (existsUnique_dirichletForm_eq 0 Lp.integral_coeFn_zero).unique ⟨hmean, hharm⟩
      ⟨by rw [map_zero]; exact Lp.integral_coeFn_zero, fun v ↦ by rw [Lp.integral_zero_mul]; simp⟩
  exact ⟨c, by rw [sub_eq_zero.1 hzero, map_smul]⟩

/-- *The range of the Laplacian consists of the functions of integral zero.* On a closed connected
manifold, $`\Delta^+ f = g` has a solution $`f` in the domain exactly when $`\int g \, dV = 0`. -/
theorem mem_range_negLaplacian_iff {g : Lp ℝ 2 (riemannianVolume I M)} :
    g ∈ LinearMap.range (negLaplacian I M).toFun ↔ ∫ x, g x ∂riemannianVolume I M = 0 := by
  have hinner (w v : SobolevH1 I M) : (dirichletForm w v = ⟪g, toLp v⟫_ℝ) ↔
      dirichletForm w v = ∫ x, g x * toLp v x ∂riemannianVolume I M := by
    simp [L2.inner_def, mul_comm]
  rw [LinearMap.mem_range, ← exists_forall_dirichletForm_eq_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨w, -, hD⟩ := exists_dirichletForm_eq_inner_negLaplacian f
    refine ⟨w, fun v ↦ (hinner w v).1 ?_⟩
    rw [← hf]
    exact hD v
  · rintro ⟨w, hw⟩
    obtain ⟨f, -, hf⟩ := (negLaplacian I M).mem_graph_iff.1
      (mem_graph_negLaplacian_iff.2 ⟨w, rfl, fun v ↦ (hinner w v).2 (hw v)⟩)
    exact ⟨f, hf⟩

end Connected

section C1

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- *The Laplacian represents the Dirichlet form.* For a $`C^1` metric, if the value $`J(w)` of
$`w \in H^1(M)` lies in the domain of $`\Delta^+`, then
$`D(w, v) = \langle \Delta^+ (J(w)), J(v) \rangle_{L^2}` for every $`v \in H^1(M)`. -/
theorem dirichletForm_eq_inner_negLaplacian {w : SobolevH1 I M}
    (hw : toLp w ∈ (negLaplacian I M).domain) (v : SobolevH1 I M) :
    dirichletForm w v = ⟪negLaplacian I M ⟨toLp w, hw⟩, toLp v⟫_ℝ := by
  obtain ⟨w', hw', hD⟩ := exists_dirichletForm_eq_inner_negLaplacian ⟨toLp w, hw⟩
  obtain rfl : w' = w := toLp_injective hw'
  exact hD v

end C1

end Boundaryless

end Closed

/-! ### Naturality under Riemannian isometries -/

section Isometry

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [CompactSpace N] [IsManifold I' 1 N]
  [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I' y)]

/-- Composing with a Riemannian isometry {lean}`Φ` and then with its inverse is the identity on
$`L^2`. -/
private theorem compMeasurePreserving_symm_compMeasurePreserving
    (Φ : RiemannianIsometry I I' M N) (u : Lp ℝ 2 (riemannianVolume I' N)) :
    Lp.compMeasurePreserving Φ.symm Φ.symm.measurePreserving_riemannianVolume
      (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume u) = u :=
  Lp.leftInverse_compMeasurePreserving _ _ (.of_forall Φ.apply_symm_apply) u

variable [IsManifold I ∞ M] [T2Space M] [IsManifold I' ∞ N] [T2Space N]

/-- Composition with a Riemannian isometry $`\Phi : M \to N` maps the graph of $`\Delta^+` on
{lean}`N` into that on {lean}`M`. -/
private theorem mem_graph_negLaplacian_compMeasurePreserving
    (Φ : RiemannianIsometry I I' M N) {f g : Lp ℝ 2 (riemannianVolume I' N)}
    (h : (f, g) ∈ (negLaplacian I' N).graph) :
    (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume g) ∈
        (negLaplacian I M).graph := by
  obtain ⟨w, rfl, hD⟩ := mem_graph_negLaplacian_iff.1 h
  refine mem_graph_negLaplacian_iff.2
    ⟨compRiemannianIsometry Φ w, toLp_compRiemannianIsometry Φ w, fun v ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (compRiemannianIsometry Φ).surjective v
  rw [dirichletForm_compRiemannianIsometry, hD, toLp_compRiemannianIsometry]
  exact ((Lp.compMeasurePreservingₗᵢ ℝ Φ Φ.measurePreserving_riemannianVolume).inner_map_map
    g (toLp v)).symm

/-- *The Laplacian is natural under Riemannian isometries.* For a Riemannian isometry
$`\Phi : M \to N`, $`(f \circ \Phi, g \circ \Phi)` lies on the graph of $`\Delta^+` on {lean}`M`
exactly when $`(f, g)` lies on the graph of $`\Delta^+` on {lean}`N`. -/
theorem mem_graph_negLaplacian_compMeasurePreserving_iff (Φ : RiemannianIsometry I I' M N)
    {f g : Lp ℝ 2 (riemannianVolume I' N)} :
    (Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume g) ∈
        (negLaplacian I M).graph ↔ (f, g) ∈ (negLaplacian I' N).graph := by
  refine ⟨fun h ↦ ?_, mem_graph_negLaplacian_compMeasurePreserving Φ⟩
  simpa only [compMeasurePreserving_symm_compMeasurePreserving] using
    mem_graph_negLaplacian_compMeasurePreserving Φ.symm h

/-- A Riemannian isometry $`\Phi : M \to N` preserves the domain of the Laplacian: $`f \circ \Phi`
lies in the domain of $`\Delta^+` on {lean}`M` exactly when {lean}`f` lies in the domain of
$`\Delta^+` on {lean}`N`. -/
theorem compMeasurePreserving_mem_domain_negLaplacian_iff (Φ : RiemannianIsometry I I' M N)
    {f : Lp ℝ 2 (riemannianVolume I' N)} :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f ∈
        (negLaplacian I M).domain ↔ f ∈ (negLaplacian I' N).domain := by
  refine ⟨fun h ↦ ?_, fun h ↦ LinearPMap.mem_domain_of_mem_graph
    (mem_graph_negLaplacian_compMeasurePreserving Φ ((negLaplacian I' N).mem_graph ⟨f, h⟩))⟩
  have hgraph :=
    mem_graph_negLaplacian_compMeasurePreserving Φ.symm ((negLaplacian I M).mem_graph ⟨_, h⟩)
  rw [compMeasurePreserving_symm_compMeasurePreserving] at hgraph
  exact LinearPMap.mem_domain_of_mem_graph hgraph

/-- *Riemannian isometries commute with the Laplacian.* For a Riemannian isometry $`\Phi : M \to N`
and {lean}`f` in the domain of $`\Delta^+` on {lean}`N`,
$`\Delta^+ (f \circ \Phi) = (\Delta^+ f) \circ \Phi`. -/
@[simp]
theorem negLaplacian_compMeasurePreserving (Φ : RiemannianIsometry I I' M N)
    (f : (negLaplacian I' N).domain) :
    negLaplacian I M ⟨Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume f,
        (compMeasurePreserving_mem_domain_negLaplacian_iff Φ).2 f.property⟩ =
      Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume
        (negLaplacian I' N f) :=
  (negLaplacian I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (mem_graph_negLaplacian_compMeasurePreserving Φ ((negLaplacian I' N).mem_graph f)) rfl

/-- *Isometries fixing an element fix its Laplacian.* If a Riemannian isometry {lean}`Φ` of
{lean}`M` fixes {lean}`f` in the domain of $`\Delta^+`, that is $`f \circ \Phi = f`, then it fixes
$`\Delta^+ f`: $`(\Delta^+ f) \circ \Phi = \Delta^+ f`. -/
theorem compMeasurePreserving_negLaplacian_eq_self (Φ : RiemannianIsometry I I M M)
    {f : (negLaplacian I M).domain}
    (hf : Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume
      (f : Lp ℝ 2 (riemannianVolume I M)) = f) :
    Lp.compMeasurePreserving Φ Φ.measurePreserving_riemannianVolume (negLaplacian I M f) =
      negLaplacian I M f := by
  rw [← negLaplacian_compMeasurePreserving Φ f]
  exact congrArg (negLaplacian I M) (Subtype.ext hf)

end Isometry

/-! ### Smooth metrics: the Laplacian on smooth functions -/

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [IsManifold I ∞ M]
  [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- *The Laplacian on smooth functions.* For a smooth metric, the value of every smooth function
{lean}`u` lies in the domain of $`\Delta^+`, and $`\Delta^+ u = -\Delta u`, where
$`\Delta = \operatorname{div} \operatorname{grad}` is the Laplace–Beltrami operator. -/
theorem mem_graph_negLaplacian_toLp_ofSmooth (u : C^∞⟮I, M; ℝ⟯) :
    (toLp (ofSmooth u), -toLp (ofSmooth (smoothLaplaceBeltrami I M u))) ∈
      (negLaplacian I M).graph := by
  refine mem_graph_negLaplacian_iff.2 ⟨ofSmooth u, rfl, fun v ↦ ?_⟩
  rw [dirichletForm_comm, dirichletForm_ofSmooth_right, inner_neg_left, real_inner_comm,
    inner_toLp_ofSmooth_right, ← integral_neg]
  simp

/-- For a smooth metric, the value of every smooth function lies in the domain of $`\Delta^+`. -/
theorem toLp_ofSmooth_mem_domain_negLaplacian (u : C^∞⟮I, M; ℝ⟯) :
    toLp (ofSmooth u) ∈ (negLaplacian I M).domain :=
  LinearPMap.mem_domain_of_mem_graph (mem_graph_negLaplacian_toLp_ofSmooth u)

/-- For a smooth metric, $`\Delta^+ u = -\Delta u` for every smooth function {lean}`u`, where
$`\Delta = \operatorname{div} \operatorname{grad}` is the Laplace–Beltrami operator. -/
theorem negLaplacian_toLp_ofSmooth (u : C^∞⟮I, M; ℝ⟯) :
    negLaplacian I M ⟨toLp (ofSmooth u), toLp_ofSmooth_mem_domain_negLaplacian u⟩ =
      -toLp (ofSmooth (smoothLaplaceBeltrami I M u)) :=
  (negLaplacian I M).mem_graph_snd_inj (LinearPMap.mem_graph _ _)
    (mem_graph_negLaplacian_toLp_ofSmooth u) rfl

/-- *The domain of the Laplacian lies in $`H^2`.* For a smooth metric, every {lean}`f` in the domain
of $`\Delta^+` has square-integrable second weak derivatives near every point of {lean}`M`: for
every $`p \in M` there are a linear identification $`L` of the model space with $`\mathbb{R}^n`, an
open neighbourhood $`\Omega` of $`L(\varphi(p))` in $`\mathbb{R}^n`, where
$`\varphi = \operatorname{extChartAt}(I, p)`, on which $`\varphi^{-1} \circ L^{-1}` is defined, and
an element of $`W^{2,2}(\Omega)` whose value is $`f \circ \varphi^{-1} \circ L^{-1}` almost
everywhere on $`\Omega`. -/
theorem exists_wkp_ae_eq_of_mem_domain_negLaplacian {f : Lp ℝ 2 (riemannianVolume I M)}
    (hf : f ∈ (negLaplacian I M).domain) (p : M) :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
      L (extChartAt I p p) ∈ Ω ∧ Set.MapsTo L.symm Ω (extChartAt I p).target ∧
      ∃ u : Wkp volume Ω 2 2, (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        fun y ↦ f ((extChartAt I p).symm (L.symm y)) := by
  obtain ⟨w, rfl, hw⟩ := exists_dirichletForm_eq_inner_negLaplacian ⟨f, hf⟩
  -- `w` weakly solves `Δ⁺w = g` with `g = Δ⁺ f ∈ L²`.
  refine exists_wkp_ae_eq_of_dirichletForm_add_eq (V := 0) continuous_const
    (Lp.memLp (negLaplacian I M ⟨toLp w, hf⟩)) (fun φ ↦ ?_) p
  rw [hw, L2.inner_def]
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
  refine integral_congr_ae ((toLp_ofSmooth_ae_eq φ).mono fun x hx ↦ ?_)
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- *$`H^2` functions lie in the domain of the Laplacian.* For a smooth metric, let $`w \in H^1(M)`
have square-integrable second weak derivatives near every point of {lean}`M`: for every $`p \in M`
there are a linear identification $`L` of the model space with $`\mathbb{R}^n`, an open
neighbourhood $`\Omega` of $`L(\varphi(p))` in $`\mathbb{R}^n`, where
$`\varphi = \operatorname{extChartAt}(I, p)`, and an element of $`W^{2,2}(\Omega)` whose value is
$`w \circ \varphi^{-1} \circ L^{-1}` almost everywhere on $`\Omega`. Then the value of {lean}`w`
lies in the domain of $`\Delta^+`.

Near every point the Dirichlet form $`D(w, \cdot)` is bounded in $`L^2` on smooth functions
supported nearby
({name}`TauCeti.Manifold.SobolevH1.exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq`). A finite
smooth partition of unity subordinate to these neighbourhoods splits every smooth function into such
pieces, so $`D(w, \cdot)` is bounded in $`L^2` on smooth functions, hence on $`H^1(M)` by density.
-/
theorem toLp_mem_domain_negLaplacian_of_forall_exists_wkp {w : SobolevH1 I M}
    (hw : ∀ p : M, ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
      L (extChartAt I p p) ∈ Ω ∧ ∃ u : Wkp volume Ω 2 2,
        (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun y ↦ toLp w ((extChartAt I p).symm (L.symm y))) :
    toLp w ∈ (negLaplacian I M).domain := by
  have hloc (p : M) : ∃ N ∈ nhds p, ∃ C, 0 ≤ C ∧ ∀ Φ : C^∞⟮I, M; ℝ⟯,
      tsupport (Φ : M → ℝ) ⊆ N → |dirichletForm w (ofSmooth Φ)| ≤ C * ‖toLp (ofSmooth Φ)‖ := by
    obtain ⟨L, Ω, hpΩ, u, hu⟩ := hw p
    exact exists_mem_nhds_abs_dirichletForm_le_of_wkp_ae_eq hpΩ hu
  choose N hN C hC hCΦ using hloc
  obtain ⟨ι, _, f, hf⟩ := isCompact_univ.exists_smoothBumpCovering_isSubordinate I fun p _ ↦ hN p
  set ρ := f.toSmoothPartitionOfUnity
  have hρ := hf.toSmoothPartitionOfUnity
  refine mem_domain_negLaplacian_iff.2 ⟨w, rfl, ∑ i, C (f.c i), fun v ↦ ?_⟩
  refine induction_on v (isClosed_le (continuous_abs.comp (dirichletForm w).continuous)
    (continuous_const.mul (continuous_norm.comp toLp.continuous))) fun Φ ↦ ?_
  have hΦ : Φ = ∑ i, ρ i * Φ := ContMDiffMap.ext fun x ↦ by
    have h := congrFun (map_sum ContMDiffMap.coeFnAddMonoidHom (fun i ↦ ρ i * Φ) Finset.univ) x
    simp only [ContMDiffMap.coeFnAddMonoidHom_apply, Finset.sum_apply, ContMDiffMap.coe_mul,
      Pi.mul_apply] at h
    rw [h, ← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (Set.mem_univ x), one_mul]
  calc |dirichletForm w (ofSmooth Φ)| = |∑ i, dirichletForm w (ofSmooth (ρ i * Φ))| := by
        conv_lhs => rw [hΦ, map_sum, map_sum]
    _ ≤ ∑ i, C (f.c i) * ‖toLp (ofSmooth Φ)‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (hCΦ _ _ ((tsupport_mul_subset_left).trans (hρ i))).trans
        (mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_) (hC _))
      filter_upwards [toLp_ofSmooth_ae_eq (ρ i * Φ), toLp_ofSmooth_ae_eq Φ] with x h₁ h₂
      rw [h₁, h₂, ContMDiffMap.coe_mul, Pi.mul_apply, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_of_nonneg (ρ.nonneg i x)).trans_le (ρ.le_one i x))
    _ = (∑ i, C (f.c i)) * ‖toLp (ofSmooth Φ)‖ := (Finset.sum_mul _ _ _).symm

/-- *The domain of the Laplacian is $`H^2`.* For a smooth metric, $`f \in L^2(M)` lies in the domain
of $`\Delta^+` exactly when {lean}`f` is the value of some $`w \in H^1(M)` with square-integrable
second weak derivatives near every point of {lean}`M`: for every $`p \in M` there are a linear
identification $`L` of the model space with $`\mathbb{R}^n`, an open neighbourhood $`\Omega` of
$`L(\varphi(p))` in $`\mathbb{R}^n`, where $`\varphi = \operatorname{extChartAt}(I, p)`, on which
$`\varphi^{-1} \circ L^{-1}` is defined, and an element of $`W^{2,2}(\Omega)` whose value is
$`w \circ \varphi^{-1} \circ L^{-1}` almost everywhere on $`\Omega`. -/
theorem mem_domain_negLaplacian_iff_exists_wkp {f : Lp ℝ 2 (riemannianVolume I M)} :
    f ∈ (negLaplacian I M).domain ↔ ∃ w : SobolevH1 I M, toLp w = f ∧ ∀ p : M,
      ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
        L (extChartAt I p p) ∈ Ω ∧ Set.MapsTo L.symm Ω (extChartAt I p).target ∧
        ∃ u : Wkp volume Ω 2 2, (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          fun y ↦ toLp w ((extChartAt I p).symm (L.symm y)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨w, hwf, hw⟩ ↦ hwf ▸ toLp_mem_domain_negLaplacian_of_forall_exists_wkp
    fun p ↦ (hw p).imp fun _ ⟨Ω, hpΩ, _, hu⟩ ↦ ⟨Ω, hpΩ, hu⟩⟩
  obtain ⟨w, rfl, -⟩ := exists_dirichletForm_eq_inner_negLaplacian ⟨f, hf⟩
  exact ⟨w, rfl, exists_wkp_ae_eq_of_mem_domain_negLaplacian hf⟩

end Smooth

end TauCeti.Manifold.SobolevH1
