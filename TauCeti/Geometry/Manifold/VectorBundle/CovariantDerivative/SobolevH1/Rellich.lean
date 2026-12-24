/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SobolevH1
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Rellich
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.MeasureTheory.Integral.ContinuousMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The Rellich–Kondrachov theorem for sections of a vector bundle

Let $`V` be a smooth real vector bundle of finite rank with a smooth fibre metric over a compact
manifold $`M` without boundary with a smooth Riemannian metric, and let $`\nabla` be a smooth
connection on $`V` compatible with the metric, with its Sobolev space $`H^1(V)`
({name}`CovariantDerivative.SobolevH1`). This file proves that the value map
$`J : H^1(V) \to L^2(V)` is a compact operator
({forward}`CovariantDerivative.SobolevH1.isCompactOperator_toLp`): a bounded sequence in $`H^1(V)`
has a subsequence converging in $`L^2(V)`. It is the bundle version of the scalar theorem
{name}`TauCeti.Manifold.SobolevH1.isCompactOperator_toLp`, from which it is deduced.

Compactness of $`J` is what makes the operators built on $`H^1(V)` by Lax–Milgram, such as the rough
Laplacian $`\nabla^*\nabla` of
{name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.SelfAdjoint")}`CovariantDerivative.SobolevH1.roughLaplacian`,
have compact resolvent, and so gives their eigensection expansions.

## The argument

Pairing a section with a fixed smooth section $`s` reduces the bundle to functions. For smooth
$`\sigma`, metric compatibility gives
$`d\langle \sigma, s \rangle = \langle \nabla\sigma, s \rangle + \langle \sigma, \nabla s \rangle`,
so the $`H^1` norm of the function $`\langle \sigma, s \rangle` is bounded by a multiple of the
$`H^1` norm of $`\sigma`; the pointwise estimate is
{name}`CovariantDerivative.IsMetricCompatible.norm_sq_mgradient_inner_le`. Hence
$`\sigma \mapsto \langle \sigma, s \rangle` extends to a continuous linear map $`H^1(V) \to H^1(M)`,
and its composite with the compact value map $`H^1(M) \to L^2(M)` is compact.

A finite Parseval frame of smooth sections $`s_k` ({name}`IsCompact.exists_sum_inner_smul_apply_eq`)
sees the whole fibre: $`\|v\|^2 = \sum_k \langle v, s_k(x) \rangle^2` for every $`v \in V_x`. So the
$`L^2` norm of a section is dominated by the $`L^2` norms of the functions
$`\langle \sigma, s_k \rangle`, first for smooth sections and then on all of $`H^1(V)` by density,
and an operator dominated by finitely many compact operators is compact
({name}`IsCompactOperator.of_norm_le_mul_sum`).

## Main results

* {forward}`CovariantDerivative.SobolevH1.isCompactOperator_toLp`: *Rellich–Kondrachov*, the value
  map $`H^1(V) \to L^2(V)` is compact.

## References

* T. Aubin, _Some Nonlinear Problems in Riemannian Geometry_, Springer (1998), Theorem 2.34.
* H. B. Lawson, Jr. and M.-L. Michelsohn, _Spin Geometry_, Princeton University Press, 1989,
  Chapter III, §2 (Rellich's lemma for sections of vector bundles).
-/

public section

open Bundle MeasureTheory Set TauCeti
open scoped ContDiff Manifold InnerProductSpace Topology

noncomputable section

namespace CovariantDerivative.SobolevH1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] {cov : CovariantDerivative I F V}

/-! ### Pairing with a fixed smooth section -/

/-- The fibre inner product {lean}`fun x ↦ ⟪σ x, s x⟫_ℝ` of two smooth sections, as a smooth
function. -/
private def innerSmooth (s σ : Cₛ^∞⟮I; F, V⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ ⟪σ x, s x⟫_ℝ, σ.contMDiff.inner_bundle s.contMDiff⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] in
private theorem innerSmooth_apply (s σ : Cₛ^∞⟮I; F, V⟯) (x : M) :
    innerSmooth s σ x = ⟪σ x, s x⟫_ℝ :=
  (rfl)

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle F V] [ContMDiffCovariantDerivative cov ∞]

/-- A smooth metric on the tangent bundle is continuous. -/
local instance instIsContinuousRiemannianBundleTangentSpaceRellich :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Pairing with a fixed smooth section {lean}`s`, from smooth sections to $`H^1(M)`. -/
private def innerSmoothL (s : Cₛ^∞⟮I; F, V⟯) :
    Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] TauCeti.Manifold.SobolevH1 I M where
  toFun σ := TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ)
  map_add' σ τ := by
    rw [← map_add]
    congr 1
    ext x
    simp [innerSmooth_apply, inner_add_left]
  map_smul' c σ := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x
    simp [innerSmooth_apply, real_inner_smul_left]

omit [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I] [SecondCountableTopology M]
  [IsContinuousRiemannianBundle F V] in
private theorem innerSmoothL_apply (s σ : Cₛ^∞⟮I; F, V⟯) :
    innerSmoothL s σ = TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ) :=
  (rfl)

omit [SecondCountableTopology M] in
/-- *The $`H^1` bound for pairing with a smooth section.* If $`|s|^2 \le C` and
$`|\nabla s|^2 \le C` everywhere, then
$`\|\langle \sigma, s \rangle\|^2_{H^1(M)} \le 5 C \|\sigma\|^2_{H^1(V)}` for every smooth section
{lean}`σ`. -/
private theorem norm_innerSmoothL_sq_le (hcov : cov.IsMetricCompatible)
    {s : Cₛ^∞⟮I; F, V⟯} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, ‖s x‖ ^ 2 ≤ C ∧ cov.innerCovariantDerivative s s x ≤ C) (σ : Cₛ^∞⟮I; F, V⟯) :
    ‖innerSmoothL s σ‖ ^ 2 ≤ 5 * C * ‖ofSmooth cov σ‖ ^ 2 := by
  -- The pointwise bound on the function `⟪σ, s⟫` and its gradient.
  have hpt (x : M) : innerSmooth s σ x ^ 2 +
      ‖TauCeti.Manifold.mgradient I (innerSmooth s σ) x‖ ^ 2 ≤
      5 * C * (‖σ x‖ ^ 2 + cov.innerCovariantDerivative σ σ x) := by
    have hval := real_inner_mul_inner_self_le (σ x) (s x)
    simp only [real_inner_self_eq_norm_sq] at hval
    have hgrad : ‖TauCeti.Manifold.mgradient I (innerSmooth s σ) x‖ ^ 2 ≤
        2 * ‖s x‖ ^ 2 * cov.innerCovariantDerivative σ σ x +
          2 * ‖σ x‖ ^ 2 * cov.innerCovariantDerivative s s x :=
      hcov.norm_sq_mgradient_inner_le ((σ.contMDiff x).mdifferentiableAt (by simp))
        ((s.contMDiff x).mdifferentiableAt (by simp))
    rw [innerSmooth_apply, sq]
    nlinarith [mul_le_mul_of_nonneg_left (hC x).1 (sq_nonneg ‖σ x‖),
      mul_le_mul_of_nonneg_left (hC x).2 (sq_nonneg ‖σ x‖),
      mul_le_mul_of_nonneg_right (hC x).1 (cov.innerCovariantDerivative_self_nonneg σ x),
      mul_nonneg hC0 (sq_nonneg ‖σ x‖),
      mul_nonneg hC0 (cov.innerCovariantDerivative_self_nonneg σ x)]
  -- Integrate it.
  rw [innerSmoothL_apply, TauCeti.Manifold.SobolevH1.norm_ofSmooth_sq, norm_ofSmooth_sq]
  exact integral_add_integral_le_mul_of_forall_le ((map_continuous (innerSmooth s σ)).pow 2)
    (TauCeti.Manifold.continuous_norm_sq_mgradient
      ((innerSmooth s σ).contMDiff.of_le (by simp)))
    ((σ.contMDiff.continuous.inner_bundle σ.contMDiff.continuous).congr
      fun x ↦ real_inner_self_eq_norm_sq _)
    (cov.contMDiff_innerCovariantDerivative σ.contMDiff σ.contMDiff).continuous hpt

omit [SecondCountableTopology M] in
/-- *Pairing with a smooth section is bounded in $`H^1`.* For a metric connection and a fixed smooth
section {lean}`s`, the $`H^1(M)` norm of $`\langle \sigma, s \rangle` is bounded by a multiple of
the $`H^1(V)` norm of $`\sigma`. -/
private theorem exists_norm_innerSmoothL_le (hcov : cov.IsMetricCompatible)
    (s : Cₛ^∞⟮I; F, V⟯) :
    ∃ C, ∀ σ : Cₛ^∞⟮I; F, V⟯, ‖innerSmoothL s σ‖ ≤ C * ‖ofSmooth cov σ‖ := by
  obtain ⟨C, hC0, hC⟩ := cov.exists_norm_sq_le_and_innerCovariantDerivative_self_le s.contMDiff
  refine ⟨Real.sqrt (5 * C), fun σ ↦ ?_⟩
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact norm_innerSmoothL_sq_le hcov hC0 hC σ

/-- Pairing with a fixed smooth section {lean}`s`, extended to $`H^1(V) \to H^1(M)`. -/
private def innerL (s : Cₛ^∞⟮I; F, V⟯) : cov.SobolevH1 →L[ℝ] TauCeti.Manifold.SobolevH1 I M :=
  (innerSmoothL s).extendOfNorm (ofSmooth cov)

omit [SecondCountableTopology M] in
private theorem innerL_ofSmooth (hcov : cov.IsMetricCompatible)
    (s σ : Cₛ^∞⟮I; F, V⟯) :
    innerL (cov := cov) s (ofSmooth cov σ) =
      TauCeti.Manifold.SobolevH1.ofSmooth (innerSmooth s σ) :=
  LinearMap.extendOfNorm_eq (denseRange_ofSmooth cov) (exists_norm_innerSmoothL_le hcov s) σ

/-! ### Rellich–Kondrachov -/

/-- *The Rellich–Kondrachov theorem for sections.* For a smooth metric connection $`\nabla` on a
smooth vector bundle {lean}`V` with a smooth fibre metric over a compact manifold without boundary
with a smooth Riemannian metric, the value map $`H^1(V) \to L^2(V)` is a compact operator: every
bounded sequence in $`H^1(V)` has a subsequence converging in $`L^2(V)`. -/
theorem isCompactOperator_toLp [I.Boundaryless] [T2Space M] (hcov : cov.IsMetricCompatible) :
    IsCompactOperator (toLp cov) := by
  -- A finite Parseval frame `sₖ`: `v = ∑ₖ ⟪sₖ(y), v⟫ sₖ(y)`, so `‖v‖² = ∑ₖ ⟪v, sₖ(y)⟫²`.
  obtain ⟨N, s, -, hs₀⟩ := isCompact_univ.exists_sum_inner_smul_apply_eq (I := I) (n := ∞)
    (F := F) (V := V)
  let ι := Fin N
  have hs (y : M) (v : V y) : ‖v‖ ^ 2 ≤ ∑ k, ⟪v, s k y⟫_ℝ ^ 2 := by
    have h := congrArg (fun w ↦ ⟪w, v⟫_ℝ) (hs₀ y (mem_univ y) v)
    simp only [sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    rw [← h]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm, sq]).le
  let K : ι → cov.SobolevH1 →L[ℝ] Lp ℝ 2 (riemannianVolume I M) := fun k ↦
    TauCeti.Manifold.SobolevH1.toLp.comp (innerL (s k))
  have hK (k : ι) : IsCompactOperator (K k) :=
    TauCeti.Manifold.SobolevH1.isCompactOperator_toLp.comp_clm _
  -- The `L²` norm is dominated by the `L²` norms of the pairings, first on smooth sections.
  have hsq (w : cov.SobolevH1) : ‖toLp cov w‖ ^ 2 ≤ ∑ k, ‖K k w‖ ^ 2 := by
    induction w using induction_on with
    | hp =>
      exact isClosed_le ((toLp cov).continuous.norm.pow 2)
        (continuous_finsetSum _ fun k _ ↦ (K k).continuous.norm.pow 2)
    | h σ =>
      have hcont (k : ι) : Continuous fun x ↦ ⟪σ x, s k x⟫_ℝ ^ 2 :=
        (σ.contMDiff.continuous.inner_bundle (s k).contMDiff.continuous).pow 2
      have hK' (k : ι) : ‖K k (ofSmooth cov σ)‖ ^ 2 =
          ∫ x, ⟪σ x, s k x⟫_ℝ ^ 2 ∂riemannianVolume I M := by
        simp only [K, ContinuousLinearMap.comp_apply, innerL_ofSmooth hcov,
          TauCeti.Manifold.SobolevH1.norm_toLp_ofSmooth_sq, innerSmooth_apply]
      have hσ : ‖toLp cov (ofSmooth cov σ)‖ ^ 2 = ∫ x, ‖σ x‖ ^ 2 ∂riemannianVolume I M := by
        rw [← real_inner_self_eq_norm_sq, inner_toLp_ofSmooth]
        simp only [real_inner_self_eq_norm_sq]
      simp only [hK', hσ]
      rw [← integral_finsetSum _ fun k _ ↦ (hcont k).integrable_of_compactSpace]
      exact integral_mono_of_nonneg (.of_forall fun x ↦ sq_nonneg _)
        (continuous_finsetSum _ fun k _ ↦ hcont k).integrable_of_compactSpace
        (.of_forall fun x ↦ hs x (σ x))
  refine IsCompactOperator.of_norm_le_mul_sum (toLp cov).toLinearMap K hK (C := 1) fun w ↦ ?_
  rw [one_mul, ContinuousLinearMap.coe_coe]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _)
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg _) two_ne_zero).1 ((hsq w).trans ?_)
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _

end CovariantDerivative.SobolevH1
