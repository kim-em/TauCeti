/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Projected
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The curvature of the projected connection: the Gauss equation

Let $`\nabla` be a smooth connection on a vector bundle $`V` and $`P` a smooth field of projections,
$`P^2 = P`, splitting $`V` into the image $`P V` and the kernel $`(1 - P) V`. The projected
connection $`\nabla^P = \nabla + (\nabla P)(1 - 2P)` ({name}`CovariantDerivative.projected`) is the
direct sum of the connections $`P \circ \nabla` and $`(1 - P) \circ \nabla` induced on the two
summands. This file computes its curvature.

*The Gauss equation.* For $`a` in the image of $`P`, with $`R` the curvature of $`\nabla`,

$`R^P(u, v) a = P (R(u, v) a) + [\nabla_u P, \nabla_v P] a`,

and for $`a` in the kernel of $`P`,

$`R^P(u, v) a = (1 - P)(R(u, v) a) + [\nabla_u P, \nabla_v P] a`

({forward}`CovariantDerivative.curvatureTensor_projected_of_apply_eq_self`,
{forward}`CovariantDerivative.curvatureTensor_projected_of_apply_eq_zero`). So on every vector,

$`R^P(u, v) = P R(u, v) P + (1 - P) R(u, v) (1 - P) + [\nabla_u P, \nabla_v P]`

({forward}`CovariantDerivative.curvatureTensor_projected`). The derivative $`\nabla_u P` exchanges
the two summands, since differentiating $`P^2 = P` gives $`(\nabla_u P) P = (1 - P)(\nabla_u P)`;
the commutator $`[\nabla_u P, \nabla_v P]` therefore preserves them. It is the quadratic term in the
second fundamental forms $`P (\nabla P) (1 - P)` and $`(1 - P) (\nabla P) P` of the two summands, as
in the Gauss equation of a submanifold, and the diagonal blocks $`P R P` and $`(1 - P) R (1 - P)`
are the restrictions of the ambient curvature. The proof applies the second-order computation
$`\nabla^P_u (\nabla^P_Y \sigma) = P (\nabla_u (\nabla_Y \sigma) + (\nabla_u P)(\nabla_{Y(x)} P) \sigma)`
for sections $`\sigma` of the image
({name}`CovariantDerivative.projected_apply_projected_apply_of_apply_eq_self`) to the definition of
the curvature, and the identity $`\nabla^P = \nabla^{1 - P}`
({name}`CovariantDerivative.projected_one_sub`) to the kernel.

*The curvature bound.* For a field of orthogonal projections, the two diagonal blocks are
orthogonal, so if $`|R(u, v) s| \le K |u| |v| |s|` and the operator norm of $`\nabla P` at the point
is at most $`c_1`, then $`|R^P(u, v) s| \le (K + 2 c_1^2) |u| |v| |s|`
({forward}`CovariantDerivative.norm_curvatureTensor_projected_le`). On a symplectic four-manifold,
Taubes splits the positive spinors of the canonical $`\operatorname{Spin}^c` structure into the
canonical line and its complement. The splitting is not parallel when the almost Kähler metric is
not Kähler, and the two components of a solution of the large-parameter Seiberg–Witten equations
satisfy a coupled Ginzburg–Landau system in the projected connection. The bound reduces the
curvature bounds on $`\nabla^P` in Taubes's gradient estimate
({name (scope := "TauCeti.Analysis.PDE.SeibergWitten.LargeParameter.DifferentiatedWeitzenbock")}`TauCeti.SeibergWitten.innerCovariantDerivative_self_add_mul_innerCovariantDerivative_self_le`)
to bounds on the curvature of the spinor connection and on $`\nabla P`.

## Main results

* {forward}`CovariantDerivative.curvatureTensor_projected_of_apply_eq_self`,
  {forward}`CovariantDerivative.curvatureTensor_projected_of_apply_eq_zero`: the Gauss equation on
  the image and on the kernel of $`P`.
* {forward}`CovariantDerivative.curvatureTensor_projected`: the curvature of $`\nabla^P` on every
  vector.
* {forward}`CovariantDerivative.norm_curvatureTensor_projected_le`: the bound
  $`|R^P(u, v) s| \le (K + 2 c_1^2) |u| |v| |s|` for a field of orthogonal projections.

## References

* S. Kobayashi and K. Nomizu, _Foundations of Differential Geometry_, Vol. II, Interscience,
  1969, Chapter VII, §3 (the equations of Gauss and Codazzi for subbundles).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Section 2.
-/

public section

open Bundle FiberBundle
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

section Gauss

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)
include hP hPP

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The Gauss equation for the curvature operator on smooth fields and a smooth section of the
image of {lean}`P`. -/
private theorem curvatureOperator_projected_of_apply_eq_self {X Y : Π x : M, TangentSpace I x}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) {σ : Π x : M, V x} (hσ : CMDiff ∞ (T% σ))
    (hPσ : ∀ y, P y (σ y) = σ y) (x : M) :
    (cov.projected P).curvatureOperator X Y σ x =
      P x (cov.curvatureOperator X Y σ x) +
        (cov.hom cov P x (X x) (cov.hom cov P x (Y x) (σ x)) -
          cov.hom cov P x (Y x) (cov.hom cov P x (X x) (σ x))) := by
  have hPx := hP.mdifferentiable (by simp) x
  rw [curvatureOperator_apply, curvatureOperator_apply,
    cov.projected_apply_projected_apply_of_apply_eq_self hP hPP hσ hPσ hY,
    cov.projected_apply_projected_apply_of_apply_eq_self hP hPP hσ hPσ hX,
    cov.projected_apply_of_apply_eq_self hPσ hPx (hσ.mdifferentiable (by simp) x),
    map_add, map_add, cov.apply_hom_apply_hom_apply_eq_self_of_apply_eq_self hPP hPx _ _ (hPσ x),
    cov.apply_hom_apply_hom_apply_eq_self_of_apply_eq_self hPP hPx _ _ (hPσ x)]
  simp only [map_sub]
  abel

/-- *The Gauss equation on the image of {lean}`P`.* For a smooth field of projections {lean}`P` and
{lean}`a` in the image of {lean}`P`, the curvature of the projected connection is
$`R^P(u, v) a = P (R(u, v) a) + [\nabla_u P, \nabla_v P] a`. -/
theorem curvatureTensor_projected_of_apply_eq_self (x : M) (u v : TangentSpace I x) {a : V x}
    (ha : P x a = a) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      P x (cov.curvatureTensor x u v a) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  obtain ⟨τ, hτ, rfl⟩ := exists_contMDiff_section_eq I F ∞ a
  -- Replace `τ` by its projection `P τ`, a smooth section of the image with the same value at `x`.
  have hσ : CMDiff ∞ (T% fun y ↦ P y (τ y)) := hP.clm_bundle_apply hτ
  have h := curvatureOperator_projected_of_apply_eq_self cov hP hPP hX hY hσ
    (fun y ↦ hPP y (τ y)) x
  rw [← curvatureTensor_apply _ x hX hY hσ, ← curvatureTensor_apply _ x hX hY hσ] at h
  simpa only [ha] using h

/-- *The Gauss equation on the kernel of {lean}`P`.* For a smooth field of projections {lean}`P` and
{lean}`a` in the kernel of {lean}`P`, the curvature of the projected connection is
$`R^P(u, v) a = (1 - P)(R(u, v) a) + [\nabla_u P, \nabla_v P] a`. -/
theorem curvatureTensor_projected_of_apply_eq_zero (x : M) (u v : TangentSpace I x) {a : V x}
    (ha : P x a = 0) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      cov.curvatureTensor x u v a - P x (cov.curvatureTensor x u v a) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have h := cov.curvatureTensor_projected_of_apply_eq_self (P := 1 - P)
    (TauCeti.contMDiff_id_endomorphism.sub_section hP) (fun y a ↦ by simp [hPP]) x u v
    (a := a) (by simp [ha])
  simpa only [projected_one_sub, hom_one_sub, neg_apply, map_neg, neg_neg, Pi.sub_apply,
    Pi.one_apply, sub_apply, one_apply_eq_self, neg_sub_neg] using h

/-- *The curvature of the projected connection.* For a smooth field of projections {lean}`P`,
$`R^P(u, v) = P R(u, v) P + (1 - P) R(u, v) (1 - P) + [\nabla_u P, \nabla_v P]`. -/
theorem curvatureTensor_projected (x : M) (u v : TangentSpace I x) (a : V x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    (cov.projected P).curvatureTensor x u v a =
      P x (cov.curvatureTensor x u v (P x a)) +
        (cov.curvatureTensor x u v (a - P x a) - P x (cov.curvatureTensor x u v (a - P x a))) +
        (cov.hom cov P x u (cov.hom cov P x v a) - cov.hom cov P x v (cov.hom cov P x u a)) := by
  have := ContMDiffCovariantDerivative.projected cov hP
  have h₁ := cov.curvatureTensor_projected_of_apply_eq_self hP hPP x u v (hPP x a)
  have h₂ := cov.curvatureTensor_projected_of_apply_eq_zero hP hPP x u v
    (a := a - P x a) (by rw [map_sub, hPP, sub_self])
  rw [show a = P x a + (a - P x a) by abel, map_add, h₁, h₂]
  simp only [map_sub, add_sub_cancel]
  abel

end Gauss

section Bound

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  (cov : _root_.CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
  {P : Π x : M, V x →L[ℝ] V x}
  (hP : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (P y)))
  (hPP : ∀ y a, P y (P y a) = P y a)

include hP hPP in
/-- *The curvature bound for the projected connection.* Let {lean}`P` be a smooth field of
projections, self-adjoint at {lean}`x`. If the curvature of $`\nabla` satisfies
$`|R(u, v) s| \le K |u| |v| |s|` at {lean}`x` and the operator norm of $`\nabla P` at {lean}`x` is
at most {lean}`c₁`, then the curvature of the projected connection satisfies
$`|R^P(u, v) s| \le (K + 2 c_1^2) |u| |v| |s|` at {lean}`x`. -/
theorem norm_curvatureTensor_projected_le {x : M}
    (hPadj : ∀ a b, inner ℝ (P x a) b = inner ℝ a (P x b)) {K c₁ : ℝ}
    (hR : ∀ u v s, ‖cov.curvatureTensor x u v s‖ ≤ K * ‖u‖ * ‖v‖ * ‖s‖)
    (hP₁ : ‖cov.hom cov P x‖ ≤ c₁) (u v : TangentSpace I x) (s : V x) :
    haveI := ContMDiffCovariantDerivative.projected cov hP
    ‖(cov.projected P).curvatureTensor x u v s‖ ≤ (K + 2 * c₁ ^ 2) * ‖u‖ * ‖v‖ * ‖s‖ := by
  have := ContMDiffCovariantDerivative.projected cov hP
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [cov.curvatureTensor_projected hP hPP]
  set R := cov.curvatureTensor x u v
  set A := cov.hom cov P x
  set t := K * ‖u‖ * ‖v‖
  have ht : 0 ≤ t := by
    by_contra! h
    nlinarith [hR u v s, norm_nonneg (R s), norm_pos_iff.2 hs0]
  -- `P` is a self-adjoint projection, so `P b ⟂ c - P c` and `|b|² = |P b|² + |b - P b|²`.
  have horth (b c : V x) : inner ℝ (P x b) (c - P x c) = 0 := by
    rw [hPadj, map_sub, hPP, sub_self, inner_zero_right]
  have hsq (b : V x) : ‖b‖ ^ 2 = ‖P x b‖ ^ 2 + ‖b - P x b‖ ^ 2 := by
    rw [sq, sq, sq, ← norm_add_sq_eq_norm_sq_add_norm_sq_real (horth b b), add_sub_cancel]
  have hle (b : V x) : ‖P x b‖ ≤ ‖b‖ ∧ ‖b - P x b‖ ≤ ‖b‖ := by
    have := hsq b
    constructor <;> nlinarith [norm_nonneg b, norm_nonneg (P x b), norm_nonneg (b - P x b)]
  -- The diagonal blocks `P R P s` and `(1 - P) R (1 - P) s` are orthogonal, each bounded by
  -- `t = K |u| |v|` times the norm of the corresponding component of `s`, so their sum is bounded
  -- by `t |s|`.
  set y₁ := P x (R (P x s))
  set y₂ := R (s - P x s) - P x (R (s - P x s))
  have h₁ : ‖y₁‖ ≤ t * ‖P x s‖ := (hle _).1.trans (hR u v _)
  have h₂ : ‖y₂‖ ≤ t * ‖s - P x s‖ := (hle _).2.trans (hR u v _)
  have hy : ‖y₁ + y₂‖ ^ 2 ≤ (t * ‖s‖) ^ 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real (horth (R (P x s)) (R (s - P x s))),
      mul_pow, hsq s]
    nlinarith [mul_le_mul h₁ h₁ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _)),
      mul_le_mul h₂ h₂ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))]
  have hy₁₂ : ‖y₁ + y₂‖ ≤ t * ‖s‖ :=
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).1 hy
  -- The commutator `[∇_u P, ∇_v P] s` is bounded by `2 c₁² |u| |v| |s|`.
  have hAA (w w' : TangentSpace I x) : ‖A w (A w' s)‖ ≤ c₁ ^ 2 * ‖w‖ * ‖w'‖ * ‖s‖ := by
    have hc₁ : 0 ≤ c₁ := (ContinuousLinearMap.opNorm_nonneg _).trans hP₁
    calc ‖A w (A w' s)‖ ≤ ‖A‖ * ‖w‖ * ‖A w' s‖ := A.le_opNorm₂ _ _
      _ ≤ c₁ * ‖w‖ * (c₁ * ‖w'‖ * ‖s‖) := by
        gcongr
        exact (A.le_opNorm₂ _ _).trans (by gcongr)
      _ = c₁ ^ 2 * ‖w‖ * ‖w'‖ * ‖s‖ := by ring
  calc ‖y₁ + y₂ + (A u (A v s) - A v (A u s))‖
      ≤ ‖y₁ + y₂‖ + (‖A u (A v s)‖ + ‖A v (A u s)‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ t * ‖s‖ + (c₁ ^ 2 * ‖u‖ * ‖v‖ * ‖s‖ + c₁ ^ 2 * ‖v‖ * ‖u‖ * ‖s‖) := by
        gcongr
        exacts [hAA u v, hAA v u]
    _ = (K + 2 * c₁ ^ 2) * ‖u‖ * ‖v‖ * ‖s‖ := by ring

end Bound

end CovariantDerivative
