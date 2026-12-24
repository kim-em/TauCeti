/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ContinuousAlternatingMap
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.HermitianPart
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
import TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The rough Laplacian of a two-form and of its skew endomorphism

Let $`V` be a Riemannian vector bundle with a metric connection $`\nabla`, let $`\varphi` be a field
of real two-forms on $`V`, and let $`K` be the field of endomorphisms metric-dual to it,
$`\varphi(u, w) = \langle K(u), w \rangle`; then $`K` is skew-adjoint
({name}`ContinuousAlternatingMap.inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner`, in
{module}`TauCeti.Analysis.InnerProductSpace.AlternatingForm.SkewEndomorphism`). On an almost
Hermitian manifold with $`V` the tangent bundle and $`\varphi = F` the real curvature form of a
connection on a line bundle, $`K` is the skew endomorphism of $`F`, and the Hermitian part
$`B(v, w) = (F(v, J(w)) + F(w, J(v))) / 2` of $`F` is the symmetric endomorphism $`-(J K + K J) / 2`
of
{module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.HermitianPart`.

Since the metric is parallel, the identification $`\varphi \leftrightarrow K` commutes with
covariant differentiation. For the connections induced on two-forms
({name}`CovariantDerivative.continuousAlternatingMap`) and on endomorphisms
({name}`CovariantDerivative.hom`):

* $`(\nabla_a \varphi)(u, w) = \langle (\nabla_a K)(u), w \rangle`
  ({name}`CovariantDerivative.IsMetricCompatible.continuousAlternatingMap_apply_eq_inner_hom_apply`,
  in {module}`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.EndomorphismForm`);
* $`\nabla^2 \varphi(a, v)(u, w) = \langle \nabla^2 K(a, v)(u), w \rangle` for any connection on the
  tangent bundle ({name}`CovariantDerivative.IsMetricCompatible`.
  {forward (full := CovariantDerivative.IsMetricCompatible.secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner)}`secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner`);
* $`(\nabla^*\nabla \varphi)(u, w) = \langle (\nabla^*\nabla K)(u), w \rangle`
  ({forward}`CovariantDerivative.IsMetricCompatible.roughLaplacian_continuousAlternatingMap_apply_eq_inner`).

For a skew-adjoint $`J` the Hermitian part of $`K` is read off $`\varphi` along $`J`,
$`-\langle (J K + K J)(u), u \rangle / 2 = \varphi(u, J(u))`
({name}`ContinuousAlternatingMap.neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons`), and
likewise for $`\nabla\cdot\nabla K` and $`\nabla\cdot\nabla\varphi`. So Hamilton's maximum principle
for the Hermitian part with a non-parallel $`J`
({name}`CovariantDerivative.IsMetricCompatible.forall_le_neg_inner_comp_add_comp_apply_self_div_two`)
can be stated with the rough Laplacian of the form itself: if at every unit vector $`v` minimizing
$`\varphi(w, J w)` over all unit vectors $`w` of the bundle, with value below $`-C`,

$`|\nabla^*\nabla J|\,|K| + 2 n\,|\nabla J|\,|\nabla K| < (\nabla^*\nabla \varphi)(v, J(v))`,

then $`\varphi(u, J(u)) \ge -C |u|^2` everywhere
({forward}`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`). In Taubes's
analysis of the large-parameter Seiberg–Witten equations on a symplectic four-manifold, the
curvature equation computes $`(\nabla\cdot\nabla F)(v, J(v))` through the Weitzenböck formula for
closed two-forms
({name (scope := "TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.ClosedTwoForm")}`CovariantDerivative.roughLaplacian_continuousAlternatingMap_apply_of_mextDeriv_eq_zero`),
and this lower bound on $`F(u, J(u))` is the Hermitian curvature theorem.

## Main results

* {forward}`CovariantDerivative.IsMetricCompatible.roughLaplacian_continuousAlternatingMap_apply_eq_inner`:
  the rough Laplacian of a two-form is that of its skew endomorphism.
* {forward}`CovariantDerivative.IsMetricCompatible.forall_le_apply_vecCons_self_apply`: Hamilton's
  maximum principle for $`\varphi(\cdot, J \cdot)`, with hypothesis on
  $`(\nabla\cdot\nabla\varphi)(v, J(v))`.

## References

* R. S. Hamilton, _Four-manifolds with positive curvature operator_, J. Differential Geom. 24
  (1986), 153–179, Section 4 (the maximum principle for symmetric tensors).
* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, Proposition 3.4.
-/

public section

open Bundle FiberBundle Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative.IsMetricCompatible

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I 1 F V]
  {cov : _root_.CovariantDerivative I F V}
  {φ : Π x : M, V x [⋀^Fin 2]→L[ℝ] ℝ} {K : Π x : M, V x →L[ℝ] V x}

/-- *The second covariant derivative of a two-form is that of its skew endomorphism.* For a smooth
metric connection $`\nabla` on a Riemannian bundle {lean}`V`, any connection $`\nabla^T` on the
tangent bundle, and smooth fields of two-forms {lean}`φ` and endomorphisms {lean}`K` with
$`\varphi(u, w) = \langle K(u), w \rangle`, the second covariant derivatives satisfy
$`\nabla^2 \varphi(a, v)(u, w) = \langle \nabla^2 K(a, v)(u), w \rangle`. -/
theorem secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner
    (hcov : cov.IsMetricCompatible) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) (a v : TangentSpace I x) (u w : V x) :
    (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).secondCovariantDerivative covT φ x a v
        ![u, w] =
      ⟪(cov.hom cov).secondCovariantDerivative covT K x a v u, w⟫ := by
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hφY := (contMDiff_continuousAlternatingMap cov (trivial ℝ) hφ).clm_bundle_apply hY
  have hKY := (cov.hom cov).contMDiff_apply hY hK
  have hrelY (y : M) (u w : V y) :
      cov.continuousAlternatingMap (Fin 2) (trivial ℝ) φ y (Y y) ![u, w] =
        ⟪cov.hom cov K y (Y y) u, w⟫ :=
    hcov.continuousAlternatingMap_apply_eq_inner_hom_apply ((hK y).mdifferentiableAt (by simp))
      ((hφ y).mdifferentiableAt (by simp)) (.of_forall hrel) (Y y) u w
  rw [secondCovariantDerivative_apply _ covT hφ x hY a,
    secondCovariantDerivative_apply _ covT hK x hY a]
  simp only [sub_apply, inner_sub_left]
  rw [hcov.continuousAlternatingMap_apply_eq_inner_hom_apply ((hKY x).mdifferentiableAt (by simp))
      ((hφY x).mdifferentiableAt (by simp)) (.of_forall hrelY) a u w,
    hcov.continuousAlternatingMap_apply_eq_inner_hom_apply ((hK x).mdifferentiableAt (by simp))
      ((hφ x).mdifferentiableAt (by simp)) (.of_forall hrel) (covT Y x a) u w]

/-- *The rough Laplacian of a two-form is that of its skew endomorphism.* For a smooth metric
connection $`\nabla` on a Riemannian bundle {lean}`V` over a Riemannian manifold, any connection
$`\nabla^T` on the tangent bundle, and smooth fields of two-forms {lean}`φ` and endomorphisms
{lean}`K` with $`\varphi(u, w) = \langle K(u), w \rangle`, the rough Laplacians satisfy
$`(\nabla^*\nabla \varphi)(u, w) = \langle (\nabla^*\nabla K)(u), w \rangle`. -/
theorem roughLaplacian_continuousAlternatingMap_apply_eq_inner
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (hcov : cov.IsMetricCompatible) [ContMDiffCovariantDerivative cov ∞]
    (covT : _root_.CovariantDerivative I E (TangentSpace I : M → Type _))
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (x : M) (u w : V x) :
    (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian covT φ x ![u, w] =
      ⟪(cov.hom cov).roughLaplacian covT K x u, w⟫ := by
  set b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [roughLaplacian_eq_sum _ covT φ x b, roughLaplacian_eq_sum _ covT K x b]
  simp only [neg_apply, sum_apply, inner_neg_left, sum_inner,
    secondCovariantDerivative_continuousAlternatingMap_apply_eq_inner hcov covT hrel hφ hK]

end Derivative

section MaximumPrinciple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [I.Boundaryless] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {φ : Π x : M, V x [⋀^Fin 2]→L[ℝ] ℝ} {J K : Π x : M, V x →L[ℝ] V x}

/-- *Hamilton's maximum principle for $`\varphi(\cdot, J \cdot)` with a non-parallel {lean}`J`.* On
a compact boundaryless Riemannian manifold of dimension $`n`, let {lean}`V` be a Riemannian bundle
with a metric connection in which every vector extends to a smooth section parallel at its base
point, such as the tangent bundle with the Levi-Civita connection. Let {lean}`J` be a smooth
skew-adjoint endomorphism field and {lean}`φ` a smooth field of two-forms with smooth skew
endomorphism {lean}`K`, $`\varphi(u, w) = \langle K(u), w \rangle`. Suppose that at every unit
vector $`v \in V x` minimizing $`\varphi(w, J w)` over all unit vectors $`w` of the bundle, with
value below $`-C`, the rough Laplacian of {lean}`φ` dominates the terms with derivatives of
{lean}`J`:
$`|\nabla^*\nabla J|\,|K| + 2 n\,|\nabla J|\,|\nabla K| < (\nabla^*\nabla \varphi)(v, J(v))`. Then
$`-C |u|^2 \le \varphi(u, J(u))` for every {lean}`u`. -/
theorem forall_le_apply_vecCons_self_apply (hcov : cov.IsMetricCompatible)
    (hrel : ∀ y (u w : V y), φ y ![u, w] = ⟪K y u, w⟫)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, F [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (F [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun z ↦ V z [⋀^Fin 2]→L[ℝ] Trivial M ℝ z) y (φ y)))
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (J y)))
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun z ↦ V z →L[ℝ] V z) y (K y)))
    (hJs : ∀ x (u w : V x), ⟪J x u, w⟫ = -⟪u, J x w⟫)
    (hpar : ∀ x (v : V x), ∃ s : Π y : M, V y, CMDiff ∞ (T% s) ∧ s x = v ∧ cov s x = 0)
    {C : ℝ} (hΔ : ∀ x (v : V x), ‖v‖ = 1 →
      (∀ y (w : V y), ‖w‖ = 1 → φ x ![v, J x v] ≤ φ y ![w, J y w]) →
      φ x ![v, J x v] < -C →
      ‖(cov.hom cov).roughLaplacian (leviCivitaConnection I M) J x‖ * ‖K x‖ +
          2 * finrank ℝ E * ‖cov.hom cov J x‖ * ‖cov.hom cov K x‖ <
        (cov.continuousAlternatingMap (Fin 2) (trivial ℝ)).roughLaplacian
          (leviCivitaConnection I M) φ x ![v, J x v])
    (x : M) : ∀ u : V x, -C * ‖u‖ ^ 2 ≤ φ x ![u, J x u] := by
  intro u
  have hB (y : M) (w : V y) :
      -⟪((J y).comp (K y) + (K y).comp (J y)) w, w⟫ / 2 = φ y ![w, J y w] :=
    (φ y).neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons (hrel y) (hJs y) w
  refine (hcov.forall_le_neg_inner_comp_add_comp_apply_self_div_two hJ hK hJs
    (fun y ↦ (φ y).inner_apply_eq_neg_inner_apply_of_apply_vecCons_eq_inner (hrel y)) hpar
    (fun x v hv hmin hlt ↦ ?_) x u).trans_eq (hB x u)
  simp only [hB] at hmin hlt
  rw [ContinuousAlternatingMap.neg_inner_comp_add_comp_apply_self_div_two_eq_apply_vecCons _
    (fun p q ↦ roughLaplacian_continuousAlternatingMap_apply_eq_inner hcov
      (leviCivitaConnection I M) hrel hφ hK x p q) (hJs x)]
  exact hΔ x v hv hmin hlt

end MaximumPrinciple

end CovariantDerivative.IsMetricCompatible
