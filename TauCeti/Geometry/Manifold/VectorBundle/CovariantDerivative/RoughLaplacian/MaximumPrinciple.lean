/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# The squared norm of a section and the maximum principle for the rough Laplacian

Let $`\nabla` be a metric connection on a Riemannian vector bundle $`V` over a Riemannian manifold
$`M`, and let $`\nabla^*\nabla` be its rough Laplacian ({name}`CovariantDerivative.roughLaplacian`),
built with the Levi-Civita connection on the tangent bundle. For a smooth section $`\sigma`, tracing
the Hessian of $`|\sigma|^2` ({name}`CovariantDerivative.IsMetricCompatible.hessian_norm_sq`) gives

$`\Delta |\sigma|^2 = 2 |\nabla\sigma|^2 - 2 \langle \nabla^*\nabla\sigma, \sigma \rangle`,
$`|\nabla\sigma|^2 = \sum_i |\nabla_{e_i} \sigma|^2`

for every orthonormal basis $`e_i` of the tangent space, where
$`\Delta = \operatorname{div} \circ \operatorname{grad}` is
{name}`TauCeti.Manifold.laplaceBeltrami`. With the nonnegative Laplacian $`d\cdot d = -\Delta` this
reads $`(1/2)\, d^*d |\sigma|^2 + |\nabla\sigma|^2 = \langle \nabla^*\nabla\sigma, \sigma \rangle`,
the form in which Weitzenböck formulas are paired with a section.

At a local maximum of $`|\sigma|` on a boundaryless manifold $`\Delta |\sigma|^2 \le 0`, so
$`|\nabla\sigma|^2 \le \langle \nabla^*\nabla\sigma, \sigma \rangle` there. On a compact
boundaryless manifold this bounds every section obeying a pointwise inequality of the form

$`\langle \nabla^*\nabla\sigma, \sigma \rangle + c |\sigma|^4 \le K |\sigma|^2`,   $`c > 0`,

by $`|\sigma|^2 \le \max(0, K / c)`: at a maximum point of $`|\sigma|^2` the left side is at least
$`c |\sigma|^4`. This is the a priori $`C^0` bound for the spinor of a solution of the
Seiberg–Witten equations. There the Weitzenböck formula
$`D_A^* D_A = \nabla_A^*\nabla_A + s / 4 + c(F_A^+) / 2` and the curvature equation turn
$`D_A \psi = 0` into such an inequality, with $`c = 1 / 4` and $`K` controlled by the scalar
curvature $`s` and the perturbation.

For Taubes's large-parameter equations on a symplectic four-manifold the normalized spinor
$`\psi = \alpha u_0 + \beta` satisfies an equation of Ginzburg–Landau type,

$`\nabla^*\nabla\psi + (r / 4) (|\psi|^2 - 1) \psi + \tau = 0`,   $`\tau = (r / 2) \beta + R \psi`,

where $`R` collects the scalar curvature and curvature terms, bounded independently of $`r`. Since
$`\langle \beta, \psi \rangle = |\beta|^2 \ge 0`, the remaining term satisfies
$`\langle \tau, \psi \rangle \ge -K |\psi|^2` with $`K` independent of $`r`, and the maximum
principle gives $`|\alpha|^2 + |\beta|^2 \le 1 + 4 K / r` for $`K \ge 0`.

## Main results

* {forward}`CovariantDerivative.IsMetricCompatible.laplaceBeltrami_norm_sq`:
  $`\Delta |\sigma|^2 = 2 \sum_i |\nabla_{e_i} \sigma|^2 - 2 \langle \nabla^*\nabla\sigma, \sigma \rangle`.
* {forward}`CovariantDerivative.IsMetricCompatible.sum_norm_sq_le_inner_roughLaplacian_of_isLocalMax`:
  at a local maximum of $`|\sigma|`,
  $`\sum_i |\nabla_{e_i} \sigma|^2 \le \langle \nabla^*\nabla\sigma, \sigma \rangle`.
* {forward}`CovariantDerivative.IsMetricCompatible.exists_forall_norm_le_and_inner_roughLaplacian_nonneg`:
  on a compact boundaryless manifold, $`\langle \nabla^*\nabla\sigma, \sigma \rangle \ge 0` at a
  maximum point of $`|\sigma|`.
* {forward}`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_inner_roughLaplacian_add_le`:
  on a compact boundaryless manifold,
  $`\langle \nabla^*\nabla\sigma, \sigma \rangle + c |\sigma|^4 \le K |\sigma|^2` everywhere implies
  $`|\sigma|^2 \le \max(0, K / c)` everywhere.
* {forward}`CovariantDerivative.IsMetricCompatible.norm_sq_le_max_of_roughLaplacian_add_eq_zero`:
  the same bound $`|\sigma|^2 \le \max(0, 1 + K / c)` for a solution of
  $`\nabla^*\nabla\sigma + c (|\sigma|^2 - 1) \sigma + \tau = 0` whose remaining term satisfies
  $`\langle \tau, \sigma \rangle \ge -K |\sigma|^2`.

## References

* P. Petersen, _Riemannian Geometry_, 3rd ed., Springer GTM 171 (2016), Chapter 9 (the Bochner
  technique).
* P. B. Kronheimer and T. S. Mrowka, _The genus of embedded surfaces in the projective plane_,
  Math. Res. Lett. 1 (1994), 797–808 (the pointwise bound on the spinor).
* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Princeton University Press (1996), Chapter 5 (compactness of the moduli space).
* C. H. Taubes, _The Seiberg–Witten invariants and symplectic forms_, Math. Res. Lett. 1 (1994),
  809–822.
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : _root_.CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {σ : Π x : M, V x}

/-- *The Laplacian of the squared norm of a section.* For a metric connection $`\nabla`, a smooth
section {lean}`σ` and an orthonormal basis $`e_i` of the tangent space at {lean}`x`,
$`\Delta |\sigma|^2 = 2 \sum_i |\nabla_{e_i} \sigma|^2 - 2 \langle \nabla^*\nabla\sigma, \sigma \rangle`,
where $`\Delta = \operatorname{div} \circ \operatorname{grad}` is the Laplace–Beltrami operator and
$`\nabla^*\nabla` is the rough Laplacian built with the Levi-Civita connection. -/
theorem laplaceBeltrami_norm_sq (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) (x : M)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    TauCeti.Manifold.laplaceBeltrami I (fun y ↦ ‖σ y‖ ^ 2) x =
      2 * ∑ i, ‖cov σ x (b i)‖ ^ 2 -
        2 * ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ := by
  rw [TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian I _ x b,
    cov.roughLaplacian_eq_sum (leviCivitaConnection I M) σ x b]
  simp only [hcov.hessian_norm_sq hσ x, real_inner_self_eq_norm_sq, inner_neg_left,
    sum_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable [I.Boundaryless]

/-- *The rough Laplacian at a maximum of the norm.* At a local maximum of $`|\sigma|` on a
boundaryless manifold,
$`\sum_i |\nabla_{e_i} \sigma|^2 \le \langle \nabla^*\nabla\sigma, \sigma \rangle` for every
orthonormal basis $`e_i` of the tangent space; in particular
$`\langle \nabla^*\nabla\sigma, \sigma \rangle \ge 0` there. -/
theorem sum_norm_sq_le_inner_roughLaplacian_of_isLocalMax (hcov : cov.IsMetricCompatible)
    (hσ : CMDiff ∞ (T% σ)) {x : M} (hmax : IsLocalMax (fun y ↦ ‖σ y‖) x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ‖cov σ x (b i)‖ ^ 2 ≤ ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x, σ x⟫ := by
  have hsq : ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖σ y‖ ^ 2) x := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact ((hσ.inner_bundle hσ).of_le (by simp)).contMDiffAt
  have hmax2 : IsLocalMax (fun y ↦ ‖σ y‖ ^ 2) x :=
    Filter.Eventually.mono hmax fun _ hy ↦ pow_le_pow_left₀ (norm_nonneg _) hy 2
  have hlap := TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax hsq
    BoundarylessManifold.isInteriorPoint hmax2
  rw [hcov.laplaceBeltrami_norm_sq hσ x b] at hlap
  linarith

/-- *The rough Laplacian at a maximum point of the norm.* On a nonempty compact boundaryless
manifold, $`|\sigma|` attains its maximum at some point $`x_0`, and
$`\langle \nabla^*\nabla\sigma, \sigma \rangle \ge 0` there. -/
theorem exists_forall_norm_le_and_inner_roughLaplacian_nonneg [CompactSpace M] [Nonempty M]
    (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) :
    ∃ x₀, (∀ y, ‖σ y‖ ≤ ‖σ x₀‖) ∧
      0 ≤ ⟪cov.roughLaplacian (leviCivitaConnection I M) σ x₀, σ x₀⟫ := by
  have hcont : Continuous fun y ↦ ‖σ y‖ := by
    have h2 : Continuous fun y ↦ ‖σ y‖ ^ 2 := by
      simpa only [real_inner_self_eq_norm_sq] using (hσ.inner_bundle hσ).continuous
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  have hlap := hcov.sum_norm_sq_le_inner_roughLaplacian_of_isLocalMax hσ
    (hx₀.isLocalMax Filter.univ_mem) (stdOrthonormalBasis ℝ (TangentSpace I x₀))
  exact ⟨x₀, fun y ↦ hx₀ (Set.mem_univ y), (Finset.sum_nonneg fun i _ ↦ sq_nonneg _).trans hlap⟩

/-- *The maximum principle bound for a section.* On a compact boundaryless manifold, if a smooth
section {lean}`σ` satisfies
$`\langle \nabla^*\nabla\sigma, \sigma \rangle + c |\sigma|^4 \le K |\sigma|^2` everywhere, with
$`c > 0`, then $`|\sigma|^2 \le \max(0, K / c)` everywhere. For the spinor of a Seiberg–Witten
solution the inequality is the Weitzenböck formula paired with the spinor. -/
theorem norm_sq_le_max_of_inner_roughLaplacian_add_le [CompactSpace M]
    (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) {c K : ℝ} (hc : 0 < c)
    (h : ∀ y, ⟪cov.roughLaplacian (leviCivitaConnection I M) σ y, σ y⟫ + c * ‖σ y‖ ^ 4 ≤
      K * ‖σ y‖ ^ 2) (x : M) :
    ‖σ x‖ ^ 2 ≤ max 0 (K / c) := by
  -- At a maximum point `x₀` of `|σ|`, `⟪∇*∇σ, σ⟫ ≥ 0`, so `c |σ(x₀)|⁴ ≤ K |σ(x₀)|²`.
  have : Nonempty M := ⟨x⟩
  obtain ⟨x₀, hx₀, hpos⟩ := hcov.exists_forall_norm_le_and_inner_roughLaplacian_nonneg hσ
  have hx₀' : c * (‖σ x₀‖ ^ 2) ^ 2 ≤ K * ‖σ x₀‖ ^ 2 := by
    have := h x₀
    nlinarith
  have hle : ‖σ x‖ ^ 2 ≤ ‖σ x₀‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hx₀ x) 2
  refine hle.trans ?_
  rcases (sq_nonneg ‖σ x₀‖).eq_or_lt with h0 | h0
  · rw [← h0]
    exact le_max_left _ _
  · refine le_max_of_le_right ((le_div_iff₀ hc).2 ?_)
    nlinarith

/-- *The maximum principle bound for a Ginzburg–Landau type equation.* On a compact boundaryless
manifold, let a smooth section {lean}`σ` satisfy
$`\nabla^*\nabla\sigma + c (|\sigma|^2 - 1) \sigma + \tau = 0` with $`c > 0`, where the remaining
term {lean}`τ` obeys $`\langle \tau, \sigma \rangle \ge -K |\sigma|^2`. Then
$`|\sigma|^2 \le \max(0, 1 + K / c)` everywhere. For Taubes's large-parameter Seiberg–Witten
equations $`c = r / 4`, and {lean}`τ` collects the curvature terms of the Weitzenböck formula and
the term $`(r / 2) \beta`, whose pairing with the spinor is nonnegative. -/
theorem norm_sq_le_max_of_roughLaplacian_add_eq_zero [CompactSpace M]
    (hcov : cov.IsMetricCompatible) (hσ : CMDiff ∞ (T% σ)) {τ : Π x : M, V x} {c K : ℝ}
    (hc : 0 < c) (hτ : ∀ y, -K * ‖σ y‖ ^ 2 ≤ ⟪τ y, σ y⟫)
    (h : ∀ y, cov.roughLaplacian (leviCivitaConnection I M) σ y +
      (c * (‖σ y‖ ^ 2 - 1)) • σ y + τ y = 0) (x : M) :
    ‖σ x‖ ^ 2 ≤ max 0 (1 + K / c) := by
  have hle : ∀ y, ⟪cov.roughLaplacian (leviCivitaConnection I M) σ y, σ y⟫ + c * ‖σ y‖ ^ 4 ≤
      (c + K) * ‖σ y‖ ^ 2 := fun y ↦ by
    have hy := congrArg (⟪·, σ y⟫) (h y)
    simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left,
      RCLike.conj_to_real] at hy
    nlinarith [hτ y]
  simpa only [add_div, div_self hc.ne'] using
    hcov.norm_sq_le_max_of_inner_roughLaplacian_add_le hσ hc hle x

end CovariantDerivative.IsMetricCompatible
