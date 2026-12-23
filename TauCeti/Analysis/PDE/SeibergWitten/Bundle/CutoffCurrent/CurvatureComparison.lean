/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Bundle.CutoffCurrent
public import TauCeti.Analysis.PDE.SeibergWitten.CutoffCurrent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.TwistedDifferential
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.ComplexStructure.DBar
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Norm
import scripts.DocRoles

set_option doc.verso true

/-!
# The cutoff current of a Hermitian line against test forms

Let $`(V, J, \nabla)` be a Hermitian line over a manifold $`M` with an almost complex structure
$`j`, and let $`\alpha` be a smooth section with $`s = |\alpha|^2`. Taubes's cutoff current
$`\Theta = i F_\nabla + d(\chi(s) \tau) = d(\chi(s) \tau) - f`
({name}`CovariantDerivative.cutoffCurrent`, where $`f` is the real curvature form and
$`\tau = \langle J \alpha, \nabla\alpha \rangle / s` the phase form) differs from the curvature
current $`i F_\nabla = -f` by the exact form $`d(\chi(s) \tau)`. This file shows that against a
fixed test form the two currents differ by an amount controlled by $`\int |1 - |\alpha|^2|` and by
$`\bar\partial_\nabla \alpha`. In Taubes's passage from Seiberg–Witten solutions on a symplectic
four-manifold to pseudoholomorphic curves, these are $`O(h^2)` and $`O(h)` for $`h = (2r)^{-1/2}`,
so $`\Theta / 2\pi` and $`i F_\nabla / 2\pi` have the same weak limits. The same comparison for a
trivial line over a vector space is
{module -checked}`TauCeti.Analysis.PDE.SeibergWitten.CurvatureComparison`.

* *The modulus-potential decomposition.* With the antilinear part
  $`\bar\partial_\nabla \alpha = (\nabla\alpha + J \nabla\alpha \circ j) / 2`
  ({name}`CovariantDerivative.covariantDBar`), $`H` a primitive of $`\chi(s) / s` and the twisted
  differential $`d^c_j g = -(1 / 2) dg \circ j`
  ({name}`TauCeti.SmoothAlmostComplexStructure.twistedDifferential`),

  $`\chi(s) \tau = d^c_j H(s) + E`,
  $`E = 2 \chi(s) \langle \alpha, \bar\partial_\nabla \alpha \circ j \rangle / s`

  ({forward}`CovariantDerivative.IsMetricCompatible.cutoffPhaseForm_eq_twistedDifferential_add`,
  {forward}`CovariantDerivative.cutoffDBarForm`). The correction form is also
  $`2 \chi(s) \langle J \alpha, \bar\partial_\nabla \alpha \rangle / s`
  ({forward}`CovariantDerivative.cutoffDBarForm_apply_eq_inner`), so if $`\chi` vanishes on
  $`[0, c)` and $`|\chi| \le 1` then $`|E| \le (2 / \sqrt{c}) |\bar\partial_\nabla \alpha|`
  ({forward}`CovariantDerivative.abs_cutoffDBarForm_apply_le`,
  {forward}`CovariantDerivative.norm_cutoffDBarForm_le`). The decomposition needs only a metric
  connection and a skew-adjoint $`J`, and the estimates only that $`J` is a skew-adjoint complex
  structure: neither uses the rank of $`V` or that $`J` is parallel.
* *The comparison identity.* On an oriented boundaryless manifold, for a compactly supported
  smooth form $`\zeta`, Stokes's theorem and the integration by parts of the twisted differential
  ({name}`TauCeti.SmoothAlmostComplexStructure.integralTopForm_twistedDifferential_wedge_eq`) give

  $`\int \Theta \wedge \zeta + \int f \wedge \zeta = (1 / 2) \int H(s) \, d((-j)^* d\zeta) + \int E \wedge d\zeta`

  ({forward}`CovariantDerivative.IsHermitianLine.integralTopForm_cutoffCurrent_wedge_add_eq`). The
  derivative of $`H(s)`, which is not small, has been moved onto $`\zeta`.
* *The bound.* On a closed Riemannian manifold, with the modulus-potential bound
  $`|H(s)| \le |s - 1| / c` ({name}`TauCeti.SeibergWitten.abs_modulusPotential_le`),

  $`|\int \Theta \wedge \zeta + \int f \wedge \zeta| \le A_2 / (2 c) \int |1 - |\alpha|^2| \operatorname{vol} + (2 A_1 / \sqrt{c}) \int D \operatorname{vol}`

  when $`d\zeta` has comass at most $`A_1`, $`d((-j)^* d\zeta)` comass at most $`A_2` and $`D`
  bounds $`|\bar\partial_\nabla \alpha|`
  ({forward}`CovariantDerivative.IsHermitianLine.abs_integralTopForm_cutoffCurrent_wedge_add_le`).
* *Equal limits.* Along a family of connections and sections for which both integrals tend to zero,
  the pairings of $`\Theta` with $`\zeta` converge exactly when those of $`-f` do, to the same limit
  ({forward}`CovariantDerivative.IsHermitianLine.tendsto_integralTopForm_cutoffCurrent_wedge_iff`).

The coarse estimates of the large-parameter solutions, which make the two integrals small, are
hypotheses here.

## References

* C. H. Taubes, _SW ⇒ Gr: From the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918, §5.
-/

public section

open Bundle Filter Set TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace CovariantDerivative

section DBar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V]
  (cov : CovariantDerivative I F V) (J : Π x : M, V x →L[ℝ] V x)
  (j : SmoothAlmostComplexStructure I M)

/-- The correction one-form
$`E = 2 \chi(|\alpha|^2) \langle \alpha, \bar\partial_\nabla \alpha \circ j \rangle / |\alpha|^2` of
the modulus-potential decomposition of the cutoff phase form. -/
def cutoffDBarForm (χ : ℝ → ℝ) (α : Π x : M, V x) : RoughForm I M ℝ 1 :=
  fun x ↦ (2 * χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) •
    ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      ((innerSL ℝ (α x)).comp ((cov.covariantDBar J j α x).comp (j.toEndomorphism x)))

/-- The correction form evaluated on a vector. -/
@[simp]
theorem cutoffDBarForm_apply (χ : ℝ → ℝ) (α : Π x : M, V x) (x : M)
    (v : Fin 1 → TangentSpace I x) :
    cov.cutoffDBarForm J j χ α x v =
      2 * χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2 * inner ℝ (α x) (cov.covariantDBar J j α x (j x (v 0))) := by
  simp [cutoffDBarForm]

/-- Since $`\bar\partial_\nabla \alpha` is antilinear and {lean}`J` is skew-adjoint, the correction
form is $`E = 2 \chi(|\alpha|^2) \langle J \alpha, \bar\partial_\nabla \alpha \rangle / |\alpha|^2`.
-/
theorem cutoffDBarForm_apply_eq_inner (χ : ℝ → ℝ) (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, J x (J x a) = -a) (hJs : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b))
    (v : Fin 1 → TangentSpace I x) :
    cov.cutoffDBarForm J j χ α x v =
      2 * χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2 * inner ℝ (J x (α x)) (cov.covariantDBar J j α x (v 0)) := by
  rw [cutoffDBarForm_apply, covariantDBar_apply_apply cov J j α hJ, inner_neg_right, hJs]

/-- *Pointwise bound on the correction form.* Where {lean}`J` is a skew-adjoint complex structure,
if {lean}`χ` vanishes on $`[0, c)` and $`|\chi| \le 1`, then
$`|E(v)| \le (2 / \sqrt{c}) |\bar\partial_\nabla \alpha (v)|`. -/
theorem abs_cutoffDBarForm_apply_le {χ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, J x (J x a) = -a) (hJs : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b))
    (v : Fin 1 → TangentSpace I x) :
    |cov.cutoffDBarForm J j χ α x v| ≤ 2 / √c * ‖cov.covariantDBar J j α x (v 0)‖ := by
  rw [cutoffDBarForm_apply_eq_inner cov J j χ α hJ hJs]
  set D := ‖cov.covariantDBar J j α x (v 0)‖
  rcases lt_or_ge (‖α x‖ ^ 2) c with hlt | hge
  · rw [hχc _ (sq_nonneg _) hlt]
    simp only [mul_zero, zero_div, zero_mul, abs_zero]
    positivity
  · have hsc : 0 < √c := Real.sqrt_pos.2 hc
    have hα : √c ≤ ‖α x‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (α x))]
      exact Real.sqrt_le_sqrt hge
    have hα₀ : 0 < ‖α x‖ := hsc.trans_le hα
    calc |2 * χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2 * inner ℝ (J x (α x)) (cov.covariantDBar J j α x (v 0))|
        ≤ 2 * 1 / ‖α x‖ ^ 2 * (‖α x‖ * D) := by
          simp only [abs_mul, abs_div, abs_two, abs_of_pos (by positivity : 0 < ‖α x‖ ^ 2)]
          gcongr
          · exact hχ₁ _
          · exact (abs_real_inner_le_norm _ _).trans_eq
              (by rw [norm_apply_of_skew_of_sq_neg_id hJs hJ])
      _ = 2 / ‖α x‖ * D := by field_simp
      _ ≤ 2 / √c * D := by gcongr

end DBar

section Decomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} {J : Π x : M, V x →L[ℝ] V x}
  (j : SmoothAlmostComplexStructure I M)

/-- *The modulus-potential decomposition of the cutoff phase form.* For a metric connection on a
bundle over an almost complex manifold and a field {lean}`J` that is skew-adjoint at {lean}`x`, if
{lean}`H` has derivative $`\chi(s) / s` at $`s = |\alpha(x)|^2`, then

$`\chi(|\alpha|^2) \tau = d^c_j H(|\alpha|^2) + 2 \chi(|\alpha|^2) \langle \alpha, \bar\partial_\nabla \alpha \circ j \rangle / |\alpha|^2`

at {lean}`x`, where $`\tau = \langle J \alpha, \nabla\alpha \rangle / |\alpha|^2` is the phase form
of {lean}`α`. The modulus potential {lean}`TauCeti.SeibergWitten.modulusPotential χ` has this
derivative at every $`s` when {lean}`χ` is continuous and vanishes near $`0`
({name}`TauCeti.SeibergWitten.hasDerivAt_modulusPotential`). -/
theorem IsMetricCompatible.cutoffPhaseForm_eq_twistedDifferential_add
    (hcov : cov.IsMetricCompatible) {χ : ℝ → ℝ} {α : Π x : M, V x} {x : M}
    (hJ : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) (hα : MDiffAt (T% α) x) {Hχ : ℝ → ℝ}
    (hH : HasDerivAt Hχ (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) (‖α x‖ ^ 2)) :
    cov.cutoffPhaseForm J χ α x =
      j.twistedDifferential (fun y ↦ Hχ (‖α y‖ ^ 2)) x + cov.cutoffDBarForm J j χ α x := by
  have hs : MDiffAt (fun y ↦ ‖α y‖ ^ 2) x :=
    ((contMDiff_norm_sq_bundle I ∞ F V).mdifferentiableAt (by simp)).comp x hα
  -- By the chain rule, `d^c_j H(|α|²) = H'(|α|²) d^c_j |α|²`.
  rw [show (fun y ↦ Hχ (‖α y‖ ^ 2)) = Hχ ∘ fun y ↦ ‖α y‖ ^ 2 from rfl,
    j.twistedDifferential_comp hH hs]
  ext v
  have hjj : j x (j x (v 0)) = -v 0 := by simp
  -- `J` is skew-adjoint, so `⟪α, J ∇_v α⟫ = -⟪J α, ∇_v α⟫`.
  have hskew := hJ (α x) (cov α x (v 0))
  simp only [add_apply, smul_apply, smul_eq_mul,
    SmoothAlmostComplexStructure.twistedDifferential_apply,
    hcov.mvfderiv_norm_sq hα, cutoffPhaseForm_apply, cutoffDBarForm_apply,
    covariantDBar_apply, hjj, phaseForm_apply, map_neg, inner_smul_right, inner_add_right,
    inner_neg_right, real_inner_comm (α x)] at hskew ⊢
  linear_combination (χ (‖α x‖ ^ 2) / ‖α x‖ ^ 2) * hskew

/-- *The modulus-potential decomposition with the modulus potential.* For a metric connection on a
bundle over an almost complex manifold and a skew-adjoint field {lean}`J`, for a differentiable
section {lean}`α` and a continuous cutoff {lean}`χ` vanishing near $`0`,
$`\chi(|\alpha|^2) \tau = d^c_j H(|\alpha|^2) + E` as forms, where {lean}`H` is the modulus
potential of {lean}`χ` and {lean}`E` the correction form. -/
theorem IsMetricCompatible.cutoffPhaseForm_eq_twistedDifferential_modulusPotential_add
    (hcov : cov.IsMetricCompatible)
    (hJ : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b))
    {α : Π x : M, V x} (hα : MDiff (T% α)) {χ : ℝ → ℝ}
    (hχ : Continuous χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    cov.cutoffPhaseForm J χ α = j.twistedDifferential
      (fun x ↦ SeibergWitten.modulusPotential χ (‖α x‖ ^ 2)) + cov.cutoffDBarForm J j χ α :=
  funext fun x ↦ hcov.cutoffPhaseForm_eq_twistedDifferential_add j (hJ x) (hα x)
    (SeibergWitten.hasDerivAt_modulusPotential hχ hχ₀ _)

end Decomposition

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {cov : CovariantDerivative I F V} [ContMDiffCovariantDerivative cov ∞]
  {J : Π x : M, V x →L[ℝ] V x} (j : SmoothAlmostComplexStructure I M)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [FiniteDimensional ℝ F] [ContMDiffVectorBundle ∞ F V I]
  [ContMDiffCovariantDerivative cov ∞] in
/-- The modulus potential $`H(|\alpha|^2)` of a smooth section, for a continuous cutoff vanishing
near $`0`, is a $`C^1` function. -/
private theorem contMDiff_modulusPotential_norm_sq {α : Π x : M, V x} (hα : CMDiff ∞ (T% α))
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) :
    ContMDiff I 𝓘(ℝ) 1 fun x ↦ SeibergWitten.modulusPotential χ (‖α x‖ ^ 2) := by
  exact (SeibergWitten.contDiff_modulusPotential hχ hχ₀).comp_contMDiff
    (((contMDiff_norm_sq_bundle I ∞ F V).comp hα).of_le (by simp))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- For a metric connection and a smooth skew-adjoint field {lean}`J`, the correction form of a
smooth section, for a smooth cutoff vanishing near $`0`, is continuous: it is the difference of the
smooth cutoff phase form and the twisted differential of the modulus potential. -/
theorem IsMetricCompatible.isSmoothForm_cutoffDBarForm (hcov : cov.IsMetricCompatible)
    (hJ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x ↦ TotalSpace.mk' (F →L[ℝ] F) (E := fun y ↦ V y →L[ℝ] V y) x (J x)))
    (hJs : ∀ x (a b : V x), inner ℝ (J x a) b = -inner ℝ a (J x b))
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) : IsSmoothForm I 0 (cov.cutoffDBarForm J j χ α) := by
  rw [eq_sub_of_add_eq' (hcov.cutoffPhaseForm_eq_twistedDifferential_modulusPotential_add j hJs
    (hα.mdifferentiable (by simp)) hχ.continuous hχ₀).symm, sub_eq_add_neg]
  exact ((isSmoothForm_cutoffPhaseForm hJ hα hχ hχ₀).of_le (by simp)).add
    (j.isSmoothForm_twistedDifferential
      (contMDiff_modulusPotential_norm_sq hα hχ.continuous hχ₀)).neg

/-- *The cutoff current minus the curvature current, integrated by parts.* On an oriented
boundaryless manifold of dimension $`2 + l`, the cutoff current $`\Theta` of a smooth section
{lean}`α` of a Hermitian line with curvature form $`f`, for a smooth cutoff {lean}`χ` vanishing near
$`0`, satisfies
$`\int \Theta \wedge \zeta + \int f \wedge \zeta = \int \chi(|\alpha|^2) \tau \wedge d\zeta` for
every compactly supported smooth {lean}`l`-form {lean}`ζ`, since
$`\Theta + f = d(\chi(|\alpha|^2) \tau)`. -/
theorem IsHermitianLine.integralTopForm_cutoffCurrent_wedge_add_eq_cutoffPhaseForm_wedge
    (hL : cov.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {l : ℕ}
    (o : Manifold.Orientation I M (Fin (2 + l))) (ζ : SmoothForm I M ℝ l)
    (hζ : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ζ.val)) :
    integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) +
        integralTopForm o ((cov.lineCurvatureForm J).wedge ζ.val) =
      integralTopForm (o.reindex (finCongr (show 2 + l = 1 + (l + 1) by omega)))
        ((cov.cutoffPhaseForm J χ α).wedge (mextDeriv ζ.val)) := by
  set τ := cov.cutoffPhaseForm J χ α
  have hτ : IsSmoothForm I ∞ τ := isSmoothForm_cutoffPhaseForm hL.contMDiff hα hχ hχ₀
  have hζs : IsSmoothForm I ∞ ζ.val := ζ.isSmoothForm
  -- `Θ ∧ ζ + f ∧ ζ = dτ ∧ ζ`, since `Θ = dτ - f`.
  rw [← integralTopForm_add o (((hL.isSmoothForm_cutoffCurrent hα hχ hχ₀).wedge hζs).of_le
      (by simp)) ((hL.isSmoothForm_lineCurvatureForm.wedge hζs).of_le (by simp))
      (RoughForm.isCompact_tsupport_wedge_of_right _ hζ)
      (RoughForm.isCompact_tsupport_wedge_of_right _ hζ),
    ← RoughForm.wedge_add_left, show cov.cutoffCurrent J χ α = mextDeriv τ - cov.lineCurvatureForm J
      from funext (cutoffCurrent_apply χ α), sub_add_cancel]
  -- Integration by parts: `∫ τ ∧ dζ = ∫ dτ ∧ ζ`, read in degree `2 + l`.
  have hbp := integralTopForm_wedge_mextDeriv (j := 1) (k := l)
    (o.reindex (finCongr (show 2 + l = 1 + (l + 1) by omega))) (hτ.of_le (by simp))
    (hζs.of_le (by simp)) hζ
  have hcast : LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (show 2 + l = 1 + 1 + l by omega).symm ((mextDeriv τ).wedge ζ.val) =
        (mextDeriv τ).wedge ζ.val := by
    funext x
    ext v
    rw [RoughForm.cast_apply]
    -- The degrees `2 + l` and `1 + 1 + l` agree definitionally, so the cast is the identity.
    rfl
  -- Reindexing along the two degree casts is reindexing along their composite.
  rw [Manifold.Orientation.reindex_reindex,
    show (finCongr (show 2 + l = 1 + (l + 1) by omega)).trans
      (finCongr (show 1 + (l + 1) = 1 + 1 + l by omega)) =
        finCongr (show 2 + l = 1 + 1 + l by omega) from Equiv.ext fun _ ↦ rfl,
    integralTopForm_reindex_finCongr (show 2 + l = 1 + 1 + l by omega) o, hcast,
    show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hbp
  exact hbp.symm

/-- *The cutoff current and the curvature current against a test form.* On an oriented boundaryless
manifold of dimension $`2 + l` with an almost complex structure {lean}`j`, let $`\Theta` be the
cutoff current of a smooth section {lean}`α` of a Hermitian line with curvature form $`f`, for a
smooth cutoff {lean}`χ` vanishing near $`0`, so that $`\Theta + f = d(\chi(|\alpha|^2) \tau)`. For
every compactly supported smooth {lean}`l`-form {lean}`ζ`,

$`\int \Theta \wedge \zeta + \int f \wedge \zeta = (1 / 2) \int H(|\alpha|^2) \, d((-j)^* d\zeta) + \int E \wedge d\zeta`,

where {lean}`H` is the modulus potential of {lean}`χ` and {lean}`E` the correction form
$`2 \chi(|\alpha|^2) \langle \alpha, \bar\partial_\nabla \alpha \circ j \rangle / |\alpha|^2`. The
right side involves the derivative of {lean}`α` only through $`\bar\partial_\nabla \alpha`, and
{lean}`α` itself otherwise only through $`H(|\alpha|^2)`, which vanishes where $`|\alpha| = 1`, and
the bounded factor $`\chi(|\alpha|^2) \alpha / |\alpha|^2`. -/
theorem IsHermitianLine.integralTopForm_cutoffCurrent_wedge_add_eq (hL : cov.IsHermitianLine J)
    {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {l : ℕ} (o : Manifold.Orientation I M (Fin (2 + l)))
    (ζ : SmoothForm I M ℝ l) (hζ : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ζ.val)) :
    integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) +
        integralTopForm o ((cov.lineCurvatureForm J).wedge ζ.val) =
      2⁻¹ * integralTopForm (o.reindex (finCongr (show 2 + l = l + 1 + 1 by omega)))
          (fun x ↦ SeibergWitten.modulusPotential χ (‖α x‖ ^ 2) • mextDeriv (fun y ↦
            (mextDeriv ζ.val y).compContinuousLinearMap (-j.toEndomorphism y)) x) +
        integralTopForm (o.reindex (finCongr (show 2 + l = 1 + (l + 1) by omega)))
          ((cov.cutoffDBarForm J j χ α).wedge (mextDeriv ζ.val)) := by
  have hdζ : IsSmoothForm I ∞ (mextDeriv ζ.val) := isSmoothForm_mextDeriv ζ.isSmoothForm (by simp)
  have hdζc : IsCompact (_root_.tsupport (α := E [⋀^Fin (l + 1)]→L[ℝ] ℝ) (mextDeriv ζ.val)) :=
    hζ.of_isClosed_subset (isClosed_tsupport _) (RoughForm.tsupport_mextDeriv_subset _)
  have hg := contMDiff_modulusPotential_norm_sq hα hχ.continuous hχ₀
  -- Split `χ(|α|²) τ = d^c_j H(|α|²) + E` and integrate `d^c_j H(|α|²) ∧ dζ` by parts.
  rw [hL.integralTopForm_cutoffCurrent_wedge_add_eq_cutoffPhaseForm_wedge hα hχ hχ₀ o ζ hζ,
    hL.isMetricCompatible.cutoffPhaseForm_eq_twistedDifferential_modulusPotential_add j
      hL.inner_apply_left (hα.mdifferentiable (by simp)) hχ.continuous hχ₀,
    RoughForm.wedge_add_left, integralTopForm_add _
      ((j.isSmoothForm_twistedDifferential hg).wedge (hdζ.of_le (by simp)))
      ((hL.isMetricCompatible.isSmoothForm_cutoffDBarForm j hL.contMDiff hL.inner_apply_left hα hχ
        hχ₀).wedge (hdζ.of_le (by simp)))
      (RoughForm.isCompact_tsupport_wedge_of_right _ hdζc)
      (RoughForm.isCompact_tsupport_wedge_of_right _ hdζc)]
  have htw := j.integralTopForm_twistedDifferential_wedge_eq (m := l + 1)
    (o.reindex (finCongr (show 2 + l = l + 1 + 1 by omega))) hg (hdζ.of_le (by simp)) hdζc
  -- Reindexing along the two degree casts is reindexing along their composite.
  rw [Manifold.Orientation.reindex_reindex, show (finCongr (show 2 + l = l + 1 + 1 by omega)).trans
      (finCongr (Nat.add_comm (l + 1) 1)) = finCongr (show 2 + l = 1 + (l + 1) by omega) from
        Equiv.ext fun _ ↦ rfl] at htw
  rw [htw]

section Bound

variable [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [∀ x, InnerProductSpace ℝ (V x)] [FiniteDimensional ℝ F]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [ContMDiffCovariantDerivative cov ∞] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
/-- The comass of $`H(|\alpha|^2) \beta` is at most $`(A / c) |1 - |\alpha|^2|` where {lean}`β` has
comass at most {lean}`A`, for the modulus potential {lean}`H` of a cutoff {lean}`χ` with
$`|\chi| \le 1` vanishing on $`[0, c)`. -/
private theorem norm_modulusPotential_smul_apply_le {χ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (α : Π x : M, V x) {n : ℕ}
    (β : RoughForm I M ℝ n) (x : M) {A : ℝ} (hA : ‖β x‖ ≤ A) :
    ‖SeibergWitten.modulusPotential χ (‖α x‖ ^ 2) • β x‖ ≤ A / c * |1 - ‖α x‖ ^ 2| := by
  have hA₀ : 0 ≤ A := le_trans (by positivity) hA
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hH := SeibergWitten.abs_modulusPotential_le hc (fun t ht htc ↦ hχc t ht.le htc) hχ₁
    (sq_nonneg ‖α x‖)
  have hd := ((β x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (by positivity))
  rw [smul_apply, norm_smul, Real.norm_eq_abs]
  calc _ ≤ |‖α x‖ ^ 2 - 1| / c * (A * ∏ i, ‖v i‖) := mul_le_mul hH hd (abs_nonneg _) (by positivity)
    _ = A / c * |1 - ‖α x‖ ^ 2| * ∏ i, ‖v i‖ := by rw [abs_sub_comm]; ring

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ F] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffCovariantDerivative cov ∞] [CompactSpace M]
  [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)] in
/-- *Comass bound on the correction form.* Over a Riemannian manifold, where {lean}`J` is a
skew-adjoint complex structure, if {lean}`χ` vanishes on $`[0, c)` and $`|\chi| \le 1`, then
$`\|E\| \le (2 / \sqrt{c}) \|\bar\partial_\nabla \alpha\|`. -/
theorem norm_cutoffDBarForm_le {χ : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) (α : Π x : M, V x) {x : M}
    (hJ : ∀ a, J x (J x a) = -a) (hJs : ∀ a b : V x, inner ℝ (J x a) b = -inner ℝ a (J x b)) :
    ‖cov.cutoffDBarForm J j χ α x‖ ≤ 2 / √c * ‖cov.covariantDBar J j α x‖ :=
  ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [Fin.prod_univ_one, mul_assoc]
    exact (cov.abs_cutoffDBarForm_apply_le J j hc hχc hχ₁ α hJ hJs v).trans
      (mul_le_mul_of_nonneg_left ((cov.covariantDBar J j α x).le_opNorm (v 0)) (by positivity))

/-- *The cutoff current and the curvature current have nearby pairings.* On a closed oriented
Riemannian manifold of dimension $`2 + l` with an almost complex structure {lean}`j`, let $`\Theta`
be the cutoff current of a smooth section {lean}`α` of a Hermitian line with curvature form $`f`,
for a smooth cutoff {lean}`χ` with $`|\chi| \le 1` that vanishes near $`0` and on $`[0, c)`. Let
{lean}`ζ` be a smooth {lean}`l`-form whose derivative $`d\zeta` has comass at most {lean}`A₁` and
for which $`d((-j)^* d\zeta)` has comass at most {lean}`A₂`, and let {lean}`D` be a continuous
function bounding the norm of $`\bar\partial_\nabla \alpha`. Then

$`|\int \Theta \wedge \zeta + \int f \wedge \zeta| \le A_2 / (2 c) \int |1 - |\alpha|^2| \operatorname{vol} + (2 A_1 / \sqrt{c}) \int D \operatorname{vol}`.

Both integrals on the right are small for the large-parameter Seiberg–Witten solutions of Taubes,
with $`h = (2r)^{-1/2}`: the first is $`O(h^2)` and the second $`O(h)`. So $`\Theta` and $`-f`,
whose $`1 / 2\pi` multiples are the cutoff current and the curvature current $`i F_\nabla / 2\pi`,
have pairings with {lean}`ζ` that differ by $`O(h)`. -/
theorem IsHermitianLine.abs_integralTopForm_cutoffCurrent_wedge_add_le
    (hL : cov.IsHermitianLine J) {α : Π x : M, V x} (hα : CMDiff ∞ (T% α)) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : 0 < c)
    (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0) (hχ₁ : ∀ t, |χ t| ≤ 1) {l : ℕ}
    (o : Manifold.Orientation I M (Fin (2 + l))) (ζ : SmoothForm I M ℝ l) {A₁ A₂ : ℝ}
    (hA₁ : ∀ x, ‖mextDeriv ζ.val x‖ ≤ A₁)
    (hA₂ : ∀ x, ‖mextDeriv (fun y ↦
      (mextDeriv ζ.val y).compContinuousLinearMap (-j.toEndomorphism y)) x‖ ≤ A₂)
    {D : M → ℝ} (hD : Continuous D) (hDα : ∀ x, ‖cov.covariantDBar J j α x‖ ≤ D x) :
    |integralTopForm o ((cov.cutoffCurrent J χ α).wedge ζ.val) +
        integralTopForm o ((cov.lineCurvatureForm J).wedge ζ.val)| ≤
      A₂ / (2 * c) * integralTopForm o (fun x ↦ |1 - ‖α x‖ ^ 2| • riemannianVolumeForm o x) +
        2 * A₁ / √c * integralTopForm o (fun x ↦ D x • riemannianVolumeForm o x) := by
  have hζc : IsCompact (_root_.tsupport (α := E [⋀^Fin l]→L[ℝ] ℝ) ζ.val) :=
    (isClosed_tsupport _).isCompact
  rw [hL.integralTopForm_cutoffCurrent_wedge_add_eq j hα hχ hχ₀ o ζ hζc,
    integralTopForm_reindex_finCongr, integralTopForm_reindex_finCongr]
  -- The modulus-potential term.
  have h₁ := abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm o
    (η := LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (show 2 + l = l + 1 + 1 by omega).symm (fun x ↦
        SeibergWitten.modulusPotential χ (‖α x‖ ^ 2) • mextDeriv (fun y ↦
          (mextDeriv ζ.val y).compContinuousLinearMap (-j.toEndomorphism y)) x))
    (ρ := fun x ↦ A₂ / c * |1 - ‖α x‖ ^ 2|)
    (continuous_const.mul (continuous_const.sub
      ((contMDiff_norm_sq_bundle I ∞ F V).comp hα).continuous).abs) fun x ↦ by
      rw [RoughForm.norm_cast_apply]
      exact norm_modulusPotential_smul_apply_le hc hχc hχ₁ α _ x (hA₂ x)
  -- The correction term.
  have h₂ := abs_integralTopForm_le_integralTopForm_smul_riemannianVolumeForm o
    (η := LinearEquiv.cast (R := ℝ) (M := fun q ↦ RoughForm I M ℝ q)
      (show 2 + l = 1 + (l + 1) by omega).symm
        ((cov.cutoffDBarForm J j χ α).wedge (mextDeriv ζ.val)))
    (ρ := fun x ↦ 2 * A₁ / √c * D x) (continuous_const.mul hD) fun x ↦ by
      rw [RoughForm.norm_cast_apply]
      have hD₀ : 0 ≤ D x := le_trans (by positivity) (hDα x)
      have hE : ‖cov.cutoffDBarForm J j χ α x‖ ≤ 2 / √c * D x :=
        (norm_cutoffDBarForm_le j hc hχc hχ₁ α (hL.apply_apply x) (hL.inner_apply_left x)).trans
          (by gcongr; exact hDα x)
      calc _ ≤ ‖cov.cutoffDBarForm J j χ α x‖ * ‖mextDeriv ζ.val x‖ :=
            RoughForm.norm_wedge_apply_le _ _ x
        _ ≤ 2 / √c * D x * A₁ := mul_le_mul hE (hA₁ x) (by positivity) (by positivity)
        _ = _ := by ring
  rw [integralTopForm_mul_smul_riemannianVolumeForm] at h₁ h₂
  calc _ ≤ |2⁻¹ * _| + |_| := abs_add_le _ _
    _ ≤ 2⁻¹ * (A₂ / c * integralTopForm o
          (fun x ↦ |1 - ‖α x‖ ^ 2| • riemannianVolumeForm o x)) +
        2 * A₁ / √c * integralTopForm o (fun x ↦ D x • riemannianVolumeForm o x) := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          gcongr
    _ = _ := by ring

omit [ContMDiffCovariantDerivative cov ∞] in
/-- *The cutoff current and the curvature current have the same limits.* On a closed oriented
Riemannian manifold with an almost complex structure {lean}`j`, take a family of unitary connections
$`\nabla n` on a Hermitian line and smooth sections $`\alpha n`, and continuous functions
{lean}`fun n ↦ D n` bounding the norms of $`\bar\partial_{\nabla n} (\alpha n)`. If
$`\int |1 - |\alpha n|^2| \operatorname{vol} \to 0` and $`\int D(n) \operatorname{vol} \to 0`, then
for every smooth form {lean}`ζ` the pairings $`\int \Theta n \wedge \zeta` of the cutoff currents
converge to {lean}`a` exactly when the pairings $`-\int f n \wedge \zeta` of the curvature currents
do. Here {lean}`χ` is a fixed smooth cutoff with $`|\chi| \le 1` that vanishes near $`0` and on
$`[0, c)`. -/
theorem IsHermitianLine.tendsto_integralTopForm_cutoffCurrent_wedge_iff {ι : Type*}
    {L : Filter ι} {cov : ι → CovariantDerivative I F V}
    [∀ n, ContMDiffCovariantDerivative (cov n) ∞] (hL : ∀ n, (cov n).IsHermitianLine J)
    {α : ι → Π x : M, V x} (hα : ∀ n, CMDiff ∞ (T% (α n))) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : χ =ᶠ[𝓝 0] 0) {c : ℝ} (hc : 0 < c) (hχc : ∀ t, 0 ≤ t → t < c → χ t = 0)
    (hχ₁ : ∀ t, |χ t| ≤ 1) {l : ℕ} (o : Manifold.Orientation I M (Fin (2 + l)))
    (ζ : SmoothForm I M ℝ l) {D : ι → M → ℝ} (hD : ∀ n, Continuous (D n))
    (hDα : ∀ n x, ‖(cov n).covariantDBar J j (α n) x‖ ≤ D n x)
    (hα₁ : Tendsto (fun n ↦ integralTopForm o
      (fun x ↦ |1 - ‖α n x‖ ^ 2| • riemannianVolumeForm o x)) L (𝓝 0))
    (hD₀ : Tendsto (fun n ↦ integralTopForm o (fun x ↦ D n x • riemannianVolumeForm o x)) L (𝓝 0))
    {a : ℝ} :
    Tendsto (fun n ↦ integralTopForm o (((cov n).cutoffCurrent J χ (α n)).wedge ζ.val)) L (𝓝 a) ↔
      Tendsto (fun n ↦ -integralTopForm o (((cov n).lineCurvatureForm J).wedge ζ.val)) L
        (𝓝 a) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have hdζ : IsSmoothForm I ∞ (mextDeriv ζ.val) := isSmoothForm_mextDeriv ζ.isSmoothForm (by simp)
  -- The test form has bounded derivatives on the compact manifold.
  obtain ⟨A₁, hA₁⟩ := (hdζ.of_le (by simp)).exists_bound_norm_of_isCompact isCompact_univ
  obtain ⟨A₂, hA₂⟩ := (isSmoothForm_mextDeriv (j.isSmoothForm_compContinuousLinearMap_neg le_rfl
    hdζ) (by simp) : IsSmoothForm I 0 _).exists_bound_norm_of_isCompact isCompact_univ
  -- The difference of the two pairings tends to zero.
  have hdiff : Tendsto (fun n ↦ integralTopForm o (((cov n).cutoffCurrent J χ (α n)).wedge ζ.val) +
      integralTopForm o (((cov n).lineCurvatureForm J).wedge ζ.val)) L (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ (hL n).abs_integralTopForm_cutoffCurrent_wedge_add_le j
      (hα n) hχ hχ₀ hc hχc hχ₁ o ζ (fun x ↦ hA₁ x (mem_univ x)) (fun x ↦ hA₂ x (mem_univ x))
      (hD n) (hDα n)) ?_
    simpa using (hα₁.const_mul (A₂ / (2 * c))).add (hD₀.const_mul (2 * A₁ / √c))
  constructor
  · intro h
    simpa using (h.sub hdiff)
  · intro h
    simpa using (h.add hdiff)

end Bound

end Integral

end CovariantDerivative
