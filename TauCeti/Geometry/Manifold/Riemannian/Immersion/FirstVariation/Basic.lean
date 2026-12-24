/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FamilyVariation
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.MeanCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Weingarten
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.Pullback
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Family
import scripts.DocRoles

set_option doc.verso true

/-!
# The first variation of volume of an immersion

Let $`\Phi t : M \to N`, $`t \in \mathbb{R}`, be a jointly smooth family of immersions into a
manifold $`N` whose metric is compatible with a torsion-free connection $`\nabla`, and let
$`X = \partial_t \Phi(t_0, \cdot)` ({name}`TauCeti.familyVariationField`) be its variation field at
$`t_0`, a vector field along $`\Phi t_0`. This file computes the derivative at $`t_0` of the volume
of $`\Phi t`, read as the relative volume $`V(t) = \int (J_t - 1) \, dV_{g_{t_0}}` of the induced
metrics $`g_t = \Phi_t^* h` ({name}`Bundle.ContMDiffRiemannianMetric.relativeVolume`), whose
derivative is already known to be $`\int \partial_t J_t \, dV_{g_{t_0}}`
({name}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback`).

* *The variation of the induced metric* ({forward}`TauCeti.hasDerivAt_inner_mfderiv_family`):
  $`\partial_t \langle d\Phi_t v, d\Phi_t w \rangle = \langle \nabla_v X, d\Phi\, w \rangle + \langle d\Phi\, v, \nabla_w X \rangle`
  at $`t_0`, where $`\nabla_v X` is covariant differentiation along $`\Phi t_0`
  ({name}`CovariantDerivative.alongMap`). Through a curve $`c` with velocity $`v`, $`d\Phi_t v` is
  the velocity of $`s \mapsto \Phi t(c(s))`; the symmetry lemma for the parametrized surface
  $`(t, s) \mapsto \Phi t(c(s))` ({name}`CovariantDerivative.alongCurve_curveVelocity_comm`) turns
  the $`t`-derivative of $`d\Phi_t v` into $`\nabla_v X`
  ({forward}`TauCeti.alongCurve_mfderiv_family`), and metric compatibility along
  $`t \mapsto \Phi t x` gives the product rule.
* *The variation of the relative volume density*: the variation
  $`\tfrac{1}{2} \operatorname{tr}_{g_{t_0}} \partial_t g_t` of the relative volume density of a
  family of metrics ({name}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity`) is,
  for induced metrics, $`\sum_i \langle \nabla_{e_i} X, d\Phi\, e_i \rangle` in a
  $`g_{t_0}`-orthonormal basis
  ({forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity_pullback_family`).
* *Normal variations*: if $`X` is normal to $`\Phi t_0`, the pointwise Weingarten equation
  $`\langle \nabla_v X, d\Phi\, w \rangle = -\langle B(v, w), X \rangle`
  ({name}`TauCeti.inner_alongMap_mfderiv_of_eventually_mem`) turns the sum into
  $`-\langle \sum_i B(e_i, e_i), X \rangle = -m \langle H, X \rangle`, $`m = \dim M`, with $`H` the
  mean curvature vector
  ({forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity_pullback_family_of_normal`).
  Integrating gives the *first variation formula*
  $`\delta \operatorname{Vol} = -m \int \langle H, X \rangle \, dV` for normal variations of a
  compact boundaryless immersion
  ({forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_normal`) and for
  compactly supported normal variations of a noncompact one
  ({forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal`).
  In particular a minimal immersion, $`H = 0`, is stationary for these variations
  ({forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_normal_of_minimal`
  and its compactly supported analogue
  {forward (full := Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal_of_minimal)}`ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal_of_minimal`).

The metric of $`M` used for the mean curvature vector is an arbitrary instance, assumed to be the
metric induced by $`\Phi t_0`, and the metric $`h` of $`N` that is pulled back is assumed to be the
inner product of the instance on $`TN` with which $`\nabla` is compatible.

## Main results

* {forward}`TauCeti.hasDerivAt_inner_mfderiv_family`: the variation of the induced metric.
* {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity_pullback_family`,
  {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolumeDensity_pullback_family_of_normal`:
  the pointwise first variation for a family of immersions, and for a normal variation.
* {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_normal`,
  {forward}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal`:
  the first variation of volume $`-m \int \langle H, X \rangle \, dV` for normal variations.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the Weingarten equation and the mean curvature vector).
-/

public section

open Bundle Manifold Filter Function
open TauCeti.Manifold
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M}

variable [IsManifold I 2 M] [IsManifold J 2 N]

/-! ### The variation of the induced metric -/

variable [FiniteDimensional ℝ F] {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}

/-- *The $`t`-derivative of $`d\Phi_t v`.* For a family which is $`C^2` at $`(t_0, x)`, with
{lean}`x` an interior point, and a torsion-free connection on {lean}`N`, the covariant derivative of
$`t \mapsto d\Phi_t v` along $`t \mapsto \Phi t x` at {lean}`t₀` is the covariant derivative
$`\nabla_v X` of the variation field along {lean}`Φ t₀`. -/
theorem alongCurve_mfderiv_family (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v : TangentSpace I x) :
    CovariantDerivative.alongCurve cov (fun t ↦ Φ t x) (fun t ↦ mfderiv I J (Φ t) x v) t₀ =
      cov.alongMap I (Φ t₀) (familyVariationField J Φ t₀) x v := by
  obtain ⟨c, hc0, hc, hcv⟩ := exists_contMDiffAt_curveVelocity_eq (n := 2) x hx v (0 : ℝ)
  subst hc0 hcv
  have hc1 : MDifferentiableAt 𝓘(ℝ, ℝ) I c 0 := hc.mdifferentiableAt (by norm_num)
  have hσ := contMDiffAt_surface_family hΦ hc
  have hfield : CovariantDerivative.alongCurve cov (fun t ↦ Φ t (c 0))
      (fun t ↦ mfderiv I J (Φ t) (c 0) (curveVelocity I c 0)) t₀ =
      CovariantDerivative.alongCurve cov (fun t ↦ Φ t (c 0))
      (fun t ↦ curveVelocity J (fun s ↦ Φ t (c s)) 0) t₀ :=
    CovariantDerivative.alongCurve_congr cov _ _
      (eventually_mfderiv_family_apply_curveVelocity hΦ two_ne_zero hc1)
  rw [hfield]
  have : IsManifold J (minSmoothness ℝ 2) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hcomm := CovariantDerivative.alongCurve_curveVelocity_comm
    (f := fun t s ↦ Φ t (c s)) (u := t₀) (v := (0 : ℝ)) cov ht
    (by rwa [minSmoothness_of_isRCLikeNormedField])
  rw [← hcomm]
  have hX := (contMDiffAt_familyVariationField (Φ := Φ) (t₀ := t₀) (x := c 0) hΦ).mdifferentiableAt
    (by norm_num)
  have h := (CovariantDerivative.alongMap_curveVelocity (Φ t₀) cov (familyVariationField J Φ t₀)
    hc1 hX).symm
  simp only [familyVariationField_def] at h ⊢
  exact h

variable [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]

/-- *The first variation of the induced metric.* For a family of maps $`\Phi t : M \to N` which is
$`C^2` at $`(t_0, x)`, with {lean}`x` an interior point, into a manifold with a torsion-free
metric-compatible connection,
$`\partial_t \langle d\Phi_t v, d\Phi_t w \rangle = \langle \nabla_v X, d\Phi\, w \rangle + \langle d\Phi\, v, \nabla_w X \rangle`
at {lean}`t₀`, where $`X = \partial_t \Phi(t_0, \cdot)` is the variation field and $`\nabla`
differentiates along {lean}`Φ t₀`. -/
theorem hasDerivAt_inner_mfderiv_family
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree)
    (hΦ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x)) (hx : I.IsInteriorPoint x)
    (v w : TangentSpace I x) :
    HasDerivAt (fun t ↦ ⟪mfderiv I J (Φ t) x v, mfderiv I J (Φ t) x w⟫_ℝ)
      (⟪cov.alongMap I (Φ t₀) (familyVariationField J Φ t₀) x v, mfderiv I J (Φ t₀) x w⟫_ℝ +
        ⟪mfderiv I J (Φ t₀) x v, cov.alongMap I (Φ t₀) (familyVariationField J Φ t₀) x w⟫_ℝ)
      t₀ := by
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) J (fun t ↦ Φ t x) t₀ :=
    hΦ.curry_left.mdifferentiableAt (by norm_num)
  have hbase := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (Φ t₀ x)
  have h := hcov.hasDerivAt_inner_alongCurve hγ
    (differentiableAt_sectionCoord_mfderiv_family hΦ hx v _ hbase)
    (differentiableAt_sectionCoord_mfderiv_family hΦ hx w _ hbase)
  rwa [alongCurve_mfderiv_family ht hΦ hx, alongCurve_mfderiv_family ht hΦ hx] at h

end TauCeti

namespace Bundle.ContMDiffRiemannianMetric

open TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 2 N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {Φ : ℝ → M → N} {t₀ : ℝ} {x : M}
  {n : ℕ∞ω} (h : ContMDiffRiemannianMetric J n F (fun y : N ↦ TangentSpace J y))

/-- *The first variation of the relative volume density of a family of immersions.* Let
$`\Phi t : M \to N` be a jointly $`C^{n+1}` family of immersions, $`n \ge 1`, into a manifold whose
metric {lean}`h` is the inner product of a torsion-free metric-compatible connection, and let
{lean}`x` be an interior point. In a basis $`(e_i)` of $`T_x M` orthonormal for $`\Phi_{t_0}^* h`,
the relative volume density of $`\Phi_t^* h` with respect to $`\Phi_{t_0}^* h` has derivative
$`\sum_i \langle \nabla_{e_i} X, d\Phi_{t_0} e_i \rangle` at {lean}`t₀`, where
$`X = \partial_t \Phi(t_0, \cdot)` is the variation field. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_family
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x)) (hx : I.IsInteriorPoint x)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, ⟪mfderiv I J (Φ t₀) x (b i), mfderiv I J (Φ t₀) x (b j)⟫_ℝ =
      if i = j then 1 else 0) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolumeDensity
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)) x)
      (∑ i, ⟪cov.alongMap I (Φ t₀) (familyVariationField J Φ t₀) x (b i),
        mfderiv I J (Φ t₀) x (b i)⟫_ℝ) t₀ := by
  have hΦ₂ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x) :=
    (hΦ _).of_le (add_le_add_left hn 1)
  have hd := hasDerivAt_relativeVolumeDensity
    (g := fun t ↦ h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)) (t₀ := t₀) b
    (by simpa only [ContMDiffRiemannianMetric.pullback_inner, hh] using hb)
    (fun v w ↦ by
      simpa only [ContMDiffRiemannianMetric.pullback_inner, hh] using
        hasDerivAt_inner_mfderiv_family hcov ht hΦ₂ hx v w)
  convert hd using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm (mfderiv I J (Φ t₀) x (b i))]
  ring

/-- *The first variation of the relative volume density along a normal variation.* If moreover the
variation field $`X` is normal to {lean}`Φ t₀` near {lean}`x` and the metric of {lean}`M` agrees at
{lean}`x` with the metric induced by {lean}`Φ t₀`, the relative volume density of $`\Phi_t^* h` with
respect to $`\Phi_{t_0}^* h` has derivative $`-m \langle H, X \rangle` at {lean}`t₀`, where
$`m = \dim M` and {lean}`H` is the mean curvature vector of {lean}`Φ t₀`. -/
theorem hasDerivAt_relativeVolumeDensity_pullback_family_of_normal
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x)) (hx : I.IsInteriorPoint x)
    (hM : ∀ v w : TangentSpace I x,
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) x v, mfderiv I J (Φ t₀) x w⟫_ℝ)
    (hX : ∀ᶠ y in 𝓝 x, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolumeDensity
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)) x)
      (-(Module.finrank ℝ E : ℝ) *
        ⟪immersionMeanCurvatureVector (I := I) cov (Φ t₀) x, familyVariationField J Φ t₀ x⟫_ℝ)
      t₀ := by
  have hΦ₂ : ContMDiffAt (𝓘(ℝ).prod I) J 2 (uncurry Φ) (t₀, x) :=
    (hΦ _).of_le (add_le_add_left hn 1)
  have hf : ContMDiffAt I J 2 (Φ t₀) x := hΦ₂.curry_right
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, ⟪mfderiv I J (Φ t₀) x (e.toBasis i), mfderiv I J (Φ t₀) x (e.toBasis j)⟫_ℝ =
      if i = j then 1 else 0 := fun i j ↦ by
    rw [OrthonormalBasis.coe_toBasis, ← hM]
    exact orthonormal_iff_ite.1 e.orthonormal i j
  convert hasDerivAt_relativeVolumeDensity_pullback_family h hh hcov ht hn hΦ hinj hx
    e.toBasis hb using 1
  simp only [OrthonormalBasis.coe_toBasis]
  rw [Finset.sum_congr rfl fun i _ ↦ inner_alongMap_mfderiv_of_eventually_mem hcov hf
    (mdifferentiableAt_sectionCoord_familyVariationField hΦ₂) hX (e i) (e i),
    immersionMeanCurvatureVector_eq_sum e, Finset.sum_neg_distrib, ← sum_inner,
    real_inner_smul_left]
  by_cases hm : (Module.finrank ℝ E : ℝ) = 0
  · have : IsEmpty (Fin (Module.finrank ℝ (TangentSpace I x))) := by
      rw [Fin.isEmpty_iff]
      exact_mod_cast hm
    simp [hm]
  · field_simp

/-- *The first variation of volume along a normal variation, compactly supported case.* Let
$`\Phi t : M \to N` be a jointly $`C^{n+1}` family of immersions, $`n \ge 1`, of a boundaryless
manifold {lean}`M`, not necessarily compact, into a manifold whose metric {lean}`h` is the inner
product of a torsion-free metric-compatible connection, with $`\Phi t = \Phi t_0` outside a compact
set {lean}`K` for $`t` near {lean}`t₀`. Suppose that the metric of {lean}`M` is the one induced by
{lean}`Φ t₀` and that the variation field $`X = \partial_t \Phi(t_0, \cdot)` is normal to
{lean}`Φ t₀`. Then the relative volume of $`\Phi_t^* h` with respect to $`\Phi_{t_0}^* h` has
derivative $`-m \int \langle H, X \rangle \, dV` at {lean}`t₀`, where $`m = \dim M`, {lean}`H` is
the mean curvature vector of {lean}`Φ t₀` and $`dV` is the Riemannian volume of $`\Phi_{t_0}^* h`.
-/
theorem hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal
    [LindelofSpace M] [T2Space M] [BoundarylessManifold I M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hM : ∀ y (v w : TangentSpace I y),
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) y v, mfderiv I J (Φ t₀) y w⟫_ℝ)
    (hX : ∀ y, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y)
    {K : Set M} (hK : IsCompact K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ y ∉ K, Φ t y = Φ t₀ y) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolume
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)))
      (-(Module.finrank ℝ E : ℝ) * ∫ y, ⟪immersionMeanCurvatureVector (I := I) cov (Φ t₀)
          y.ofWithMetric, familyVariationField J Φ t₀ y.ofWithMetric⟫_ℝ
        ∂riemannianVolume I (WithMetric (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀))
          (hinj t₀)))) t₀ := by
  convert ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact h hn hΦ
    hinj hK hΦK using 1
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext y
  exact ((hasDerivAt_relativeVolumeDensity_pullback_family_of_normal h hh hcov ht hn hΦ hinj
    BoundarylessManifold.isInteriorPoint (hM _) (Eventually.of_forall hX)).deriv).symm

/-- *The first variation of volume along a normal variation, compact case.* Let $`\Phi t : M \to N`
be a jointly $`C^{n+1}` family of immersions, $`n \ge 1`, of a compact boundaryless manifold
{lean}`M` into a manifold whose metric {lean}`h` is the inner product of a torsion-free
metric-compatible connection. Suppose that the metric of {lean}`M` is the one induced by
{lean}`Φ t₀` and that the variation field $`X = \partial_t \Phi(t_0, \cdot)` is normal to
{lean}`Φ t₀`. Then the relative volume of $`\Phi_t^* h` with respect to any fixed metric {lean}`g₀`
has derivative $`-m \int \langle H, X \rangle \, dV` at {lean}`t₀`, where $`m = \dim M`, {lean}`H`
is the mean curvature vector of {lean}`Φ t₀` and $`dV` is the Riemannian volume of
$`\Phi_{t_0}^* h`. -/
theorem hasDerivAt_relativeVolume_pullback_of_normal [CompactSpace M] [BoundarylessManifold I M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)] {n₀ : ℕ∞ω}
    (g₀ : ContMDiffRiemannianMetric I n₀ E (fun x : M ↦ TangentSpace I x))
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hM : ∀ y (v w : TangentSpace I y),
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) y v, mfderiv I J (Φ t₀) y w⟫_ℝ)
    (hX : ∀ y, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolume g₀
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t)))
      (-(Module.finrank ℝ E : ℝ) * ∫ y, ⟪immersionMeanCurvatureVector (I := I) cov (Φ t₀)
          y.ofWithMetric, familyVariationField J Φ t₀ y.ofWithMetric⟫_ℝ
        ∂riemannianVolume I (WithMetric (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀))
          (hinj t₀)))) t₀ := by
  convert ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback (g₀ := g₀) h hn hΦ
    hinj t₀ using 1
  rw [← MeasureTheory.integral_const_mul]
  congr 1
  funext y
  exact ((hasDerivAt_relativeVolumeDensity_pullback_family_of_normal h hh hcov ht hn hΦ hinj
    BoundarylessManifold.isInteriorPoint (hM _) (Eventually.of_forall hX)).deriv).symm

/-- *Minimal immersions are stationary for normal variations.* Under the hypotheses of
{name}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_normal`, if the mean
curvature vector of {lean}`Φ t₀` vanishes, the relative volume of $`\Phi_t^* h` has derivative $`0`
at {lean}`t₀`. -/
theorem hasDerivAt_relativeVolume_pullback_of_normal_of_minimal [CompactSpace M]
    [BoundarylessManifold I M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)] {n₀ : ℕ∞ω}
    (g₀ : ContMDiffRiemannianMetric I n₀ E (fun x : M ↦ TangentSpace I x))
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hM : ∀ y (v w : TangentSpace I y),
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) y v, mfderiv I J (Φ t₀) y w⟫_ℝ)
    (hX : ∀ y, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y)
    (hH : ∀ y, immersionMeanCurvatureVector (I := I) cov (Φ t₀) y = 0) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolume g₀
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t))) 0 t₀ := by
  simpa [hH] using hasDerivAt_relativeVolume_pullback_of_normal h g₀ hh hcov ht hn hΦ hinj hM hX

/-- *Minimal immersions are stationary for compactly supported normal variations.* Under the
hypotheses of
{name}`Bundle.ContMDiffRiemannianMetric.hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal`,
if the mean curvature vector of {lean}`Φ t₀` vanishes, the relative volume of $`\Phi_t^* h` with
respect to $`\Phi_{t_0}^* h` has derivative $`0` at {lean}`t₀`. -/
theorem hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal_of_minimal
    [LindelofSpace M] [T2Space M] [BoundarylessManifold I M]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    (hh : ∀ y (v w : TangentSpace J y), h.inner y v w = ⟪v, w⟫_ℝ)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hn : 1 ≤ n)
    (hΦ : ContMDiff (𝓘(ℝ).prod I) J (n + 1) (uncurry Φ))
    (hinj : ∀ t x, Injective (mfderiv I J (Φ t) x))
    (hM : ∀ y (v w : TangentSpace I y),
      ⟪v, w⟫_ℝ = ⟪mfderiv I J (Φ t₀) y v, mfderiv I J (Φ t₀) y w⟫_ℝ)
    (hX : ∀ y, familyVariationField J Φ t₀ y ∈ orthogonalNormalSpace I J (Φ t₀) y)
    {K : Set M} (hK : IsCompact K) (hΦK : ∀ᶠ t in 𝓝 t₀, ∀ y ∉ K, Φ t y = Φ t₀ y)
    (hH : ∀ y, immersionMeanCurvatureVector (I := I) cov (Φ t₀) y = 0) :
    HasDerivAt (fun t ↦ ContMDiffRiemannianMetric.relativeVolume
        (h.pullback (Φ t₀) (hΦ.curry_right (x := t₀)) (hinj t₀))
        (h.pullback (Φ t) (hΦ.curry_right (x := t)) (hinj t))) 0 t₀ := by
  simpa [hH] using
    hasDerivAt_relativeVolume_pullback_of_isCompact_of_normal h hh hcov ht hn hΦ hinj hM hX hK hΦK

end Bundle.ContMDiffRiemannianMetric
