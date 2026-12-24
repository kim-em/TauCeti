/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Seamed
public import TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LoopVariation
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Variation
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import scripts.DocRoles

set_option doc.verso true

/-!
# The Hamiltonian action of seamed paths

Let $`\sigma` be a two-form on a manifold $`M`, $`f : M \to M` a map and
$`H : \mathbb{R} \to M \to \mathbb{R}` a time-dependent Hamiltonian. The Floer theory of a
symplectomorphism $`f` replaces the loops of Hamiltonian Floer theory by $`f`-seamed paths, paths
$`\gamma` on $`[0, 1]` with $`\gamma 1 = f (\gamma 0)` ({name}`TauCeti.SeamedPath`), and its action
functional measures a seamed path $`\gamma` against a smooth $`f`-seamed cylinder $`u` from
$`\gamma` to a reference seamed path $`\gamma_0` ({name}`TauCeti.IsSmoothSeamedCylinder`):

$`\mathcal{A}_H(\gamma, u) = \int u^* \sigma - \int_0^1 H(t, \gamma(t))\, dt`,

which is {forward_lean}`TauCeti.cylinderAction σ H u`, the action of the loop case measured
against a seamed cylinder. Its gluing and recapping laws
({name}`TauCeti.cylinderAction_rectangleTrans`,
{name}`TauCeti.cylinderAction_sub_cylinderAction`) hold for arbitrary maps of the plane, and so
apply to seamed cylinders as they stand. When $`\sigma` is closed and $`f` preserves it,
$`f^* \sigma = \sigma`, the action does not change along a homotopy of seamed cylinders relative to
their end paths ({name}`TauCeti.cylinderAction_eq_of_seamedHomotopy`). When $`\sigma` vanishes on
$`f`-seamed tori ({name}`TauCeti.VanishesOnSeamedTori`), for instance when $`\sigma = d\alpha` and
$`f` preserves the primitive, $`f^* \alpha = \alpha`
({name}`TauCeti.vanishesOnSeamedTori_mextDeriv`), the action does not depend on the seamed cylinder,
and defines the action
{forward_lean}`TauCeti.SmoothTwoForm.seamedReferenceAction σ f H γ₀ γ` of a seamed path
$`\gamma` relative to $`\gamma_0` ({name}`TauCeti.SmoothTwoForm.seamedReferenceAction_eq`); for
$`f = \operatorname{id}` it is the action {name}`TauCeti.SmoothTwoForm.referenceAction` relative to
a reference loop ({name}`TauCeti.SmoothTwoForm.seamedReferenceAction_id`). These are in
{module}`TauCeti.Geometry.Symplectic.Hamiltonian.Action.Basic`; in general the action is measured
against reference seamed cylinders on the reference-cylinder cover of the space of seamed paths
({name (scope := "TauCeti.Geometry.Symplectic.Floer.Seamed.Cover")}`TauCeti.Floer.ReferenceCylinderCover`).
This file computes the first variation of the action relative to $`\gamma_0` and its critical
points; for $`f = \operatorname{id}` these give the first variation formula and the critical loops
of the action relative to a reference loop in
{module -checked}`TauCeti.Geometry.Symplectic.Hamiltonian.Action.FirstVariation`.

* *The first variation formula.* Along a smooth variation $`w` through $`f`-seamed paths,
  $`w(s, 1) = f(w(s, 0))`, the action relative to $`\gamma_0` has derivative
  $`\int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w)\, dt`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_seamedReferenceAction`), for
  Hamiltonian vector fields $`\iota_{X_{H_t}} \sigma = dH_t`, exactly as for loops: the area swept
  out by the variation is the only part of the action that moves.
* *Critical points.* A smooth seamed path joined to $`\gamma_0` by a seamed cylinder is a critical
  point of the action ({forward}`TauCeti.SmoothTwoForm.IsSeamedReferenceActionCritical`) exactly
  when it solves $`\gamma' = X_{H_t}(\gamma)` at the times $`t \in (0, 1)`
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSeamedReferenceActionCritical_iff`), on a
  manifold without boundary modelled on a finite-dimensional space; a critical point then solves it
  on $`[0, 1]` ({forward}`TauCeti.SmoothTwoForm.IsSeamedReferenceActionCritical.hasMFDerivAt`).
  Unlike the loop case no periodicity of $`H` in time is needed: the test variations are supported
  inside $`(0, 1)`, away from the seam, as for paths between Lagrangians, and the chart-variation
  argument is shared with that case, in
  {module}`TauCeti.Geometry.Symplectic.Hamiltonian.LoopVariation`. In particular the seamed
  solutions of $`X_H` ({name}`TauCeti.seamedSolutions`), which generate the Floer complex of $`f`,
  are critical
  ({forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSeamedReferenceActionCritical_of_mem_seamedSolutions`);
  when the suspension of $`X_H` is complete, their time-zero points are the points where the
  time-one map agrees with $`f` ({name}`TauCeti.seamedSolutionsEquiv`).
* *Reversing time.* For an inverse $`g` of $`f`, the reversal $`t \mapsto \gamma (1 - t)` of an
  $`f`-seamed path is $`g`-seamed. It is a seamed solution of $`H` with seam $`g` exactly when
  $`\gamma` is a seamed solution of the reversed Hamiltonian $`H\lor(t, x) = -H(1 - t, x)` with seam
  $`f`
  ({forward}`TauCeti.SmoothTwoForm.comp_one_sub_mem_seamedSolutions_hamiltonianVectorField_iff`),
  and, since reversing time negates the action
  ({name}`TauCeti.SmoothTwoForm.seamedReferenceAction_comp_one_sub`), the critical points of the
  action of $`g`-seamed paths for $`H\lor` are the reversed critical points of the action of
  $`f`-seamed paths for $`H`
  ({forward}`TauCeti.SmoothTwoForm.isSeamedReferenceActionCritical_comp_one_sub_iff`). This
  identifies the generators of the Floer theory of $`f` with those of $`f^{-1}`.

## Main definitions

* {forward_lean}`TauCeti.SmoothTwoForm.IsSeamedReferenceActionCritical σ f H γ₀ γ`:
  $`\gamma` is a critical point of the action relative to $`\gamma_0`.

## Main results

* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.hasDerivAt_seamedReferenceAction`: the first
  variation formula.
* {forward}`TauCeti.SmoothTwoForm.IsNondegenerate.isSeamedReferenceActionCritical_iff`: the critical
  points of the action are the seamed paths solving the Hamiltonian equation on $`(0, 1)`.
* {forward}`TauCeti.SmoothTwoForm.comp_one_sub_mem_seamedSolutions_hamiltonianVectorField_iff`,
  {forward}`TauCeti.SmoothTwoForm.isSeamedReferenceActionCritical_comp_one_sub_iff`: reversing time
  exchanges the seamed solutions and the critical points for $`f` and $`H` with those for an inverse
  of $`f` and the reversed Hamiltonian.

## References

* A. Floer, _Symplectic fixed points and holomorphic spheres_, Comm. Math. Phys. 120 (1989),
  575–611.
* Y.-J. Lee, *Reidemeister torsion in Floer–Novikov theory and counting pseudo-holomorphic tori,
  I*, J. Symplectic Geom. 3 (2005), 221–311, §3.1.
-/

public section

noncomputable section

open Function Set
open scoped Manifold Interval ContDiff Topology

namespace TauCeti

variable {E H' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} [TopologicalSpace M] [ChartedSpace H' M] {f : M → M}

namespace SmoothTwoForm

variable [IsManifold I ∞ M] {σ : SmoothTwoForm I M} {H : ℝ → M → ℝ} {γ γ₀ : ℝ → M}
  {u : ℝ × ℝ → M} {w : ℝ × ℝ → M}

/-! ### The first variation formula -/

variable [FiniteDimensional ℝ E]

/-- *The first variation of the action of seamed paths.* Let {lean}`σ` be a nondegenerate two-form
vanishing on {lean}`f`-seamed tori, {lean}`H` a jointly $`C^1` time-dependent Hamiltonian and
{lean}`w` a smooth variation through {lean}`f`-seamed paths, $`w(s, 1) = f(w(s, 0))`, whose path
$`w (s_0, \cdot)` is joined to the reference path {lean}`γ₀` by a smooth {lean}`f`-seamed cylinder.
Then the action of the paths $`w (s, \cdot)` relative to {lean}`γ₀` has derivative
$`\int_0^1 \sigma(\partial_t w - X_{H_t}(w), \partial_s w)\, dt` at {lean}`s₀`, with all terms taken
at $`(s_0, t)`. -/
theorem IsNondegenerate.hasDerivAt_seamedReferenceAction (h : σ.IsNondegenerate)
    (hT : VanishesOnSeamedTori f σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w) (hseam : ∀ s, w (s, 1) = f (w (s, 0))) {s₀ : ℝ}
    (hcyl : ∃ u, IsSmoothSeamedCylinder I f (fun t ↦ w (s₀, t)) γ₀ u) :
    HasDerivAt (fun s ↦ σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, t))
      (∫ t in 0..1, σ.val (w (s₀, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (s₀, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (s₀, t) (1, 0)]) s₀ := by
  obtain ⟨u, hu⟩ := hcyl
  have hσ : IsSmoothForm I 0 σ.val := σ.isSmoothForm.of_le (by simp)
  have hw1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 w := hwc.of_le (by simp)
  -- the area term of the action of `w (s, ·)` is the area swept from `s` to `s₀` plus the area
  -- of `u`
  have heq : (fun s ↦ σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, t)) = fun s ↦
      (rectangleIntegral σ.val (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) (0, 0) (1, 1) +
        rectangleIntegral σ.val u (0, 0) (1, 1)) - ∫ t in 0..1, H t (w (s, t)) := by
    funext s
    -- the path `w (s, ·)` is joined to `γ₀` through the variation from `s` to `s₀`, then `u`
    have hcyl : IsSmoothSeamedCylinder I f (fun t ↦ w (s, t)) γ₀
        (rectangleTrans (w ∘ Prod.map (fun r ↦ s + (s₀ - s) * r) id) u) :=
      (isSmoothSeamedCylinder_comp_prodMap_affine hwc hseam s s₀).trans hu fun t ↦ by
        simp [hu.apply_zero]
    rw [seamedReferenceAction_eq hT hcyl,
      cylinderAction_rectangleTrans hσ H (hw1.comp (contMDiff_prodMap_affine s s₀))
        (hu.contMDiff.of_le (by simp)) fun t ↦ by simp [hu.apply_zero], cylinderAction_def]
    simp only [comp_apply, Prod.map_apply, mul_zero, add_zero, id_eq]
    ring
  rw [heq]
  exact h.hasDerivAt_sub_intervalIntegral hH hw1
    ((hasDerivAt_rectangleIntegral_comp_prodMap_affine hσ hw1 s₀ 0 1).add_const _)

/-! ### Critical points of the seamed action -/

/-- A path {lean}`γ` is a *critical point of the action of {lean}`f`-seamed paths relative to the
reference path* {lean}`γ₀` when it is a smooth path joined to {lean}`γ₀` by a smooth
{lean}`f`-seamed cylinder, hence an {lean}`f`-seamed path
({forward}`TauCeti.SmoothTwoForm.IsSeamedReferenceActionCritical.apply_one`), and, for every smooth
variation $`w` through {lean}`f`-seamed paths starting at {lean}`γ`, the action
$`\mathcal{A}_H(w (s, \cdot))` relative to {lean}`γ₀` has derivative $`0` at $`s = 0`. -/
structure IsSeamedReferenceActionCritical (σ : SmoothTwoForm I M) (f : M → M) (H : ℝ → M → ℝ)
    (γ₀ γ : ℝ → M) : Prop where
  /-- A critical path is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ
  /-- A critical path is joined to the reference path by a smooth seamed cylinder. -/
  exists_isSmoothSeamedCylinder : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u
  /-- The action is stationary along every variation through seamed paths. -/
  hasDerivAt : ∀ ⦃w : ℝ × ℝ → M⦄, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w →
    (∀ s, w (s, 1) = f (w (s, 0))) → (∀ t, w (0, t) = γ t) →
    HasDerivAt (fun s ↦ σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, t)) 0 0

omit [FiniteDimensional ℝ E] in
/-- A critical point of the action of {lean}`f`-seamed paths is an {lean}`f`-seamed path. -/
theorem IsSeamedReferenceActionCritical.apply_one
    (hc : σ.IsSeamedReferenceActionCritical f H γ₀ γ) : γ 1 = f (γ 0) :=
  hc.exists_isSmoothSeamedCylinder.choose_spec.source_apply_one

/-- Along a smooth variation through seamed paths of a path {lean}`γ` joined to {lean}`γ₀` by a
smooth seamed cylinder, the action relative to {lean}`γ₀` has at $`s = 0` the derivative given by
the first variation formula. -/
private theorem IsNondegenerate.hasDerivAt_seamedReferenceAction_zero (h : σ.IsNondegenerate)
    (hT : VanishesOnSeamedTori f σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hcyl : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u) (hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ w)
    (hseam : ∀ s, w (s, 1) = f (w (s, 0))) (h0 : ∀ t, w (0, t) = γ t) :
    HasDerivAt (fun s ↦ σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, t))
      (∫ t in 0..1, σ.val (w (0, t))
        ![mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (0, 1) - σ.hamiltonianVectorField (H t) (w (0, t)),
          mfderiv 𝓘(ℝ, ℝ × ℝ) I w (0, t) (1, 0)]) 0 :=
  h.hasDerivAt_seamedReferenceAction hT hH hwc hseam (funext h0 ▸ hcyl)

/-- *Seamed paths solving the Hamiltonian equation are critical.* For a nondegenerate two-form
vanishing on {lean}`f`-seamed tori and a jointly $`C^1` Hamiltonian, a smooth path joined to
{lean}`γ₀` by a smooth {lean}`f`-seamed cylinder which solves $`\gamma' = X_{H_t}(\gamma)` at the
times $`t \in (0, 1)` is a critical point of the action relative to {lean}`γ₀`. -/
theorem IsNondegenerate.isSeamedReferenceActionCritical (h : σ.IsNondegenerate)
    (hT : VanishesOnSeamedTori f σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hcyl : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u)
    (hsol : ∀ t ∈ Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H t) (γ t)))) :
    σ.IsSeamedReferenceActionCritical f H γ₀ γ where
  contMDiff := hγ
  exists_isSmoothSeamedCylinder := hcyl
  hasDerivAt w hwc hw h0 := by
    convert h.hasDerivAt_seamedReferenceAction_zero hT hH hcyl hwc hw h0 using 1
    exact (σ.intervalIntegral_apply_sub_hamiltonianVectorField_eq_zero
      (fun t ht ↦ hsol t (by rwa [uIoo_of_le zero_le_one] at ht))
      (fun t ↦ (hwc (0, t)).mdifferentiableAt (by simp)) h0).symm

/-- *Seamed solutions are critical.* For a nondegenerate two-form vanishing on {lean}`f`-seamed tori
and a jointly $`C^1` Hamiltonian, a smooth seamed solution of $`X_H` with seam {lean}`f` joined to
{lean}`γ₀` by a smooth {lean}`f`-seamed cylinder is a critical point of the action relative to
{lean}`γ₀`. -/
theorem IsNondegenerate.isSeamedReferenceActionCritical_of_mem_seamedSolutions
    (h : σ.IsNondegenerate) (hT : VanishesOnSeamedTori f σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hcyl : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u)
    (hsol : γ ∈ seamedSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) f) :
    σ.IsSeamedReferenceActionCritical f H γ₀ γ :=
  h.isSeamedReferenceActionCritical hT hH hγ hcyl fun t _ ↦ (mem_seamedSolutions.mp hsol).1 t

/-- *The chart variations of a seamed path.* Let {lean}`γ` be a critical point of the seamed action,
$`J \subseteq (0, 1)` an open set of times on which {lean}`γ` stays in the chart at {lean}`x₀`, and
{lean}`φ` a smooth profile supported in {lean}`J` such that the points
$`\psi(\gamma(t)) + (c\,\varphi(t)) \cdot e`, $`|c| \le 1`, stay in the chart target. Write $`g(t)`
for the pairing of the obstruction $`\gamma' - X_H` at $`t` with the tangent vector of chart
coordinates {lean}`e` at $`\gamma t`. Then $`\int_0^1 \varphi g = 0`. The chart variation leaves
{lean}`γ` unchanged outside {lean}`J`, in particular at the times $`0` and $`1`, so it is a
variation through seamed paths. -/
private theorem IsSeamedReferenceActionCritical.integral_mul_apply_eq_zero [I.Boundaryless]
    (hc : σ.IsSeamedReferenceActionCritical f H γ₀ γ) (h : σ.IsNondegenerate)
    (hT : VanishesOnSeamedTori f σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {x₀ : M} {J : Set ℝ} {φ : ℝ → ℝ} {e : E} (hJo : IsOpen J) (hJ01 : J ⊆ Ioo 0 1)
    (hJ : ∀ t ∈ J, γ t ∈ (extChartAt I x₀).source)
    (hTJ : ∀ t ∈ J, ∀ c : ℝ, |c| ≤ 1 →
      extChartAt I x₀ (γ t) + (c * φ t) • e ∈ (extChartAt I x₀).target)
    (hφ : ContDiff ℝ ∞ φ) (hφJ : tsupport φ ⊆ J) :
    ∫ t in 0..1, φ t * σ.val (γ t) ![Manifold.curveVelocity I γ t -
      σ.hamiltonianVectorField (H t) (γ t), (trivializationAt E (TangentSpace I) x₀).symmL ℝ
        (γ t) e] = 0 := by
  have hwc : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (Manifold.sinChartVariation I γ x₀ J φ e) :=
    Manifold.contMDiff_sinChartVariation hJo hJ hTJ hφ hφJ hc.contMDiff
  -- the variation fixes the end points `γ 0` and `γ 1`, so it runs through seamed paths
  have hseam (s : ℝ) : Manifold.sinChartVariation I γ x₀ J φ e (s, 1) =
      f (Manifold.sinChartVariation I γ x₀ J φ e (s, 0)) := by
    rw [Manifold.sinChartVariation_of_notMem (fun h1 ↦ (hJ01 h1).2.false),
      Manifold.sinChartVariation_of_notMem (fun h0 ↦ (hJ01 h0).1.false), hc.apply_one]
  have h0 := Manifold.sinChartVariation_zero (φ := φ) (e := e) hJ
  -- the first-variation integrand along the chart variation is `φ g`
  exact (intervalIntegral.integral_congr fun t _ ↦ (σ.apply_mfderiv_sinChartVariation
    (n := ⊤) le_top hJo hJ hTJ hφ hφJ hc.contMDiff t).symm).trans
    ((h.hasDerivAt_seamedReferenceAction_zero hT hH hc.exists_isSmoothSeamedCylinder hwc hseam
      h0).unique (hc.hasDerivAt hwc hseam h0))

/-- *Critical points of the seamed action solve the Hamiltonian equation.* Let {lean}`σ` be a
nondegenerate two-form vanishing on {lean}`f`-seamed tori on a manifold without boundary modelled on
a finite-dimensional space, and {lean}`H` a jointly $`C^1` Hamiltonian. Then a critical point
{lean}`γ` of the action of {lean}`f`-seamed paths relative to {lean}`γ₀` solves
$`\gamma' = X_{H_t}(\gamma)` at every time $`t_0 \in [0, 1]`: the first variation vanishes along its
chart variations supported in $`(0, 1)`. -/
theorem IsSeamedReferenceActionCritical.hasMFDerivAt [I.Boundaryless]
    (hc : σ.IsSeamedReferenceActionCritical f H γ₀ γ) (h : σ.IsNondegenerate)
    (hT : VanishesOnSeamedTori f σ.val) (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I γ t₀
      ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H t₀) (γ t₀))) := by
  rw [← h.curveVelocity_eq_hamiltonianVectorField_of_forall_integral_mul_eq_zero hH (n := ⊤)
    le_top hc.contMDiff (fun _ _ _ _ hJo hJ01 hJ hTJ hφ hφJ ↦
      hc.integral_mul_apply_eq_zero h hT hH hJo hJ01 hJ hTJ hφ hφJ) ht₀]
  exact Manifold.hasMFDerivAt_curveVelocity
    ((hc.contMDiff t₀).mdifferentiableAt (by simp))

/-- *The critical points of the seamed action.* Let {lean}`σ` be a nondegenerate two-form vanishing
on {lean}`f`-seamed tori on a manifold without boundary modelled on a finite-dimensional space, and
{lean}`H` a jointly $`C^1` Hamiltonian. A smooth path joined to the reference path {lean}`γ₀` by a
smooth {lean}`f`-seamed cylinder is a critical point of the action relative to {lean}`γ₀` exactly
when it solves $`\gamma' = X_{H_t}(\gamma)` at every time $`t \in (0, 1)`. -/
theorem IsNondegenerate.isSeamedReferenceActionCritical_iff [I.Boundaryless]
    (h : σ.IsNondegenerate) (hT : VanishesOnSeamedTori f σ.val)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (uncurry H)) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ)
    (hcyl : ∃ u, IsSmoothSeamedCylinder I f γ γ₀ u) :
    σ.IsSeamedReferenceActionCritical f H γ₀ γ ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, HasMFDerivAt 𝓘(ℝ, ℝ) I γ t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (σ.hamiltonianVectorField (H t) (γ t))) :=
  ⟨fun hc _ ht ↦ hc.hasMFDerivAt h hT hH (Ioo_subset_Icc_self ht),
    h.isSeamedReferenceActionCritical hT hH hγ hcyl⟩

/-! ### Reversing time -/

omit [FiniteDimensional ℝ E] in
/-- *Reversing time in seamed Hamiltonian solutions.* For mutually inverse {lean}`f` and {lean}`g`,
the curve $`t \mapsto \gamma (1 - t)` is a seamed solution of the Hamiltonian {lean}`H` with seam
{lean}`g` exactly when {lean}`γ` is a seamed solution of the reversed Hamiltonian
$`(t, x) \mapsto -H (1 - t) x` with seam {lean}`f`: both the time and the Hamiltonian vector field
change sign. -/
theorem comp_one_sub_mem_seamedSolutions_hamiltonianVectorField_iff {g : M → M}
    (hgf : LeftInverse g f) (hfg : RightInverse g f) :
    (fun t ↦ γ (1 - t)) ∈ seamedSolutions (fun t ↦ σ.hamiltonianVectorField (H t)) g ↔
      γ ∈ seamedSolutions (fun t ↦ σ.hamiltonianVectorField fun x ↦ -H (1 - t) x) f := by
  rw [comp_one_sub_mem_seamedSolutions_iff hgf hfg]
  have h : (fun t x ↦ -σ.hamiltonianVectorField (H (1 - t)) x) =
      fun t ↦ σ.hamiltonianVectorField fun x ↦ -H (1 - t) x :=
    funext fun t ↦ funext fun x ↦ (hamiltonianVectorField_neg (f := H (1 - t)) x).symm
  rw [h]

omit [FiniteDimensional ℝ E] in
/-- *Reversing time preserves the critical points of the seamed action.* Let {lean}`σ` vanish on
{lean}`f`-seamed tori and let {lean}`g` be inverse to {lean}`f`. If {lean}`γ` is a critical point of
the action of {lean}`f`-seamed paths relative to {lean}`γ₀`, then $`t \mapsto \gamma (1 - t)` is a
critical point of the action of {lean}`g`-seamed paths relative to $`t \mapsto \gamma_0 (1 - t)`,
for the reversed Hamiltonian $`(t, x) \mapsto -H (1 - t) x`. -/
theorem IsSeamedReferenceActionCritical.comp_one_sub {g : M → M}
    (hc : σ.IsSeamedReferenceActionCritical f H γ₀ γ) (hT : VanishesOnSeamedTori f σ.val)
    (hgf : LeftInverse g f) (hfg : RightInverse g f) :
    σ.IsSeamedReferenceActionCritical g (fun t x ↦ -H (1 - t) x) (fun t ↦ γ₀ (1 - t))
      (fun t ↦ γ (1 - t)) where
  contMDiff := hc.contMDiff.comp (contDiff_const.sub contDiff_id).contMDiff
  exists_isSmoothSeamedCylinder :=
    let ⟨_, hu⟩ := hc.exists_isSmoothSeamedCylinder
    ⟨_, hu.comp_prodMap_id_one_sub hgf⟩
  hasDerivAt w hw hseam h0 := by
    -- the variation `w` run backwards in `t` is a variation through `f`-seamed paths from `γ`
    have hd := hc.hasDerivAt (w := w ∘ Prod.map id fun t ↦ 1 - t)
      (hw.comp (contDiff_id.prodMap (contDiff_const.sub contDiff_id)).contMDiff)
      (fun s ↦ by simp [hseam s, hfg (w (s, 0))]) fun t ↦ by simp [h0]
    -- and reversing time negates the action of each path of the variation
    have heq : (fun s ↦ σ.seamedReferenceAction g (fun t x ↦ -H (1 - t) x)
        (fun t ↦ γ₀ (1 - t)) fun t ↦ w (s, t)) =
        fun s ↦ -σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, 1 - t) := funext fun s ↦ by
      simpa only [sub_sub_cancel] using
        seamedReferenceAction_comp_one_sub (γ := fun t ↦ w (s, 1 - t)) hT hgf hfg
    have hd' : HasDerivAt (fun s ↦ σ.seamedReferenceAction f H γ₀ fun t ↦ w (s, 1 - t)) 0 0 := by
      simpa only [Function.comp_apply, Prod.map_apply, id_eq] using hd
    rw [heq]
    exact hd'.neg.congr_deriv neg_zero

omit [FiniteDimensional ℝ E] in
/-- *Reversing time preserves the critical points of the seamed action*, as a characterization: for
{lean}`σ` vanishing on {lean}`f`-seamed tori and {lean}`g` inverse to {lean}`f`, the curve
$`t \mapsto \gamma (1 - t)` is a critical point of the action of {lean}`g`-seamed paths relative to
$`t \mapsto \gamma_0 (1 - t)` for the reversed Hamiltonian $`(t, x) \mapsto -H (1 - t) x` exactly
when {lean}`γ` is a critical point of the action of {lean}`f`-seamed paths relative to {lean}`γ₀`
for {lean}`H`. -/
theorem isSeamedReferenceActionCritical_comp_one_sub_iff {g : M → M}
    (hT : VanishesOnSeamedTori f σ.val) (hgf : LeftInverse g f) (hfg : RightInverse g f) :
    σ.IsSeamedReferenceActionCritical g (fun t x ↦ -H (1 - t) x) (fun t ↦ γ₀ (1 - t))
        (fun t ↦ γ (1 - t)) ↔ σ.IsSeamedReferenceActionCritical f H γ₀ γ := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.comp_one_sub hT hgf hfg⟩
  -- reversing time twice is the identity
  simpa only [sub_sub_cancel, neg_neg] using hc.comp_one_sub (hT.of_rightInverse hfg) hfg hgf

end SmoothTwoForm

end TauCeti
