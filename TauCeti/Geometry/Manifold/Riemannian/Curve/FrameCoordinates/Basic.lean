/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import TauCeti.Analysis.InnerProductSpace.Complex.PairCoordinates
public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.Riemannian.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner products of curve velocities with tangent fields

For a pair of tangent fields $`s = (s_0, s_1)` and a curve $`\gamma` in a Riemannian manifold, the
complex number $`\langle s_0, \gamma' \rangle + i \langle s_1, \gamma' \rangle` packages the two
inner products with the velocity $`\gamma'(t)`
({forward}`TauCeti.Manifold.frameVelocityCoordinates`), via {name}`TauCeti.innerPairCoordinates`.
When the span of $`s` at $`\gamma t` contains the velocity, it vanishes exactly where the velocity
does; if $`s` is moreover orthonormal at $`\gamma t`, it determines the velocity,
$`\gamma' = \operatorname{Re} z \cdot s_0 + \operatorname{Im} z \cdot s_1`, and has the norm of the
velocity. It is periodic along a periodic curve, continuous along a $`C^1` curve for a continuous
metric and tangent fields continuous on a set containing the curve, and $`C^k` along a $`C^{k+1}`
curve for a $`C^k` metric and tangent fields $`C^k` on such a set.

For velocity inner products $`z` continuous and nonzero on $`[0, 1]` with equal normalized
endpoints, normalized coordinates $`z / \|z\|` form a loop in the unit circle $`S^1` by applying
{name (scope := "TauCeti.Topology.Circle.Normalize")}`ContinuousMap.exists_path_eq_div_norm` to the
restriction of $`z`. When the pair is orthonormal along the curve and its span contains the
velocity, this is the unit tangent read in the pair: if $`\theta` is a continuous angle of this
loop, the unit tangent is $`T = \cos \theta s_0 + \sin \theta s_1`.

## Main results

* {forward}`TauCeti.Manifold.curveVelocity_eq_frameVelocityCoordinates`: reconstruction of the
  velocity.
* {forward}`TauCeti.Manifold.norm_frameVelocityCoordinates`: in a pair orthonormal at the evaluation
  point whose span contains the velocity, the coordinates have the norm of the velocity.
* {forward}`TauCeti.Manifold.frameVelocityCoordinates_eq_zero_iff`: the coordinates vanish exactly
  at stationary points when the span of the pair at the evaluation point contains the velocity.
* {forward}`TauCeti.Manifold.periodic_frameVelocityCoordinates`: periodicity along periodic curves.
* {forward}`TauCeti.Manifold.continuous_frameVelocityCoordinates`: continuity along $`C^1` curves.
* {forward}`TauCeti.Manifold.contDiffAt_frameVelocityCoordinates`: pointwise $`C^k` regularity.
* {forward}`TauCeti.Manifold.contDiff_frameVelocityCoordinates`: $`C^k` regularity along $`C^{k+1}`
  curves.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, second edition, Chapter 9.
-/

public section

open Bundle Set
open scoped Manifold ContDiff

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- The pair of inner products $`\langle s_0, \gamma' \rangle + i \langle s_1, \gamma' \rangle` with
the velocity of {lean}`γ` at {lean}`t`, where the tangent fields $`s = (s_0, s_1)` are evaluated at
{lean}`γ t`. For an orthonormal pair whose span contains the velocity, these are its reconstruction
coefficients. -/
def frameVelocityCoordinates (s : Fin 2 → Π x : M, TangentSpace I x) (γ : ℝ → M) (t : ℝ) : ℂ :=
  innerPairCoordinates (fun i ↦ s i (γ t)) (curveVelocity I γ t)

/-- The frame velocity coordinates are the two inner products of the velocity. -/
theorem frameVelocityCoordinates_def
    (s : Fin 2 → Π x : M, TangentSpace I x) (γ : ℝ → M) (t : ℝ) :
    frameVelocityCoordinates s γ t =
      innerPairCoordinates (fun i ↦ s i (γ t)) (curveVelocity I γ t) :=
  (rfl)

/-- The frame coordinates of the velocity written as a real component plus an imaginary one. -/
theorem frameVelocityCoordinates_eq_inner_add_mul_I
    (s : Fin 2 → Π x : M, TangentSpace I x) (γ : ℝ → M) (t : ℝ) :
    frameVelocityCoordinates s γ t =
      (inner ℝ (s 0 (γ t)) (curveVelocity I γ t) : ℂ) +
        (inner ℝ (s 1 (γ t)) (curveVelocity I γ t) : ℂ) * Complex.I :=
  (frameVelocityCoordinates_def s γ t).trans (innerPairCoordinates_eq_inner_add_mul_I _ _)

/-- The real part of the frame coordinates is the inner product with the first field. -/
@[simp]
theorem frameVelocityCoordinates_re (s : Fin 2 → Π x : M, TangentSpace I x) (γ : ℝ → M)
    (t : ℝ) : (frameVelocityCoordinates s γ t).re = inner ℝ (s 0 (γ t)) (curveVelocity I γ t) :=
  (congrArg Complex.re (frameVelocityCoordinates_def s γ t)).trans (innerPairCoordinates_re _ _)

/-- The imaginary part of the frame coordinates is the inner product with the second field. -/
@[simp]
theorem frameVelocityCoordinates_im (s : Fin 2 → Π x : M, TangentSpace I x) (γ : ℝ → M)
    (t : ℝ) : (frameVelocityCoordinates s γ t).im = inner ℝ (s 1 (γ t)) (curveVelocity I γ t) :=
  (congrArg Complex.im (frameVelocityCoordinates_def s γ t)).trans (innerPairCoordinates_im _ _)

/-- A pair orthonormal at {lean}`γ t` whose span contains the velocity recovers the velocity from
its complex coordinates: $`\gamma' = \operatorname{Re} z \cdot s_0 + \operatorname{Im} z \cdot s_1`.
For a local frame, the span condition follows from {name}`IsLocalFrameOn.generating`. -/
theorem curveVelocity_eq_frameVelocityCoordinates {s : Fin 2 → Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t : ℝ} (ho : Orthonormal ℝ (fun i ↦ s i (γ t)))
    (hsp : curveVelocity I γ t ∈ Submodule.span ℝ (range fun i ↦ s i (γ t))) :
    curveVelocity I γ t = (frameVelocityCoordinates s γ t).re • s 0 (γ t) +
      (frameVelocityCoordinates s γ t).im • s 1 (γ t) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hsp
  have hc' (i : Fin 2) : inner ℝ (s i (γ t)) (curveVelocity I γ t) = c i := by
    rw [← hc, ho.inner_right_fintype]
  rw [frameVelocityCoordinates_re, frameVelocityCoordinates_im, hc' 0, hc' 1, ← hc,
    Fin.sum_univ_two]

/-- Zero velocity has zero complex coordinates in any pair of tangent fields. -/
@[simp]
theorem frameVelocityCoordinates_eq_zero_of_curveVelocity_eq_zero
    {s : Fin 2 → Π x : M, TangentSpace I x} {γ : ℝ → M} {t : ℝ}
    (hv : curveVelocity I γ t = 0) : frameVelocityCoordinates s γ t = 0 := by
  apply Complex.ext <;> simp [hv]

/-- In a pair orthonormal at {lean}`γ t` whose span contains the velocity, the complex coordinates
of the velocity have the norm of the velocity. -/
theorem norm_frameVelocityCoordinates {s : Fin 2 → Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t : ℝ} (ho : Orthonormal ℝ (fun i ↦ s i (γ t)))
    (hsp : curveVelocity I γ t ∈ Submodule.span ℝ (range fun i ↦ s i (γ t))) :
    ‖frameVelocityCoordinates s γ t‖ = ‖curveVelocity I γ t‖ := by
  have h := congrArg (fun w ↦ inner ℝ w (curveVelocity I γ t))
    (curveVelocity_eq_frameVelocityCoordinates ho hsp)
  simp only [inner_add_left, real_inner_smul_left, ← frameVelocityCoordinates_re,
    ← frameVelocityCoordinates_im, real_inner_self_eq_norm_sq] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h]

/-- In a pair whose span at {lean}`γ t` contains the velocity, the complex coordinates of the
velocity vanish exactly where the velocity does. -/
@[simp]
theorem frameVelocityCoordinates_eq_zero_iff {s : Fin 2 → Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t : ℝ}
    (hsp : curveVelocity I γ t ∈ Submodule.span ℝ (range fun i ↦ s i (γ t))) :
    frameVelocityCoordinates s γ t = 0 ↔ curveVelocity I γ t = 0 := by
  refine ⟨fun h ↦ ?_, frameVelocityCoordinates_eq_zero_of_curveVelocity_eq_zero⟩
  have hker : Submodule.span ℝ (range fun i ↦ s i (γ t)) ≤
      (innerSL ℝ (curveVelocity I γ t)).toLinearMap.ker := by
    refine Submodule.span_le.mpr (range_subset_iff.mpr fun i ↦ ?_)
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply]
    fin_cases i
    · simpa [real_inner_comm] using congrArg Complex.re h
    · simpa [real_inner_comm] using congrArg Complex.im h
  have hself := hker hsp
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hself
  exact inner_self_eq_zero.mp hself

/-- Along an {lean}`a`-periodic curve, the frame coordinates of the velocity are {lean}`a`-periodic.
-/
theorem periodic_frameVelocityCoordinates (s : Fin 2 → Π x : M, TangentSpace I x) {γ : ℝ → M}
    {a : ℝ} (hp : Function.Periodic γ a) :
    Function.Periodic (frameVelocityCoordinates s γ) a := by
  intro t
  unfold frameVelocityCoordinates
  rw [hp.curveVelocity_add (I := I), hp t]

section Continuous

variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]

/-- For continuous tangent fields on a set and a continuous metric, the frame coordinates of
the velocity of a $`C^1` curve in that set are continuous. -/
theorem continuous_frameVelocityCoordinates {s : Fin 2 → Π x : M, TangentSpace I x}
    {u : Set M} (hs : ∀ i, ContinuousOn (fun x ↦ TotalSpace.mk' E x (s i x)) u) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hγu : ∀ t, γ t ∈ u) :
    Continuous (frameVelocityCoordinates s γ) := by
  have hv : Continuous (fun t ↦ TotalSpace.mk' E (γ t) (curveVelocity I γ t)) :=
    (ContMDiff.continuous_curveVelocityLift hγ).congr fun t ↦ curveVelocityLift_apply γ t
  have hframe (i : Fin 2) : Continuous (fun t ↦ TotalSpace.mk' E (γ t) (s i (γ t))) :=
    (hs i).comp_continuous hγ.continuous hγu
  have hi (i : Fin 2) : Continuous (fun t ↦ inner ℝ (s i (γ t)) (curveVelocity I γ t)) :=
    Continuous.inner_bundle (F := E) (E := fun x : M ↦ TangentSpace I x) (b := γ)
      (v := fun t ↦ s i (γ t)) (w := fun t ↦ curveVelocity I γ t) (hframe i) hv
  have h : Continuous (fun t ↦
      (inner ℝ (s 0 (γ t)) (curveVelocity I γ t) : ℂ) +
        (inner ℝ (s 1 (γ t)) (curveVelocity I γ t) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (hi 0)).add
      ((Complex.continuous_ofReal.comp (hi 1)).mul continuous_const)
  convert h using 1
  funext t
  exact frameVelocityCoordinates_eq_inner_add_mul_I s γ t

end Continuous

variable {k : ℕ∞ω} [IsManifold I 1 M]
  [IsContMDiffRiemannianBundle I k E (TangentSpace I : M → Type _)]

/-- If the two fields are $`C^k` along the curve at a parameter, the velocity coordinates there
are $`C^k` for a curve of regularity $`C^{k+1}`. -/
theorem contDiffAt_frameVelocityCoordinates {s : Fin 2 → Π x : M, TangentSpace I x}
    {γ : ℝ → M} {t : ℝ}
    (hs : ∀ i, ContMDiffAt 𝓘(ℝ) I.tangent k (fun r ↦ TotalSpace.mk' E (γ r) (s i (γ r))) t)
    (hγ : ContMDiffAt 𝓘(ℝ) I (k + 1) γ t) :
    ContDiffAt ℝ k (frameVelocityCoordinates s γ) t := by
  have hv : ContMDiffAt 𝓘(ℝ) I.tangent k
      (fun r ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) t := by
    exact (hγ.contMDiffAt_curveVelocityLift (m := k) le_rfl).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r ↦ (curveVelocityLift_apply γ r).symm)
  have hi (i : Fin 2) :
      ContDiffAt ℝ k (fun r ↦ inner ℝ (s i (γ r)) (curveVelocity I γ r)) t := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact ContMDiffAt.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x)
      (b := γ) (hs i) hv
  rw [funext (frameVelocityCoordinates_eq_inner_add_mul_I s γ)]
  simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using
    (Complex.ofRealCLM.contDiff.contDiffAt.comp t (hi 0)).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp t (hi 1)).mul
        (contDiffAt_const (c := Complex.I)))

/-- For $`C^k` tangent fields on a set and a $`C^k` metric, the frame coordinates of the
velocity of a $`C^{k+1}` curve in that set are $`C^k`. -/
theorem contDiff_frameVelocityCoordinates {s : Fin 2 → Π x : M, TangentSpace I x}
    {u : Set M} (hs : ∀ i, ContMDiffOn I I.tangent k (fun x ↦ TotalSpace.mk' E x (s i x)) u)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I (k + 1) γ) (hγu : ∀ t, γ t ∈ u) :
    ContDiff ℝ k (frameVelocityCoordinates s γ) := by
  exact contDiff_iff_contDiffAt.mpr fun t ↦ contDiffAt_frameVelocityCoordinates
    (fun i ↦ ((hs i).comp_contMDiff (hγ.of_le le_self_add) hγu).contMDiffAt) hγ.contMDiffAt

end TauCeti.Manifold
