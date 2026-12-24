/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Digon.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Triangle.Edge
import scripts.DocRoles

set_option doc.verso true

/-!
# The orbit continuations of a triangle field

A triangle field $`W` on $`M \times \mathbb{R}^2` from $`X_0` through $`X_1` to $`X_2`
({name}`TauCeti.IsTriangleField`) compares the composite of two continuations
$`f_0 \rightsquigarrow f_1 \rightsquigarrow f_2` with the direct continuation
$`f_0 \rightsquigarrow f_2`. Its trajectories from the source $`(0, 0)` to the sink $`(1, 1)` of the
ordered triangle run over the source-to-sink orbits of the triangle base, which form an interval
$`[0, \infty)` of orbit parameters: the diagonal at $`0`, the direct continuation, and the broken
pair of edges through the corner $`(1, 0)` in the limit $`\infty`, the composite continuation. This
file reads the trajectories of $`W` over one such orbit as the trajectories of a continuation field
on $`M \times \mathbb{R}`, and shows that over the orbits of parameter in a bounded interval
$`[0, C S]` these continuation fields form a family of continuation fields from $`X_0` to $`X_2`,
starting at the diagonal.

*The orbit curves.* For $`\sigma \ge 0`, the orbit curve $`t \mapsto (\Phi_{\sigma} t, t)`
({name}`TauCeti.triangleBaseOrbitCurve`), with $`\Phi_{\sigma}` the flow of the interval base for
the time $`\sigma`, runs from the source to the sink along the orbit of parameter $`C \sigma`, and
moves at the speed of the interval base in its parameter $`t`: the base field of $`W` at its point
of parameter $`t` is $`C t (1 - t^2)` times its velocity
({name}`TauCeti.neg_gradient_triangleBasePotential_triangleBaseOrbitCurve`). So the continuation
field of $`W` along this curve ({name}`TauCeti.curveContinuationField`), the *orbit continuation
field* $`\operatorname{triangleOrbitContinuationField}(C, W, \sigma)`, reads the trajectories of
$`W` along the curve: its integral curves are those of $`W` along the orbit
({forward}`TauCeti.IsTriangleField.isMIntegralCurve_triangleOrbitContinuationField_iff`), and its
middle-level slice from $`p` to $`r` consists of the points $`x` through which, at the point
$`(\Phi_{\sigma} (1 / 2), 1 / 2)` of the orbit, a trajectory of $`W` runs from $`(p, (0, 0))` to
$`(r, (1, 1))`
({forward}`TauCeti.IsTriangleField.morseContinuationSlice_triangleOrbitContinuationField`).

*The orbit family.* The orbit continuation fields are continuation fields from $`X_0` to $`X_2`
({forward}`TauCeti.IsTriangleField.isContinuationField_triangleOrbitContinuationField`). Since the
orbit curves of the times $`\sigma \in [0, S]` leave the source uniformly in $`\sigma`, and those of
all times $`\sigma \ge 0` reach the sink uniformly, the fields
$`\lambda \mapsto \operatorname{triangleOrbitContinuationField}(C, W, S \lambda)`,
$`\lambda \in [0, 1]`, form a family of continuation fields in the sense of
{name}`TauCeti.IsContinuationFamily`
({forward}`TauCeti.IsTriangleField.isContinuationFamily_triangleOrbitContinuationField`). At
$`\lambda = 0` it is the field of $`W` along the diagonal
({forward}`TauCeti.triangleOrbitContinuationField_zero`), the direct continuation from $`X_0` to
$`X_2` of {name}`TauCeti.IsTriangleField.isContinuationField_diagonal`. Its digon trajectories
({name}`TauCeti.morseDigonSlice`) are the trajectories of $`W` from the source to the sink over the
orbits of parameter at most $`C S`, each recorded by its point on the level $`v = 1 / 2`
({forward}`TauCeti.IsTriangleField.mem_morseDigonSlice_triangleOrbitContinuationField`).

So the trajectories of $`W` over the bounded part of the triangle are the digon trajectories of a
family of continuation fields, the moduli spaces of the digon homotopy of
{module}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Digon.Basic`, whose edges are the
direct continuation along the diagonal and the continuation along the orbit curve of time $`S`. The
corner $`(1, 0)`, where the orbits break into the two edge continuations as $`S \to \infty`, is not
reached by this family.

## Main definitions

* {forward}`TauCeti.triangleOrbitContinuationField`: the continuation field of a field on
  $`M \times \mathbb{R}^2` along the orbit curve of time $`\sigma` of the triangle base.

## Main results

* {forward}`TauCeti.IsTriangleField.isMIntegralCurve_triangleOrbitContinuationField_iff`: its
  trajectories are those of $`W` along the orbit.
* {forward}`TauCeti.IsTriangleField.snd_eq_triangleBaseOrbitCurve_of_isMIntegralCurve`: a trajectory
  of $`W` through a point of an orbit curve runs along the curve.
* {forward}`TauCeti.IsTriangleField.morseContinuationSlice_triangleOrbitContinuationField`: its
  continuation slices.
* {forward}`TauCeti.IsTriangleField.isContinuationField_triangleOrbitContinuationField`: it is a
  continuation field from $`X_0` to $`X_2`.
* {forward}`TauCeti.IsTriangleField.isContinuationFamily_triangleOrbitContinuationField`: over the
  times in $`[0, S]` the orbit continuation fields form a family of continuation fields.
* {forward}`TauCeti.triangleOrbitContinuationField_zero`: at time $`0` it is the field along the
  diagonal.
* {forward}`TauCeti.IsTriangleField.mem_morseDigonSlice_triangleOrbitContinuationField`: the digon
  trajectories of the orbit family are the trajectories of $`W` over the bounded part of the
  triangle.
* {forward}`TauCeti.contMDiff_triangleOrbitContinuationField`: the orbit continuation fields are as
  smooth as $`W`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2, Lemmas 4.2 and 4.3 (homotopic continuations, and the
  composition of continuation maps through a two-parameter family).
-/

public section

open Filter Set
open scoped ContDiff Gradient Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-! ### The orbit continuation fields -/

variable (C : ℝ)
  (W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z) in
/-- The *orbit continuation field* of time {lean}`σ` of a field {lean}`W` on
$`M \times \mathbb{R}^2`: its continuation field along the orbit curve
$`t \mapsto (\Phi_{\sigma} t, t)` of the triangle base ({name}`TauCeti.triangleBaseOrbitCurve`),
with space component $`W (x, (\Phi_{\sigma} t, t))` read in {lean}`M` and time component
$`C t (1 - t^2)`. For a triangle field {lean}`W` at rate {lean}`C` with $`C \sigma \ge 0`, its
trajectories are those of {lean}`W` along the orbit
({forward}`TauCeti.IsTriangleField.isMIntegralCurve_triangleOrbitContinuationField_iff`). -/
noncomputable def triangleOrbitContinuationField (σ : ℝ) :
    (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z :=
  curveContinuationField C W (triangleBaseOrbitCurve C σ)

variable {C : ℝ}
  {W : (z : M × WithLp 2 (ℝ × ℝ)) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) z}
  {σ : ℝ}

/-- The space component of the orbit continuation field is the space component of {lean}`W` on the
orbit curve. -/
@[simp]
theorem triangleOrbitContinuationField_fst (z : M × ℝ) :
    (triangleOrbitContinuationField C W σ z : E × ℝ).1 =
      (W (z.1, triangleBaseOrbitCurve C σ z.2) : E × WithLp 2 (ℝ × ℝ)).1 :=
  curveContinuationField_fst z

/-- The time component of the orbit continuation field is the field $`C t (1 - t^2)` of the interval
base. -/
@[simp]
theorem triangleOrbitContinuationField_snd (z : M × ℝ) :
    (triangleOrbitContinuationField C W σ z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) :=
  curveContinuationField_snd z

/-- *The orbit continuation field of time $`0` is the field along the diagonal*, the direct
continuation of {name}`TauCeti.IsTriangleField.isContinuationField_diagonal`. -/
theorem triangleOrbitContinuationField_zero :
    triangleOrbitContinuationField C W 0 =
      lineContinuationField C W (WithLp.toLp 2 (0, 0)) (WithLp.toLp 2 (1, 1)) := by
  funext z
  refine Prod.ext ?_ ?_
  · rw [triangleOrbitContinuationField_fst, lineContinuationField_fst, triangleBaseOrbitCurve_zero]
  · rw [triangleOrbitContinuationField_snd, lineContinuationField_snd]

/-- *The orbit continuation fields are as smooth as {lean}`W`*, for $`C \sigma \ge 0`. -/
theorem contMDiff_triangleOrbitContinuationField [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ∞ω}
    (hCσ : 0 ≤ C * σ)
    (hW : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ)))
      (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))).tangent n
      fun z ↦ (⟨z, W z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ)))
        (M × WithLp 2 (ℝ × ℝ)))) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent n fun z ↦
      (⟨z, triangleOrbitContinuationField C W σ z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)) :=
  contMDiff_curveContinuationField hW (contDiff_triangleBaseOrbitCurve hCσ)

namespace IsTriangleField

variable {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hW : IsTriangleField X₀ X₁ X₂ C W)
include hW

/-- The base component of a triangle field along an orbit curve is $`C t (1 - t^2)` times the
velocity of the curve. -/
private theorem snd_triangleBaseOrbitCurve_eq (hCσ : 0 ≤ C * σ) (x : M) (t : ℝ) :
    (W (x, triangleBaseOrbitCurve C σ t) : E × WithLp 2 (ℝ × ℝ)).2 =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 (deriv (intervalBaseFlow C σ) t, 1) := by
  rw [hW.snd_eq, neg_gradient_triangleBasePotential_triangleBaseOrbitCurve hCσ]

omit hW in
/-- The second coordinate reads the parameter off the orbit curves. -/
private theorem exists_apply_triangleBaseOrbitCurve_sub_eq :
    ∃ ℓ : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ,
      ∀ t, ℓ (triangleBaseOrbitCurve C σ t - triangleBaseOrbitCurve C σ 0) = t :=
  ⟨(ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap,
    fun t ↦ by simp⟩

/-- *The trajectories of an orbit continuation field are those of {lean}`W` along the orbit.* For a
triangle field {lean}`W` at rate {lean}`C` and $`C \sigma \ge 0`, a curve {lean}`δ` in
$`M \times \mathbb{R}` is an integral curve of the orbit continuation field of time {lean}`σ`
exactly when $`s \mapsto (\delta(s)_1, (\Phi_{\sigma}(\delta(s)_2), \delta(s)_2))` is an integral
curve of {lean}`W`. -/
theorem isMIntegralCurve_triangleOrbitContinuationField_iff (hCσ : 0 ≤ C * σ)
    {δ : ℝ → M × ℝ} :
    IsMIntegralCurve δ (triangleOrbitContinuationField C W σ) ↔
      IsMIntegralCurve (fun s ↦ ((δ s).1, triangleBaseOrbitCurve C σ (δ s).2)) W :=
  have ⟨_, hℓ⟩ := exists_apply_triangleBaseOrbitCurve_sub_eq (C := C) (σ := σ)
  isMIntegralCurve_curveContinuationField_iff (hasDerivAt_triangleBaseOrbitCurve hCσ)
    (hW.snd_triangleBaseOrbitCurve_eq hCσ) hℓ

/-- *A trajectory through an orbit curve runs along it.* For a triangle field {lean}`W` at rate
{lean}`C` and $`C \sigma \ge 0`, an integral curve {lean}`γ` of {lean}`W` passing at time {lean}`s₀`
through the point of parameter $`\tau \in [0, 1]` of the orbit curve of time {lean}`σ` is at time
{lean}`s` at its point of parameter $`\Phi_{s - s_0} \tau`: the flow of the base carries it along
the curve. -/
theorem snd_eq_triangleBaseOrbitCurve_of_isMIntegralCurve (hCσ : 0 ≤ C * σ)
    {γ : ℝ → M × WithLp 2 (ℝ × ℝ)} (hγ : IsMIntegralCurve γ W) {s₀ τ : ℝ} (hτ : τ ∈ Icc 0 1)
    (hγ0 : (γ s₀).2 = triangleBaseOrbitCurve C σ τ) (s : ℝ) :
    (γ s).2 = triangleBaseOrbitCurve C σ (intervalBaseFlow C (s - s₀) τ) := by
  have h₀ : (γ s₀).2 ∈ triangleBase := hγ0 ▸ triangleBaseOrbitCurve_mem_triangleBase hCσ hτ
  rw [hW.snd_eq_triangleBaseFlow hγ h₀ s, hγ0,
    triangleBaseFlow_triangleBaseOrbitCurve C (s - s₀) σ ⟨by linarith [hτ.1], hτ.2⟩]

/-- *The continuation slices of an orbit continuation field.* For a triangle field {lean}`W` at rate
{lean}`C` and $`C \sigma \ge 0`, the middle-level slice of the continuation trajectories of the
orbit continuation field of time {lean}`σ` from $`(p, 0)` to $`(r, 1)` consists of the points $`x`
such that a trajectory of {lean}`W` through $`(x, (\Phi_{\sigma} (1 / 2), 1 / 2))` runs from
$`(p, (0, 0))` to $`(r, (1, 1))`. For $`C > 0` these are the trajectories of {lean}`W` from the
source to the sink over the orbit of parameter $`C \sigma`
({name}`TauCeti.triangleBaseOrbitParameter_triangleBaseOrbitCurve`). -/
theorem morseContinuationSlice_triangleOrbitContinuationField (hCσ : 0 ≤ C * σ) (p r : M) :
    morseContinuationSlice (triangleOrbitContinuationField C W σ) p r =
      {x | ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (x, triangleBaseOrbitCurve C σ (1 / 2)) ∧
          Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
            Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1)))} := by
  obtain ⟨_, hℓ⟩ := exists_apply_triangleBaseOrbitCurve_sub_eq (C := C) (σ := σ)
  have h := morseContinuationSlice_curveContinuationField_eq
    (hasDerivAt_triangleBaseOrbitCurve hCσ) (hW.snd_triangleBaseOrbitCurve_eq hCσ) hℓ
    (fun γ hγ hγ0 s ↦
      ⟨_, hW.snd_eq_triangleBaseOrbitCurve_of_isMIntegralCurve hCσ hγ
        ⟨by norm_num, by norm_num⟩ hγ0 s⟩) p r
  rwa [triangleBaseOrbitCurve_apply_zero, triangleBaseOrbitCurve_apply_one] at h

/-- *The orbit continuation fields form a family of continuation fields.* For a triangle field
{lean}`W` from {lean}`X₀` through {lean}`X₁` to {lean}`X₂` at rate $`C \ge 0` and a time $`S \ge 0`,
the orbit continuation fields
$`\lambda \mapsto \operatorname{triangleOrbitContinuationField}(C, W, S \lambda)` of the times in
$`[0, S]` form a family of continuation fields from {lean}`X₀` to {lean}`X₂`: the orbit curves of
these times leave the source and reach the sink of the triangle uniformly. -/
theorem isContinuationFamily_triangleOrbitContinuationField (hC : 0 ≤ C) {S : ℝ} (hS : 0 ≤ S) :
    IsContinuationFamily X₀ X₂ C fun l ↦ triangleOrbitContinuationField C W (S * l) where
  snd_eq _ _ z _ := triangleOrbitContinuationField_snd z
  eventually_fst_eq_left := by
    filter_upwards [eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_zero_zero
      hC S hW.eventually_fst_eq_source] with t ht l hl x
    rw [triangleOrbitContinuationField_fst]
    exact ht (S * l) ⟨mul_nonneg hS hl.1, mul_le_of_le_one_right hS hl.2⟩ x
  eventually_fst_eq_right := by
    filter_upwards [eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_one_one
      hC hW.eventually_fst_eq_sink] with t ht l hl x
    rw [triangleOrbitContinuationField_fst]
    exact ht (S * l) (mul_nonneg hS hl.1) x

/-- *The orbit continuation fields are continuation fields* from {lean}`X₀` to {lean}`X₂`, for a
triangle field at rate $`C \ge 0` and a time $`\sigma \ge 0`. -/
theorem isContinuationField_triangleOrbitContinuationField (hC : 0 ≤ C) (hσ : 0 ≤ σ) :
    IsContinuationField X₀ X₂ C (triangleOrbitContinuationField C W σ) := by
  simpa using (hW.isContinuationFamily_triangleOrbitContinuationField hC hσ).isContinuationField
    (right_mem_Icc.2 zero_le_one)

/-- *The digon trajectories of the orbit family.* For a triangle field {lean}`W` at rate $`C \ge 0`
and a time $`S \ge 0`, the digon trajectories from {lean}`p` to {lean}`r` of the family of orbit
continuation fields of the times in $`[0, S]` are the pairs $`(\lambda, x)` with
$`\lambda \in [0, 1]` such that a trajectory of {lean}`W` through
$`(x, (\Phi_{S \lambda}(1 / 2), 1 / 2))` runs from $`(p, (0, 0))` to $`(r, (1, 1))`: the
trajectories of {lean}`W` from the source to the sink over the orbits of parameter at most $`C S`,
recorded on the level $`v = 1 / 2`. -/
theorem mem_morseDigonSlice_triangleOrbitContinuationField (hC : 0 ≤ C) {S : ℝ} (hS : 0 ≤ S)
    {p r : M} {y : ℝ × M} :
    y ∈ morseDigonSlice (fun l ↦ triangleOrbitContinuationField C W (S * l)) p r ↔
      y.1 ∈ Icc 0 1 ∧ ∃ γ : ℝ → M × WithLp 2 (ℝ × ℝ), IsMIntegralCurve γ W ∧
        γ 0 = (y.2, triangleBaseOrbitCurve C (S * y.1) (1 / 2)) ∧
          Tendsto γ atBot (𝓝 (p, WithLp.toLp 2 (0, 0))) ∧
            Tendsto γ atTop (𝓝 (r, WithLp.toLp 2 (1, 1))) := by
  rw [mem_morseDigonSlice]
  refine and_congr_right fun hy ↦ ?_
  rw [hW.morseContinuationSlice_triangleOrbitContinuationField
    (mul_nonneg hC (mul_nonneg hS hy.1)), mem_ofPred_eq]

end IsTriangleField

end TauCeti
