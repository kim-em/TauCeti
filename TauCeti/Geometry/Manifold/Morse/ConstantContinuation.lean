/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.IntervalBase.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# Trajectories of the continuation field of a constant path

A continuation from a Morse function $`f_0` to a Morse function $`f_1` on $`M` counts trajectories
of a vector field on $`M \times \mathbb{R}` running from $`(p, 0)` to $`(q, 1)`, for critical points
$`p` of $`f_0` and $`q` of $`f_1`. For the large-constant product realization, the field has time
component $`C t (1 - t^2) - \partial_t f_t`, the negative gradient of $`C h(t) + f_t(x)` with
$`h(t) = (t^2 - 1)^2 / 4` for every metric $`dt^2 + g_t`. For the constant path $`f_t = f` there is
no time derivative, and with an adapted pseudo-gradient $`X` of $`f` in the space direction the
field is the product field

$`V(x, t) = (X x, C t (1 - t^2))` ({forward}`TauCeti.constantContinuationField`).

This file determines all of its trajectories between the critical points $`(p, 0)` and $`(q, 1)` of
the slab, on a compact boundaryless manifold $`M` and for $`C > 0`. The field is as smooth as $`X`
({forward}`TauCeti.contMDiff_constantContinuationField`).

* *Product structure.* A curve is an integral curve of $`V` exactly when its components are an
  integral curve of $`X` and a negative gradient trajectory of the base potential
  {forward_lean}`TauCeti.intervalBasePotential C`
  ({forward}`TauCeti.isMIntegralCurve_constantContinuationField_iff`).
* *Trajectories across the slab.* The trajectories from $`(p, 0)` to $`(q, 1)` are the curves
  $`s \mapsto (\varphi_s y, q_C(s + \tau))`, where $`y` lies on a trajectory of $`X` from $`p` to
  $`q`, $`\varphi` is the flow of $`X` and $`q_C` is the base trajectory
  {forward_lean}`TauCeti.intervalBaseOrbit C` from $`0` to $`1`. The two components run
  independently, so the parametrized trajectories correspond to the pairs
  $`(y, \tau) \in (W^u(p) \cap W^s(q)) \times \mathbb{R}`.
* *Trajectories in an end level.* The trajectories from $`(p, 0)` to $`(q, 0)`, and likewise from
  $`(p, 1)` to $`(q, 1)`, stay in the level and are the trajectories of $`X` from $`p` to $`q`. So
  the two ends of the slab carry the Morse trajectories of $`f` itself.
* *The constant-path identity.* Under the Morse–Smale condition, if
  $`\operatorname{ind}(p) \le \operatorname{ind}(q)` then a trajectory from $`(p, 0)` to $`(q, 1)`
  exists only for $`q = p`, and it is then $`s \mapsto (p, q_C(s + \tau))` for a shift $`\tau`. So
  between critical points of equal index there is exactly one unparametrized continuation trajectory
  from $`(p, 0)` to $`(p, 1)` and none from $`(p, 0)` to $`(q, 1)` with $`q \ne p`. These are the
  counts defining the continuation map, so for a constant path they form the identity matrix.
* *Product fields in general.* The argument for the space component applies to any product field
  $`(X(x), Y(b))` on $`M \times N`: under the Morse–Smale condition, the Morse index does not rise
  along a trajectory of it.

## Main declarations

* {forward}`TauCeti.constantContinuationField`: the field $`(X x, C t (1 - t^2))` on
  $`M \times \mathbb{R}`.
* {forward}`TauCeti.contMDiff_constantContinuationField`: it is as smooth as $`X`.
* {forward}`TauCeti.isMIntegralCurve_constantContinuationField_iff`: its integral curves are pairs.

In the namespace {name}`TauCeti.IsAdaptedPseudoGradient`:

* {forward (full := TauCeti.IsAdaptedPseudoGradient.isMIntegralCurve_constantContinuationField_and_tendsto_iff)}`isMIntegralCurve_constantContinuationField_and_tendsto_iff`:
  the trajectories from $`(p, 0)` to $`(q, 1)`.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.isMIntegralCurve_constantContinuationField_and_tendsto_level_iff)}`isMIntegralCurve_constantContinuationField_and_tendsto_level_iff`:
  the trajectories inside an end level.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.isMIntegralCurve_constantContinuationField_and_tendsto_iff_of_le)}`IsMorseSmale.isMIntegralCurve_constantContinuationField_and_tendsto_iff_of_le`:
  the constant-path identity.
* {forward (full := TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.manifoldMorseIndex_le_of_isMIntegralCurve_prodVectorField)}`IsMorseSmale.manifoldMorseIndex_le_of_isMIntegralCurve_prodVectorField`:
  the Morse index does not rise along a trajectory of a product field.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4, Exercise 1 (the continuation map of a constant path is the
  identity).
-/

public section

open Filter Set Topology
open scoped ContDiff Gradient Manifold

namespace TauCeti

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The *continuation field of a constant path* on $`M \times \mathbb{R}`: the product of a vector
field {lean}`X` on {lean}`M` with the negative gradient $`C t (1 - t^2)` of the base potential
$`C (t^2 - 1)^2 / 4` on $`\mathbb{R}`. Its time component is that of the continuation field of a
path $`f_t` of functions on {lean}`M`, $`C t (1 - t^2) - \partial_t f_t`, for the constant path
$`f_t = f`; with an adapted pseudo-gradient {lean}`X` of $`f` in the space direction, it is the
continuation field of that constant path. -/
noncomputable def constantContinuationField (X : (x : M) → TangentSpace I x) (C : ℝ) :
    (z : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) z :=
  Manifold.prodVectorField X fun t ↦ (-∇ (intervalBasePotential C) t : TangentSpace 𝓘(ℝ) t)

/-- The defining formula of {name}`TauCeti.constantContinuationField`: the product of {lean}`X` with
the negative gradient of the base potential, so the {name}`TauCeti.Manifold.prodVectorField` API
applies. -/
theorem constantContinuationField_def (X : (x : M) → TangentSpace I x) (C : ℝ) :
    constantContinuationField X C =
      Manifold.prodVectorField X fun t ↦ (-∇ (intervalBasePotential C) t : TangentSpace 𝓘(ℝ) t) :=
  (rfl)

/-- The space component of the continuation field of a constant path is the field {lean}`X`. -/
@[simp]
theorem constantContinuationField_fst (X : (x : M) → TangentSpace I x) (C : ℝ) (z : M × ℝ) :
    (constantContinuationField X C z).1 = X z.1 :=
  Manifold.prodVectorField_fst _ _ z

/-- The time component of the continuation field of a constant path is $`C t (1 - t^2)`. -/
@[simp]
theorem constantContinuationField_snd (X : (x : M) → TangentSpace I x) (C : ℝ) (z : M × ℝ) :
    (constantContinuationField X C z).2 = C * z.2 * (1 - z.2 ^ 2) :=
  (Manifold.prodVectorField_snd _ _ z).trans (by rw [gradient_intervalBasePotential]; ring)

/-- *The continuation field of a constant path is as smooth as {lean}`X`*: if the section
$`x \mapsto (x, X x)` of the tangent bundle of {lean}`M` is $`C^n`, so is the section
$`z \mapsto (z, V z)` of the tangent bundle of $`M \times \mathbb{R}`, for
$`V = (X x, C t (1 - t^2))`. For a smooth pseudo-gradient this is the smoothness under which $`V`
has transition diffeomorphisms. -/
theorem contMDiff_constantContinuationField [IsManifold I 1 M] {X : (x : M) → TangentSpace I x}
    {n : WithTop ℕ∞} (hX : ContMDiff I I.tangent n fun x ↦ (⟨x, X x⟩ : TangentBundle I M))
    (C : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)).tangent n
      fun z ↦ (⟨z, constantContinuationField X C z⟩ : TangentBundle (I.prod 𝓘(ℝ)) (M × ℝ)) := by
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ -∇ (intervalBasePotential C) t := by
    simp only [gradient_intervalBasePotential]
    exact ContDiff.contMDiff (by fun_prop)
  rw [constantContinuationField_def]
  exact Manifold.contMDiff_prodVectorField hX
    (contMDiff_tangentBundle_mk_modelSpace contMDiff_id hv)

/-- *The trajectories of the continuation field of a constant path are pairs*: a curve in
$`M \times \mathbb{R}` is an integral curve of {lean}`constantContinuationField X C` exactly when
its space component is an integral curve of {lean}`X` and its time component a negative gradient
trajectory of the base potential {lean}`TauCeti.intervalBasePotential C`. -/
theorem isMIntegralCurve_constantContinuationField_iff {X : (x : M) → TangentSpace I x} {C : ℝ}
    {γ : ℝ → M × ℝ} :
    IsMIntegralCurve γ (constantContinuationField X C) ↔
      IsMIntegralCurve (fun s ↦ (γ s).1) X ∧
        IsIntegralCurve (fun s ↦ (γ s).2) (fun _ t ↦ -∇ (intervalBasePotential C) t) :=
  Manifold.isMIntegralCurve_prodVectorField_iff.trans <| and_congr Iff.rfl <|
    isMIntegralCurve_iff_isIntegralCurve

end Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {C : ℝ} {p q : M} {γ : ℝ → M × ℝ}

namespace IsAdaptedPseudoGradient

section

variable (hX : IsAdaptedPseudoGradient f X)
include hX

/-- *The trajectories of the constant continuation across the slab.* For $`C > 0`, the integral
curves of {lean}`constantContinuationField X C` tending to $`(p, 0)` at $`-\infty` and to $`(q, 1)`
at $`+\infty` are the curves $`s \mapsto (\varphi_s y, q_C(s + \tau))`, for $`y` on a trajectory of
{lean}`X` from {lean}`p` to {lean}`q` and a shift $`\tau`, where $`\varphi` is the flow of {lean}`X`
and $`q_C` the base trajectory {lean}`TauCeti.intervalBaseOrbit C`. -/
theorem isMIntegralCurve_constantContinuationField_and_tendsto_iff (hC : 0 < C) :
    (IsMIntegralCurve γ (constantContinuationField X C) ∧ Tendsto γ atBot (𝓝 (p, 0)) ∧
        Tendsto γ atTop (𝓝 (q, 1))) ↔
      ∃ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q, ∃ τ,
        γ = fun s ↦ (hX.flow s y, intervalBaseOrbit C (s + τ)) := by
  rw [isMIntegralCurve_constantContinuationField_iff]
  constructor
  · rintro ⟨⟨hγ₁, hγ₂⟩, hp, hq⟩
    obtain ⟨hy, hflow⟩ := hX.mem_unstableSet_inter_stableSet_of_isMIntegralCurve hγ₁
      ((continuous_fst.tendsto _).comp hp) ((continuous_fst.tendsto _).comp hq)
    obtain ⟨τ, hτ⟩ := exists_eq_intervalBaseOrbit_of_isIntegralCurve hγ₂
      ((continuous_snd.tendsto _).comp hp) ((continuous_snd.tendsto _).comp hq)
    exact ⟨_, hy, τ, funext fun s ↦ Prod.ext (congrFun hflow s) (congrFun hτ s)⟩
  · rintro ⟨y, hy, τ, rfl⟩
    have hshift : Tendsto (fun s : ℝ ↦ s + τ) atBot atBot := tendsto_atBot_add_const_right _ τ
      tendsto_id
    refine ⟨⟨hX.isMIntegralCurve_flow y, fun s ↦ ?_⟩, (Flow.mem_unstableSet.1 hy.1).prodMk_nhds
      ((tendsto_intervalBaseOrbit_atBot hC).comp hshift), (Flow.mem_stableSet.1 hy.2).prodMk_nhds
      ((tendsto_intervalBaseOrbit_atTop hC).comp (tendsto_atTop_add_const_right _ τ tendsto_id))⟩
    exact (isIntegralCurve_intervalBaseOrbit C (s + τ)).comp_add_const s τ

/-- *The trajectories of the constant continuation in an end level.* For $`C > 0` and a critical
point {lean}`a` of the base potential, the integral curves of {lean}`constantContinuationField X C`
tending to $`(p, a)` at $`-\infty` and to $`(q, a)` at $`+\infty` stay in the level $`t = a` and are
the trajectories of {lean}`X` from {lean}`p` to {lean}`q`. For $`a = 0` and $`a = 1` these are the
trajectories in the two ends of the slab. -/
theorem isMIntegralCurve_constantContinuationField_and_tendsto_level_iff (hC : 0 < C) {a : ℝ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    (IsMIntegralCurve γ (constantContinuationField X C) ∧ Tendsto γ atBot (𝓝 (p, a)) ∧
        Tendsto γ atTop (𝓝 (q, a))) ↔
      ∃ y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q, γ = fun s ↦ (hX.flow s y, a) := by
  rw [isMIntegralCurve_constantContinuationField_iff]
  constructor
  · rintro ⟨⟨hγ₁, hγ₂⟩, hp, hq⟩
    obtain ⟨hy, hflow⟩ := hX.mem_unstableSet_inter_stableSet_of_isMIntegralCurve hγ₁
      ((continuous_fst.tendsto _).comp hp) ((continuous_fst.tendsto _).comp hq)
    have hconst := eq_const_of_isIntegralCurve_intervalBasePotential hC hγ₂
      (by rcases ha with rfl | rfl | rfl <;> norm_num)
      ((continuous_snd.tendsto (p, a)).comp hp) ((continuous_snd.tendsto (q, a)).comp hq)
    exact ⟨_, hy, funext fun s ↦ Prod.ext (congrFun hflow s) (congrFun hconst s)⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨hX.isMIntegralCurve_flow y, fun s ↦ ?_⟩,
      (Flow.mem_unstableSet.1 hy.1).prodMk_nhds tendsto_const_nhds,
      (Flow.mem_stableSet.1 hy.2).prodMk_nhds tendsto_const_nhds⟩
    have h0 : -∇ (intervalBasePotential C) a = 0 := by
      rw [gradient_intervalBasePotential]
      rcases ha with rfl | rfl | rfl <;> ring
    exact (hasDerivAt_const s a).congr_deriv h0.symm

end

namespace IsMorseSmale

variable {hX : IsAdaptedPseudoGradient f X} (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
include h hf

section ProdVectorField

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- *The Morse index does not rise along a trajectory of a product field.* Under the Morse–Smale
condition, if an integral curve of the product field $`(X(x), Y(b))` on $`M \times N` runs from
$`(p, b)` to $`(q, b')`, then $`\operatorname{ind}(q) \le \operatorname{ind}(p)`: its space
component is a trajectory of {lean}`X` from {lean}`p` to {lean}`q`. -/
theorem manifoldMorseIndex_le_of_isMIntegralCurve_prodVectorField
    {Y : (b : N) → TangentSpace J b} {γ : ℝ → M × N}
    (hγ : IsMIntegralCurve γ (Manifold.prodVectorField X Y)) {b b' : N}
    (hp : Tendsto γ atBot (𝓝 (p, b))) (hq : Tendsto γ atTop (𝓝 (q, b'))) :
    manifoldMorseIndex 𝓘(ℝ, E) f q ≤ manifoldMorseIndex 𝓘(ℝ, E) f p := by
  rcases eq_or_ne p q with rfl | hpq
  · exact le_rfl
  obtain ⟨hy, -⟩ := hX.mem_unstableSet_inter_stableSet_of_isMIntegralCurve
    (Manifold.isMIntegralCurve_prodVectorField_iff.1 hγ).1
    ((continuous_fst.tendsto _).comp hp) ((continuous_fst.tendsto _).comp hq)
  exact (h.manifoldMorseIndex_lt hf hpq ⟨_, hy⟩).le

end ProdVectorField

/-- *The constant-path continuation trajectories.* Under the Morse–Smale condition, for $`C > 0`, a
critical point {lean}`p` and a point {lean}`q` with
$`\operatorname{ind}(p) \le \operatorname{ind}(q)`, an integral curve of
{lean}`constantContinuationField X C` runs from $`(p, 0)` to $`(q, 1)` exactly when $`q = p` and it
is $`s \mapsto (p, q_C(s + \tau))` for a shift $`\tau`. In particular, between critical points of
equal index the trajectories from $`(p, 0)` to $`(q, 1)` form a single orbit of the time
translations if $`q = p`, and there are none if $`q \ne p`: the trajectory counts of the
continuation map of a constant path form the identity matrix. -/
theorem isMIntegralCurve_constantContinuationField_and_tendsto_iff_of_le (hC : 0 < C)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) f)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p ≤ manifoldMorseIndex 𝓘(ℝ, E) f q) :
    (IsMIntegralCurve γ (constantContinuationField X C) ∧ Tendsto γ atBot (𝓝 (p, 0)) ∧
        Tendsto γ atTop (𝓝 (q, 1))) ↔
      q = p ∧ ∃ τ, γ = fun s ↦ (p, intervalBaseOrbit C (s + τ)) := by
  have hfix := hX.flow_apply_of_mfderiv_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp)
  rw [hX.isMIntegralCurve_constantContinuationField_and_tendsto_iff hC]
  constructor
  · rintro ⟨y, hy, τ, rfl⟩
    -- A trajectory of `X` from `p` to `q ≠ p` would force `ind q < ind p`.
    obtain rfl : q = p := by
      by_contra hqp
      exact (h.manifoldMorseIndex_lt hf (Ne.symm hqp) ⟨y, hy⟩).not_ge hind
    -- A trajectory of `X` from `p` back to `p` is constant.
    obtain rfl := hX.eq_of_mem_unstableSet_inter_stableSet hy
    exact ⟨rfl, τ, funext fun s ↦ by rw [hfix]⟩
  · rintro ⟨rfl, τ, rfl⟩
    exact ⟨q, hX.mem_unstableSet_inter_stableSet_self
      (mem_criticalPoints_iff_mfderiv_eq_zero.1 hp), τ, funext fun s ↦ by rw [hfix]⟩

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
