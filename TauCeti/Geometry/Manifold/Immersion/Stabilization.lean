/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Analysis.Normed.Operator.Rotation.Stabilization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The stabilization track between two embeddings

Two embeddings $`e_0, e_1 : M \to V` become isotopic after stabilization: in $`V \times V`, the maps
$`x \mapsto (\cos \theta \cdot e_0 x, \sin \theta \cdot e_1 x)` are injective immersions for every
$`\theta`, and they join $`(e_0, 0)` to $`(0, e_1)`. Composing with the rotation
$`(u, v) \mapsto (\cos \theta \cdot u + \sin \theta \cdot v, -\sin \theta \cdot u + \cos \theta \cdot v)`
of $`V \times V` gives the _stabilization track_ {forward}`TauCeti.stabilizationTrack` e₀ e₁ θ x,
equal to
$`(\cos^2 \theta \cdot e_0(x) + \sin^2 \theta \cdot e_1(x), (\sin \theta \cdot \cos \theta) \cdot (e_1(x) - e_0(x)))`.
It runs from $`(e_0, 0)` at $`\theta = 0` to $`(e_1, 0)` at $`\theta = \pi / 2`, and stays at
$`(e_0 x, 0)` at every point $`x` where $`e_0 x = e_1 x`.

A coordinate $`h : M \to W` may be carried along unchanged: if $`x \mapsto (e_0 x, h x)` and
$`x \mapsto (e_1 x, h x)` are injective, or have injective derivatives, then so does
$`x \mapsto (\operatorname{stabilizationTrack}(e_0, e_1, \theta, x), h(x))` for every $`\theta`. For
neat embeddings of a manifold with boundary, $`h` is the collar coordinate, which the track holds
fixed.

## Main definitions

* {forward}`TauCeti.stabilizationTrack` e₀ e₁ θ x: the stabilization track, the stabilization map
  {name}`TauCeti.stabilizationMap` θ
  ({module}`TauCeti.Analysis.Normed.Operator.Rotation.Stabilization`) applied to $`(e_0 x, e_1 x)`.

## Main results

* {forward}`TauCeti.stabilizationTrack_eq_comp`: at a fixed time, the track is the stabilization map
  composed with $`(e_0, e_1)`.
* {forward}`TauCeti.stabilizationTrack_zero`, {forward}`TauCeti.stabilizationTrack_pi_div_two`: the
  endpoints.
* {forward}`TauCeti.stabilizationTrack_of_eq`: the track is constant where $`e_0` and $`e_1` agree.
* {forward}`Function.Injective.stabilizationTrack_prodMk`: injectivity at every time.
* {forward}`MDifferentiableAt.stabilizationTrack`: differentiability at a fixed time.
* {forward}`TauCeti.mvfderiv_stabilizationTrack_apply`: the derivative of the track is the track of
  the derivatives.
* {forward}`Function.Injective.mfderiv_stabilizationTrack_prodMk`: injective derivative at every
  time.
* {forward}`ContMDiff.stabilizationTrack`: joint smoothness in time and the source point.
-/

public section

noncomputable section

open Real Function
open scoped Manifold ContDiff Real

namespace TauCeti

section Linear

variable {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The track -/

variable {M : Type*}

/-- The stabilization track from $`(e_0, 0)` to $`(e_1, 0)`: at time {lean}`θ`, the map
$`x \mapsto (\cos^2 \theta \cdot e_0(x) + \sin^2 \theta \cdot e_1(x), (\sin \theta \cos \theta) \cdot (e_1(x) - e_0(x)))`.
-/
def stabilizationTrack (e₀ e₁ : M → V) (θ : ℝ) (x : M) : V × V :=
  stabilizationMap θ (e₀ x, e₁ x)

theorem stabilizationTrack_def (e₀ e₁ : M → V) (θ : ℝ) (x : M) :
    stabilizationTrack e₀ e₁ θ x = stabilizationMap θ (e₀ x, e₁ x) :=
  (rfl)

/-- At a fixed time, the stabilization track is the stabilization map composed with the pair
$`(e_0, e_1)`. -/
theorem stabilizationTrack_eq_comp (e₀ e₁ : M → V) (θ : ℝ) :
    stabilizationTrack e₀ e₁ θ = stabilizationMap θ ∘ fun x ↦ (e₀ x, e₁ x) :=
  funext fun x ↦ stabilizationTrack_def e₀ e₁ θ x

/-- The stabilization track in coordinates:
$`(\cos^2 \theta \cdot e_0(x) + \sin^2 \theta \cdot e_1(x), (\sin \theta \cdot \cos \theta) \cdot (e_1(x) - e_0(x)))`.
-/
theorem stabilizationTrack_apply (e₀ e₁ : M → V) (θ : ℝ) (x : M) :
    stabilizationTrack e₀ e₁ θ x =
      (cos θ ^ 2 • e₀ x + sin θ ^ 2 • e₁ x, (sin θ * cos θ) • (e₁ x - e₀ x)) := by
  rw [stabilizationTrack_def, stabilizationMap_apply]

/-- The stabilization track starts at $`(e_0, 0)`. -/
@[simp]
theorem stabilizationTrack_zero (e₀ e₁ : M → V) (x : M) :
    stabilizationTrack e₀ e₁ 0 x = (e₀ x, 0) := by
  simp [stabilizationTrack_apply]

/-- The stabilization track ends at $`(e_1, 0)`. -/
@[simp]
theorem stabilizationTrack_pi_div_two (e₀ e₁ : M → V) (x : M) :
    stabilizationTrack e₀ e₁ (π / 2) x = (e₁ x, 0) := by
  simp [stabilizationTrack_apply]

/-- The stabilization track stays at {lean}`(e₀ x, 0)` at a point {lean}`x` where {lean}`e₀` and
{lean}`e₁` agree. -/
@[simp]
theorem stabilizationTrack_of_eq {e₀ e₁ : M → V} {x : M} (h : e₀ x = e₁ x) (θ : ℝ) :
    stabilizationTrack e₀ e₁ θ x = (e₀ x, 0) := by
  simp only [stabilizationTrack_apply, h, sub_self, smul_zero, ← add_smul, cos_sq_add_sin_sq,
    one_smul]

/-- Carrying a coordinate {lean}`h` along, the stabilization track is injective at every time when
{lean}`e₀` and {lean}`e₁` are, jointly with {lean}`h`. -/
theorem _root_.Function.Injective.stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W}
    (h₀ : Injective fun x ↦ (e₀ x, h x)) (h₁ : Injective fun x ↦ (e₁ x, h x)) (θ : ℝ) :
    Injective fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x) := by
  intro x y hxy
  simp only [Prod.mk.injEq, stabilizationTrack_def] at hxy
  obtain ⟨hxy, hh⟩ := hxy
  rcases fst_eq_or_snd_eq_of_stabilizationMap_apply_eq hxy with he | he
  · exact h₀ (Prod.ext he hh)
  · exact h₁ (Prod.ext he hh)

end Linear

/-! ### Derivatives and smoothness -/

variable {V W M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The stabilization track at a fixed time is differentiable where {lean}`e₀` and {lean}`e₁` are.
-/
theorem _root_.MDifferentiableAt.stabilizationTrack {e₀ e₁ : M → V} {x : M}
    (he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x) (he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x) (θ : ℝ) :
    MDifferentiableAt I 𝓘(ℝ, V × V) (stabilizationTrack e₀ e₁ θ) x := by
  rw [stabilizationTrack_eq_comp]
  exact (stabilizationMap θ).mdifferentiableAt.comp x (he₀.prodMk_space he₁)

/-- The derivative of the stabilization track at a point where {lean}`e₀` and {lean}`e₁` are
differentiable is the stabilization track of their derivatives. -/
theorem mvfderiv_stabilizationTrack_apply {e₀ e₁ : M → V} {x : M}
    (he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x) (he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x) (θ : ℝ)
    (v : TangentSpace I x) :
    mvfderiv I (stabilizationTrack e₀ e₁ θ) x v =
      stabilizationTrack (mvfderiv I e₀ x) (mvfderiv I e₁ x) θ v := by
  rw [stabilizationTrack_eq_comp, (stabilizationMap θ).mvfderiv_comp_apply (he₀.prodMk_space he₁),
    MDifferentiableAt.mvfderiv_prodMk_apply he₀ he₁, stabilizationTrack_def]

/-- Carrying a coordinate {lean}`h` along, the stabilization track has injective derivative at every
time where {lean}`e₀` and {lean}`e₁` do, jointly with {lean}`h`. -/
theorem _root_.Function.Injective.mfderiv_stabilizationTrack_prodMk {e₀ e₁ : M → V} {h : M → W}
    {x : M} (h₀ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₀ x, h x)) x))
    (h₁ : Injective (mfderiv I 𝓘(ℝ, V × W) (fun x ↦ (e₁ x, h x)) x)) (θ : ℝ) :
    Injective (mfderiv I 𝓘(ℝ, (V × V) × W) (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x) := by
  obtain ⟨he₀, hh⟩ := (mdifferentiableAt_prod_module_iff _).1
    (mdifferentiableAt_of_mfderiv_injective h₀)
  -- `Prod.fst ∘ fun x ↦ (e₀ x, h x)` is `e₀` up to beta reduction, and likewise for `h`.
  replace he₀ : MDifferentiableAt I 𝓘(ℝ, V) e₀ x := he₀
  replace hh : MDifferentiableAt I 𝓘(ℝ, W) h x := hh
  have he₁ : MDifferentiableAt I 𝓘(ℝ, V) e₁ x := ((mdifferentiableAt_prod_module_iff _).1
    (mdifferentiableAt_of_mfderiv_injective h₁)).1
  rw [← injective_mvfderiv_iff] at h₀ h₁ ⊢
  -- In derivatives, the track of `e₀, e₁` is the track of their derivatives.
  have hD : ⇑(mvfderiv I (fun x ↦ (stabilizationTrack e₀ e₁ θ x, h x)) x) = fun v ↦
      (stabilizationTrack (mvfderiv I e₀ x) (mvfderiv I e₁ x) θ v, mvfderiv I h x v) := by
    ext1 v
    rw [MDifferentiableAt.mvfderiv_prodMk_apply (he₀.stabilizationTrack he₁ θ) hh,
      mvfderiv_stabilizationTrack_apply he₀ he₁]
  have hD₀ : ⇑(mvfderiv I (fun x ↦ (e₀ x, h x)) x) =
      fun v ↦ (mvfderiv I e₀ x v, mvfderiv I h x v) :=
    funext fun v ↦ MDifferentiableAt.mvfderiv_prodMk_apply he₀ hh v
  have hD₁ : ⇑(mvfderiv I (fun x ↦ (e₁ x, h x)) x) =
      fun v ↦ (mvfderiv I e₁ x v, mvfderiv I h x v) :=
    funext fun v ↦ MDifferentiableAt.mvfderiv_prodMk_apply he₁ hh v
  rw [hD₀] at h₀
  rw [hD₁] at h₁
  rw [hD]
  exact h₀.stabilizationTrack_prodMk h₁ θ

/-- The stabilization track is jointly $`C^k` in time and the source point. -/
theorem _root_.ContMDiff.stabilizationTrack {k : ℕ∞ω} {e₀ e₁ : M → V}
    (he₀ : ContMDiff I 𝓘(ℝ, V) k e₀) (he₁ : ContMDiff I 𝓘(ℝ, V) k e₁) :
    ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V × V) k fun p : ℝ × M ↦ stabilizationTrack e₀ e₁ p.1 p.2 := by
  have hcos : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ cos p.1 ^ 2 :=
    ((contDiff_cos.pow 2).contMDiff).comp contMDiff_fst
  have hsin : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ sin p.1 ^ 2 :=
    ((contDiff_sin.pow 2).contMDiff).comp contMDiff_fst
  have hsc : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) k fun p : ℝ × M ↦ sin p.1 * cos p.1 :=
    ((contDiff_sin.mul contDiff_cos).contMDiff).comp contMDiff_fst
  have h₀ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) k fun p : ℝ × M ↦ e₀ p.2 := he₀.comp contMDiff_snd
  have h₁ : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, V) k fun p : ℝ × M ↦ e₁ p.2 := he₁.comp contMDiff_snd
  simp only [stabilizationTrack_apply]
  exact ((hcos.smul h₀).add (hsin.smul h₁)).prodMk_space (hsc.smul (h₁.sub h₀))

end TauCeti
