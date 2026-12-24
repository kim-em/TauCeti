/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
import TauCeti.Geometry.Manifold.IntegralCurve.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.VectorField.Regularity
import scripts.DocRoles

set_option doc.verso true

/-!
# The continuation field along a curve

For a vector field $`W` on $`M \times F`, with $`F` a real normed space, and a curve
$`c : \mathbb{R} \to F`, the field {forward}`TauCeti.curveContinuationField` of $`C`, $`W` and $`c`
on $`M \times \mathbb{R}` has space component $`W(x, c(t))` read in $`M`, and time component
$`C t (1 - t^2)`, the field of the interval base. It reads the trajectories of $`W` running along
$`M \times c` as the trajectories of a field on $`M \times \mathbb{R}`, to which the continuation
theory of {module}`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Basic` applies.

Suppose that $`c` is differentiable with derivative $`c'(t)` and that the base component of $`W`
along $`c` is $`C t (1 - t^2) \cdot c' t`, so that $`W` is tangent to $`M \times c` and moves along
$`c` at the speed of the interval base. Suppose also that a continuous linear form $`\mathcal{l}`
reads the parameter off the curve, $`\ell(c(t) - c(0)) = t`. Then the map $`(x, t) \mapsto (x, c t)`
carries the integral curves of the curve field exactly onto the integral curves of $`W` running
along the curve ({forward}`TauCeti.isMIntegralCurve_curveContinuationField_iff`). If moreover the
trajectories of $`W` through the middle point $`c(1 / 2)` stay on the curve, the middle-level slice
of the continuation trajectories of the curve field from $`(p, 0)` to $`(q, 1)` is the set of points
$`x` through which a trajectory of $`W` runs from $`(p, c(0))` to $`(q, c(1))`
({forward}`TauCeti.morseContinuationSlice_curveContinuationField_eq`). The curve field is as smooth
as $`W` and $`c` ({forward}`TauCeti.contMDiff_curveContinuationField`).

The affine lines $`t \mapsto P + t \cdot D` are the first examples
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Line")}`TauCeti.lineContinuationField`).
The orbits of the ordered-triangle base leaving the diagonal are the curved ones: along them the
trajectories of a triangle field form a family of continuation fields
({name (scope := "TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Triangle.Orbit")}`TauCeti.IsTriangleField.isContinuationFamily_triangleOrbitContinuationField`).

## Main definitions

* {forward}`TauCeti.curveContinuationField`: the continuation field on $`M \times \mathbb{R}` read
  off a field on $`M \times F` along a curve of $`F`.

## Main results

* {forward}`TauCeti.isMIntegralCurve_curveContinuationField_iff`: the integral curves of the curve
  field are those of $`W` along the curve.
* {forward}`TauCeti.morseContinuationSlice_curveContinuationField_eq`: its continuation slices are
  read off the trajectories of $`W`.
* {forward}`TauCeti.contMDiff_curveContinuationField`: the curve field is as smooth as $`W` and the
  curve.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps, Lemma 4.3).
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The *continuation field along a curve* $`c : \mathbb{R} \to F` of a vector field {lean}`W` on
$`M \times F`: the field on $`M \times \mathbb{R}` whose space component at $`(x, t)` is the space
component of {lean}`W` at $`(x, c(t))` and whose time component is $`C t (1 - t^2)`, the field of
the interval base. When {lean}`W` is tangent to $`M \times c` with base component
$`C t (1 - t^2) \cdot c' t`, its trajectories along the curve are those of this field
({forward}`isMIntegralCurve_curveContinuationField_iff`). -/
noncomputable def curveContinuationField (C : ℝ)
    (W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z) (c : ℝ → F) :
    (z : M × ℝ) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ)) z :=
  fun z ↦ ((W (z.1, c z.2) : E × F).1, C * z.2 * (1 - z.2 ^ 2))

variable {C : ℝ} {W : (z : M × F) → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) z} {c c' : ℝ → F}

/-- The space component of the field along a curve is the space component of {lean}`W` on the curve.
-/
@[simp]
theorem curveContinuationField_fst (z : M × ℝ) :
    (curveContinuationField C W c z : E × ℝ).1 = (W (z.1, c z.2) : E × F).1 :=
  (rfl)

/-- The time component of the field along a curve is the field $`C t (1 - t^2)` of the interval
base. -/
@[simp]
theorem curveContinuationField_snd (z : M × ℝ) :
    (curveContinuationField C W c z : E × ℝ).2 = C * z.2 * (1 - z.2 ^ 2) :=
  (rfl)

variable (hc : ∀ t, HasDerivAt c (c' t) t)
  (hW : ∀ x t, (W (x, c t) : E × F).2 = (C * t * (1 - t ^ 2)) • c' t)
include hc hW

/-- The image {lean}`fun s ↦ ((δ s).1, c (δ s).2)` of an integral curve {lean}`δ` of the field along
the curve is an integral curve of {lean}`W`. -/
private theorem isMIntegralCurve_of_isMIntegralCurve_curveContinuationField {δ : ℝ → M × ℝ}
    (hδ : IsMIntegralCurve δ (curveContinuationField C W c)) :
    IsMIntegralCurve (fun s ↦ ((δ s).1, c (δ s).2)) W := fun s ↦ by
  -- The base component moves with velocity `C t (1 - t²) • c' t`, the base component of `W`.
  have h₂ : HasDerivAt (fun s ↦ c (δ s).2) ((C * (δ s).2 * (1 - (δ s).2 ^ 2)) • c' (δ s).2) s :=
    (hc (δ s).2).scomp s (hδ.hasDerivAt_snd s)
  rw [← hW (δ s).1] at h₂
  have h₂' := hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 h₂)
  exact HasMFDerivAt.prodMk_curve (hδ s).fst_curve h₂'

variable {ℓ : F →L[ℝ] ℝ} (hℓ : ∀ t, ℓ (c t - c 0) = t)
include hℓ

omit hW in
/-- A linear form reading the parameter off the curve takes the value $`1` on its velocity. -/
private theorem apply_deriv_eq_one (t : ℝ) : ℓ (c' t) = 1 := by
  -- `ℓ ∘ c` differs from the identity by the constant `ℓ (c 0)`.
  have h : HasDerivAt (fun t ↦ ℓ (c t)) (ℓ (c' t)) t := ℓ.hasFDerivAt.comp_hasDerivAt t (hc t)
  have hid : (fun t ↦ ℓ (c t)) = fun t ↦ t + ℓ (c 0) := funext fun t ↦ by
    linarith [map_sub ℓ (c t) (c 0), hℓ t]
  rw [hid] at h
  exact h.unique ((hasDerivAt_id t).add_const _)

/-- *Trajectories along a curve.* When {lean}`c` has derivative {lean}`c'`, the base component of
{lean}`W` along {lean}`c` is $`C t (1 - t^2) \cdot c' t`, and a continuous linear form {lean}`ℓ`
reads the parameter off the curve, $`\ell(c(t) - c(0)) = t`, a curve {lean}`δ` in
$`M \times \mathbb{R}` is an integral curve of the field along the curve exactly when its image
{lean}`fun s ↦ ((δ s).1, c (δ s).2)` is an integral curve of {lean}`W`. -/
theorem isMIntegralCurve_curveContinuationField_iff {δ : ℝ → M × ℝ} :
    IsMIntegralCurve δ (curveContinuationField C W c) ↔
      IsMIntegralCurve (fun s ↦ ((δ s).1, c (δ s).2)) W := by
  refine ⟨isMIntegralCurve_of_isMIntegralCurve_curveContinuationField hc hW, fun hδ s ↦ ?_⟩
  -- The form `ℓ` reads the time off the base component.
  have h₂ : HasDerivAt (fun s ↦ ℓ (c (δ s).2 - c 0)) (C * (δ s).2 * (1 - (δ s).2 ^ 2)) s := by
    have h := ℓ.hasFDerivAt.comp_hasDerivAt s ((hδ.hasDerivAt_snd s).sub_const (c 0))
    simpa only [Function.comp_def, hW, map_smul, apply_deriv_eq_one hc hℓ, smul_eq_mul,
      mul_one] using h
  simp only [hℓ] at h₂
  have h₂' := hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_iff_hasFDerivAt.1 h₂)
  exact HasMFDerivAt.prodMk_curve (hδ s).fst_curve h₂'

/-- *Continuation slices along a curve.* When {lean}`c` has derivative {lean}`c'`, the base
component of {lean}`W` along {lean}`c` is $`C t (1 - t^2) \cdot c' t`, a continuous linear form
{lean}`ℓ` reads the parameter off the curve, and every trajectory of {lean}`W` through the middle
point {lean}`c (1 / 2)` stays on the curve, the middle-level slice of the continuation trajectories
of the field along the curve from $`(p, 0)` to $`(q, 1)` consists of the points $`x` such that a
trajectory of {lean}`W` through $`(x, c(1 / 2))` runs from {lean}`(p, c 0)` to {lean}`(q, c 1)`. -/
theorem morseContinuationSlice_curveContinuationField_eq
    (hinv : ∀ γ : ℝ → M × F, IsMIntegralCurve γ W → (γ 0).2 = c (1 / 2) →
      ∀ s, ∃ t : ℝ, (γ s).2 = c t) (p q : M) :
    morseContinuationSlice (curveContinuationField C W c) p q =
      {x | ∃ γ : ℝ → M × F, IsMIntegralCurve γ W ∧ γ 0 = (x, c (1 / 2)) ∧
        Tendsto γ atBot (𝓝 (p, c 0)) ∧ Tendsto γ atTop (𝓝 (q, c 1))} := by
  ext x
  simp only [mem_morseContinuationSlice, mem_ofPred_eq]
  constructor
  · rintro ⟨δ, hδ, hδ0, hbot, htop⟩
    -- The image of `δ` on the curve.
    have hΦ : Continuous fun z : M × ℝ ↦ (z.1, c z.2) :=
      continuous_fst.prodMk ((continuous_iff_continuousAt.2 fun t ↦
        (hc t).continuousAt).comp continuous_snd)
    refine ⟨fun s ↦ ((δ s).1, c (δ s).2),
      (isMIntegralCurve_curveContinuationField_iff hc hW hℓ).1 hδ, by simp [hδ0], ?_, ?_⟩
    · simpa [Function.comp_def] using (hΦ.tendsto (p, 0)).comp hbot
    · simpa [Function.comp_def] using (hΦ.tendsto (q, 1)).comp htop
  · rintro ⟨γ, hγ, hγ0, hbot, htop⟩
    -- `γ` runs along the curve, at the parameter read off by `ℓ`.
    have hcurve : ∀ s, c (ℓ ((γ s).2 - c 0)) = (γ s).2 := fun s ↦ by
      obtain ⟨t, ht⟩ := hinv γ hγ (by rw [hγ0]) s
      rw [ht, hℓ]
    have hΨ : Continuous fun z : M × F ↦ (z.1, ℓ (z.2 - c 0)) := by fun_prop
    refine ⟨fun s ↦ ((γ s).1, ℓ ((γ s).2 - c 0)), ?_, ?_, ?_, ?_⟩
    · rw [isMIntegralCurve_curveContinuationField_iff hc hW hℓ]
      simpa only [hcurve] using hγ
    · simp [hγ0, hℓ]
    · simpa [Function.comp_def] using (hΨ.tendsto (p, c 0)).comp hbot
    · simpa [Function.comp_def, hℓ] using (hΨ.tendsto (q, c 1)).comp htop

omit hc hW hℓ

/-- *The field along a curve is as smooth as {lean}`W` and the curve.* -/
theorem contMDiff_curveContinuationField [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ∞ω}
    (hW : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)).tangent n
      fun z ↦ (⟨z, W z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (M × F)))
    (hc : ContDiff ℝ n c) :
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ)).tangent n fun z ↦
      (⟨z, curveContinuationField C W c z⟩ : TangentBundle (𝓘(ℝ, E).prod 𝓘(ℝ)) (M × ℝ)) := by
  have hg : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      fun z : M × ℝ ↦ (z.1, c z.2) :=
    contMDiff_fst.prodMk ((contMDiff_iff_contDiff.2 hc).comp contMDiff_snd)
  have hv : ContMDiff 𝓘(ℝ) 𝓘(ℝ) n fun t : ℝ ↦ C * t * (1 - t ^ 2) :=
    (by fun_prop : ContDiff ℝ n fun t : ℝ ↦ C * t * (1 - t ^ 2)).contMDiff
  -- The tangent bundle of `M × F` splits as a product, and the space component of the field along
  -- the curve is the first factor of the split section on the curve.
  have h₁ := contMDiff_fst.comp (contMDiff_equivTangentBundleProd.comp (hW.comp hg))
  have h₂ := (contMDiff_tangentBundle_mk_modelSpace contMDiff_id hv).comp
    (contMDiff_snd (M := M) (N := ℝ) (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ)))
  exact contMDiff_equivTangentBundleProd_symm.comp (h₁.prodMk h₂)

end TauCeti
