/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Orientation.Preserving
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
public import Mathlib.Analysis.InnerProductSpace.TwoDim
import scripts.DocRoles

set_option doc.verso true

/-!
# Orientation-preserving maps into an oriented vector space

Let $`M` be an oriented Riemannian manifold and $`F` an oriented real inner product space of the
same dimension, with its constant orientation. If $`f : M \to F` preserves orientations at $`x`, its
derivative $`\operatorname{mvfderiv}(I, f, x)` sends a family of tangent vectors at $`x` on which
the Riemannian volume form is positive to a family on which the volume form of $`F` is positive, and
conversely
({forward}`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.volumeForm_mvfderiv_comp_pos_iff`).

On an oriented Riemannian surface the volume form of a pair of tangent vectors is the area form of
the oriented tangent plane
({forward}`TauCeti.Manifold.Orientation.riemannianVolumeForm_eq_areaForm`).

For an oriented Riemannian surface and a map $`\varphi` into $`\mathbb{C}` with its constant
standard orientation {name}`Complex.orientation`, the volume form of $`\mathbb{C}` is the area form
$`(w, z) \mapsto \operatorname{Im}(\operatorname{conj}(w) \cdot z)`. If $`\varphi` preserves
orientations at $`x`, a pair of tangent vectors has positive area form exactly when its image
$`(w, z)` under $`\operatorname{mvfderiv}(I, \varphi, x)` satisfies
$`0 < \operatorname{Im}(\operatorname{conj}(w) \cdot z)`
({forward}`TauCeti.Manifold.Orientation.IsOrientationPreservingAt.im_conj_mvfderiv_mul_pos_iff`).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ComplexConjugate

namespace TauCeti.Manifold.Orientation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- If {lean}`f` maps an oriented Riemannian manifold into {lean}`F` with its constant orientation
{lean}`oF` and preserves orientations at {lean}`x`, then {lean}`oF.volumeForm (mvfderiv I f x ∘ v)`
is positive exactly when the Riemannian volume form is positive on the family of tangent vectors
{lean}`v`. -/
theorem IsOrientationPreservingAt.volumeForm_mvfderiv_comp_pos_iff {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [Fact (Module.finrank ℝ F = n)] {o : Manifold.Orientation I M (Fin n)}
    {oF : _root_.Orientation ℝ F (Fin n)} {hn : Fintype.card (Fin n) = Module.finrank ℝ F}
    {f : M → F} {x : M} (hf : IsOrientationPreservingAt o (model (I := 𝓘(ℝ, F)) oF hn) f x)
    (v : Fin n → TangentSpace I x) :
    0 < oF.volumeForm (mvfderiv I f x ∘ v) ↔ 0 < riemannianVolumeForm o x v := by
  let := o.fact_finrank_tangentSpace x
  obtain ⟨e, he, hmap⟩ := (isOrientationPreservingAt_iff _ _ _ _).mp hf
  let e' : TangentSpace I x ≃ₗ[ℝ] F :=
    (e.trans (NormedSpace.fromTangentSpace (f x))).toLinearEquiv
  have hmap' : _root_.Orientation.map (Fin n) e' (o.orientationAt x) = oF := by
    simp only [e', ContinuousLinearEquiv.trans_toLinearEquiv, _root_.Orientation.map_trans,
      hmap, map_orientationAt_model]
  have hv : mvfderiv I f x ∘ v = e' ∘ v := by
    ext i
    simp [e', mvfderiv, ← he]
  rw [riemannianVolumeForm_apply, hv, ← hmap', _root_.Orientation.volumeForm_map_comp_pos_iff]

/-- On an oriented Riemannian surface, the volume form evaluated on a pair {lean}`![v₀, v₁]` is the
area form $`\omega(v_0, v_1)` of the oriented tangent plane. -/
theorem riemannianVolumeForm_eq_areaForm (o : Manifold.Orientation I M (Fin 2)) {x : M}
    (v₀ v₁ : TangentSpace I x) :
    riemannianVolumeForm o x ![v₀, v₁] =
      (letI := o.fact_finrank_tangentSpace x; (o.orientationAt x).areaForm v₀ v₁) := by
  let := o.fact_finrank_tangentSpace x
  rw [riemannianVolumeForm_apply, (o.orientationAt x).areaForm_to_volumeForm]

/-- If {lean}`φ` maps an oriented Riemannian surface into $`\mathbb{C}` with its constant standard
orientation {name}`Complex.orientation` and preserves orientations at {lean}`x`, then
$`0 < \operatorname{Im}(\operatorname{conj}(\operatorname{mvfderiv}(I, \varphi, x, X)) \cdot \operatorname{mvfderiv}(I, \varphi, x, Y))`
exactly when the area form is positive on the pair of tangent vectors $`(X, Y)`. -/
theorem IsOrientationPreservingAt.im_conj_mvfderiv_mul_pos_iff
    {o : Manifold.Orientation I M (Fin 2)}
    {hn : Fintype.card (Fin 2) = Module.finrank ℝ ℂ} {φ : M → ℂ} {x : M}
    (hφ : IsOrientationPreservingAt o (model (I := 𝓘(ℝ, ℂ)) Complex.orientation hn) φ x)
    (X Y : TangentSpace I x) :
    0 < (conj (mvfderiv I φ x X) * mvfderiv I φ x Y).im ↔
      0 < (letI := o.fact_finrank_tangentSpace x; (o.orientationAt x).areaForm X Y) := by
  let := o.fact_finrank_tangentSpace x
  have : Fact (Module.finrank ℝ ℂ = 2) := Complex.finrank_real_complex_fact
  have h := hφ.volumeForm_mvfderiv_comp_pos_iff ![X, Y]
  rw [riemannianVolumeForm_eq_areaForm] at h
  rw [← h, ← Complex.areaForm, Orientation.areaForm_to_volumeForm]
  congr! 2
  ext i
  fin_cases i <;> rfl

end TauCeti.Manifold.Orientation
