/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.Orientation.Pullback
import scripts.DocRoles

set_option doc.verso true

/-!
# Volume of a Riemannian immersion

The *immersion volume* {forward}`TauCeti.immersionVolume` of an oriented $`C^1` immersion
$`f : N \to M` in a $`C^n` metric $`g` is the top-form integral of the volume form of $`f^* g`. On a
compact source $`N`, it equals the total Riemannian volume of $`N` with the pullback at any common
order of regularity supported by the ambient metric and the differential of $`f`
({forward}`TauCeti.immersionVolume_eq_riemannianTotalVolume_ofLE`). On a noncompact source it
evaluates to $`0` by {name}`TauCeti.integralTopForm`'s compact-support convention
({forward}`TauCeti.immersionVolume_eq_zero_of_not_compactSpace`), even when $`f^* g` has finite
Riemannian volume. In all cases it is independent of the choice of orientation on $`N`
({forward}`TauCeti.immersionVolume_congr_orientation`) and of the smoothness and injectivity
witnesses of equal maps ({forward}`TauCeti.immersionVolume_congr`).

## Main definitions

* {forward}`TauCeti.immersionVolume`: the top-form integral over $`N` of the Riemannian volume form
  of the pulled-back Riemannian metric $`f^* g`.

## Main results

* {forward}`TauCeti.immersionVolume_eq_riemannianTotalVolume` and
  {forward}`TauCeti.immersionVolume_eq_riemannianTotalVolume_ofLE` identify the compact immersion
  volume with the total Riemannian volume of the pullback metric.
* {forward}`TauCeti.immersionVolume_def` and
  {forward}`TauCeti.immersionVolume_eq_integralTopForm_pullback` give the bare and smooth pullback
  formulas.
* {forward}`TauCeti.immersionVolume_ofLE` identifies volumes when lowering the metric order.
* {forward}`TauCeti.immersionVolume_eq_zero_of_not_compactSpace`: the integral returns zero on
  noncompact sources.
* {forward}`TauCeti.immersionVolume_congr_orientation`, {forward}`TauCeti.immersionVolume_congr`,
  {forward}`TauCeti.immersionVolume_neg`, {forward}`TauCeti.immersionVolume_nonneg`, and
  {forward}`TauCeti.immersionVolume_pos`: orientation independence, congruence under map equality,
  nonnegativity, and positivity on nonempty compact sources.
* {forward}`TauCeti.immersionVolume_comp_diffeomorph`: invariance of
  {forward (full := TauCeti.immersionVolume)}`immersionVolume` under arbitrary diffeomorphisms of
  the source.

## References

* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 2
  (Riemannian submanifolds and immersions, pullback metrics, and induced volume forms).
-/

public section

noncomputable section

open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace TauCeti

section Immersions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N] {n : ℕ∞ω}

/-- The volume of a $`C^1` immersion $`f : N \to M` of an oriented {lean}`k`-manifold is the
top-form integral over {lean}`N`, against its orientation {lean}`o`, of the volume form of the
pulled-back metric $`f^* g`. The ambient metric and map may have different orders of
differentiability. On compact {lean}`N` this equals the total Riemannian volume of the pullback
formed at any order $`r \le n` for which the map is $`C^{r+1}`
({forward}`immersionVolume_eq_riemannianTotalVolume_ofLE`). On noncompact {lean}`N` it returns $`0`
via {name}`integralTopForm`'s compact-support convention
({forward}`immersionVolume_eq_zero_of_not_compactSpace`). It does not depend on the orientation
chosen ({forward}`immersionVolume_congr_orientation`). -/
def immersionVolume {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (_hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) : ℝ :=
  letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  letI := immersionMetric f hinj
  integralTopForm o (riemannianVolumeForm o)

/-- The volume is the integral of the volume form for the induced metric. -/
theorem immersionVolume_def {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o =
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      letI := immersionMetric f hinj
      integralTopForm o (riemannianVolumeForm o) :=
  (rfl)

/-- Formula for immersion volume using the smooth pullback at the order of the ambient metric. -/
theorem immersionVolume_eq_integralTopForm_pullback {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f) (hfs : ContMDiff I' I (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o =
      letI : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
        ⟨(g.pullback f hfs hinj).toRiemannianMetric⟩
      integralTopForm o (riemannianVolumeForm o) := by
  rw [immersionVolume_def, g.immersionMetric_eq_pullback hfs hinj]

/-- Lowering metric regularity preserves immersion volume. -/
@[simp]
theorem immersionVolume_ofLE {k : ℕ} {m : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)) (hm : m ≤ n)
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume (g.ofLE hm) f hf hinj o =
      immersionVolume g f hf hinj o := by
  rw [immersionVolume_def, immersionVolume_def,
    ContMDiffRiemannianMetric.toRiemannianMetric_ofLE]

/-- On a noncompact source {lean}`N`, {name}`immersionVolume` evaluates to $`0` via
{name}`integralTopForm`'s compact-support fallback, because {name}`riemannianVolumeForm` has support
{name}`Set.univ`. -/
theorem immersionVolume_eq_zero_of_not_compactSpace {k : ℕ} (hnc : ¬CompactSpace N)
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o = 0 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let := immersionMetric f hinj
  rw [immersionVolume_def]
  exact integralTopForm_riemannianVolumeForm_eq_zero_of_not_compactSpace o hnc

/-- On a compact source {lean}`N`, {name}`immersionVolume` equals the total Riemannian volume of
{lean}`N` equipped with the pulled-back metric $`f^* g`
({lean}`WithMetric (g.pullback f hfs hinj)`), in every degree $`k : \mathbb{N}`. -/
theorem immersionVolume_eq_riemannianTotalVolume [CompactSpace N] {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f) (hfs : ContMDiff I' I (n + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o =
      riemannianTotalVolume I' (WithMetric (g.pullback f hfs hinj)) := by
  set g' := g.pullback f hfs hinj
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) := ⟨g'.toRiemannianMetric⟩
  let Φ : WithMetric g' ≃ₘ^∞⟮I', I'⟯ N := WithMetric.diffeomorph g' ∞
  let oW : Manifold.Orientation I' (WithMetric g') (Fin k) :=
    o.pullback (Φ.contMDiff.of_le (by simp)) (fun x ↦ Φ.isInvertible_mfderiv (by simp)) o.card_eq
  have ho : ∀ x, oW.IsOrientationPreservingAt o Φ x :=
    o.isOrientationPreservingAt_pullback (Φ.contMDiff.of_le (by simp))
      (fun x ↦ Φ.isInvertible_mfderiv (by simp)) o.card_eq
  have hvol : mpullback I' I' Φ (riemannianVolumeForm o) = riemannianVolumeForm oW :=
    mpullback_riemannianVolumeForm_of_isOrientationPreservingAt ho fun x v w ↦ by
      rw [WithMetric.coe_diffeomorph, g'.inner_riemannianBundle]
      exact (WithMetric.inner_def x v w).symm
  let : MeasurableSpace (WithMetric g') := borel (WithMetric g')
  have : BorelSpace (WithMetric g') := ⟨rfl⟩
  rw [immersionVolume_eq_integralTopForm_pullback g f hf hfs,
    ← Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt ho
      (by simp),
    Φ.coe_toHomeomorph, hvol, integralTopForm_riemannianVolumeForm oW]

/-- Compute the compact immersion volume using the pullback at a common order of regularity. -/
theorem immersionVolume_eq_riemannianTotalVolume_ofLE [CompactSpace N] {k : ℕ} {r : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (hg : r ≤ n) (f : N → M) (hf : ContMDiff I' I 1 f) (hfs : ContMDiff I' I (r + 1) f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o =
      riemannianTotalVolume I' (WithMetric ((g.ofLE hg).pullback f hfs hinj)) := by
  rw [← immersionVolume_eq_riemannianTotalVolume (g.ofLE hg) f hf hfs hinj o, immersionVolume_ofLE]

/-- {name}`immersionVolume` is independent of the orientation chosen on {lean}`N` (even across
disconnected components). -/
theorem immersionVolume_congr_orientation {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o₁ o₂ : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj o₁ = immersionVolume g f hf hinj o₂ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := n) zero_le
  let := immersionMetric f hinj
  have : IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace I' x) :=
    isContinuousRiemannianBundle_immersionMetric hf hinj
  rw [immersionVolume_def, immersionVolume_def]
  exact integralTopForm_riemannianVolumeForm_congr o₁ o₂

/-- Equal immersions have the same {name}`immersionVolume`, regardless of the smoothness proofs,
injectivity proofs, or source orientations supplied. -/
theorem immersionVolume_congr {k : ℕ}
    {g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x)}
    {f₁ f₂ : N → M} (h : f₁ = f₂)
    {hf₁ : ContMDiff I' I 1 f₁} {hinj₁ : ∀ x, Function.Injective (mfderiv I' I f₁ x)}
    {hf₂ : ContMDiff I' I 1 f₂} {hinj₂ : ∀ x, Function.Injective (mfderiv I' I f₂ x)}
    {o₁ o₂ : Manifold.Orientation I' N (Fin k)} :
    immersionVolume g f₁ hf₁ hinj₁ o₁ = immersionVolume g f₂ hf₂ hinj₂ o₂ := by
  subst h
  exact immersionVolume_congr_orientation g f₁ hf₁ hinj₁ o₁ o₂

/-- Reversing the orientation of the source does not change {name}`immersionVolume`. -/
@[simp]
theorem immersionVolume_neg {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    immersionVolume g f hf hinj (-o) = immersionVolume g f hf hinj o :=
  immersionVolume_congr_orientation g f hf hinj (-o) o

/-- The volume of an oriented immersion is nonnegative. -/
theorem immersionVolume_nonneg {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    0 ≤ immersionVolume g f hf hinj o := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let := immersionMetric f hinj
  rw [immersionVolume_def]
  exact integralTopForm_riemannianVolumeForm_nonneg o

/-- The volume of a nonempty compact oriented immersion is positive. -/
theorem immersionVolume_pos [CompactSpace N] [Nonempty N] {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    0 < immersionVolume g f hf hinj o := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I 0 E (TangentSpace I : M → Type _) :=
    IsContMDiffRiemannianBundle.of_le (n := n) zero_le
  let := immersionMetric f hinj
  have : IsContinuousRiemannianBundle E' (fun x : N ↦ TangentSpace I' x) :=
    isContinuousRiemannianBundle_immersionMetric hf hinj
  rw [immersionVolume_def]
  exact integralTopForm_riemannianVolumeForm_pos o

section Transport

variable {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold I'' 1 N']

/-- Precomposing an immersion with a $`C^1` diffeomorphism preserves {name}`immersionVolume`
(regardless of whether the diffeomorphism preserves or reverses orientations). -/
theorem immersionVolume_comp_diffeomorph {k : ℕ}
    (g : ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x))
    (f : N → M) (hf : ContMDiff I' I 1 f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (Φ : N' ≃ₘ^1⟮I'', I'⟯ N)
    (o' : Manifold.Orientation I'' N' (Fin k)) :
    immersionVolume g (f ∘ Φ) (hf.comp Φ.contMDiff)
        (fun x ↦ ((Φ.isLocalDiffeomorph x).injective_mfderiv_comp_iff (by simp)).2 (hinj (Φ x)))
          o' =
      immersionVolume g f hf hinj o := by
  let oΦ : Manifold.Orientation I'' N' (Fin k) :=
    o.pullback Φ.contMDiff (fun x ↦ Φ.isInvertible_mfderiv (by simp)) o'.card_eq
  have ho : ∀ x, oΦ.IsOrientationPreservingAt o Φ x :=
    o.isOrientationPreservingAt_pullback Φ.contMDiff
      (fun x ↦ Φ.isInvertible_mfderiv (by simp)) o'.card_eq
  rw [immersionVolume_congr_orientation g (f ∘ Φ) _ _ o' oΦ]
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let := immersionMetric f hinj
  let := immersionMetric (f ∘ Φ)
    (fun x ↦ ((Φ.isLocalDiffeomorph x).injective_mfderiv_comp_iff (by simp)).2 (hinj (Φ x)))
  have hvol : mpullback I'' I' Φ (riemannianVolumeForm o) = riemannianVolumeForm oΦ :=
    mpullback_riemannianVolumeForm_of_isOrientationPreservingAt ho fun x v w ↦ by
      simp only [immersionMetric_inner,
        mfderiv_comp_apply x (hf.mdifferentiable (by simp) (Φ x)) (Φ.mdifferentiable (by simp) x)]
  rw [immersionVolume_def, immersionVolume_def,
    ← hvol, ← Φ.coe_toHomeomorph]
  exact Φ.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt ho
    (by simp)

end Transport

end Immersions

end TauCeti
