/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Calibrated.Basic
public import TauCeti.Geometry.Calibrated.Immersion
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import scripts.DocRoles

set_option doc.verso true

/-!
# The fundamental theorem of calibrations

On any oriented smooth immersion $`f : N \to M` in every degree $`k : \mathbb{N}`, a form $`\varphi`
of comass at most $`1` at $`f(x)` satisfies the pointwise calibration inequalities
$`|f^* \varphi(v)| \le |\operatorname{dvol}_{f^* g}(v)|` on arbitrary tangent $`k`-tuples $`v` and
$`|f^* \varphi(c)| \le \operatorname{dvol}_{f^* g}(c)` on positively oriented tangent bases $`c`,
specializing the intrinsic top-form bounds from
{module}`TauCeti.Geometry.Manifold.Riemannian.VolumeForm`.

On a compact source $`N` ({name}`CompactSpace` on $`N`, which is already equivalent to
{name}`TauCeti.IntegrableTopForm` of {name}`TauCeti.riemannianVolumeForm` $`o` under
{name}`TauCeti.integralTopForm`'s compact-support convention), integrating yields
$`\int_N f^* \varphi \le \operatorname{Vol}(f)` and
$`\left|\int_N f^* \varphi\right| \le \operatorname{Vol}(f)` for every rough $`k`-form $`\varphi` of
comass at most $`1` along $`f` ({forward}`TauCeti.integralTopForm_mpullback_le_immersionVolume`,
{forward}`TauCeti.abs_integralTopForm_mpullback_le_immersionVolume`; when $`f^* \varphi` is not
integrable, the left-hand side evaluates to $`0` by {name}`TauCeti.integralTopForm`'s fallback and
the inequality holds by nonnegativity of {name}`TauCeti.immersionVolume`). When $`\varphi` is
continuous ({name}`TauCeti.IsSmoothForm` with arguments I, 0 and φ), equality holds if and only if
$`f` is calibrated by $`\varphi`
({forward}`TauCeti.integralTopForm_mpullback_eq_immersionVolume_iff_isCalibratedImmersion`),
specializing the intrinsic compact-manifold comass theorems from
{module}`TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral`.

Combining the compact-source bound on $`f' : N' \to M` with closedness of a calibration $`\varphi`
gives {forward}`TauCeti.immersionVolume_le_of_isCalibratedImmersion` and
{forward}`TauCeti.immersionVolume_eq_iff_isCalibratedImmersion` for any calibrated immersion
$`f : N \to M` and compact competitor $`f' : N' \to M` (allowing boundary or corners) that have
equal {name}`TauCeti.integralTopForm` periods on all smooth closed $`k`-forms. When $`N` is also
compact, {name}`TauCeti.immersionVolume` agrees with {name}`TauCeti.riemannianTotalVolume`
({name}`TauCeti.immersionVolume_eq_riemannianTotalVolume`), specializing on closed sources to
Harvey–Lawson's homological volume-minimization theorem (whereas on noncompact $`N`,
{name}`TauCeti.immersionVolume` and
$`\operatorname{integralTopForm}(o, \operatorname{mpullback}(I', I, f, \varphi))` both evaluate to
$`0` by {name}`TauCeti.integralTopForm`'s compact-support fallback).

## Main results

* {forward}`TauCeti.abs_mpullback_apply_le_abs_riemannianVolumeForm`,
  {forward}`TauCeti.abs_mpullback_apply_le_riemannianVolumeForm`, and
  {forward}`TauCeti.mpullback_apply_le_riemannianVolumeForm`: pointwise calibration inequalities in
  every degree $`k : \mathbb{N}`.
* {forward}`TauCeti.integralTopForm_mpullback_le_immersionVolume` and
  {forward}`TauCeti.abs_integralTopForm_mpullback_le_immersionVolume`: integrated calibration
  inequalities on compact sources.
* {forward}`TauCeti.integralTopForm_mpullback_eq_immersionVolume_iff_isCalibratedImmersion`:
  equality in the compact-source integrated bound holds iff the immersion is calibrated by
  $`\varphi`.
* {forward}`TauCeti.immersionVolume_le_of_isCalibratedImmersion` and
  {forward}`TauCeti.immersionVolume_eq_iff_isCalibratedImmersion`: the fundamental theorem of
  calibrations and its equality characterization.

## References

* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. *148* (1982), 47–157,
  Theorem II.4.2.
* D. Joyce, _Lectures on special Lagrangian geometry_, in _Global Theory of Minimal Surfaces_,
  Clay Math. Proc. *2* (2005), arXiv:math/0111111v3, Section 2.1.
* R. C. McLean, _Deformations of calibrated submanifolds_, Comm. Anal. Geom. *6* (1998), 705–747,
  Section 1, p. 706.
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
  [IsManifold I' 1 N]

/-! ### Pointwise and integrated calibration inequalities -/

/-- *Pointwise calibration inequality* on arbitrary tangent {lean}`k`-tuples: in every degree
$`k : \mathbb{N}`, if {lean}`φ` has comass at most $`1` for {lean}`g` at {lean}`f x`, then
$`|f^* \varphi(v)| \le |\operatorname{dvol}_{f^* g}(v)|` for every
$`v : \operatorname{Fin}(k) \to T_x N`. -/
theorem abs_mpullback_apply_le_abs_riemannianVolumeForm {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k}
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (x : N)
    (hcomass : ∀ v : Fin k → TangentSpace I (f x),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1)
    (v : Fin k → TangentSpace I' x) :
    letI : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
      ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
    |mpullback I' I f φ x v| ≤ |riemannianVolumeForm o x v| := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  exact abs_apply_le_abs_riemannianVolumeForm o x (mpullback I' I f φ x)
    (fun u hu ↦ by
      rw [mpullback_apply]
      exact hcomass (mfderiv I' I f x ∘ u) ((g.orthonormal_pullback_iff f hf hinj x u).1 hu))
    v

/-- *Pointwise calibration inequality* on positively oriented tangent bases: in every degree
$`k : \mathbb{N}`, if {lean}`φ` has comass at most $`1` for {lean}`g` at {lean}`f x`, then
$`|f^* \varphi(c)| \le \operatorname{dvol}_{f^* g}(c)` on every positively oriented tangent basis
{lean}`c` of $`T_x N`. -/
theorem abs_mpullback_apply_le_riemannianVolumeForm {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k}
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (x : N)
    (hcomass : ∀ v : Fin k → TangentSpace I (f x),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1)
    (c : Module.Basis (Fin k) ℝ (TangentSpace I' x)) (hc : c.orientation = o.orientationAt x) :
    letI : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
      ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
    |mpullback I' I f φ x c| ≤ riemannianVolumeForm o x c := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  exact abs_apply_le_riemannianVolumeForm o x (mpullback I' I f φ x)
    (fun u hu ↦ by
      rw [mpullback_apply]
      exact hcomass (mfderiv I' I f x ∘ u) ((g.orthonormal_pullback_iff f hf hinj x u).1 hu))
    c hc

/-- Signed pointwise calibration inequality in every degree $`k : \mathbb{N}`: if {lean}`φ` has
comass at most $`1` for {lean}`g` at {lean}`f x`, then
$`f^* \varphi(c) \le \operatorname{dvol}_{f^* g}(c)` on every positively oriented tangent basis
{lean}`c` of $`T_x N`. -/
theorem mpullback_apply_le_riemannianVolumeForm {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k}
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (x : N)
    (hcomass : ∀ v : Fin k → TangentSpace I (f x),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1)
    (c : Module.Basis (Fin k) ℝ (TangentSpace I' x)) (hc : c.orientation = o.orientationAt x) :
    letI : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
      ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
    mpullback I' I f φ x c ≤ riemannianVolumeForm o x c :=
  (le_abs_self _).trans (abs_mpullback_apply_le_riemannianVolumeForm g f hf hinj o x hcomass c hc)

/-- *Integrated calibration inequality* on a compact source: if {lean}`φ` has comass at most $`1`
for {lean}`g` at $`f(x)` for every $`x : N`, then $`\int_N f^* \varphi \le \operatorname{Vol}(f)`.
When $`f^* \varphi` is not integrable, the left-hand side evaluates to $`0` and the inequality holds
by nonnegativity of {name}`immersionVolume`. -/
theorem integralTopForm_mpullback_le_immersionVolume [CompactSpace N] {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k}
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k))
    (hcomass : ∀ x (v : Fin k → TangentSpace I (f x)),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1) :
    integralTopForm o (mpullback I' I f φ) ≤
      immersionVolume g f (hf.of_le (by simp)) hinj o := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  rw [immersionVolume_eq_integralTopForm_pullback g f _ (by simpa using hf)]
  exact integralTopForm_le_riemannianVolumeForm o fun x v hv ↦ by
    rw [mpullback_apply]
    exact hcomass x (mfderiv I' I f x ∘ v) ((g.orthonormal_pullback_iff f hf hinj x v).1 hv)

/-- Absolute integrated calibration inequality on a compact source: if {lean}`φ` has comass at most
$`1` for {lean}`g` at $`f(x)` for every $`x : N`, then
$`\left|\int_N f^* \varphi\right| \le \operatorname{Vol}(f)`. When $`f^* \varphi` is not integrable,
the left-hand side evaluates to $`0` and the inequality holds by nonnegativity of
{name}`immersionVolume`. -/
theorem abs_integralTopForm_mpullback_le_immersionVolume [CompactSpace N] {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k}
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k))
    (hcomass : ∀ x (v : Fin k → TangentSpace I (f x)),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1) :
    |integralTopForm o (mpullback I' I f φ)| ≤
      immersionVolume g f (hf.of_le (by simp)) hinj o := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  rw [immersionVolume_eq_integralTopForm_pullback g f _ (by simpa using hf)]
  exact abs_integralTopForm_le_riemannianVolumeForm o fun x v hv ↦ by
    rw [mpullback_apply]
    exact hcomass x (mfderiv I' I f x ∘ v) ((g.orthonormal_pullback_iff f hf hinj x v).1 hv)

/-- *Equality case of the integrated calibration inequality* on a compact source: for a continuous
{lean}`k`-form {lean}`φ` ({lean}`IsSmoothForm I 0 φ`) of comass at most $`1` for {lean}`g` along
{lean}`f`, $`\int_N f^* \varphi = \operatorname{Vol}(f)` holds if and only if the immersion
{lean}`f` is calibrated by {lean}`φ` with its orientation {lean}`o`. -/
theorem integralTopForm_mpullback_eq_immersionVolume_iff_isCalibratedImmersion [CompactSpace N]
    {k : ℕ} (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {φ : RoughForm I M ℝ k} (hφ : IsSmoothForm I 0 φ)
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k))
    (hcomass : ∀ x (v : Fin k → TangentSpace I (f x)),
      (∀ i j, g.inner (f x) (v i) (v j) = if i = j then 1 else 0) → |φ (f x) v| ≤ 1) :
    integralTopForm o (mpullback I' I f φ) =
      immersionVolume g f (hf.of_le (by simp)) hinj o ↔
      IsCalibratedImmersion g φ f hf hinj o := by
  let : RiemannianBundle (fun y : N ↦ TangentSpace I' y) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E' (fun y : N ↦ TangentSpace I' y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I') (n := ∞)
  have : IsManifold I' (0 + 1) N := by simpa using ‹IsManifold I' 1 N›
  rw [immersionVolume_eq_integralTopForm_pullback g f _ (by simpa using hf),
    isCalibratedImmersion_iff]
  exact integralTopForm_eq_riemannianVolumeForm_iff o (hφ.mpullback (hf.of_le (by simp)))
    fun x v hv ↦ by
      rw [mpullback_apply]
      exact hcomass x (mfderiv I' I f x ∘ v) ((g.orthonormal_pullback_iff f hf hinj x v).1 hv)

end Immersions

/-! ### The fundamental theorem of calibrations -/

section FundamentalTheorem

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]
  {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} [TopologicalSpace N']
  [ChartedSpace H'' N'] [IsManifold I'' 1 N']

/-- *The fundamental theorem of calibrations*: an oriented immersion $`f : N \to M` calibrated by a
smooth calibration {lean}`φ` has {name}`immersionVolume` at most that of every compact oriented
immersion $`f' : N' \to M` (allowing boundary or corners) whose {name}`integralTopForm` periods
agree with those of {lean}`f` on every smooth closed {lean}`k`-form $`\eta` (Harvey–Lawson 1982,
Theorem II.4.2; McLean 1998, Section 1, p. 706). Holds in every degree $`k : \mathbb{N}`, including
degree zero. When {lean}`N` is also compact ({lean}`[CompactSpace N]`), both sides equal the total
Riemannian volumes of $`f^* g` and $`f'^* g` ({name}`immersionVolume_eq_riemannianTotalVolume`),
recovering Riemannian volume minimization within a real homology class on closed sources; on
noncompact {lean}`N`, $`\operatorname{immersionVolume}(g, f, hf, hinj, o)` evaluates to $`0`
({name}`immersionVolume_eq_zero_of_not_compactSpace`). -/
theorem immersionVolume_le_of_isCalibratedImmersion {k : ℕ} [CompactSpace N']
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (φ : RoughForm I M ℝ k)
    (hφ : IsCalibration g φ)
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (hcal : IsCalibratedImmersion g φ f hf hinj o)
    (f' : N' → M) (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin k))
    (hhom : ∀ η : RoughForm I M ℝ k, IsSmoothForm I ∞ η → mextDeriv η = 0 →
      integralTopForm o (mpullback I' I f η) = integralTopForm o' (mpullback I'' I f' η)) :
    immersionVolume g f (hf.of_le (by simp)) hinj o
      ≤ immersionVolume g f' (hf'.of_le (by simp)) hinj' o' := by
  calc immersionVolume g f (hf.of_le (by simp)) hinj o
      = integralTopForm o (mpullback I' I f φ) :=
        hcal.integralTopForm_mpullback_eq_immersionVolume.symm
    _ = integralTopForm o' (mpullback I'' I f' φ) :=
        hhom φ hφ.isSmoothForm hφ.mextDeriv_eq_zero
    _ ≤ immersionVolume g f' (hf'.of_le (by simp)) hinj' o' :=
        integralTopForm_mpullback_le_immersionVolume g f' hf' hinj' o'
          fun x ↦ hφ.abs_apply_le_one (f' x)

/-- *Equality case of the fundamental theorem of calibrations*: under equal {name}`integralTopForm`
periods on smooth closed {lean}`k`-forms for a calibrated immersion $`f : N \to M` and a compact
oriented competitor $`f' : N' \to M`,
$`\operatorname{immersionVolume}(g, f, \ldots) = \operatorname{immersionVolume}(g, f', \ldots)`
holds if and only if {lean}`f'` is itself calibrated by {lean}`φ` with its orientation {lean}`o'`.
When {lean}`N` is also compact, this characterizes equality of total Riemannian volumes
({name}`immersionVolume_eq_riemannianTotalVolume`), whereas on noncompact {lean}`N` the left-hand
side is $`0`. -/
theorem immersionVolume_eq_iff_isCalibratedImmersion {k : ℕ} [CompactSpace N']
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (φ : RoughForm I M ℝ k)
    (hφ : IsCalibration g φ)
    (f : N → M) (hf : ContMDiff I' I ∞ f) (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) (hcal : IsCalibratedImmersion g φ f hf hinj o)
    (f' : N' → M) (hf' : ContMDiff I'' I ∞ f')
    (hinj' : ∀ x, Function.Injective (mfderiv I'' I f' x))
    (o' : Manifold.Orientation I'' N' (Fin k))
    (hhom : ∀ η : RoughForm I M ℝ k, IsSmoothForm I ∞ η → mextDeriv η = 0 →
      integralTopForm o (mpullback I' I f η) = integralTopForm o' (mpullback I'' I f' η)) :
    immersionVolume g f (hf.of_le (by simp)) hinj o
      = immersionVolume g f' (hf'.of_le (by simp)) hinj' o' ↔
      IsCalibratedImmersion g φ f' hf' hinj' o' := by
  rw [← hcal.integralTopForm_mpullback_eq_immersionVolume,
    hhom φ hφ.isSmoothForm hφ.mextDeriv_eq_zero,
    integralTopForm_mpullback_eq_immersionVolume_iff_isCalibratedImmersion g
      (hφ.isSmoothForm.of_le (by simp)) f' hf' hinj' o' fun x ↦ hφ.abs_apply_le_one (f' x)]

end FundamentalTheorem

end TauCeti
