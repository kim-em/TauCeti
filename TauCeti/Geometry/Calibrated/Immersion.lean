/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
public import TauCeti.Geometry.Manifold.Riemannian.Immersion.Volume
import scripts.DocRoles

set_option doc.verso true

/-!
# Calibrated immersions

An oriented smooth immersion $`f : N \to M` into a Riemannian manifold $`(M, g)` is *calibrated* by
a $`k`-form $`\varphi` ({forward}`TauCeti.IsCalibratedImmersion`) when
$`f^* \varphi = \operatorname{dvol}_{f^* g}`, the Riemannian volume form of the pulled-back metric
$`f^* g`. Integrating $`f^* \varphi` over $`N` then recovers the immersion volume
{name}`TauCeti.immersionVolume`
({forward}`TauCeti.IsCalibratedImmersion.integralTopForm_mpullback_eq_immersionVolume`), which
agrees with {name}`TauCeti.riemannianTotalVolume` on compact sources and evaluates to $`0` on
noncompact sources via {name}`TauCeti.integralTopForm`'s compact-support convention.

## Main definitions

* {forward}`TauCeti.IsCalibratedImmersion`: an oriented smooth immersion whose pullback of
  $`\varphi` equals the Riemannian volume form of the pulled-back metric.

## Main results

* {forward}`TauCeti.isCalibratedImmersion_iff_forall_orthonormal_basis`,
  {forward}`TauCeti.isCalibratedImmersion_iff_exists_orthonormal_basis`, and
  {forward}`TauCeti.isCalibratedImmersion_zeroDim_iff`: tangent-frame characterizations in positive
  degree and degree zero.
* {forward}`TauCeti.IsCalibratedImmersion.neg` and
  {forward}`TauCeti.isCalibratedImmersion_neg_right_iff`: orientation-reversal properties.
* {forward}`TauCeti.IsCalibratedImmersion.integralTopForm_mpullback_eq_immersionVolume` and
  {forward}`TauCeti.IsCalibratedImmersion.integralTopForm_mpullback_eq_riemannianTotalVolume`:
  integral of $`f^* \varphi` along a calibrated immersion.
* {forward}`TauCeti.IsCalibratedImmersion.comp_of_isOrientationPreservingAt`,
  {forward}`TauCeti.IsCalibratedImmersion.comp_diffeomorph_of_isOrientationPreservingAt`, and
  {forward}`TauCeti.isCalibratedImmersion_comp_diffeomorph_iff_of_isOrientationPreservingAt`:
  invariance of {forward (full := TauCeti.IsCalibratedImmersion)}`IsCalibratedImmersion` under
  orientation-preserving smooth maps and diffeomorphisms of the source.

## References

* R. Harvey and H. B. Lawson, _Calibrated geometries_, Acta Math. *148* (1982), 47–157,
  Definition II.4.1.
* D. Joyce, _Lectures on special Lagrangian geometry_, in _Global Theory of Minimal Surfaces_,
  Clay Math. Proc. *2* (2005), arXiv:math/0111111v3, Definition 2.1.
-/

public section

noncomputable section

open Bundle Manifold
open scoped Bundle ContDiff Manifold

namespace TauCeti

/-! ### Calibrated immersions -/

section Immersions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' 1 N]

/-- The oriented immersion {lean}`f` is calibrated by the {lean}`k`-form {lean}`φ`: $`f^* \varphi`
is the Riemannian volume form of the pulled-back metric $`f^* g` for the orientation {lean}`o`. -/
def IsCalibratedImmersion {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) : Prop :=
  letI : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  mpullback I' I f φ = riemannianVolumeForm o

/-- Unfolding lemma for {name}`IsCalibratedImmersion`. -/
theorem isCalibratedImmersion_iff {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    IsCalibratedImmersion g φ f hf hinj o ↔
      letI : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
        ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
      mpullback I' I f φ = riemannianVolumeForm o :=
  Iff.rfl

/-- Equal immersions are calibrated by the same forms regardless of the smoothness and injectivity
proofs supplied. -/
theorem isCalibratedImmersion_congr {k : ℕ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f₁ f₂ : N → M} (h : f₁ = f₂)
    {hf₁ : ContMDiff I' I ∞ f₁} {hinj₁ : ∀ x, Function.Injective (mfderiv I' I f₁ x)}
    {hf₂ : ContMDiff I' I ∞ f₂} {hinj₂ : ∀ x, Function.Injective (mfderiv I' I f₂ x)}
    {o : Manifold.Orientation I' N (Fin k)} :
    IsCalibratedImmersion g φ f₁ hf₁ hinj₁ o ↔ IsCalibratedImmersion g φ f₂ hf₂ hinj₂ o := by
  subst h
  rfl

/-- In positive degree, an immersion is calibrated by {lean}`φ` iff {lean}`φ` evaluates to $`1` on
the image of every positively oriented $`f^* g`-orthonormal tangent basis. -/
theorem isCalibratedImmersion_iff_forall_orthonormal_basis {k : ℕ} [NeZero k]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    IsCalibratedImmersion g φ f hf hinj o ↔
      ∀ x (b : Module.Basis (Fin k) ℝ (TangentSpace I' x)),
        b.orientation = o.orientationAt x →
        (∀ i j, g.inner (f x) (mfderiv I' I f x (b i)) (mfderiv I' I f x (b j)) =
          if i = j then 1 else 0) →
        φ (f x) (mfderiv I' I f x ∘ b) = 1 := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  constructor
  · intro h x b hb horth
    have hx := DFunLike.congr_fun
      (congrFun ((isCalibratedImmersion_iff g φ f hf hinj o).1 h) x) ⇑b
    rwa [mpullback_apply, riemannianVolumeForm_apply_of_orthonormal o x b hb
      ((g.orthonormal_pullback_iff f hf hinj x b).2 horth)] at hx
  · intro h
    rw [isCalibratedImmersion_iff]
    ext x v
    obtain ⟨b, hb, hb_orth⟩ := o.exists_basis_orientationAt_eq_and_orthonormal x
    have hEq := eq_riemannianVolumeForm_of_apply_of_orthonormal o x (mpullback I' I f φ x) b hb
      hb_orth <| by
        rw [mpullback_apply]
        exact h x b hb ((g.orthonormal_pullback_iff f hf hinj x b).1 hb_orth)
    exact DFunLike.congr_fun hEq v

/-- In positive degree, an immersion is calibrated by {lean}`φ` iff at every point there exists a
positively oriented $`f^* g`-orthonormal tangent basis on whose image {lean}`φ` evaluates to $`1`.
-/
theorem isCalibratedImmersion_iff_exists_orthonormal_basis {k : ℕ} [NeZero k]
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    IsCalibratedImmersion g φ f hf hinj o ↔
      ∀ x, ∃ b : Module.Basis (Fin k) ℝ (TangentSpace I' x),
        b.orientation = o.orientationAt x ∧
        (∀ i j, g.inner (f x) (mfderiv I' I f x (b i)) (mfderiv I' I f x (b j)) =
          if i = j then 1 else 0) ∧
        φ (f x) (mfderiv I' I f x ∘ b) = 1 := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  constructor
  · intro h x
    obtain ⟨b, hb, hb_orth⟩ := o.exists_basis_orientationAt_eq_and_orthonormal x
    have horth := (g.orthonormal_pullback_iff f hf hinj x b).1 hb_orth
    exact ⟨b, hb, horth,
      (isCalibratedImmersion_iff_forall_orthonormal_basis g φ f hf hinj o).1 h x b hb horth⟩
  · intro h
    rw [isCalibratedImmersion_iff]
    ext x v
    obtain ⟨b, hb, horth, hval⟩ := h x
    have hEq := eq_riemannianVolumeForm_of_apply_of_orthonormal o x (mpullback I' I f φ x) b hb
      ((g.orthonormal_pullback_iff f hf hinj x b).2 horth)
      (by rwa [mpullback_apply])
    exact DFunLike.congr_fun hEq v

open scoped Classical in
/-- In degree zero, an oriented immersion is calibrated by {lean}`φ` if and only if $`\varphi(f(x))`
evaluated on the empty tuple equals $`1` at positively oriented points of {lean}`N` and $`-1` at
negatively oriented points. -/
theorem isCalibratedImmersion_zeroDim_iff
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ 0) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin 0)) :
    IsCalibratedImmersion g φ f hf hinj o ↔
      ∀ x, φ (f x) ![] = if o.orientationAt x = positiveOrientation then 1 else -1 := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  rw [isCalibratedImmersion_iff]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · have hx := DFunLike.congr_fun (congrFun h x) ![]
    rw [mpullback_apply, riemannianVolumeForm_zeroDim_apply,
      Subsingleton.elim (fun i : Fin 0 ↦ mfderiv I' I f x (![] i)) ![]] at hx
    exact hx
  · ext x v
    rw [mpullback_apply, riemannianVolumeForm_zeroDim_apply,
      Subsingleton.elim (fun i : Fin 0 ↦ mfderiv I' I f x (v i)) ![], h x]

/-- An immersion is calibrated for the opposite source orientation $`-o` by {lean}`φ` if and only if
it is calibrated for {lean}`o` by $`-\varphi`. -/
@[simp]
theorem isCalibratedImmersion_neg_right_iff {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k)) :
    IsCalibratedImmersion g φ f hf hinj (-o) ↔ IsCalibratedImmersion g (-φ) f hf hinj o := by
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) :=
    ⟨(g.pullback f hf hinj).toRiemannianMetric⟩
  rw [isCalibratedImmersion_iff, isCalibratedImmersion_iff, riemannianVolumeForm_neg,
    ← neg_one_smul ℝ φ, mpullback_smul, neg_one_smul, neg_eq_iff_eq_neg.symm]

/-- If {lean}`f` is calibrated by {lean}`φ` for {lean}`o`, then {lean}`f` is calibrated by
$`-\varphi` for $`-o`. -/
theorem IsCalibratedImmersion.neg {k : ℕ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f : N → M} {hf : ContMDiff I' I ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin k)}
    (hcal : IsCalibratedImmersion g φ f hf hinj o) :
    IsCalibratedImmersion g (-φ) f hf hinj (-o) := by
  simpa using hcal

/-- For an oriented immersion {lean}`f` calibrated by {lean}`φ`,
{lean}`integralTopForm o (mpullback I' I f φ)` unconditionally equals
{name}`TauCeti.immersionVolume` of $`g`, $`f`, $`hf`, $`hinj` and $`o` (evaluating to the total
Riemannian volume on compact {lean}`N` and to $`0` on noncompact {lean}`N`). -/
theorem IsCalibratedImmersion.integralTopForm_mpullback_eq_immersionVolume {k : ℕ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f : N → M} {hf : ContMDiff I' I ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin k)}
    (hcal : IsCalibratedImmersion g φ f hf hinj o) :
    integralTopForm o (mpullback I' I f φ) =
      immersionVolume g f (hf.of_le (by simp)) hinj o := by
  rw [immersionVolume_eq_integralTopForm_pullback g f _ (by simpa using hf)]
  exact congrArg (integralTopForm o) ((isCalibratedImmersion_iff g φ f hf hinj o).1 hcal)

/-- On a compact source {lean}`N`, the integral of $`f^* \varphi` along an immersion calibrated by
{lean}`φ` equals the total Riemannian volume of {lean}`N` equipped with $`f^* g`. -/
theorem IsCalibratedImmersion.integralTopForm_mpullback_eq_riemannianTotalVolume [CompactSpace N]
    {k : ℕ} {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f : N → M} {hf : ContMDiff I' I ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin k)}
    (hcal : IsCalibratedImmersion g φ f hf hinj o) :
    integralTopForm o (mpullback I' I f φ) =
      riemannianTotalVolume I' (WithMetric (g.pullback f hf hinj)) :=
  hcal.integralTopForm_mpullback_eq_immersionVolume.trans
    (immersionVolume_eq_riemannianTotalVolume g f (hf.of_le (by simp)) (by simpa using hf) hinj o)

section Transport

variable {E'' H'' N' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [TopologicalSpace N'] [ChartedSpace H'' N'] [IsManifold I'' 1 N']

/-- Precomposing a calibrated immersion with any smooth map that preserves orientations everywhere
gives a calibrated immersion. -/
theorem IsCalibratedImmersion.comp_of_isOrientationPreservingAt {k : ℕ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f : N → M} {hf : ContMDiff I' I ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin k)} (hcal : IsCalibratedImmersion g φ f hf hinj o)
    {h : N' → N} (hh : ContMDiff I'' I' ∞ h) (o' : Manifold.Orientation I'' N' (Fin k))
    (ho : ∀ x, o'.IsOrientationPreservingAt o h x) :
    IsCalibratedImmersion g φ (f ∘ h) (hf.comp hh)
      (fun x ↦ mfderiv_comp x (hf.mdifferentiable (by simp) (h x))
        (hh.mdifferentiable (by simp) x) ▸
          (hinj (h x)).comp (ho x).isInvertible_mfderiv.injective) o' := by
  let hinj' : ∀ x, Function.Injective (mfderiv I'' I (f ∘ h) x) :=
    fun x ↦ mfderiv_comp x (hf.mdifferentiable (by simp) (h x))
      (hh.mdifferentiable (by simp) x) ▸
        (hinj (h x)).comp (ho x).isInvertible_mfderiv.injective
  set gN := g.pullback f hf hinj
  set gN' := g.pullback (f ∘ h) (hf.comp hh) hinj'
  let : RiemannianBundle (fun x : N ↦ TangentSpace I' x) := ⟨gN.toRiemannianMetric⟩
  let : RiemannianBundle (fun x : N' ↦ TangentSpace I'' x) := ⟨gN'.toRiemannianMetric⟩
  rw [isCalibratedImmersion_iff,
    mpullback_comp (hh.mdifferentiable (by simp)) (hf.mdifferentiable (by simp)),
    (isCalibratedImmersion_iff g φ f hf hinj o).1 hcal]
  exact mpullback_riemannianVolumeForm_of_isOrientationPreservingAt ho fun x v w ↦ by
    rw [gN.inner_riemannianBundle, gN'.inner_riemannianBundle]
    exact (g.pullback_comp_inner _ (hh.mdifferentiable (by simp) x) _ _ _ v w).symm

/-- Precomposing a calibrated immersion with an orientation-preserving diffeomorphism gives a
calibrated immersion. -/
theorem IsCalibratedImmersion.comp_diffeomorph_of_isOrientationPreservingAt {k : ℕ}
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {φ : RoughForm I M ℝ k} {f : N → M} {hf : ContMDiff I' I ∞ f}
    {hinj : ∀ x, Function.Injective (mfderiv I' I f x)}
    {o : Manifold.Orientation I' N (Fin k)} (hcal : IsCalibratedImmersion g φ f hf hinj o)
    (Φ : N' ≃ₘ^∞⟮I'', I'⟯ N) (o' : Manifold.Orientation I'' N' (Fin k))
    (ho : ∀ x, o'.IsOrientationPreservingAt o Φ x) :
    IsCalibratedImmersion g φ (f ∘ Φ) (hf.comp Φ.contMDiff)
      (fun x ↦ ((Φ.isLocalDiffeomorph x).injective_mfderiv_comp_iff (by simp)).2 (hinj (Φ x))) o' :=
  (isCalibratedImmersion_congr rfl).1
    (hcal.comp_of_isOrientationPreservingAt Φ.contMDiff o' ho)

/-- Precomposing an immersion with an orientation-preserving diffeomorphism preserves
{name}`IsCalibratedImmersion` in both directions. -/
theorem isCalibratedImmersion_comp_diffeomorph_iff_of_isOrientationPreservingAt {k : ℕ}
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    (φ : RoughForm I M ℝ k) (f : N → M) (hf : ContMDiff I' I ∞ f)
    (hinj : ∀ x, Function.Injective (mfderiv I' I f x))
    (o : Manifold.Orientation I' N (Fin k))
    (Φ : N' ≃ₘ^∞⟮I'', I'⟯ N) (o' : Manifold.Orientation I'' N' (Fin k))
    (ho : ∀ x, o'.IsOrientationPreservingAt o Φ x) :
    IsCalibratedImmersion g φ (f ∘ Φ) (hf.comp Φ.contMDiff)
        (fun x ↦ ((Φ.isLocalDiffeomorph x).injective_mfderiv_comp_iff (by simp)).2 (hinj (Φ x)))
          o' ↔
      IsCalibratedImmersion g φ f hf hinj o :=
  ⟨fun h ↦ (isCalibratedImmersion_congr (funext fun y ↦ congrArg f (Φ.apply_symm_apply y))).1
    (h.comp_diffeomorph_of_isOrientationPreservingAt Φ.symm o
      fun y ↦ (ho (Φ.symm y)).diffeomorph_symm (by simp)),
   fun h ↦ h.comp_diffeomorph_of_isOrientationPreservingAt Φ o' ho⟩

end Transport

end Immersions

end TauCeti
