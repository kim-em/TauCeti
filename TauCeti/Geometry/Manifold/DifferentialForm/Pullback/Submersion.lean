/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Descent
public import TauCeti.Geometry.Manifold.Submersion.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of basic forms along submersions

A form $`\alpha` on $`M` is basic for $`f : M \to M'` ({name}`TauCeti.RoughForm.IsBasic`) when
$`\alpha_x(v) = \alpha_y(w)` whenever $`f(x) = f(y)` and $`df_x v_i = df_y w_i` for every $`i`. When
every derivative of $`f` has a continuous right inverse, a basic form is the pullback along $`f` of
its descent {name}`TauCeti.RoughForm.descendedForm`, so the basic forms are exactly the pullbacks
(see {module}`TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Descent`). This file specializes
that descent to submersions, whose derivatives have such right inverses when the source is
boundaryless, and adds regularity.

For a submersion with boundaryless source, local sections give the regularity of descended forms.
Near $`f(x)`, a form $`\omega` is the pullback of $`f^* \omega` along a local section of $`f`
through $`x`, so $`\omega` is $`C^m` near $`f(x)` exactly when $`f^* \omega` is $`C^m` near $`x`,
for a $`C^n` submersion with $`m + 1 \le n`
({forward}`Manifold.IsSubmersionAt.contMDiffAt_mpullback_form_iff`, an instance of
{name}`TauCeti.contMDiffAt_mpullback_form_iff_of_section`). For a surjective smooth submersion $`f`
this gives the smooth descent {forward}`TauCeti.SmoothForm.descendedForm`: a smooth basic form
$`\alpha` on $`M` is the pullback of exactly one smooth form on $`M'`
({forward}`TauCeti.SmoothForm.mpullback_descendedForm` and
{forward}`TauCeti.SmoothForm.eq_descendedForm_iff`). The exterior derivative of a smooth basic form
is basic ({forward}`TauCeti.SmoothForm.isBasic_mextDerivₗ`), descent commutes with the exterior
derivative, and the descended form is closed exactly when $`\alpha` is.

This is how forms are put on the base of a principal bundle or on the quotient of a free and proper
group action, such as the reduced space of a symplectic reduction: the restriction of the
symplectic form to a level set descends along the orbit projection.

## Main definitions

* {forward}`TauCeti.SmoothForm.descendedForm` of $`hf`, $`hsurj`, $`\alpha` and $`h_\alpha` (hf,
  hsurj, α, hα): the descent of a smooth basic form along a surjective smooth submersion.

## Main results

* {forward}`Manifold.IsSubmersion.isSmoothForm_mpullback_iff`: along a surjective $`C^n` submersion
  with boundaryless source, a form is $`C^m`, $`m + 1 \le n`, exactly when its pullback is.
* {forward}`Manifold.IsSubmersion.exists_smoothForm_mpullback_eq_iff`: along a surjective smooth
  submersion, a smooth form is the pullback of a smooth form exactly when it is basic.
* {forward}`Manifold.IsSubmersion.mpullback_injective`: pullback along a surjective smooth
  submersion is injective.
* {forward}`Manifold.IsSubmersion.isClosed_of_mpullback_eq_mextDerivₗ`: a form whose pullback along
  a surjective smooth submersion is exact is closed.
* {forward}`TauCeti.SmoothForm.eq_descendedForm_iff`: the descended form is the unique smooth form
  pulling back to $`\alpha`.
* {forward}`TauCeti.SmoothForm.mextDerivₗ_descendedForm`,
  {forward}`TauCeti.SmoothForm.isClosed_descendedForm_iff`: descent commutes with the exterior
  derivative and detects closedness.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Theorem 4.26 (local sections of submersions) and Chapter 14
  (pullbacks of differential forms).
* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the reduced form of a symplectic quotient as a descended form).
-/

public section

noncomputable section

open Bundle Set Filter Function Manifold
open scoped Manifold Topology

variable {E H M E' H' M' F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ} {m n : WithTop ℕ∞} {f : M → M'} {x : M}

open TauCeti

namespace Manifold

variable [IsManifold I 1 M] [IsManifold I' 1 M'] [I.Boundaryless]

/-- For a $`C^n` submersion {lean}`f` at {lean}`x` with boundaryless source and $`m + 1 \le n`, a
form is a $`C^m` section near {lean}`f x` exactly when its pullback along {lean}`f` is a $`C^m`
section near {lean}`x`. -/
theorem IsSubmersionAt.contMDiffAt_mpullback_form_iff (hf : IsSubmersionAt I I' n f x)
    (hmn : m + 1 ≤ n) {ω : RoughForm I' M' F k} :
    ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) m
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (mpullback I I' f ω y)) x ↔
      ContMDiffAt I' (I'.prod 𝓘(ℝ, E' [⋀^Fin k]→L[ℝ] F)) m
        (fun y ↦ TotalSpace.mk' (E' [⋀^Fin k]→L[ℝ] F) y (ω y)) (f x) := by
  -- Near `f x`, the form `ω` is the pullback of `f^* ω` along a local section of `f`.
  obtain ⟨U, hU, hxU, s, hsx, hs, hfs⟩ := hf.exists_contMDiffOn_section
  exact contMDiffAt_mpullback_form_iff_of_section hU hxU hsx hs hfs hf.contMDiffAt hmn

/-- For a surjective $`C^n` submersion {lean}`f` with boundaryless source and $`m + 1 \le n`, a form
is $`C^m` exactly when its pullback along {lean}`f` is. -/
theorem IsSubmersion.isSmoothForm_mpullback_iff (hf : IsSubmersion I I' n f)
    (hsurj : Surjective f) (hmn : m + 1 ≤ n) {ω : RoughForm I' M' F k} :
    IsSmoothForm I m (mpullback I I' f ω) ↔ IsSmoothForm I' m ω := by
  simp only [isSmoothForm_def]
  refine ⟨fun h y ↦ ?_, fun h x ↦
    ((hf.isSubmersionAt x).contMDiffAt_mpullback_form_iff hmn).mpr (h (f x))⟩
  obtain ⟨x, rfl⟩ := hsurj y
  exact ((hf.isSubmersionAt x).contMDiffAt_mpullback_form_iff hmn).mp (h x)

open scoped ContDiff

/-- *Descent of smooth forms along a submersion.* Along a surjective smooth submersion with
boundaryless source, a smooth form on {lean}`M` is the pullback of a smooth form on {lean}`M'`
exactly when it is basic for {lean}`f`. -/
theorem IsSubmersion.exists_smoothForm_mpullback_eq_iff (hf : IsSubmersion I I' ∞ f)
    (hsurj : Surjective f) {α : SmoothForm I M F k} :
    (∃ β : SmoothForm I' M' F k, SmoothForm.mpullback f hf.contMDiff β = α) ↔
      RoughForm.IsBasic (V := F) I' f α.val := by
  simp only [Subtype.ext_iff, SmoothForm.coe_mpullback]
  rw [← RoughForm.exists_mpullback_eq_iff_isBasic (hf.hasRightInverse_mfderiv (by simp))]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨β.val, hβ⟩, fun ⟨β, hβ⟩ ↦ ⟨⟨β, ?_⟩, hβ⟩⟩
  -- The descended rough form is smooth because its pullback `α` is.
  exact IsSmoothForm.mem_smoothBundleForms
    ((hf.isSmoothForm_mpullback_iff hsurj (by simp)).mp (hβ ▸ α.isSmoothForm))

omit [I.Boundaryless] in
/-- Along a surjective smooth submersion, a smooth form is closed exactly when its pullback is. -/
theorem IsSubmersion.isClosed_mpullback_iff [IsManifold I 2 M] [IsManifold I' 2 M']
    (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f) {φ : SmoothForm I' M' F k} :
    (SmoothForm.mpullback f hf.contMDiff φ).IsClosed ↔ φ.IsClosed :=
  SmoothForm.isClosed_mpullback_iff_of_surjective hf.contMDiff hsurj
    (hf.surjective_mfderiv (by simp))

omit [I.Boundaryless] in
/-- A smooth form whose pullback along a surjective smooth submersion is exact is closed. -/
theorem IsSubmersion.isClosed_of_mpullback_eq_mextDerivₗ [IsManifold I 2 M] [IsManifold I' 2 M']
    (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f) {α : SmoothForm I M F k}
    {β : SmoothForm I' M' F (k + 1)}
    (h : SmoothForm.mpullback f hf.contMDiff β = mextDerivₗ I k α) :
    β.IsClosed := by
  rw [← hf.isClosed_mpullback_iff hsurj, h]
  exact SmoothForm.isClosed_mextDerivₗ α

omit [I.Boundaryless] in
/-- Pullback of smooth forms along a surjective smooth submersion is injective. -/
theorem IsSubmersion.mpullback_injective (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f) :
    Injective (SmoothForm.mpullback (F := F) (k := k) f hf.contMDiff) :=
  SmoothForm.mpullback_injective_of_surjective hf.contMDiff hsurj (hf.surjective_mfderiv (by simp))

end Manifold

namespace TauCeti.SmoothForm

open scoped ContDiff

variable [IsManifold I 1 M] [IsManifold I' 1 M'] [I.Boundaryless]

/-- The descent of a smooth form {lean}`α` that is basic for a surjective smooth submersion
{lean}`f` with boundaryless source: the unique smooth form on {lean}`M'` whose pullback along
{lean}`f` is {lean}`α` ({forward}`TauCeti.SmoothForm.eq_descendedForm_iff`). -/
def descendedForm (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f) (α : SmoothForm I M F k)
    (hα : RoughForm.IsBasic (V := F) I' f α.val) : SmoothForm I' M' F k :=
  ⟨RoughForm.descendedForm (V := F) I I' f α.val, IsSmoothForm.mem_smoothBundleForms <|
    (hf.isSmoothForm_mpullback_iff hsurj (by simp)).mp <| by
      rw [hα.mpullback_descendedForm (hf.hasRightInverse_mfderiv (by simp))]
      exact α.isSmoothForm⟩

variable {hf : IsSubmersion I I' ∞ f} {hsurj : Surjective f} {α : SmoothForm I M F k}
  {hα : RoughForm.IsBasic (V := F) I' f α.val}

/-- The underlying rough form of the smooth descent is the rough descent. -/
@[simp]
theorem coe_descendedForm :
    (descendedForm hf hsurj α hα).val = RoughForm.descendedForm (V := F) I I' f α.val := (rfl)

/-- A smooth basic form is the pullback of its descent. -/
@[simp]
theorem mpullback_descendedForm : mpullback f hf.contMDiff (descendedForm hf hsurj α hα) = α :=
  Subtype.ext <| (coe_mpullback _ _ _).trans <|
    hα.mpullback_descendedForm (hf.hasRightInverse_mfderiv (by simp))

/-- The descent of a smooth basic form {lean}`α` is the unique smooth form whose pullback is
{lean}`α`. -/
theorem eq_descendedForm_iff {β : SmoothForm I' M' F k} :
    β = descendedForm hf hsurj α hα ↔ mpullback f hf.contMDiff β = α :=
  ⟨fun h ↦ h ▸ mpullback_descendedForm, fun h ↦
    mpullback_injective_of_surjective hf.contMDiff hsurj (hf.surjective_mfderiv (by simp))
      (h.trans mpullback_descendedForm.symm)⟩

/-- Descending the pullback of a smooth form {lean}`β` along {lean}`f` gives back {lean}`β`. -/
@[simp]
theorem descendedForm_mpullback (β : SmoothForm I' M' F k) :
    descendedForm hf hsurj (mpullback f hf.contMDiff β)
      (by rw [coe_mpullback]; exact RoughForm.isBasic_mpullback _) = β :=
  (eq_descendedForm_iff.mpr rfl).symm

/-- The descent of a smooth basic form evaluates on images under the derivative of {lean}`f` as the
form. -/
theorem descendedForm_apply_mfderiv (x : M) (v : Fin k → TangentSpace I x) :
    (descendedForm hf hsurj α hα).val (f x) (fun i ↦ mfderiv I I' f x (v i)) = α.val x v :=
  hα.descendedForm_apply_mfderiv (hf.hasRightInverse_mfderiv (by simp)) x v

variable [IsManifold I 2 M] [IsManifold I' 2 M']

/-- The exterior derivative of a smooth form that is basic for a surjective smooth submersion is
basic. -/
theorem isBasic_mextDerivₗ (hf : IsSubmersion I I' ∞ f) (hsurj : Surjective f)
    {α : SmoothForm I M F k} (hα : RoughForm.IsBasic (V := F) I' f α.val) :
    RoughForm.IsBasic (V := F) I' f (mextDerivₗ I k α).val := by
  obtain ⟨β, rfl⟩ := (hf.exists_smoothForm_mpullback_eq_iff hsurj).mpr hα
  rw [mextDerivₗ_mpullback, coe_mpullback]
  exact RoughForm.isBasic_mpullback _

/-- The exterior derivative of the descent of a smooth basic form is the descent of its exterior
derivative. -/
theorem mextDerivₗ_descendedForm :
    mextDerivₗ I' k (descendedForm hf hsurj α hα) =
      descendedForm hf hsurj (mextDerivₗ I k α) (isBasic_mextDerivₗ hf hsurj hα) := by
  rw [eq_descendedForm_iff, ← mextDerivₗ_mpullback, mpullback_descendedForm]

/-- The descent of a smooth basic form is closed exactly when the form is closed. -/
@[simp]
theorem isClosed_descendedForm_iff : (descendedForm hf hsurj α hα).IsClosed ↔ α.IsClosed := by
  rw [← hf.isClosed_mpullback_iff hsurj]
  exact iff_of_eq (congrArg IsClosed mpullback_descendedForm)

end TauCeti.SmoothForm
