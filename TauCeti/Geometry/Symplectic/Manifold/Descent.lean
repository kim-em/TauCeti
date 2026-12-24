/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ConnectedFiber
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import scripts.DocRoles

set_option doc.verso true

/-!
# Symplectic forms descended along submersions

Let $`f : M \to M'` be a surjective smooth submersion from a boundaryless manifold, and let
$`\sigma` be a smooth two-form on $`M` that is basic for $`f` ({name}`TauCeti.RoughForm.IsBasic`).
Then $`\sigma` is the pullback of a unique smooth two-form $`\beta` on $`M'`, its descent
{name}`TauCeti.SmoothForm.descendedForm`. This file determines when $`\beta` is symplectic.

Since $`\sigma_x(u, w) = \beta_{f x}(df_x u, df_x w)` and $`df_x` is surjective, a vector $`u` lies
in the kernel of $`\sigma_x` exactly when $`df_x u` lies in the kernel of $`\beta_{f x}`. So
$`\beta` is nondegenerate exactly when the kernel of $`\sigma_x` is the kernel of $`df_x` at every
point ({forward}`TauCeti.SmoothTwoForm.isNondegenerate_descendedForm_iff`). As descent detects
closedness, $`\beta` is symplectic exactly when $`\sigma` is closed and has these kernels
({forward}`TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff`).

This is the final step of symplectic reduction: on a regular level $`Z = \mu^{-1}(c)` of a moment
map with free and proper stabilizer action, the restriction of the symplectic form is closed, basic
for the orbit projection $`Z \to Z / G_c`, and has kernel the tangent spaces of the orbits, which
are the kernels of the derivative of the projection; its descent is the reduced symplectic form.

## Main results

* {forward}`TauCeti.SmoothTwoForm.isBasic_of_mpullback_eq_of_ker_mfderiv_le`: an invariant two-form
  whose kernels contain the vertical vectors is basic.
* {forward}`TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq_of_isPreconnected`: along a
  surjective submersion with preconnected fibres, a closed two-form whose kernels are the vertical
  spaces descends to a unique symplectic form, with no group action along the fibres.
* {forward}`TauCeti.SmoothTwoForm.existsUnique_isSymplectic_mpullback_eq`: a closed basic two-form
  with these kernels descends to a unique symplectic form.
* {forward}`TauCeti.SmoothTwoForm.eval₂_descendedForm_mfderiv`: the descent evaluates on images
  under the derivative of $`f` as the form.
* {forward}`TauCeti.SmoothTwoForm.isNondegenerate_descendedForm_iff`: the descent of a basic
  two-form is nondegenerate exactly when the kernel of the form is the kernel of the derivative of
  $`f`.
* {forward}`TauCeti.SmoothTwoForm.isSymplectic_descendedForm_iff`: the descent is symplectic exactly
  when the form is moreover closed.

## References

* Ana Cannas da Silva, _Lectures on Symplectic Geometry_, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 23 (the Marsden–Weinstein–Meyer theorem: the reduced form as the
  descent of the restricted form).
* Jerrold Marsden and Alan Weinstein, _Reduction of symplectic manifolds with symmetry_, Reports
  on Mathematical Physics 5 (1974), 121–130.
-/

public section

noncomputable section

open Function Manifold
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm

section Basic

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ M] {f : M → M'}

/-- A two-form whose null space at {lean}`x` contains the kernel of the derivative of {lean}`f` at
{lean}`x` vanishes at {lean}`x` as soon as one of its two arguments is vertical. -/
theorem apply_eq_zero_of_ker_mfderiv_le {σ : SmoothTwoForm I M} {x : M}
    (hker : (mfderiv I I' f x).ker ≤ LinearMap.ker (σ.bilinFormAt x))
    (v : Fin 2 → TangentSpace I x) {j : Fin 2} (hj : mfderiv I I' f x (v j) = 0) :
    σ.val x v = 0 :=
  apply_eq_zero_of_le_ker_bilinFormAt hker v hj

/-- *Invariant two-forms with vertical null directions are basic.* Let {lean}`f` be differentiable
and let {lean}`τ` be a family of differentiable self-maps of {lean}`M` over {lean}`f`
($`f \circ \tau i = f`) that is transitive on the fibres of {lean}`f`. A two-form {lean}`σ`
invariant under every $`\tau i` whose kernel at each point contains the kernel of the derivative of
{lean}`f` is basic for {lean}`f`. -/
theorem isBasic_of_mpullback_eq_of_ker_mfderiv_le {ι : Type*} {τ : ι → M → M}
    (hf : MDifferentiable I I' f) (hτ : ∀ i, MDifferentiable I I (τ i)) (hfτ : ∀ i, f ∘ τ i = f)
    (hτf : ∀ x y, f x = f y → x = y ∨ ∃ i, τ i x = y) {σ : SmoothTwoForm I M}
    (hker : ∀ x, (mfderiv I I' f x).ker ≤ LinearMap.ker (σ.bilinFormAt x))
    (hσ : ∀ i, TauCeti.mpullback I I (τ i) σ.val = σ.val) :
    RoughForm.IsBasic (V := ℝ) I' f σ.val :=
  RoughForm.isBasic_of_mpullback_eq hf hτ hfτ hτf
    (fun x v _ hj ↦ apply_eq_zero_of_ker_mfderiv_le (hker x) v hj) hσ

end Basic

section Descent

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  [IsManifold I ∞ M] [IsManifold I' ∞ M'] [I.Boundaryless]
  {f : M → M'} {hf : IsSubmersion I I' ∞ f} {hsurj : Surjective f} {σ : SmoothTwoForm I M}
  {hσ : RoughForm.IsBasic (V := ℝ) I' f σ.val}

/-- The descent $`\beta` of a basic two-form {lean}`σ` evaluates on images under the derivative of
{lean}`f` as {lean}`σ`: $`\sigma_x(u, w) = \beta_{f x}(df_x u, df_x w)`. -/
theorem eval₂_descendedForm_mfderiv (x : M) (u w : TangentSpace I x) :
    SmoothBundleForm.eval₂ (SmoothForm.descendedForm hf hsurj σ hσ) (f x)
        (mfderiv I I' f x u) (mfderiv I I' f x w) =
      SmoothBundleForm.eval₂ σ x u w := by
  rw [← SmoothForm.eval₂_mpullback f hf.contMDiff, SmoothForm.mpullback_descendedForm]

/-- *The descended form is nondegenerate exactly when the kernels match.* The descent of a two-form
{lean}`σ` basic for a surjective smooth submersion {lean}`f` is nondegenerate exactly when, at every
point $`x`, the kernel of $`\sigma_x` is the kernel of the derivative of {lean}`f` at $`x`. -/
theorem isNondegenerate_descendedForm_iff :
    IsNondegenerate (SmoothForm.descendedForm hf hsurj σ hσ) ↔
      ∀ x, LinearMap.ker (σ.bilinFormAt x) = (mfderiv I I' f x).ker := by
  simpa only [SmoothForm.mpullback_descendedForm] using
    (isNondegenerate_iff_forall_ker_bilinFormAt_mpullback
      (η := SmoothForm.descendedForm hf hsurj σ hσ) hf.contMDiff hsurj
      (hf.surjective_mfderiv (by simp)))

/-- *Symplectic descent.* The descent of a two-form {lean}`σ` basic for a surjective smooth
submersion {lean}`f` is symplectic exactly when {lean}`σ` is closed and, at every point $`x`, the
kernel of $`\sigma_x` is the kernel of the derivative of {lean}`f` at $`x`. -/
theorem isSymplectic_descendedForm_iff :
    IsSymplectic (SmoothForm.descendedForm hf hsurj σ hσ) ↔
      SmoothForm.IsClosed σ ∧
        ∀ x, LinearMap.ker (σ.bilinFormAt x) = (mfderiv I I' f x).ker :=
  isSymplectic_iff_of_mpullback_eq hf.contMDiff hsurj (hf.surjective_mfderiv (by simp))
    SmoothForm.mpullback_descendedForm

end Descent

section Existence

variable {E H Z E' H' Q : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {p : Z → Q} {σ : SmoothTwoForm I Z} {η : SmoothTwoForm J Q}

variable [I.Boundaryless]

/-- *Existence and uniqueness of the descended symplectic form.* For a surjective smooth submersion
{lean}`p` out of a manifold whose model has no boundary, and a closed basic two-form {lean}`σ` whose
null space at every point is the kernel of the derivative of {lean}`p`, there is exactly one
symplectic two-form $`\eta` with $`p^* \eta = \sigma`. -/
theorem existsUnique_isSymplectic_mpullback_eq (hp : IsSubmersion I J ∞ p)
    (hsurj : Surjective p) (hσ : σ.IsClosed)
    (hbasic : RoughForm.IsBasic (V := ℝ) (k := 2) J p σ.val)
    (hker : ∀ z, LinearMap.ker (σ.bilinFormAt z) = (mfderiv I J p z).ker) :
    ∃! η : SmoothTwoForm J Q, η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = σ :=
  ⟨SmoothForm.descendedForm hp hsurj σ hbasic,
    ⟨(isSymplectic_descendedForm_iff (hf := hp) (hsurj := hsurj) (hσ := hbasic)).mpr ⟨hσ, hker⟩,
      SmoothForm.mpullback_descendedForm⟩,
    fun _ h ↦ SmoothForm.eq_descendedForm_iff.mpr h.2⟩

/-- *Symplectic descent along a submersion with connected fibres.* For a surjective smooth
submersion {lean}`p` out of a manifold whose model has no boundary, with preconnected fibres, and a
closed two-form {lean}`σ` whose null space at every point is the kernel of the derivative of
{lean}`p`, there is exactly one symplectic two-form $`\eta` with $`p^* \eta = \sigma`. No symmetry
along the fibres is assumed: closedness makes {lean}`σ` basic
({name}`TauCeti.SmoothForm.IsClosed.isBasic`). This is the reduction of a presymplectic form by its
characteristic foliation when the leaves are the fibres of {lean}`p`. -/
theorem existsUnique_isSymplectic_mpullback_eq_of_isPreconnected (hp : IsSubmersion I J ∞ p)
    (hsurj : Surjective p) (hconn : ∀ q, IsPreconnected (p ⁻¹' {q})) (hσ : σ.IsClosed)
    (hker : ∀ z, LinearMap.ker (σ.bilinFormAt z) = (mfderiv I J p z).ker) :
    ∃! η : SmoothTwoForm J Q, η.IsSymplectic ∧ SmoothForm.mpullback p hp.contMDiff η = σ :=
  existsUnique_isSymplectic_mpullback_eq hp hsurj hσ
    (SmoothForm.IsClosed.isBasic (k := 1) hσ hp hconn fun z v _ hj ↦
      apply_eq_zero_of_ker_mfderiv_le (hker z).ge v hj) hker

end Existence

end TauCeti.SmoothTwoForm
