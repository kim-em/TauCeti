/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.LinearAlgebra.Multilinear.Quotient
import scripts.DocRoles

set_option doc.verso true

/-!
# Descent of basic rough forms

Let $`f : M \to M'` be a map whose derivatives are all surjective. A form $`\alpha` on $`M` is the
pullback $`f^* \beta` of a form $`\beta` on $`M'` only if its value at $`x` depends on tangent
vectors at $`x` only through their images under $`df_x`, and, at two points of one fibre of $`f`,
gives the same value on tangent vectors with the same images. Such a form is *basic* for $`f`
({forward}`TauCeti.RoughForm.IsBasic`): $`\alpha_x(v) = \alpha_y(w)` whenever $`f(x) = f(y)` and
$`df_x v_i = df_y w_i` for every $`i`. Being basic is a pointwise condition, and it is all that
descent requires.

* Pullbacks are basic ({forward}`TauCeti.RoughForm.isBasic_mpullback`). Conversely, when every
  derivative of $`f` has a continuous right inverse, a basic form $`\alpha` is the pullback of
  {forward_lean (ns := TauCeti.RoughForm)}`descendedForm I I' f α`
  ({forward}`TauCeti.RoughForm.IsBasic.mpullback_descendedForm`), the form that at $`f(x)` reads
  $`\alpha_x` through a right inverse of $`df_x`; on images under $`df_x` it takes the values of
  $`\alpha_x` ({forward}`TauCeti.RoughForm.IsBasic.descendedForm_apply_mfderiv`). So the basic forms
  are exactly the pullbacks ({forward}`TauCeti.RoughForm.exists_mpullback_eq_iff_isBasic`).
* When moreover $`f` is surjective, pullback along $`f` is injective
  ({name}`TauCeti.mpullback_injective_of_surjective`), so the descended form is unique.
* A form that vanishes when one of its arguments lies in the kernel of the derivative of $`f`, and
  that is invariant under a family of self-maps of $`M` over $`f` transitive on its fibres, is basic
  ({forward}`TauCeti.RoughForm.isBasic_of_mpullback_eq`). This is how the restriction of a
  symplectic form to a level of a moment map is shown to be basic for the quotient by the
  stabilizer.

No regularity of $`f` is assumed here. The descent applies along submersions with boundaryless
source, local diffeomorphisms and orbit projections of properly discontinuous actions, whose
derivatives all have continuous right inverses.

## Main definitions

* {forward_lean (ns := TauCeti.RoughForm)}`IsBasic I' f α`: the form $`\alpha` is basic for $`f`.
* {forward_lean (ns := TauCeti.RoughForm)}`descendedForm I I' f α`: the descent of $`\alpha` along
  $`f`, through chosen preimages and right inverses of the derivative.

## Main results

* {forward}`TauCeti.RoughForm.exists_mpullback_eq_iff_isBasic`: when the derivatives of $`f` have
  continuous right inverses, a form is a pullback along $`f` exactly when it is basic.
* {forward}`TauCeti.RoughForm.isBasic_of_mpullback_eq`: invariant forms vanishing on vertical
  vectors are basic.

## References

* John M. Lee, _Introduction to Smooth Manifolds_, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 14 (pullbacks of differential forms).
-/

public section

noncomputable section

open Bundle Set Function Manifold
open scoped Manifold

variable {E H M E' H' M' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
  {k : ℕ} {f : M → M'}

namespace TauCeti

namespace RoughForm

section Basic

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

variable (I') (f) in
/-- A form {lean}`α` on {lean}`M` is *basic* for a map $`f : M \to M'` when its values only depend
on the images of tangent vectors under the derivative of {lean}`f`, also across a fibre of
{lean}`f`: $`\alpha_x(v) = \alpha_y(w)` whenever $`f(x) = f(y)` and $`df_x v_i = df_y w_i` for every
$`i`. The tangent spaces at $`f(x)` and $`f(y)` are both the model space, identified by
{name}`tangentSpaceCast`. Pullbacks along {lean}`f` are basic, and when the derivatives of {lean}`f`
have continuous right inverses the basic forms are exactly the pullbacks
({forward}`TauCeti.RoughForm.exists_mpullback_eq_iff_isBasic`). -/
def IsBasic (α : RoughForm I M V k) : Prop :=
  ∀ ⦃x y : M⦄, f x = f y → ∀ (v : Fin k → TangentSpace I x) (w : Fin k → TangentSpace I y),
    (∀ i, mfderiv I I' f x (v i) = tangentSpaceCast I' (f y) (f x) (mfderiv I I' f y (w i))) →
      α x v = α y w

/-- The defining property of a basic form: $`\alpha_x(v) = \alpha_y(w)` whenever $`f(x) = f(y)` and
$`df_x v_i = df_y w_i` for every $`i`. -/
theorem isBasic_iff {α : RoughForm I M V k} :
    IsBasic I' f α ↔ ∀ ⦃x y : M⦄, f x = f y →
      ∀ (v : Fin k → TangentSpace I x) (w : Fin k → TangentSpace I y),
        (∀ i, mfderiv I I' f x (v i) = tangentSpaceCast I' (f y) (f x) (mfderiv I I' f y (w i))) →
          α x v = α y w :=
  Iff.rfl

/-- The pullback of any form along {lean}`f` is basic for {lean}`f`. -/
@[simp]
theorem isBasic_mpullback [ContinuousAdd V] [ContinuousConstSMul ℝ V] (ω : RoughForm I' M' V k) :
    IsBasic I' f (mpullback I I' f ω) := by
  refine isBasic_iff.mpr fun x y hxy v w hvw ↦ ?_
  simp only [mpullback_apply, hvw]
  exact apply_tangentSpaceCast hxy.symm _

/-- Every form is basic for an injective map whose derivatives are all injective, such as an
open embedding that is a local diffeomorphism: two points of a fibre coincide, and tangent vectors
with the same images under the derivative coincide. -/
theorem isBasic_of_injective (hf : Function.Injective f)
    (hdf : ∀ x, Function.Injective (mfderiv I I' f x)) (α : RoughForm I M V k) :
    IsBasic I' f α := by
  refine isBasic_iff.mpr fun x y hxy v w hvw ↦ ?_
  obtain rfl := hf hxy
  exact congrArg (α x) (funext fun i ↦ hdf x ((hvw i).trans (tangentSpaceCast_self _)))

/-- *Invariant forms killing vertical vectors are basic.* Let {lean}`f` be differentiable and let
{lean}`σ` be a family of differentiable self-maps of {lean}`M` over {lean}`f`
($`f \circ \sigma i = f`) that is transitive on the fibres of {lean}`f`. A form {lean}`α` that
vanishes as soon as one of its arguments is vertical, that is, lies in the kernel of the derivative
of {lean}`f`, and that is invariant under every $`\sigma i`, is basic for {lean}`f`. At a single
point the first condition makes $`\alpha_x` depend only on the images of its arguments under
$`df_x`; invariance compares two points of a fibre. When {lean}`f` is a local diffeomorphism the
first condition is vacuous, as in
{name (scope := "TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph")}`IsLocalDiffeomorph.isBasic_of_mpullback_eq`.
-/
theorem isBasic_of_mpullback_eq [ContinuousAdd V] [ContinuousConstSMul ℝ V] {ι : Type*}
    {σ : ι → M → M} (hf : MDifferentiable I I' f)
    (hσ : ∀ i, MDifferentiable I I (σ i)) (hfσ : ∀ i, f ∘ σ i = f)
    (hσf : ∀ x y, f x = f y → x = y ∨ ∃ i, σ i x = y) {α : RoughForm I M V k}
    (hvert : ∀ x (v : Fin k → TangentSpace I x) j, mfderiv I I' f x (v j) = 0 → α x v = 0)
    (hα : ∀ i, mpullback I I (σ i) α = α) : IsBasic I' f α := by
  -- At one point, `α` only sees the images of its arguments under `df`.
  have key (x : M) (v w : Fin k → TangentSpace I x)
      (hvw : ∀ j, mfderiv I I' f x (v j) = mfderiv I I' f x (w j)) : α x v = α x w :=
    (α x).toMultilinearMap.apply_eq_of_mkQ_eq (fun _ ↦ (mfderiv I I' f x).ker)
      (fun u j t ht ↦ hvert x _ j (by simpa using ht))
      fun j ↦ (Submodule.Quotient.eq _).2 (by simp [hvw j])
  refine isBasic_iff.mpr fun x y hxy v w hvw ↦ ?_
  rcases hσf y x hxy.symm with rfl | ⟨i, rfl⟩
  · exact key y v w hvw
  rw [← congrFun (hα i) y, mpullback_apply]
  refine key _ v _ fun j ↦ ?_
  -- By the chain rule, `df_y` factors through the derivative of `σ i`.
  have hcomp := mfderiv_comp y (hf (σ i y)) (hσ i y)
  rw [hfσ i] at hcomp
  exact (hvw j).trans (congrArg (· (w j)) hcomp)

open scoped Classical in
variable (I I') in
/-- The descent of a form {lean}`α` on {lean}`M` along $`f : M \to M'`. At a point $`y` of the image
of {lean}`f` it is {lean}`α` at a chosen preimage {lean}`x` at which the derivative of {lean}`f` has
a continuous right inverse $`r`, read through $`r`: $`v \mapsto \alpha_x(r v)`. Elsewhere it is
zero. When {lean}`α` is basic for {lean}`f` and every derivative of {lean}`f` has a continuous right
inverse, these choices do not matter, and the descent pulls back to {lean}`α`
({forward}`TauCeti.RoughForm.IsBasic.mpullback_descendedForm`). -/
def descendedForm (f : M → M') (α : RoughForm I M V k) : RoughForm I' M' V k := fun y ↦
  if h : ∃ x, f x = y ∧ (mfderiv I I' f x).HasRightInverse then
    (α h.choose).compContinuousLinearMap (h.choose_spec.2.rightInverse ∘L
      (tangentSpaceCast I' y (f h.choose) : TangentSpace I' y →L[ℝ] TangentSpace I' (f h.choose)))
  else 0

/-- The descent of a basic form {lean}`α` evaluates on images under the derivative of {lean}`f` as
{lean}`α`:
$`(\operatorname{descendedForm}(\alpha))_{f(x)}(df_x v_1, \ldots, df_x v_k) = \alpha_x(v_1, \ldots, v_k)`.
-/
theorem IsBasic.descendedForm_apply_mfderiv {α : RoughForm I M V k} (hα : IsBasic I' f α)
    (hf : ∀ x, (mfderiv I I' f x).HasRightInverse) (x : M) (v : Fin k → TangentSpace I x) :
    descendedForm I I' f α (f x) (fun i ↦ mfderiv I I' f x (v i)) = α x v := by
  rw [descendedForm]
  split_ifs with h
  swap
  · exact absurd ⟨x, rfl, hf x⟩ h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  -- The chosen preimage `x'` and `x` lie in one fibre, and the right inverse at `x'` sends
  -- `df_x vᵢ` to a vector with the same image under `df_x'`.
  exact isBasic_iff.mp hα h.choose_spec.1 _ v fun i ↦ h.choose_spec.2.rightInverse_rightInverse _

/-- *Descent of basic forms.* If every derivative of {lean}`f` has a continuous right inverse, a
form that is basic for {lean}`f` is the pullback of its descent along {lean}`f`. -/
theorem IsBasic.mpullback_descendedForm [ContinuousAdd V] [ContinuousConstSMul ℝ V]
    {α : RoughForm I M V k} (hα : IsBasic I' f α) (hf : ∀ x, (mfderiv I I' f x).HasRightInverse) :
    mpullback I I' f (descendedForm I I' f α) = α := by
  funext x
  refine ContinuousAlternatingMap.ext fun v ↦ ?_
  rw [mpullback_apply]
  exact hα.descendedForm_apply_mfderiv hf x v

/-- *Basic forms are the pullbacks.* If every derivative of {lean}`f` has a continuous right
inverse, for instance for a submersion with boundaryless source, a form on {lean}`M` is the pullback
of a form on {lean}`M'` exactly when it is basic for {lean}`f`. -/
theorem exists_mpullback_eq_iff_isBasic [ContinuousAdd V] [ContinuousConstSMul ℝ V]
    (hf : ∀ x, (mfderiv I I' f x).HasRightInverse)
    {α : RoughForm I M V k} : (∃ ω : RoughForm I' M' V k, mpullback I I' f ω = α) ↔
      IsBasic I' f α :=
  ⟨fun ⟨ω, hω⟩ ↦ hω ▸ isBasic_mpullback ω, fun hα ↦ ⟨_, hα.mpullback_descendedForm hf⟩⟩

end Basic

end RoughForm

end TauCeti

