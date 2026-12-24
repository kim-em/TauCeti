/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Liouville
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Fibrewise negation and magnetic translation of a linear cotangent space

On the normed linear cotangent space $`V \times V'` (with $`V'` the continuous dual), with Liouville
form $`\lambda_{(q,p)}(\delta q, \delta p) = p(\delta q)` and canonical symplectic form
$`\omega = -d\lambda` ({name}`TauCeti.strongDualCotangentSymplecticForm`), this file records how two
fibrewise maps act on these forms. They are the linear models of the maps that compare sign
conventions for cotangent bundles and that remove an exact magnetic term.

* The *fibrewise negation* $`\nu(q, p) = (q, -p)` ({forward}`TauCeti.cotangentFiberNeg`) covers the
  identity of $`V`, satisfies $`\nu^*\lambda = -\lambda` and reverses $`\omega`. It therefore
  identifies the cotangent space with the symplectic form $`d\lambda = -\omega` of the opposite sign
  convention with the cotangent space with $`\omega`, and it carries the Liouville primitive
  $`\lambda` of $`d\lambda` to the primitive $`-\lambda` of $`\omega`. Its Liouville vector field is
  the radial field $`Z(q, p) = (0, p)`, that is $`p \partial_p`
  ({forward}`TauCeti.cotangentLiouvilleField`): $`\iota_Z \omega = -\lambda`.
* The *magnetic translation* $`\Psi_{\sigma}(q, p) = (q, p - \sigma_q)` by a one-form $`\sigma` on
  $`V` ({forward}`TauCeti.cotangentFiberTranslate`) also covers the identity of $`V`, and it is a
  bijection with inverse $`\Psi_{-\sigma}`. At every point where $`\sigma` is differentiable, it
  satisfies the pointwise identities $`\Psi_{\sigma}^*\lambda = \lambda - \pi^*\sigma` and
  $`\Psi_{\sigma}^*\omega = \omega + \pi^*d\sigma`, where $`\pi` is the projection to $`V`. These
  need $`\sigma` to be differentiable only at the base point, and the second is proved by direct
  computation, without the second derivative of $`\sigma`. So for a smooth $`\sigma` (for which
  $`\Psi_{\sigma}` and $`\Psi_{-\sigma}` are smooth), $`\Psi_{\sigma}` is a symplectomorphism from
  the magnetic form $`\omega + \pi^*d\sigma` to $`\omega`, and for a smooth closed $`\sigma` it
  preserves $`\omega`. This file records the pointwise identities; it does not bundle
  $`\Psi_{\sigma}` as a symplectomorphism.

Conjugating a magnetic translation by $`\nu` changes the sign of the one-form
({forward}`TauCeti.cotangentFiberNeg_cotangentFiberTranslate_cotangentFiberNeg`).

## Main declarations

* {forward}`TauCeti.cotangentFiberNeg`, with
  {forward}`TauCeti.cotangentLiouvilleForm_cotangentFiberNeg` and
  {forward}`TauCeti.strongDualCotangentSymplecticForm_cotangentFiberNeg`.
* {forward}`TauCeti.cotangentLiouvilleField`, with
  {forward}`TauCeti.strongDualCotangentSymplecticForm_cotangentLiouvilleField` and
  {forward}`TauCeti.curryLeft_extDeriv_neg_cotangentLiouvilleForm`.
* {forward}`TauCeti.cotangentFiberTranslate`, with its derivative
  {forward}`TauCeti.fderiv_cotangentFiberTranslate`,
  {forward}`TauCeti.cotangentLiouvilleForm_cotangentFiberTranslate`
  ($`\Psi_{\sigma}^*\lambda = \lambda - \pi^*\sigma`) and
  {forward}`TauCeti.strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate`
  ($`\Psi_{\sigma}^*\omega = \omega + \pi^*d\sigma`).

## References

* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Section 3.2 (cotangent bundles and the Liouville form).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953: the sign conventions for cotangent
  bundles and the magnetic cotangent bundles of Corollary D.
-/

public section

open ContinuousAlternatingMap

noncomputable section

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Fibrewise negation -/

/-- The *fibrewise negation* $`(q, p) \mapsto (q, -p)` of the linear cotangent space. -/
def cotangentFiberNeg : (V × StrongDual ℝ V) ≃L[ℝ] (V × StrongDual ℝ V) :=
  (ContinuousLinearEquiv.refl ℝ V).prodCongr (ContinuousLinearEquiv.neg ℝ)

/-- The fibrewise negation keeps the base point and negates the covector. -/
@[simp]
lemma cotangentFiberNeg_apply (x : V × StrongDual ℝ V) :
    cotangentFiberNeg x = (x.1, -x.2) :=
  (rfl)

/-- The fibrewise negation is an involution. -/
@[simp]
lemma cotangentFiberNeg_symm : (cotangentFiberNeg (V := V)).symm = cotangentFiberNeg := by
  ext x <;> simp [cotangentFiberNeg]

/-- The fibrewise negation pulls the Liouville form back to its negative:
$`\nu^*\lambda = -\lambda`. The derivative of $`\nu` at every point is $`\nu` itself
({name}`ContinuousLinearEquiv.fderiv`). -/
lemma cotangentLiouvilleForm_cotangentFiberNeg (x : V × StrongDual ℝ V) :
    (cotangentLiouvilleForm (cotangentFiberNeg x)).compContinuousLinearMap
        ((cotangentFiberNeg (V := V)) : (V × StrongDual ℝ V) →L[ℝ] (V × StrongDual ℝ V)) =
      -cotangentLiouvilleForm x := by
  ext v
  simp

/-- The fibrewise negation reverses the canonical symplectic form: $`\nu^*\omega = -\omega`. -/
lemma strongDualCotangentSymplecticForm_cotangentFiberNeg (v w : V × StrongDual ℝ V) :
    strongDualCotangentSymplecticForm (cotangentFiberNeg v) (cotangentFiberNeg w) =
      -strongDualCotangentSymplecticForm v w := by
  simp only [strongDualCotangentSymplecticForm_apply, cotangentFiberNeg_apply, _root_.neg_apply]
  ring

/-! ### The radial Liouville field -/

/-- The radial vector field $`p \partial_p` of the linear cotangent space, $`(q, p) \mapsto (0, p)`,
as a continuous linear map. It is the Liouville vector field of the primitive $`-\lambda` of
$`\omega` ({forward}`strongDualCotangentSymplecticForm_cotangentLiouvilleField`). -/
def cotangentLiouvilleField : (V × StrongDual ℝ V) →L[ℝ] (V × StrongDual ℝ V) :=
  (ContinuousLinearMap.inr ℝ V (StrongDual ℝ V)).comp
    (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V))

/-- The radial field at $`(q, p)` is the vertical vector $`(0, p)`. -/
@[simp]
lemma cotangentLiouvilleField_apply (x : V × StrongDual ℝ V) :
    cotangentLiouvilleField x = (0, x.2) :=
  (rfl)

/-- The radial field is the Liouville field of $`-\lambda` for $`\omega`:
$`\iota_Z \omega = -\lambda`. -/
lemma strongDualCotangentSymplecticForm_cotangentLiouvilleField (x v : V × StrongDual ℝ V) :
    strongDualCotangentSymplecticForm (cotangentLiouvilleField x) v =
      -cotangentLiouvilleForm x (fun _ ↦ v) := by
  simp

/-- The fibrewise negation preserves the radial field. -/
lemma cotangentLiouvilleField_cotangentFiberNeg (x : V × StrongDual ℝ V) :
    cotangentLiouvilleField (cotangentFiberNeg x) =
      cotangentFiberNeg (cotangentLiouvilleField x) := by
  simp

/-- The radial field $`p \partial_p` satisfies $`\iota_{p \partial_p} d(-\lambda) = -\lambda` for
the tautological form $`\lambda = p\, dq`. -/
lemma curryLeft_extDeriv_neg_cotangentLiouvilleForm (x : V × StrongDual ℝ V) :
    (extDeriv (-cotangentLiouvilleForm) x).curryLeft (cotangentLiouvilleField x) =
      -cotangentLiouvilleForm x := by
  ext v
  simp [extDeriv_neg]

/-! ### Magnetic translation -/

/-- The *magnetic translation* $`(q, p) \mapsto (q, p - \sigma_q)` of the linear cotangent space by
a one-form {lean}`σ` on {lean}`V`. The covector $`\sigma_q` is the one-form $`\sigma q` read as a
continuous linear map. -/
def cotangentFiberTranslate (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (x : V × StrongDual ℝ V) :
    V × StrongDual ℝ V :=
  (x.1, x.2 - (ofSubsingletonLIE (0 : Fin 1)).symm (σ x.1))

/-- A magnetic translation covers the identity of {lean}`V`. -/
@[simp]
lemma cotangentFiberTranslate_fst (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (x : V × StrongDual ℝ V) :
    (cotangentFiberTranslate σ x).1 = x.1 :=
  (rfl)

/-- A magnetic translation subtracts $`\sigma_q` from the covector at $`q`. -/
@[simp]
lemma cotangentFiberTranslate_snd_apply (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (x : V × StrongDual ℝ V)
    (v : V) :
    (cotangentFiberTranslate σ x).2 v = x.2 v - σ x.1 (fun _ ↦ v) :=
  (rfl)

/-- The magnetic translation by the zero one-form is the identity. -/
@[simp]
lemma cotangentFiberTranslate_zero :
    cotangentFiberTranslate (0 : V → V [⋀^Fin 1]→L[ℝ] ℝ) = id := by
  funext x
  ext v <;> simp

/-- Magnetic translations compose by adding the one-forms. -/
lemma cotangentFiberTranslate_add (σ τ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (x : V × StrongDual ℝ V) :
    cotangentFiberTranslate (σ + τ) x =
      cotangentFiberTranslate σ (cotangentFiberTranslate τ x) := by
  ext v
  · simp
  · simp only [cotangentFiberTranslate_snd_apply, cotangentFiberTranslate_fst, Pi.add_apply,
      add_apply]
    ring

/-- Translating by $`-\sigma` undoes the translation by {lean}`σ`. -/
lemma leftInverse_cotangentFiberTranslate_neg (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) :
    Function.LeftInverse (cotangentFiberTranslate (-σ)) (cotangentFiberTranslate σ) := fun x ↦ by
  rw [← cotangentFiberTranslate_add, neg_add_cancel, cotangentFiberTranslate_zero, id_eq]

/-- Translating by {lean}`σ` undoes the translation by $`-\sigma`. -/
lemma rightInverse_cotangentFiberTranslate_neg (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) :
    Function.RightInverse (cotangentFiberTranslate (-σ)) (cotangentFiberTranslate σ) :=
  fun x ↦ by simpa only [neg_neg] using leftInverse_cotangentFiberTranslate_neg (-σ) x

/-- Conjugation by the fibrewise negation changes the sign of the one-form:
$`\nu \circ \Psi_{\sigma} \circ \nu` is the fibre translation $`(q, p) \mapsto (q, p + \sigma_q)`.
-/
lemma cotangentFiberNeg_cotangentFiberTranslate_cotangentFiberNeg
    (σ : V → V [⋀^Fin 1]→L[ℝ] ℝ) (x : V × StrongDual ℝ V) :
    cotangentFiberNeg (cotangentFiberTranslate σ (cotangentFiberNeg x)) =
      cotangentFiberTranslate (-σ) x := by
  ext v
  · simp
  · simp only [cotangentFiberNeg_apply, _root_.neg_apply, cotangentFiberTranslate_snd_apply,
      Pi.neg_apply, neg_apply]
    ring

/-- The magnetic translation by a $`C^n` one-form is $`C^n`. -/
lemma contDiff_cotangentFiberTranslate {n : WithTop ℕ∞} {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    (hσ : ContDiff ℝ n σ) : ContDiff ℝ n (cotangentFiberTranslate σ) :=
  contDiff_fst.prodMk <| contDiff_snd.sub <|
    (ofSubsingletonLIE (0 : Fin 1)).symm.contDiff.comp (hσ.comp contDiff_fst)

/-- The derivative of a magnetic translation:
$`D\Psi_{\sigma}(\delta q, \delta p) = (\delta q, \delta p - (D\sigma(\delta q))_q)`. -/
lemma hasFDerivAt_cotangentFiberTranslate {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {x : V × StrongDual ℝ V} (hσ : DifferentiableAt ℝ σ x.1) :
    HasFDerivAt (cotangentFiberTranslate σ)
      ((ContinuousLinearMap.fst ℝ V (StrongDual ℝ V)).prod
        (ContinuousLinearMap.snd ℝ V (StrongDual ℝ V) -
          ((ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm :
            (V [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] StrongDual ℝ V).comp
            ((fderiv ℝ σ x.1).comp (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V))))) x :=
  hasFDerivAt_fst.prodMk <| hasFDerivAt_snd.sub <|
    (ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm.hasFDerivAt.comp x
      (hσ.hasFDerivAt.comp x hasFDerivAt_fst)

/-- The derivative of a magnetic translation on a tangent vector. -/
lemma fderiv_cotangentFiberTranslate {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V × StrongDual ℝ V}
    (hσ : DifferentiableAt ℝ σ x.1) (v : V × StrongDual ℝ V) :
    fderiv ℝ (cotangentFiberTranslate σ) x v =
      (v.1, v.2 - (ofSubsingletonLIE (0 : Fin 1)).symm (fderiv ℝ σ x.1 v.1)) := by
  simp [(hasFDerivAt_cotangentFiberTranslate hσ).fderiv]

/-- *The magnetic translation pulls the Liouville form back to $`\lambda - \pi^*\sigma`.* -/
lemma cotangentLiouvilleForm_cotangentFiberTranslate {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ}
    {x : V × StrongDual ℝ V} (hσ : DifferentiableAt ℝ σ x.1) :
    (cotangentLiouvilleForm (cotangentFiberTranslate σ x)).compContinuousLinearMap
        (fderiv ℝ (cotangentFiberTranslate σ) x) =
      cotangentLiouvilleForm x -
        (σ x.1).compContinuousLinearMap (ContinuousLinearMap.fst ℝ V (StrongDual ℝ V)) := by
  ext v
  have hv : Prod.fst ∘ v = fun _ ↦ (v 0).1 := by
    funext i
    simp [Subsingleton.elim i 0]
  simp [fderiv_cotangentFiberTranslate hσ, hv]

/-- *The magnetic translation pulls $`\omega` back to the magnetic form $`\omega + \pi^*d\sigma`.*
On tangent vectors {lean}`v` and {lean}`w` at {lean}`x`,
$`\omega(D\Psi_{\sigma}(v), D\Psi_{\sigma}(w)) = \omega(v, w) + d\sigma_q(\delta q_v, \delta q_w)`,
where $`q = \pi x`. Only the differentiability of {lean}`σ` at $`q` is used. -/
lemma strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate
    {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V × StrongDual ℝ V} (hσ : DifferentiableAt ℝ σ x.1)
    (v w : V × StrongDual ℝ V) :
    strongDualCotangentSymplecticForm (fderiv ℝ (cotangentFiberTranslate σ) x v)
        (fderiv ℝ (cotangentFiberTranslate σ) x w) =
      strongDualCotangentSymplecticForm v w + extDeriv σ x.1 ![v.1, w.1] := by
  rw [extDeriv_apply_pair]
  simp only [fderiv_cotangentFiberTranslate hσ, ofSubsingletonLIE_symm_apply,
    strongDualCotangentSymplecticForm_apply, _root_.sub_apply, ofSubsingleton_symm_apply_apply]
  ring

/-- For a one-form {lean}`σ` that is closed at $`q = \pi x`, the derivative of the magnetic
translation at {lean}`x` preserves the canonical symplectic form. -/
lemma strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate_of_extDeriv_eq_zero
    {σ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V × StrongDual ℝ V} (hσ : DifferentiableAt ℝ σ x.1)
    (hdσ : extDeriv σ x.1 = 0) (v w : V × StrongDual ℝ V) :
    strongDualCotangentSymplecticForm (fderiv ℝ (cotangentFiberTranslate σ) x v)
        (fderiv ℝ (cotangentFiberTranslate σ) x w) =
      strongDualCotangentSymplecticForm v w := by
  simp [strongDualCotangentSymplecticForm_fderiv_cotangentFiberTranslate hσ, hdσ]

end TauCeti

end
