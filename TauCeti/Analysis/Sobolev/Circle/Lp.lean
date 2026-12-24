/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The circle Sobolev space $`H^0` is $`L^2` of the circle

The Fourier-coefficient Sobolev space $`H^s` of {module}`TauCeti.Analysis.Sobolev.Circle.Basic` has
the weights $`(1 + |n|)^s`, which are all $`1` when $`s = 0`. So $`H^0` is the space
$`\mathcal{l}^2(\mathbb{Z})` of square-summable coefficient sequences, and Mathlib's Fourier basis
{name}`AddCircle.fourierBasis` of $`L^2(\operatorname{AddCircle}(T))` identifies it with the
square-integrable functions on the circle, normalized Haar measure, by Parseval's identity. Under
this identification an element of $`H^0` is the $`L^2` function whose Fourier coefficients are its
coefficients, and for $`s > 1/2` the $`L^2` function of an element of $`H^s` is its
continuous representative
{name (full := TauCeti.CircleSobolev.toContinuousMap)}`CircleSobolev.toContinuousMap`.

Operations on functions on the circle which are not diagonal in the Fourier basis, such as
precomposition with a diffeomorphism of the circle, are defined on $`H^0` through this
identification.

## Main definitions

* {forward}`TauCeti.CircleSobolev.toLpₗᵢ` applied to $`T`: the linear isometric equivalence
  between $`H^0` and $`L^2(\operatorname{AddCircle}(T))` over $`\mathbb{C}`.

## Main statements

* {forward}`TauCeti.CircleSobolev.fourierCoeff_toLpₗᵢ` and
  {forward}`TauCeti.CircleSobolev.coeff_toLpₗᵢ_symm`: the Fourier coefficients of
  {forward}`TauCeti.CircleSobolev.toLpₗᵢ` applied to $`T` and $`a` are the coefficients of $`a`.
* {forward}`TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap`: for $`s > 1/2` and
  $`a \in H^s`, the $`L^2` function of $`a` is the class of its continuous representative.

## References

* Y. Katznelson, _An Introduction to Harmonic Analysis_, 3rd ed., Cambridge University Press,
  2004, Chapter I (the Fourier coefficients of $`L^2` functions and Parseval's identity).
-/

public section

noncomputable section

open MeasureTheory

namespace TauCeti

namespace CircleSobolev

variable (T : ℝ) [hT : Fact (0 < T)]

/-- *$`H^0` is $`L^2` of the circle.* The linear isometric equivalence between $`H^0` and the space
of square-integrable functions on {lean}`AddCircle T`, for normalized Haar measure, sending a
coefficient sequence to the $`L^2` sum of its Fourier series. -/
def toLpₗᵢ : CircleSobolev 0 ℂ ≃ₗᵢ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := T)) :=
  toℓ2ₗᵢ.trans AddCircle.fourierBasis.repr.symm

/-- The Fourier coefficients of the $`L^2` function of $`a \in H^0` are the coefficients of
{lean}`a`. -/
@[simp]
theorem fourierCoeff_toLpₗᵢ (a : CircleSobolev 0 ℂ) (n : ℤ) :
    AddCircle.fourierCoeff (toLpₗᵢ T a) n = a.coeff n := by
  rw [← AddCircle.fourierBasis_repr, toLpₗᵢ, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, coe_toℓ2ₗᵢ, toℓ2_apply, weight_zero_left, one_smul]

/-- The coefficients of the element of $`H^0` attached to an $`L^2` function are its Fourier
coefficients. -/
@[simp]
theorem coeff_toLpₗᵢ_symm (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
    ((toLpₗᵢ T).symm f).coeff n = AddCircle.fourierCoeff f n := by
  rw [← fourierCoeff_toLpₗᵢ T, LinearIsometryEquiv.apply_symm_apply]

/-- The Fourier monomial $`x e^{in\theta}` of $`H^0` is the $`L^2` Fourier mode $`x e_n`. -/
@[simp]
theorem toLpₗᵢ_single (n : ℤ) (x : ℂ) :
    toLpₗᵢ T (single n x) = x • AddCircle.fourierLp (T := T) 2 n := by
  refine AddCircle.fourierBasis.repr.injective (lp.ext (funext fun m ↦ ?_))
  rw [AddCircle.fourierBasis_repr, fourierCoeff_toLpₗᵢ, coeff_single, map_smul,
      ← AddCircle.coe_fourierBasis,
    HilbertBasis.repr_self]
  rcases eq_or_ne m n with rfl | hm
  · simp
  · simp [hm]

/-- *The $`L^2` function of a continuous element.* For $`s > 1/2` and $`a \in H^s`, the $`L^2`
function of {lean}`a`, regarded as an element of $`H^0`, is the class of its continuous
representative. -/
theorem toLpₗᵢ_inclusion_eq_toLp_toContinuousMap {s : ℝ} (hs : 1 / 2 < s)
    (a : CircleSobolev s ℂ) :
    toLpₗᵢ T (inclusion (by linarith) a) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (toContinuousMap T hs a) := by
  refine AddCircle.fourierBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [AddCircle.fourierBasis_repr, AddCircle.fourierBasis_repr, fourierCoeff_toLpₗᵢ,
      AddCircle.fourierCoeff_toLp,
    fourierCoeff_toContinuousMap, coeff_inclusion]

end CircleSobolev

end TauCeti
