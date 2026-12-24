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
# Duality between the circle Sobolev spaces $`H^s` and $`H^{-s}`

All the Fourier-coefficient Sobolev spaces $`H^s` of the circle are isometric to
$`\mathcal{l}^2(\mathbb{Z})`, so any two of them are isometric: multiplying the $`n`-th coefficient
by $`(1 + |n|)^{s - t}` is a linear isometric equivalence $`H^s \simeq H^t`
({forward}`TauCeti.CircleSobolev.weightEquiv`).

For $`t = -s` this isometry realizes the duality between $`H^s` and $`H^{-s}` through the $`L^2`
pairing $`\sum_n \langle a_n, b_n \rangle`: the inner product of $`H^{-s}` between the image of
$`a \in H^s` and $`b \in H^{-s}` is this pairing
({forward}`TauCeti.CircleSobolev.inner_weightEquiv_neg`). In particular, for $`s \le 0`,
$`a \in H^0` and $`b \in H^{-s}`, it is the inner product of $`a` and $`b` in $`H^0`
({forward}`TauCeti.CircleSobolev.inner_weightEquiv_inclusion`). This is how an operator on a Sobolev
space $`H^s` of negative order is obtained from the $`L^2` adjoint of an operator on $`H^{-s}`, for
instance the action of a circle diffeomorphism on the Sobolev spaces of negative order.

## Main definitions

* {forward_lean}`TauCeti.CircleSobolev.weightEquiv s t`: the linear isometric equivalence
  $`H^s \simeq H^t` multiplying the $`n`-th coefficient by $`(1 + |n|)^{s - t}`.

## Main statements

* {forward}`TauCeti.CircleSobolev.coeff_weightEquiv`: the coefficients of
  {forward}`TauCeti.CircleSobolev.weightEquiv` applied to $`s`, $`t` and $`a`.
* {forward}`TauCeti.CircleSobolev.inner_weightEquiv_neg`: for $`a \in H^s` and $`b \in H^{-s}`, the
  inner product of the image of $`a` under {forward}`TauCeti.CircleSobolev.weightEquiv` from
  $`H^s` to $`H^{-s}` and $`b` in $`H^{-s}` is $`\sum_n \langle a_n, b_n \rangle`.
* {forward}`TauCeti.CircleSobolev.inner_weightEquiv_inclusion`: for $`s \le 0`, $`a \in H^0` and
  $`b \in H^{-s}`, the same inner product is the inner product of $`a` and $`b` in $`H^0`.

## References

* M. E. Taylor, _Partial Differential Equations I_, Chapter 4, §1 (Sobolev spaces on the torus
  and the duality of $`H^s` with $`H^{-s}`).
-/

public section

noncomputable section

namespace TauCeti

namespace CircleSobolev

variable {s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable (s t E) in
/-- *The isometry between two circle Sobolev spaces.* Multiplying the $`n`-th Fourier coefficient by
$`(1 + |n|)^{s - t}` is a linear isometric equivalence $`H^s \simeq H^t`: both spaces are isometric
to $`\mathcal{l}^2(\mathbb{Z}, E)` by their weights ({name}`TauCeti.CircleSobolev.toℓ2ₗᵢ`). -/
def weightEquiv : CircleSobolev s E ≃ₗᵢ[ℂ] CircleSobolev t E :=
  toℓ2ₗᵢ.trans toℓ2ₗᵢ.symm

/-- The coefficients of {lean}`weightEquiv s t E a` are $`(1 + |n|)^{s - t} \cdot a_n`. -/
@[simp]
theorem coeff_weightEquiv (a : CircleSobolev s E) (n : ℤ) :
    (weightEquiv s t E a).coeff n = weight (s - t) n • a.coeff n := by
  simp only [weightEquiv, LinearIsometryEquiv.trans_apply, coe_toℓ2ₗᵢ, coe_toℓ2ₗᵢ_symm,
    toℓ2_symm_apply, coeff_ofℓ2, toℓ2_apply, smul_smul, sub_eq_neg_add, weight_add]

/-- The inverse of {lean}`weightEquiv s t` is {lean}`weightEquiv t s`. -/
@[simp]
theorem weightEquiv_symm : (weightEquiv s t E).symm = weightEquiv t s E :=
  (rfl)

/-- {lean}`weightEquiv s s` is the identity. -/
@[simp]
theorem weightEquiv_self (a : CircleSobolev s E) : weightEquiv s s E a = a :=
  CircleSobolev.ext <| funext fun n ↦ by simp

/-- {name}`weightEquiv` composes along the orders. -/
@[simp]
theorem weightEquiv_weightEquiv {u : ℝ} (a : CircleSobolev s E) :
    weightEquiv t u E (weightEquiv s t E a) = weightEquiv s u E a :=
  CircleSobolev.ext <| funext fun n ↦ by
    rw [coeff_weightEquiv, coeff_weightEquiv, coeff_weightEquiv, smul_smul, ← weight_add]
    ring_nf

section Inner

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- *The $`L^2` pairing of $`H^s` with $`H^{-s}`.* For $`a \in H^s` and $`b \in H^{-s}`, the inner
product of {lean}`weightEquiv s (-s) F a` and {lean}`b` in $`H^{-s}` is
$`\sum_n \langle a_n, b_n \rangle`. -/
theorem inner_weightEquiv_neg (a : CircleSobolev s F) (b : CircleSobolev (-s) F) :
    inner ℂ (weightEquiv s (-s) F a) b = ∑' n, inner ℂ (a.coeff n) (b.coeff n) := by
  rw [inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_weightEquiv, ← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, ← weight_add]
  ring_nf
  simp

/-- *The $`L^2` pairing on $`H^0`.* For $`s \le 0`, $`a \in H^0` and $`b \in H^{-s}`, the inner
product of {lean}`weightEquiv s (-s) F (inclusion hs a)` and {lean}`b` in $`H^{-s}` is the inner
product of {lean}`a` and {lean}`b` in $`H^0`. -/
theorem inner_weightEquiv_inclusion (hs : s ≤ 0) (a : CircleSobolev 0 F)
    (b : CircleSobolev (-s) F) :
    inner ℂ (weightEquiv s (-s) F (inclusion hs a)) b =
      inner ℂ a (inclusion (neg_nonneg.2 hs) b) := by
  rw [inner_weightEquiv_neg, inner_eq_tsum]
  simp [coeff_inclusion]

end Inner

end CircleSobolev

end TauCeti
