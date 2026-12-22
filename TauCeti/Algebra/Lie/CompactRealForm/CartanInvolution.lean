/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CompactRealForm.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cartan involution of a real form compatible with a compact real form

Let $`L` be a complex Lie algebra with a conjugation $`\sigma`, whose fixed points form a real form
$`\mathfrak{g}_0 = \operatorname{Fix} \sigma` ({name}`TauCeti.IsLieConjugation.realForm`), and let
$`\tau` be a compact conjugation ({name}`TauCeti.IsCompactConjugation`) commuting with $`\sigma`.
Then $`\tau` maps $`\mathfrak{g}_0` to itself, and its restriction
$`\theta = \sigma\tau|_{\mathfrak{g}_0}` (on $`\mathfrak{g}_0` the conjugation $`\sigma` is the
identity, so this is also $`\tau|_{\mathfrak{g}_0}`) is an involutive automorphism of the real Lie
algebra $`\mathfrak{g}_0`. It is a *Cartan involution*: for $`X \in \mathfrak{g}_0`, the real
Killing form of $`\mathfrak{g}_0` is the restriction of the complex Killing form
({name}`TauCeti.IsLieConjugation.killingForm_realForm`), so
$`B_{\mathfrak{g}_0}(X, \theta X) = B(X, \tau X) = -H_{\tau}(X, X) < 0` for $`X \ne 0`, where
$`H_{\tau}` is the positive definite Hermitian Killing form of $`\tau`.

This is the construction of the Cartan involution of a real form from a compact real form commuting
with it. Such a $`\tau` exists for every conjugation of a complex Lie algebra with nondegenerate
Killing form, by conjugating a given compact conjugation by an automorphism
({name (scope := "TauCeti.Algebra.Lie.CompactRealForm.Commute")}`TauCeti.IsLieConjugation.exists_isCompactConjugation_commute`
in {module -checked}`TauCeti.Algebra.Lie.CompactRealForm.Commute`).

## Main declarations

* {forward}`TauCeti.IsLieConjugation.apply_mem_realForm_of_commute`: $`\tau` preserves
  $`\operatorname{Fix} \sigma`.
* {forward}`TauCeti.IsLieConjugation.restrictRealForm`: the restriction $`\theta` of $`\tau` to
  $`\operatorname{Fix} \sigma`, an automorphism of the real Lie algebra
  $`\operatorname{Fix} \sigma`.
* {forward}`TauCeti.IsLieConjugation.coe_restrictRealForm_apply_eq_apply_apply`:
  $`\theta = \sigma\tau` on $`\operatorname{Fix} \sigma`.
* {forward}`TauCeti.IsCompactConjugation.isCartanInvolution_restrictRealForm`: $`\theta` is a Cartan
  involution.

## References

* A. W. Knapp, _Lie Groups Beyond an Introduction_, 2nd ed., Birkhäuser, 2002, Chapter VI, §2.
-/

public section

open scoped ComplexOrder

namespace TauCeti

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra ℝ L] [IsScalarTower ℝ ℂ L]
  {σ τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsLieConjugation

/-- *A conjugation commuting with {lean}`σ` preserves the real form $`\operatorname{Fix} \sigma`.*
-/
theorem apply_mem_realForm_of_commute (hσ : IsLieConjugation σ)
    (hcomm : ∀ x, σ (τ x) = τ (σ x)) {x : L} (hx : x ∈ hσ.realForm) : τ x ∈ hσ.realForm := by
  rw [mem_realForm] at hx ⊢
  rw [hcomm, hx]

/-- *The restriction of a conjugation {lean}`τ` commuting with {lean}`σ` to the real form
$`\operatorname{Fix} \sigma`*, an automorphism of the real Lie algebra $`\operatorname{Fix} \sigma`.
On $`\operatorname{Fix} \sigma` it is $`\theta = \sigma\tau`
({forward}`TauCeti.IsLieConjugation.coe_restrictRealForm_apply_eq_apply_apply`). -/
def restrictRealForm (hσ : IsLieConjugation σ) (hτ : IsLieConjugation τ)
    (hcomm : ∀ x, σ (τ x) = τ (σ x)) : hσ.realForm ≃ₗ⁅ℝ⁆ hσ.realForm where
  toFun x := ⟨τ x, hσ.apply_mem_realForm_of_commute hcomm x.property⟩
  invFun x := ⟨τ x, hσ.apply_mem_realForm_of_commute hcomm x.property⟩
  map_add' x y := Subtype.ext (map_add τ (x : L) (y : L))
  map_smul' r x := Subtype.ext (τ.map_real_smul r (x : L))
  map_lie' {x y} := Subtype.ext (hτ.map_lie (x : L) (y : L))
  left_inv x := Subtype.ext (hτ.apply_apply (x : L))
  right_inv x := Subtype.ext (hτ.apply_apply (x : L))

variable (hσ : IsLieConjugation σ) (hτ : IsLieConjugation τ) (hcomm : ∀ x, σ (τ x) = τ (σ x))

/-- The restriction of {lean}`τ` to $`\operatorname{Fix} \sigma` is {lean}`τ`. -/
@[simp]
theorem coe_restrictRealForm_apply (x : hσ.realForm) :
    (hσ.restrictRealForm hτ hcomm x : L) = τ x :=
  (rfl)

/-- *On $`\operatorname{Fix} \sigma` the restriction of {lean}`τ` is $`\theta = \sigma\tau`.* -/
theorem coe_restrictRealForm_apply_eq_apply_apply (x : hσ.realForm) :
    (hσ.restrictRealForm hτ hcomm x : L) = σ (τ x) := by
  rw [coe_restrictRealForm_apply, hcomm, apply_coe_realForm]

/-- Applying the restriction of {lean}`τ` to $`\operatorname{Fix} \sigma` twice gives the identity.
-/
@[simp]
theorem restrictRealForm_restrictRealForm (x : hσ.realForm) :
    hσ.restrictRealForm hτ hcomm (hσ.restrictRealForm hτ hcomm x) = x :=
  Subtype.ext (hτ.apply_apply (x : L))

/-- The restriction of {lean}`τ` to $`\operatorname{Fix} \sigma` is an involution. -/
theorem restrictRealForm_involutive :
    Function.Involutive (hσ.restrictRealForm hτ hcomm) :=
  hσ.restrictRealForm_restrictRealForm hτ hcomm

/-- The restriction of {lean}`τ` to $`\operatorname{Fix} \sigma` is its own inverse. -/
@[simp]
theorem restrictRealForm_symm :
    (hσ.restrictRealForm hτ hcomm).symm = hσ.restrictRealForm hτ hcomm :=
  (rfl)

end IsLieConjugation

namespace IsCompactConjugation

/-- *The Cartan involution of a real form from a commuting compact real form.* If {lean}`τ` is a
compact conjugation commuting with the conjugation {lean}`σ`, then
$`\theta = \sigma\tau|_{\operatorname{Fix} \sigma}` is a Cartan involution of the real form
$`\operatorname{Fix} \sigma`: $`B(X, \theta X) = -H_{\tau}(X, X) < 0` for $`X \ne 0`. -/
theorem isCartanInvolution_restrictRealForm (hσ : IsLieConjugation σ)
    (hτ : IsCompactConjugation τ) (hcomm : ∀ x, σ (τ x) = τ (σ x)) :
    (hσ.restrictRealForm hτ.toIsLieConjugation hcomm).IsCartanInvolution :=
  LieEquiv.isCartanInvolution_iff.mpr
    ⟨hσ.restrictRealForm_involutive hτ.toIsLieConjugation hcomm, fun _ hx =>
      hτ.killingForm_realForm_neg hσ (hσ.coe_restrictRealForm_apply hτ.toIsLieConjugation hcomm _)
        hx⟩

end IsCompactConjugation

end TauCeti
