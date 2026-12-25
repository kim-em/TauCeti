/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdaptedPoint.FrameVector.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.RealCoordinates.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite frame vectors and Weil data

Let $`D` be an isotropic splitting of a framed hermitian space $`V` over $`V_0` along $`p`, $`g` a
point of the adelic unitary group $`G(s)`, $`t \in \operatorname{GL}_p(\mathbb{A})`, and
$`F_f(a, w, b) = g^{-1} x^{-1}(l (t^{-1})^{*} a + k t b + \iota x_0 w)` the finite frame vectors
({name}`TauCeti.IsotropicSplitting.finFrameVector`). For Weil data $`W` of $`E`, this file computes
the finite coordinate insertion {name (full := TauCeti.WeilData.finVec)}`finVec`
({name}`TauCeti.WeilData.finVec`) and the semicharacter ({name}`TauCeti.WeilData.semichar`) of a
finite frame vector in terms of its parts. These are the two facts through which the finite
Heisenberg operators $`\varrho_f(F_f(a, w, b))` are expressed in the frames.

## Main results

* {forward}`TauCeti.IsotropicSplitting.finVec_finFrameVector`:
  $`\operatorname{finVec}(F_f(a, w, b)) = F(\operatorname{finVec}(a), \operatorname{finVec}(b), \operatorname{finVec}(w))`
  for the adelic frames $`F`.
* {forward}`TauCeti.IsotropicSplitting.semichar_finFrameVector`:
  $`\operatorname{semi}(F_f(a, w, b)) = \operatorname{semi}(w)` when
  {forward_lean}`a* b + b* a = 0`.
* {forward}`TauCeti.IsotropicSplitting.IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt`: for $`g`
  adapted to $`t`, a real vector $`y` is $`F` applied to the real vectors of its frame coordinates
  $`\Phi(F_l)^{\mathsf{H}} y`, $`\Phi(F_k)^{\mathsf{H}} y`, $`\Phi(F_{\iota})^{\mathsf{H}} y`.

## References

Ported from steps of the proofs of
[New.Space.Splitting.IsMixedLaw.apply\_omega\_rho\_finFrameVector][ZeroTerm-435] (the finite vector)
and [New.Space.Splitting.IsAdapted.omega\_projOn\_of\_isMixedLaw][ZeroTerm-474] (the semicharacter)
in [src/Lib/Weil/MixedModel/ZeroTerm.lean][ZeroTerm] of
https://github.com/leanprover-community/riemann-hypothesis at commit
[bc0e48a9c6][riemannhypothesis-bc0e48a] (Apache 2.0, descended from
https://github.com/lsernau/grh-lean). The frame coordinates of a real vector are a step of the proof
of the source's lemma on the integrated Weil operator at zero for adapted points in
[src/Lib/Weil/MixedModel/RealTheta.lean][RealTheta] at the same commit.

[ZeroTerm]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean
[ZeroTerm-435]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean#L435
[ZeroTerm-474]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/ZeroTerm.lean#L474
[riemannhypothesis-bc0e48a]: https://github.com/leanprover-community/riemann-hypothesis/tree/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5
[RealTheta]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/Lib/Weil/MixedModel/RealTheta.lean
-/

public section
noncomputable section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

open WeilData

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p]
  {s : n → ℤˣ} {s₀ : n₀ → ℤˣ} {V : FramedHermitianSpace E s} {V₀ : FramedHermitianSpace E s₀}
  (D : IsotropicSplitting V.gram V₀.gram p)
  (g : adelicUnitaryGroup E s) (t : GL p (InfiniteAdeleRing E) × GL p 𝔸ᶠ[E])
  {Φ : CMType E} (W : WeilData Φ)

/-- The finite vector of a finite frame vector is the adelic frames applied to the finite vectors of
its parts:
$`\operatorname{finVec}(F_f(a, w, b)) = F(\operatorname{finVec}(a), \operatorname{finVec}(b), \operatorname{finVec}(w))`.
-/
@[simp]
theorem finVec_finFrameVector (a : p → 𝔸ᶠ[E]) (w : n₀ → 𝔸ᶠ[E]) (b : p → 𝔸ᶠ[E]) :
    W.finVec (D.finFrameVector g t a w b) = (D.adelicFramesAt g t).adelicMulVec
      (Sum.elim (Sum.elim (W.finVec a).1 (W.finVec b).1) (W.finVec w).1,
        Sum.elim (Sum.elim (W.finVec a).2 (W.finVec b).2) (W.finVec w).2) := by
  simp only [finVec_apply, Prod.adelicMulVec_apply, finFrameVector_def, Sum.elim_zero_zero,
    mulVec_zero, Prod.mk.injEq, true_and]
  rw [Units.smul_def, ← mulVec_smul]
  congr 1
  ext ((i | i) | i) <;> simp only [Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, Units.smul_def]

variable {D g t} in
/-- The semicharacter of a finite frame vector $`F_f(a, w, b)` with {lean}`a* b + b* a = 0` is that
of its part {lean}`w` along the core. -/
theorem semichar_finFrameVector {a : p → 𝔸ᶠ[E]} (w : n₀ → 𝔸ᶠ[E]) {b : p → 𝔸ᶠ[E]}
    (h : star a ⬝ᵥ b + star b ⬝ᵥ a = 0) :
    W.semichar (D.finFrameVector g t a w b) = W.semichar w := by
  have h_dot := D.star_finFrameVector_dotProduct g t a w b a w b
  rw [h, zero_add] at h_dot
  simp only [dotProduct, Pi.star_apply] at h_dot
  rw [semichar_apply, semichar_apply, h_dot]

variable {D g t} in
/-- *Frame coordinates of a real vector.* For {lean}`g` adapted to {lean}`t`, let $`F` be the frames
of {lean}`D` seen from {lean}`g` and scaled by {lean}`t`, with blocks $`F_l`, $`F_k`, $`F_{\iota}`.
A real vector {lean}`y` is $`F` applied to the real vectors of its frame coordinates
$`\Phi(F_l)^{\mathsf{H}} y`, $`\Phi(F_k)^{\mathsf{H}} y` and $`\Phi(F_{\iota})^{\mathsf{H}} y`. -/
theorem IsAdapted.realVec_eq_adelicMulVec_adelicFramesAt (hg : D.IsAdapted g t)
    [DecidableEq (InfinitePlace E)] (y : InfinitePlace E × n → ℂ) :
    W.realVec y = (D.adelicFramesAt g t).adelicMulVec
      (W.realBlockVec ((Φ.realMatrixL (D.adelicFramesAt g t).1)ᴴ *ᵥ y)
        ((Φ.realMatrixK (D.adelicFramesAt g t).1)ᴴ *ᵥ y)
        ((Φ.realMatrixI (D.adelicFramesAt g t).1)ᴴ *ᵥ y)) := by
  have h_card : Fintype.card n = Fintype.card ((p ⊕ p) ⊕ n₀) := by
    rw [D.card_eq, Fintype.card_sum, Fintype.card_sum]
    ring
  exact W.realVec_eq_adelicMulVec_of_mul_conjTranspose_eq_one _
    ((mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h_card.symm)).1
      (isAdapted_iff.1 hg).conjTranspose_mul_self) y

end TauCeti.IsotropicSplitting
