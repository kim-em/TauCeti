/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.RingTheory.Trace.RealAlgebra
import TauCeti.RingTheory.MvPolynomial.ZeroLocus
import scripts.DocRoles

set_option doc.verso true

/-!
# Counting real solutions with a trace form

Let $`I` be an ideal of $`R[X_{\sigma}]` and $`h` a polynomial. The trace form of $`h` is the
bilinear form $`(\alpha, \beta) \mapsto \operatorname{Tr}(\alpha h \beta)` on the quotient
$`A = R[X_{\sigma}] / I`, Mathlib's trace form of $`A` composed in its second argument with
multiplication by the class of $`h` ({forward}`Ideal.traceFormOf`); its quadratic form is
$`\alpha \mapsto \operatorname{Tr}(\alpha^2 h)`.

Over $`R = \mathbb{R}`, when $`A` is finite-dimensional, the signature of the trace form of $`h` is
the number of real points of $`I` at which $`h` is positive minus the number at which it is negative
({forward}`Ideal.signature_traceFormOf`). Each real point is counted once, whatever its
multiplicity, and the non-real complex points do not contribute. For $`h = 1` the signature is the
number of real points.

The real points of $`I` are the $`\mathbb{R}`-algebra maps $`A \to \mathbb{R}`
({name}`Ideal.zeroLocusEquivAlgHom`), so this is the signature of the twisted trace form of a
finite-dimensional real algebra, {name}`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`, applied to
$`A`.

## References

* D. A. Cox, _Stickelberger and the Eigenvalue Theorem_, arXiv:2007.12573, Theorem 5.3 and
  Corollary 5.2.
* B. Sturmfels, _Solving Systems of Polynomial Equations_, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.4, Theorem 2.8 and Corollary 2.9.
-/

public section

open MvPolynomial

namespace Ideal

/-- The trace form of {lean}`h` on the quotient by {lean}`I`: the bilinear form
$`(\alpha, \beta) \mapsto \operatorname{Tr}(\alpha h \beta)` on {lean}`MvPolynomial σ R ⧸ I`, that
is, the trace form of the quotient composed in its second argument with multiplication by the class
of {lean}`h`. Its quadratic form is $`\alpha \mapsto \operatorname{Tr}(\alpha^2 h)`. -/
noncomputable def traceFormOf {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R))
    (h : MvPolynomial σ R) : LinearMap.BilinForm R (MvPolynomial σ R ⧸ I) :=
  (Algebra.traceForm R (MvPolynomial σ R ⧸ I)).compl₂
    (Algebra.lmul R (MvPolynomial σ R ⧸ I) (Ideal.Quotient.mk I h))

@[simp]
theorem traceFormOf_apply {σ R : Type*} [CommRing R] (I : Ideal (MvPolynomial σ R))
    (h : MvPolynomial σ R) (α β : MvPolynomial σ R ⧸ I) :
    I.traceFormOf h α β =
      Algebra.trace R (MvPolynomial σ R ⧸ I) (α * (Ideal.Quotient.mk I h * β)) := by
  simp [traceFormOf, Algebra.traceForm_apply]

/-- The $`\mathbb{R}`-algebra maps from the quotient by {lean}`I` at which the class of {lean}`h`
satisfies {lean}`P` are counted by the real points of {lean}`I` at which {lean}`h` satisfies
{lean}`P`. -/
private theorem natCard_algHom_eq_ncard {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    (h : MvPolynomial σ ℝ) (P : ℝ → Prop) :
    Nat.card {φ : MvPolynomial σ ℝ ⧸ I →ₐ[ℝ] ℝ // P (φ (Ideal.Quotient.mk I h))} =
      {a ∈ zeroLocus ℝ I | P (eval a h)}.ncard := by
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr ((Equiv.Set.sep _ _).trans ?_).symm
  refine (zeroLocusEquivAlgHom I).subtypeEquiv fun a ↦ ?_
  rw [Set.mem_ofPred_eq, zeroLocusEquivAlgHom_apply_mk, aeval_eq_eval]

/-- *Counting real solutions.* If the quotient of {lean}`MvPolynomial σ ℝ` by {lean}`I` is
finite-dimensional, the signature of the trace form of {lean}`h` is the number of real points of
{lean}`I` at which {lean}`h` is positive minus the number at which {lean}`h` is negative. Each real
point is counted once, whatever its multiplicity. -/
theorem signature_traceFormOf {σ : Type*} (I : Ideal (MvPolynomial σ ℝ))
    [Module.Finite ℝ (MvPolynomial σ ℝ ⧸ I)] (h : MvPolynomial σ ℝ) :
    (sigPos (I.traceFormOf h).toQuadraticMap : ℤ) - sigNeg (I.traceFormOf h).toQuadraticMap =
      ({a ∈ zeroLocus ℝ I | 0 < eval a h}.ncard : ℤ) -
        {a ∈ zeroLocus ℝ I | eval a h < 0}.ncard := by
  rw [traceFormOf, TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul,
    natCard_algHom_eq_ncard I h (0 < ·), natCard_algHom_eq_ncard I h (· < 0)]

end Ideal
