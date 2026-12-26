/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Geometry.RealAlgebraic.SignDetermination.Defs
public import TauCeti.RingTheory.Trace.RealAlgebra
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.AdjoinRoot.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Signatures of the trace forms of $`\mathbb{R}[X] / (p)`

Let $`p, h \in \mathbb{R}[X]`. The trace form of $`A = \mathbb{R}[X] / (p)` twisted by $`h` is the
bilinear form $`(\alpha, \beta) \mapsto \operatorname{Tr}_{A/\mathbb{R}} (\alpha h \beta)`, whose
quadratic form is $`\alpha \mapsto \operatorname{Tr}_{A/\mathbb{R}} (\alpha^2 h)`. For $`p \ne 0` of
degree $`n`, its Gram matrix in the basis $`1, x, \ldots, x^{n-1}` is Hermite's matrix
$`(\operatorname{Tr}_{A/\mathbb{R}} (x^{i+j} h))_{i, j}`. Its signature is the Tarski query
{name}`Polynomial.tarskiQuery` of $`p` and $`h`: for $`p \ne 0`, this is the number of distinct real
roots of $`p` at which $`h` is positive minus the number at which $`h` is negative
({forward}`Polynomial.sigPos_sub_sigNeg_traceForm_adjoinRoot_compl₂_lmul_mk`). Repeated roots are
counted once and non-real roots not at all. For $`p \ne 0` and $`h = 1` this is Sylvester's theorem:
the signature of the trace form of $`\mathbb{R}[X] / (p)` is the number of distinct real roots of
$`p` ({forward}`Polynomial.sigPos_sub_sigNeg_traceForm_adjoinRoot`).

The trace form of $`h` is thus a second way, besides Sturm sequences, to compute the Tarski query
{name}`Polynomial.tarskiQuery` of $`p` and $`h`. The Sturm–Tarski theorem
{name (scope := "TauCeti.Algebra.Polynomial.Sturm.CauchyIndex.Sequence")}`Polynomial.tarskiQuery_eq_signVariationsAtBot_sub_signVariationsAtTop`
computes the same number by the sign variations at $`\pm\infty` of the Sturm sequence of $`p` and
$`p' h`.

The statements hold for every $`p`. For $`p \ne 0` they are the one-variable case of the signature
of a twisted trace form of a finite-dimensional real algebra,
{name}`TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul`, since the $`\mathbb{R}`-algebra maps
$`\mathbb{R}[X] / (p) \to \mathbb{R}` are the evaluations at the real roots of $`p`. For $`p = 0`
the algebra $`\mathbb{R}[X]` is infinite-dimensional, both indices of inertia are $`0` by Mathlib's
convention, and so is the Tarski query, because Mathlib defines {lean}`(0 : Polynomial ℝ).roots` to
be empty; this does not count the zeros of the zero polynomial.

## References

* D. A. Cox, _Stickelberger and the Eigenvalue Theorem_, arXiv:2007.12573, Theorem 5.3.
* B. Sturmfels, _Solving Systems of Polynomial Equations_, CBMS Regional Conference Series in
  Mathematics 97, AMS, 2002, §2.4, Theorem 2.8.
* S. Basu, R. Pollack, and M.-F. Roy, _Algorithms in Real Algebraic Geometry_, second edition,
  Springer, 2006, Theorem 4.57 and Theorem 4.58.
-/

public section

open Polynomial Module QuadraticMap

namespace Polynomial

open AdjoinRoot

/-- *The signature of the trace form of {lean}`h` on $`\mathbb{R}[X] / (p)`* is the Tarski query of
{lean}`h` at the roots of {lean}`p`. For $`p \ne 0`, this is the number of distinct real roots of
{lean}`p` at which {lean}`h` is positive minus the number at which {lean}`h` is negative. Repeated
roots are counted once and non-real roots not at all. For $`p = 0` both sides are $`0` because
Mathlib defines {lean}`(0 : Polynomial ℝ).roots` to be empty; they do not count the zeros of the
zero polynomial. -/
theorem sigPos_sub_sigNeg_traceForm_adjoinRoot_compl₂_lmul_mk (p h : ℝ[X]) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot p)).compl₂
        (Algebra.lmul ℝ (AdjoinRoot p) (mk p h)))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap ((Algebra.traceForm ℝ (AdjoinRoot p)).compl₂
          (Algebra.lmul ℝ (AdjoinRoot p) (mk p h)))) =
      p.tarskiQuery h := by
  rcases eq_or_ne p 0 with rfl | hp
  · -- `AdjoinRoot 0` is `ℝ[X] ⧸ span {0}`, which is infinite-dimensional, so its `finrank` and
    -- both indices are `0`.
    have hfin : finrank ℝ (AdjoinRoot (0 : ℝ[X])) = 0 :=
      finrank_quotient_span_eq_natDegree.trans natDegree_zero
    simp [QuadraticForm.sigPos_eq_zero_of_finrank_eq_zero _ hfin,
      QuadraticForm.sigNeg_eq_zero_of_finrank_eq_zero _ hfin]
  have : Module.Finite ℝ (AdjoinRoot p) := (powerBasis hp).finite
  rw [TauCeti.sigPos_sub_sigNeg_traceForm_compl₂_lmul, tarskiQuery_eq_card_sub_card,
    natCard_algHom_eq_card_filter hp h (0 < ·), natCard_algHom_eq_card_filter hp h (· < 0)]

/-- *Sylvester's theorem.* For $`p \ne 0`, the signature of the trace form of $`\mathbb{R}[X] / (p)`
is the number of distinct real roots of {lean}`p`. The formal identity also holds for $`p = 0`: both
sides are $`0` because Mathlib defines {lean}`(0 : Polynomial ℝ).roots` to be empty, rather than
counting its zeros. -/
theorem sigPos_sub_sigNeg_traceForm_adjoinRoot (p : ℝ[X]) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm ℝ (AdjoinRoot p))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap (Algebra.traceForm ℝ (AdjoinRoot p))) =
      p.roots.toFinset.card := by
  simpa only [map_one, Module.End.one_eq_id, LinearMap.compl₂_id, tarskiQuery_one_right] using
    sigPos_sub_sigNeg_traceForm_adjoinRoot_compl₂_lmul_mk p 1

end Polynomial
