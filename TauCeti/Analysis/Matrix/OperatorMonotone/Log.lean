/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Matrix.OperatorMonotone.BendatSherman
import scripts.DocRoles

set_option doc.verso true

/-!
# The logarithm is operator monotone and operator concave, and $`t \log t` is operator convex

On Hermitian matrices with spectrum in $`(0, \infty)`, that is on positive definite matrices, the
functional calculus of {name}`Real.log` is Mathlib's {name}`CFC.log`. Mathlib proves that
{name}`CFC.log` is monotone ({name}`CFC.log_monotoneOn`) and concave ({name}`CFC.concaveOn_log`) on
the strictly positive elements of a unital C⋆-algebra; on complex matrices these are operator
monotonicity and operator concavity of {name}`Real.log` on $`(0, \infty)`. The Bendat–Sherman
criterion {name}`TauCeti.isOperatorConvexOn_Ici_iff` then turns operator monotonicity of
$`\log t = (t \log t) / t` on $`(0, \infty)` into operator convexity of $`t \mapsto t \log t` on
$`[0, \infty)`, the function behind the von Neumann entropy.

## Main results

* {forward}`TauCeti.isOperatorMonotoneOn_log_Ioi`: {name}`Real.log` is operator monotone on
  $`(0, \infty)`.
* {forward}`TauCeti.isOperatorConcaveOn_log_Ioi`: {name}`Real.log` is operator concave on
  $`(0, \infty)`.
* {forward}`TauCeti.isOperatorConvexOn_mul_log_Ici`: $`t \mapsto t \log t` is operator convex on
  $`[0, \infty)`.
* {forward}`TauCeti.isOperatorMonotoneOn_log`: the three together.

## References

* B. Simon, _Loewner's Theorem on Monotone Matrix Functions_, Springer (2019), Theorem 4.1,
  p. 33 (the logarithm).
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.9, p. 122 (the Bendat–Sherman criterion), and Exercise V.2.13, p. 123
  ($`-t \log t` on $`(0, \infty)`).
-/

public section

open Matrix Set
open scoped MatrixOrder ComplexOrder

namespace TauCeti

/-- *The logarithm is operator monotone* on $`(0, \infty)`: for Hermitian matrices $`A \le B` with
spectra in $`(0, \infty)`, $`\log A \le \log B`. -/
theorem isOperatorMonotoneOn_log_Ioi : IsOperatorMonotoneOn Real.log (Ioi 0) :=
    isOperatorMonotoneOn_iff.2 fun _ ↦ isMatrixMonotoneOn_iff.2 fun A B hA hB hAI hBI hAB ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  -- `CFC.log` is by definition the functional calculus of `Real.log`
  simpa only [CFC.log] using CFC.log_monotoneOn hApos hBpos hAB

/-- *The logarithm is operator concave* on $`(0, \infty)`: for Hermitian matrices {lean}`A`,
{lean}`B` with spectra in $`(0, \infty)` and $`t \in [0, 1]`,
$`(1 - t) \cdot \log A + t \cdot \log B \le \log ((1 - t) \cdot A + t \cdot B)`. -/
theorem isOperatorConcaveOn_log_Ioi : IsOperatorConcaveOn Real.log (Ioi 0) :=
    isOperatorConcaveOn_iff_forall_le_cfc.2 fun _ A B hA hB hAI hBI t ht ↦ by
  have hApos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos A hA.isSelfAdjoint).2 hAI
  have hBpos := (StarOrderedRing.isStrictlyPositive_iff_spectrum_pos B hB.isSelfAdjoint).2 hBI
  open scoped Matrix.Norms.L2Operator in
  -- `CFC.log` is by definition the functional calculus of `Real.log`
  simpa only [CFC.log] using
    CFC.concaveOn_log.2 hApos hBpos (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

/-- *$`t \mapsto t \log t` is operator convex* on $`[0, \infty)`: by the Bendat–Sherman criterion,
since $`(t \log t) / t = \log t` is operator monotone on $`(0, \infty)`. -/
theorem isOperatorConvexOn_mul_log_Ici :
    IsOperatorConvexOn (fun x ↦ x * Real.log x) (Ici 0) :=
  ((isOperatorConvexOn_Ici_iff Real.continuous_mul_log.continuousOn).2
    (isOperatorMonotoneOn_log_Ioi.congr fun _ hx ↦
      (mul_div_cancel_left₀ _ (ne_of_gt (mem_Ioi.1 hx))).symm)).1

/-- The logarithm is operator monotone and operator concave on $`(0, \infty)`, and
$`t \mapsto t \log t` is operator convex on $`[0, \infty)`. -/
theorem isOperatorMonotoneOn_log :
    IsOperatorMonotoneOn Real.log (Ioi 0) ∧ IsOperatorConcaveOn Real.log (Ioi 0) ∧
      IsOperatorConvexOn (fun x ↦ x * Real.log x) (Ici 0) :=
  ⟨isOperatorMonotoneOn_log_Ioi, isOperatorConcaveOn_log_Ioi, isOperatorConvexOn_mul_log_Ici⟩

end TauCeti
