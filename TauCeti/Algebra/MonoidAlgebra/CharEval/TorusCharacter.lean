/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.MonoidAlgebra.CharEval.Basic
public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Laurent polynomials evaluated at points of the split torus

For the standard basis {name}`Pi.basisFun` (over ℤ, indexed by ι) of $`\iota \to \mathbb{Z}`, the
algebra map {name}`Module.Basis.addMonoidAlgebraLift` of the basis {name}`Pi.basisFun` (over ℤ,
indexed by ι) at t evaluates a Laurent polynomial in the variables indexed by $`\iota` at the point
$`t : \iota \to R^x`. It sends the monomial $`x^{\gamma}` to the torus character
{forward}`TauCeti.torusCharacter` t γ.

## Main results

* {forward}`Module.Basis.addMonoidAlgebraLift_basisFun_single`: the value of the monomial
  $`x^{\gamma}` at $`t` is $`\operatorname{torusCharacter}(t, \gamma)`.
* {forward}`Module.Basis.addMonoidAlgebraLift_basisFun_apply`: the value of $`P` at $`t` is
  $`\sum_{\gamma} P_{\gamma} \cdot \operatorname{torusCharacter}(t, \gamma)`.
-/

public section

namespace Module.Basis

open TauCeti

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- At $`t : \iota \to R^x`, the monomial $`x^{\gamma}` evaluates to {lean}`torusCharacter t γ`. The
priority is high so that {tactic}`simp` uses this lemma rather than the generic
{name}`addMonoidAlgebraLift_single`. -/
@[simp high]
theorem addMonoidAlgebraLift_basisFun_single (t : ι → Rˣ) (γ : ι → ℤ) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t (AddMonoidAlgebra.single γ 1) =
      (torusCharacter t γ : R) := by
  simp [constr_apply_fintype, torusCharacter_def]

/-- The value of a Laurent polynomial {lean}`P` at $`t : \iota \to R^x` is
$`\sum_{\gamma} P_{\gamma} \cdot \operatorname{torusCharacter}(t, \gamma)`. -/
theorem addMonoidAlgebraLift_basisFun_apply (t : ι → Rˣ) (P : AddMonoidAlgebra R (ι → ℤ)) :
    (Pi.basisFun ℤ ι).addMonoidAlgebraLift t P =
      P.coeff.sum fun γ p ↦ p * (torusCharacter t γ : R) := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single P]
  simp only [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [← mul_one (P.coeff γ), ← AddMonoidAlgebra.smul_single', map_smul,
    addMonoidAlgebraLift_basisFun_single, smul_eq_mul, mul_one]

end Module.Basis
