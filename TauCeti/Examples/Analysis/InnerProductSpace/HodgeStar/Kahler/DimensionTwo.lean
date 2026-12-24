/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.TopPower
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the form identities in complex dimension two

On a complex inner product space $`E` of dimension $`2`, with $`\omega` the Kähler form of
multiplication by $`i`, a real two-form $`\alpha` of type (1,1) with eigenvalues
$`\lambda[\alpha] = (\lambda_1, \lambda_2)` relative to the inner product satisfies

* $`\alpha \land \omega = \frac{\lambda_1 + \lambda_2}{2} \omega^2`
  ({forward (full := TauCeti.Examples.KahlerDimensionTwo.wedge_wedgePow_one_eq)}`wedge_wedgePow_one_eq`),
  the trace identity at $`n = 2`;
* $`\alpha^2 = \lambda_1 \lambda_2 \omega^2`
  ({forward (full := TauCeti.Examples.KahlerDimensionTwo.wedgePow_two_eq)}`wedgePow_two_eq`), the
  top-power identity at $`n = 2`.

For $`\alpha = \omega` the eigenvalues are $`\lambda[\omega] = (1, 1)`
({name}`TauCeti.AlmostComplexStructure.relEigenvalues_alternatingFormEquiv_kahlerForm`), so
$`\sigma_1 = 2` gives $`\omega \land \omega = \omega^2`
({forward (full := TauCeti.Examples.KahlerDimensionTwo.wedge_wedgePow_one_alternatingFormEquiv_kahlerForm)}`wedge_wedgePow_one_alternatingFormEquiv_kahlerForm`).
-/

public section

open Module ContinuousAlternatingMap Complex TauCeti.AlmostComplexStructure

namespace TauCeti.Examples.KahlerDimensionTwo

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

section

variable {α : E [⋀^Fin 2]→L[ℝ] ℝ} (hα : ∀ u v : E, α ![I • u, I • v] = α ![u, v])
include hα

/-- In complex dimension two, $`\alpha \land \omega = \frac{\lambda_1 + \lambda_2}{2} \omega^2` for
a (1,1)-form {lean}`α`. -/
theorem wedge_wedgePow_one_eq (hE : finrank ℂ E = 2) :
    wedge ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1) α =
      (((isSymm_hermitianSesqForm hα).relEigenvalues hE 0 +
          (isSymm_hermitianSesqForm hα).relEigenvalues hE 1) / 2) •
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 := by
  have h := nsmul_wedge_wedgePow_ofComplexModule hα (m := 1) hE
  rw [Fin.sum_univ_two, ← Nat.cast_smul_eq_nsmul ℝ] at h
  rw [div_eq_inv_mul, mul_smul, ← h, smul_smul]
  norm_num

/-- In complex dimension two, $`\alpha^2 = \lambda_1 \lambda_2 \omega^2` for a (1,1)-form {lean}`α`.
-/
theorem wedgePow_two_eq (hE : finrank ℂ E = 2) :
    α.wedgePow 2 =
      ((isSymm_hermitianSesqForm hα).relEigenvalues hE 0 *
          (isSymm_hermitianSesqForm hα).relEigenvalues hE 1) •
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 := by
  rw [wedgePow_ofComplexModule hα hE, Fin.prod_univ_two]

end

/-- In complex dimension two, $`\sigma_1(\lambda[\omega]) = 2` gives
$`\omega \land \omega = \omega^2`. -/
theorem wedge_wedgePow_one_alternatingFormEquiv_kahlerForm (hE : finrank ℂ E = 2) :
    wedge ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1)
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm) =
      (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 := by
  rw [wedge_wedgePow_one_eq alternatingFormEquiv_kahlerForm_apply_I_smul hE,
    relEigenvalues_alternatingFormEquiv_kahlerForm]
  norm_num

end TauCeti.Examples.KahlerDimensionTwo
