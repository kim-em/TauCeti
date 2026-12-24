/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Maclaurin
import scripts.DocRoles

set_option doc.verso true

/-!
# Checks: the Maclaurin form inequality

On a complex inner product space $`E` of dimension $`n`, with $`\omega` the Kähler form of
multiplication by $`i`, the Maclaurin form inequality
$`(\beta^n / \omega^n)^{1 / n} \le (\beta^k \land \omega^{n - k} / \omega^n)^{1 / k}`
({name}`TauCeti.AlmostComplexStructure.wedgePow_div_rpow_le_wedge_wedgePow_wedgePow_div_rpow`) is
checked in two cases, on a tuple $`v` with $`\omega^n (v) \ne 0`:

* $`n = 2`, $`k = 1` and $`\lambda[\beta] = (4, 1)`: the left side is $`(4 \cdot 1)^{1 / 2} = 2` and
  the right side is $`(4 + 1) / 2 = 5 / 2`
  ({forward (full := TauCeti.Examples.KahlerMaclaurin.wedgePow_two_div_rpow_eq_two)}`wedgePow_two_div_rpow_eq_two`,
  {forward (full := TauCeti.Examples.KahlerMaclaurin.wedge_wedgePow_one_wedgePow_one_div_eq)}`wedge_wedgePow_one_wedgePow_one_div_eq`,
  {forward (full := TauCeti.Examples.KahlerMaclaurin.maclaurin_sides_eq_two_and_five_div_two)}`maclaurin_sides_eq_two_and_five_div_two`);
* $`\beta = \omega`, any $`1 \le k \le n`: both sides are $`1`, so the inequality is an equality
  ({forward (full := TauCeti.Examples.KahlerMaclaurin.wedgePow_kahlerForm_div_rpow_eq_one)}`wedgePow_kahlerForm_div_rpow_eq_one`,
  {forward (full := TauCeti.Examples.KahlerMaclaurin.wedge_wedgePow_kahlerForm_wedgePow_div_rpow_eq_one)}`wedge_wedgePow_kahlerForm_wedgePow_div_rpow_eq_one`).
-/

public section

open Module ContinuousAlternatingMap Complex TauCeti.AlmostComplexStructure

namespace TauCeti.Examples.KahlerMaclaurin

attribute [local instance] InnerProductSpace.complexToReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

section FourOne

variable {β : E [⋀^Fin 2]→L[ℝ] ℝ} (hβ : ∀ u v : E, β ![I • u, I • v] = β ![u, v])
  (hE : finrank ℂ E = 2)
  (hev : (isSymm_hermitianSesqForm hβ).relEigenvalues hE = ![4, 1])
  (v : Fin (2 * 2) → E)
  (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v ≠ 0)
include hβ hev hv

/-- For $`\lambda[\beta] = (4, 1)` in complex dimension two, $`(\beta^2 / \omega^2)^{1 / 2} = 2`. -/
theorem wedgePow_two_div_rpow_eq_two :
    (β.wedgePow 2 v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((2 : ℕ) : ℝ)) = 2 := by
  rw [wedgePow_div_eq_prod_relEigenvalues hβ hE v hv, hev, Fin.prod_univ_two]
  rw [show ((![4, 1] : Fin 2 → ℝ) 0 * ![4, 1] 1) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- For $`\lambda[\beta] = (4, 1)` in complex dimension two,
$`\beta \land \omega / \omega^2 = 5 / 2`. -/
theorem wedge_wedgePow_one_wedgePow_one_div_eq :
    wedge (β.wedgePow 1) ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1)
        (v ∘ Fin.cast (by omega)) /
      (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v = 5 / 2 := by
  rw [wedge_wedgePow_wedgePow_div_eq_normalizedEsymm hβ hE (by omega) v hv, hev,
    normalizedEsymm_def, MvPolynomial.esymm_one]
  norm_num [Fin.sum_univ_two]

/-- *The Maclaurin form inequality at $`\lambda[\beta] = (4, 1)`, $`k = 1`, $`n = 2`* reads
$`2 \le 5 / 2`. -/
theorem maclaurin_sides_eq_two_and_five_div_two :
    (β.wedgePow 2 v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((2 : ℕ) : ℝ)) = 2 ∧
      (wedge (β.wedgePow 1)
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 1)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow 2 v) ^
        (1 / ((1 : ℕ) : ℝ)) = 5 / 2 ∧
      (2 : ℝ) ≤ 5 / 2 := by
  refine ⟨wedgePow_two_div_rpow_eq_two hβ hE hev v hv, ?_, by norm_num⟩
  rw [wedge_wedgePow_one_wedgePow_one_div_eq hβ hE hev v hv]
  norm_num

end FourOne

section KahlerForm

variable {n : ℕ} (hn : finrank ℂ E = n) (v : Fin (2 * n) → E)
  (hv : (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v ≠ 0)
include hv

/-- For $`\beta = \omega`, the left side $`(\omega^n / \omega^n)^{1 / n}` of the Maclaurin form
inequality is $`1`. -/
theorem wedgePow_kahlerForm_div_rpow_eq_one :
    ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (n : ℝ)) = 1 := by
  rw [div_self hv, Real.one_rpow]

include hn in
/-- For $`\beta = \omega`, the right side $`(\omega^k \land \omega^l / \omega^n)^{1 / k}` of the
Maclaurin form inequality is $`1`, so the inequality is an equality. -/
theorem wedge_wedgePow_kahlerForm_wedgePow_div_rpow_eq_one {k l : ℕ} (hkl : k + l = n) :
    (wedge ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow k)
          ((alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow l)
          (v ∘ Fin.cast (by omega)) /
        (alternatingFormEquiv E 2 (ofComplexModule E).kahlerForm).wedgePow n v) ^
        (1 / (k : ℝ)) = 1 := by
  rw [wedge_wedgePow_wedgePow_div_eq_normalizedEsymm alternatingFormEquiv_kahlerForm_apply_I_smul
      hn hkl v hv, relEigenvalues_alternatingFormEquiv_kahlerForm,
    normalizedEsymm_one_right (by rw [Fintype.card_fin]; omega), Real.one_rpow]

end KahlerForm

end TauCeti.Examples.KahlerMaclaurin
