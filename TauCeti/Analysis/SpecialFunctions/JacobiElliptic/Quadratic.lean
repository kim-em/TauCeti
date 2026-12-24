/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Modulus
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.RiemannFormula
import scripts.DocRoles

set_option doc.verso true

/-!
# The quadratic relations of the Jacobian elliptic functions

With {forward_lean (ns := TauCeti)}`k = thetaModulus τ` and
$`k' = \operatorname{thetaComplModulus}(\tau)`, Neville's theta functions satisfy (DLMF 22.6.1,
Whittaker–Watson §22.11)

  $`\theta_s^2 + \theta_c^2 = \theta_n^2`, $`\theta_d^2 + k^2 \theta_s^2 = \theta_n^2`,
  $`\theta_d^2 - k^2 \theta_c^2 = k'^2 \theta_n^2`,

and hence, where $`\theta_n(u|\tau) \ne 0`,

  $`sn^2 + cn^2 = 1`,  $`dn^2 + k^2 sn^2 = 1`,  $`dn^2 - k^2 cn^2 = k'^2`.

They are the quadratic relations of the theta functions at $`\zeta = u/\theta_3^2(0|\tau)`, divided
by theta constants, with Jacobi's derivative formula
$`\theta_1'(0|\tau) = \theta_2(0|\tau) \theta_3(0|\tau) \theta_4(0|\tau)` for the normalization of
$`\theta_s`. The identity $`k^2 + k'^2 = 1` is
{name}`TauCeti.thetaModulus_sq_add_thetaComplModulus_sq`.

The proof follows the source's Jacobi sum-of-squares lemma in the file
DLMF/JacobiElliptic/ElementaryIdentities.lean of lean-DLMF (https://github.com/bjbraams/lean-DLMF),
rewritten for Tau Ceti's Neville thetas.

## Main results

* {forward}`TauCeti.nevilleTheta_sq_add_sq`: the three quadratic relations of the Neville thetas.
* {forward}`TauCeti.jacobiSnTau_sq_add_jacobiCnTau_sq`: $`sn^2 + cn^2 = 1`.
* {forward}`TauCeti.jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq`: $`dn^2 + k^2 sn^2 = 1`.
* {forward}`TauCeti.jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq`:
  $`dn^2 - k^2 cn^2 = k'^2`.

## References

* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §22.11.
* D. F. Lawden, _Elliptic Functions and Applications_, (2.1.9)–(2.1.11).
* NIST _Digital Library of Mathematical Functions_, 22.6.1.
-/

public section

open Complex

namespace TauCeti

/-- *The quadratic relations of Neville's theta functions* (DLMF 22.6.1): with
{forward_lean}`k = thetaModulus τ` and $`k' = \operatorname{thetaComplModulus}(\tau)`,
$`\theta_s^2 + \theta_c^2 = \theta_n^2`, $`\theta_d^2 + k^2 \theta_s^2 = \theta_n^2` and
$`\theta_d^2 - k^2 \theta_c^2 = k'^2 \theta_n^2`. For {lean}`τ.im ≤ 0` all of these are $`0`. -/
theorem nevilleTheta_sq_add_sq (τ u : ℂ) :
    nevilleTheta .s τ u ^ 2 + nevilleTheta .c τ u ^ 2 = nevilleTheta .n τ u ^ 2 ∧
      nevilleTheta .d τ u ^ 2 + thetaModulus τ ^ 2 * nevilleTheta .s τ u ^ 2 =
        nevilleTheta .n τ u ^ 2 ∧
      nevilleTheta .d τ u ^ 2 - thetaModulus τ ^ 2 * nevilleTheta .c τ u ^ 2 =
        thetaComplModulus τ ^ 2 * nevilleTheta .n τ u ^ 2 := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  have h2 := jacobiThetaTwo_zero_ne_zero hτ
  have h3 := jacobiThetaThree_zero_ne_zero hτ
  have h4 := jacobiThetaFour_zero_ne_zero hτ
  set ζ := u / jacobiThetaThree 0 τ ^ 2
  rw [nevilleTheta_s, nevilleTheta_c, nevilleTheta_d, nevilleTheta_n, thetaModulus_def,
    thetaComplModulus_def, deriv_jacobiThetaOne_zero]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination jacobiThetaTwo_sq_mul_jacobiThetaFour_zero_sq ζ τ
  · linear_combination jacobiThetaThree_sq_mul_jacobiThetaFour_zero_sq ζ τ
  · linear_combination -jacobiThetaFour_sq_mul_jacobiThetaFour_zero_sq ζ τ

/-- $`sn^2(u|\tau) + cn^2(u|\tau) = 1` where $`\theta_n(u|\tau) \ne 0` (DLMF 22.6.1). -/
@[simp]
theorem jacobiSnTau_sq_add_jacobiCnTau_sq {τ u : ℂ} (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiSnTau τ u ^ 2 + jacobiCnTau τ u ^ 2 = 1 := by
  have h := (nevilleTheta_sq_add_sq τ u).1
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

/-- $`dn^2(u|\tau) + k^2 sn^2(u|\tau) = 1` where $`\theta_n(u|\tau) \ne 0`, with
{forward_lean}`k = thetaModulus τ` (DLMF 22.6.1). -/
@[simp]
theorem jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq {τ u : ℂ}
    (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ u ^ 2 + thetaModulus τ ^ 2 * jacobiSnTau τ u ^ 2 = 1 := by
  have h := (nevilleTheta_sq_add_sq τ u).2.1
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

/-- $`dn^2(u|\tau) - k^2 cn^2(u|\tau) = k'^2` where $`\theta_n(u|\tau) \ne 0`, with
{forward_lean}`k = thetaModulus τ` and $`k' = \operatorname{thetaComplModulus}(\tau)` (DLMF 22.6.1).
-/
theorem jacobiDnTau_sq_sub_thetaModulus_sq_mul_jacobiCnTau_sq {τ u : ℂ}
    (hu : nevilleTheta .n τ u ≠ 0) :
    jacobiDnTau τ u ^ 2 - thetaModulus τ ^ 2 * jacobiCnTau τ u ^ 2 = thetaComplModulus τ ^ 2 := by
  have h := (nevilleTheta_sq_add_sq τ u).2.2
  simp only [jacobiGlaisherTau_def]
  field_simp
  linear_combination h

end TauCeti
