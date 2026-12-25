/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Pi
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
import scripts.DocRoles

set_option doc.verso true

/-!
# The radial majorant $`(1 + \log^2 |z|)^{-1}` for the multiplicative Haar measure of
$`\mathbb{C}^x`

The multiplicative Haar measure $`2 dx dy / (x^2 + y^2)` of $`\mathbb{C}^x`
({name}`TauCeti.complexMultHaar`) has image $`4\pi dt / t` under $`z \mapsto |z|`
({name}`TauCeti.map_norm_complexMultHaar`). The radial profile of $`(1 + \log^2 |z|)^{-1}` is
$`(1 + \log^2 t)^{-1}`; absorbing $`dt / t` into the integrand gives Mathlib's log-Cauchy density
$`(t (1 + \log^2 t))^{-1}` against $`dt` on $`(0, \infty)`, of total mass $`\pi`
({name}`integral_Ioi_zero_inv_mul_one_add_log_sq`), so
$`\int (1 + \log^2 |z|)^{-1} 2 dx dy / (x^2 + y^2) = 4\pi^2`. For a finite type $`\Phi`, the product
$`a \mapsto \prod_{\tau} (1 + \log^2 |a_{\tau}|)^{-1}` is therefore integrable on
$`\mathbb{C}^{\Phi}` for the product of the measures $`2 dx dy / (x^2 + y^2)`
({forward}`TauCeti.integrable_prod_inv_one_add_log_sq`), with integral $`(4\pi^2)^{\#\Phi}`
({forward}`TauCeti.integral_prod_inv_one_add_log_sq`). That product measure is carried by the units
$`(\mathbb{C}^{\Phi})^x = (\mathbb{C}^x)^{\Phi}` ({name}`TauCeti.ae_isUnit_pi_complexMultHaar`), and
on $`(\mathbb{C}^x)^{\Phi}` itself, for the product of the Haar measures
{name}`TauCeti.complexUnitsMultHaar`, the same product is integrable
({forward}`TauCeti.integrable_prod_inv_one_add_log_sq_units`).

## Main results

* {forward}`TauCeti.integral_inv_one_add_log_sq_complexMultHaar`:
  $`\int (1 + \log^2 |z|)^{-1} = 4\pi^2`.
* {forward}`TauCeti.integrable_prod_inv_one_add_log_sq`:
  $`a \mapsto \prod_{\tau} (1 + \log^2 |a_{\tau}|)^{-1}` is integrable on $`\mathbb{C}^{\Phi}` for
  the product of the measures $`2 dx dy / (x^2 + y^2)`.
* {forward}`TauCeti.integrable_prod_inv_one_add_log_sq_units`: the same on $`(\mathbb{C}^x)^{\Phi}`
  for the product of the Haar measures of $`\mathbb{C}^x`.

## References

* The statement {forward}`TauCeti.integrable_prod_inv_one_add_log_sq` is
  [New.integrable_prod_inv_one_add_log_sq][PrincipalIdeles-49] of
  [Lib/SiegelWeil/Tower/PrincipalIdeles.lean][PrincipalIdeles] in the folder grh of
  https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207.

[PrincipalIdeles]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean
[PrincipalIdeles-49]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/PrincipalIdeles.lean#L49
-/

public section

open MeasureTheory Measure Set
open scoped Real

namespace TauCeti

/-! ### The majorant $`(1 + \log^2 |z|)^{-1}` -/

/-- $`z \mapsto (1 + \log^2 |z|)^{-1}` is integrable against $`2 dx dy / (x^2 + y^2)`: its radial
profile $`(1 + \log^2 t)^{-1}` against $`dt / t` is Mathlib's log-Cauchy density
$`(t (1 + \log^2 t))^{-1}` against $`dt` on $`(0, \infty)`. -/
theorem integrable_inv_one_add_log_sq_complexMultHaar :
    Integrable (fun z : ℂ ↦ (1 + Real.log ‖z‖ ^ 2)⁻¹) complexMultHaar := by
  refine (integrable_complexMultHaar_comp_norm_iff (h := fun t ↦ (1 + Real.log t ^ 2)⁻¹)).2
    (integrable_multHaar_iff.2 ?_)
  simpa only [one_mul, mul_inv, smul_eq_mul] using
    integrableOn_Ioi_zero_inv_mul_one_add_log_sq one_ne_zero

/-- $`\int (1 + \log^2 |z|)^{-1} 2 dx dy / (x^2 + y^2) = 4\pi^2`: the radial profile has mass $`\pi`
against $`dt / t` (Mathlib's {name}`integral_Ioi_zero_inv_mul_one_add_log_sq`). -/
theorem integral_inv_one_add_log_sq_complexMultHaar :
    ∫ z : ℂ, (1 + Real.log ‖z‖ ^ 2)⁻¹ ∂complexMultHaar = 4 * π ^ 2 := by
  have hπ : ∫ t in Ioi 0, t⁻¹ • (1 + Real.log t ^ 2)⁻¹ = π := by
    simpa only [one_mul, mul_inv, smul_eq_mul, abs_one, div_one] using
      integral_Ioi_zero_inv_mul_one_add_log_sq 1
  rw [integral_complexMultHaar_comp_norm fun t ↦ (1 + Real.log t ^ 2)⁻¹,
    integral_multHaar_eq_setIntegral, hπ, smul_eq_mul]
  ring

/-! ### Products over a finite set of complex places -/

variable {Φ : Type*} [Fintype Φ]

/-- *The majorant $`\prod_{\tau} (1 + \log^2 |a_{\tau}|)^{-1}` is integrable* on
$`\mathbb{C}^{\Phi}` for the product of the measures $`2 dx dy / (x^2 + y^2)`, that is, for Haar
measure on $`(\mathbb{C}^x)^{\Phi}` ({name}`TauCeti.ae_isUnit_pi_complexMultHaar`). -/
theorem integrable_prod_inv_one_add_log_sq :
    Integrable (fun a : Φ → ℂ ↦ ∏ τ, (1 + Real.log ‖a τ‖ ^ 2)⁻¹)
      (Measure.pi fun _ : Φ ↦ complexMultHaar) :=
  Integrable.fintype_prod fun _ ↦ integrable_inv_one_add_log_sq_complexMultHaar

/-- *The majorant $`\prod_{\tau} (1 + \log^2 |a_{\tau}|)^{-1}` is integrable on
$`(\mathbb{C}^x)^{\Phi}`* for the product of the Haar measures {name}`TauCeti.complexUnitsMultHaar`
of the factors. -/
theorem integrable_prod_inv_one_add_log_sq_units :
    Integrable (fun a : Φ → ℂˣ ↦ ∏ τ, (1 + Real.log ‖(a τ : ℂ)‖ ^ 2)⁻¹)
      (Measure.pi fun _ : Φ ↦ complexUnitsMultHaar) :=
  Integrable.fintype_prod fun _ ↦
    integrable_complexUnitsMultHaar_iff.2 integrable_inv_one_add_log_sq_complexMultHaar

/-- The integral of $`\prod_{\tau} (1 + \log^2 |a_{\tau}|)^{-1}` on $`\mathbb{C}^{\Phi}` for the
product of the measures $`2 dx dy / (x^2 + y^2)` is $`(4\pi^2)^{\#\Phi}`. -/
theorem integral_prod_inv_one_add_log_sq :
    ∫ a : Φ → ℂ, ∏ τ, (1 + Real.log ‖a τ‖ ^ 2)⁻¹ ∂(Measure.pi fun _ : Φ ↦ complexMultHaar) =
      (4 * π ^ 2) ^ Fintype.card Φ := by
  rw [integral_fintype_prod_eq_pow fun z : ℂ ↦ (1 + Real.log ‖z‖ ^ 2)⁻¹,
    integral_inv_one_add_log_sq_complexMultHaar]

end TauCeti
