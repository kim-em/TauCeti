/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
import scripts.DocRoles

set_option doc.verso true

/-!
# The general quadratic equation reduces to Weber's equation (DLMF 12.2.1)

The equation $`w'' + (\alpha z^2 + \beta z + \gamma) w = 0` with $`\alpha \ne 0` (DLMF 12.2.1)
reduces to Weber's equation $`w'' - (z^2/4 + a) w = 0` (DLMF 12.2.2) by an affine change of
variable: if $`s^4 = -4\alpha` and $`f` solves Weber's equation with parameter
$`a = (\beta^2/(4\alpha) - \gamma)/s^2`, then $`z \mapsto f(s (z + \beta/(2\alpha)))` solves 12.2.1
(DLMF §12.2(i)).

## Main results

* {forward}`TauCeti.quadratic_equation_of_weber`: the reduction of DLMF 12.2.1 to DLMF 12.2.2.

## References

* \[DLMF\] _NIST Digital Library of Mathematical Functions_, §12.2(i),
  {url}`https://dlmf.nist.gov/12.2.i`.

The proof is adapted from the lean-DLMF project ({url}`https://github.com/bjbraams/lean-DLMF`), file
[DLMF/ParabolicCylinder/ElementaryProperties.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/ParabolicCylinder/ElementaryProperties.lean).
-/

@[expose] public section

namespace TauCeti

/-- *DLMF 12.2.1 from Weber's equation*: for $`\alpha \ne 0` and $`s^4 = -4\alpha`, if the entire
function {lean}`f` solves $`f''(z) = (z^2/4 + (\beta^2/(4\alpha) - \gamma)/s^2) f(z)` (DLMF 12.2.2),
then $`z \mapsto f(s (z + \beta/(2\alpha)))` solves $`w'' + (\alpha z^2 + \beta z + \gamma) w = 0`.
-/
theorem quadratic_equation_of_weber {α β γ s : ℂ} (hα : α ≠ 0) (hs : s ^ 4 = -4 * α)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hode : ∀ z, deriv^[2] f z = (z ^ 2 / 4 + (β ^ 2 / (4 * α) - γ) / s ^ 2) * f z) (z : ℂ) :
    deriv^[2] (fun z => f (s * (z + β / (2 * α)))) z +
      (α * z ^ 2 + β * z + γ) * f (s * (z + β / (2 * α))) = 0 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hα (by linear_combination hs / 4)
  set t := β / (2 * α) with ht
  clear_value t
  -- Chain rule for the affine substitution, via Mathlib's iterated-derivative API.
  have d2 : deriv^[2] (fun z => f (s * (z + t))) z = s ^ 2 * deriv^[2] f (s * (z + t)) := by
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate,
      iteratedDeriv_comp_add_const 2 (fun x => f (s * x)) t,
      iteratedDeriv_comp_const_mul hf.contDiff s]
  rw [d2, hode]
  have hβ : β = 2 * α * t := by rw [ht]; field_simp
  have hq : s ^ 2 * ((β ^ 2 / (4 * α) - γ) / s ^ 2) = α * t ^ 2 - γ := by
    rw [hβ]
    field_simp
    ring
  linear_combination (z + t) ^ 2 * f (s * (z + t)) / 4 * hs + f (s * (z + t)) * hq +
    z * f (s * (z + t)) * hβ

end TauCeti
