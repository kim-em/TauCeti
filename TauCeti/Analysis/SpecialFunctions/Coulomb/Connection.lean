/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
public import TauCeti.Analysis.SpecialFunctions.Coulomb.Wave
import scripts.DocRoles

set_option doc.verso true

/-!
# The regular Coulomb wave through the regular Coulomb function

The regular Coulomb wave $`F_{\mathcal{l}}(\eta, \rho)` of DLMF §33.2 and the regular Coulomb
function $`f(\varepsilon, \ell; r)` of DLMF §33.14 are connected by (DLMF 33.16.1)

$`F_{\ell}(\eta, \rho) = (2\ell + 1)!\, C_{\ell}(\eta) / (-2\eta)^{\ell+1} \cdot f(1/\eta^2, \ell; -\eta\rho)`,
for $`\eta \ne 0`.

Both sides are Kummer formulas with the same function
$`\mathbf{M}(\ell + 1 + i\eta, 2\ell + 2, -2i\rho)`: the Kummer form of
$`f(\varepsilon, \ell; \cdot)` at $`\varepsilon = 1/\eta^2` and the root $`\kappa = -i\eta` of
$`\varepsilon\kappa^2 = -1` has argument $`2r/\kappa = -2i\rho` and exponential
$`e^{-r/\kappa} = e^{i\rho}` at $`r = -\eta\rho`. The identity holds for the entire extensions in
the radius, so it is stated first at complex radius.

## Main results

* {forward}`TauCeti.coulombFComplex_eq_pow_mul_coulombEnergyFReduced`: the identity for the entire
  extensions, at every complex radius.
* {forward}`TauCeti.coulombF_eq_coulombEnergyF`: DLMF 33.16.1, for $`\eta \ne 0` and every real
  $`\rho`.

## References

* NIST Digital Library of Mathematical Functions, [33.16.1](https://dlmf.nist.gov/33.16.E1).
-/

public section

noncomputable section

open Complex
open scoped Nat

namespace TauCeti

/-- $`\kappa = -i\eta` is a root of $`\varepsilon\kappa^2 = -1` at $`\varepsilon = 1/\eta^2`. -/
private theorem inv_sq_mul_neg_mul_I_sq {η : ℝ} (hη : η ≠ 0) :
    (((1 / η ^ 2 : ℝ)) : ℂ) * (-(η : ℂ) * I) ^ 2 = -1 := by
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  push_cast
  field_simp
  linear_combination I_sq

/-- *DLMF 33.16.1 for the entire extensions*: for $`\eta \ne 0` and every complex {lean}`z`, the
entire regular wave is
$`F_{\ell}(\eta, z) = (2\ell + 1)!\, C_{\ell}(\eta)/(-2\eta)^{\ell+1} \cdot \Phi(-\eta z)`, where
$`\Phi(w) = w^{\mathcal{l}+1} \psi(w)` is the entire extension of $`f(1/\eta^2, \ell; \cdot)`. -/
theorem coulombFComplex_eq_pow_mul_coulombEnergyFReduced (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (z : ℂ) :
    coulombFComplex ℓ η z =
      ((2 * ℓ + 1)! : ℂ) * coulombC ℓ η / (-2 * (η : ℂ)) ^ (ℓ + 1) *
        ((-(η : ℂ) * z) ^ (ℓ + 1) * coulombEnergyFReduced (1 / η ^ 2) ℓ (-(η : ℂ) * z)) := by
  have hη' : (η : ℂ) ≠ 0 := ofReal_ne_zero.2 hη
  rw [coulombEnergyFReduced_eq_kummer (inv_sq_mul_neg_mul_I_sq hη), coulombFComplex_def,
    show (ℓ : ℂ) + 1 - -(η : ℂ) * I = (ℓ : ℂ) + 1 + (η : ℂ) * I by ring,
    show 2 * (-(η : ℂ) * z) / (-(η : ℂ) * I) = -2 * z * I by
      field_simp; linear_combination z * I_sq,
    show -(-(η : ℂ) * z) / (-(η : ℂ) * I) = z * I by
      field_simp; linear_combination -z * I_sq]
  -- The powers: `(−ηz)^{ℓ+1} 2^{ℓ+1} = (−2η)^{ℓ+1} z^{ℓ+1}`.
  have hp : (-(η : ℂ) * z) ^ (ℓ + 1) * 2 ^ (ℓ + 1) = (-2 * (η : ℂ)) ^ (ℓ + 1) * z ^ (ℓ + 1) := by
    rw [← mul_pow, ← mul_pow]
    ring
  have h2 : (-2 * (η : ℂ)) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ (by simpa using hη')
  rw [div_mul_eq_mul_div, eq_div_iff h2]
  linear_combination (-((2 * ℓ + 1)! : ℂ) * coulombC ℓ η * cexp (z * I) *
    regularizedHGFun {(ℓ : ℂ) + 1 + (η : ℂ) * I} {2 * (ℓ : ℂ) + 2} (-2 * z * I)) * hp

/-- *The regular Coulomb wave through $`f`* (DLMF 33.16.1): for $`\eta \ne 0` and every real
{lean}`ρ`,
$`F_{\ell}(\eta, \rho) = (2\ell + 1)!\, C_{\ell}(\eta)/(-2\eta)^{\ell+1} \cdot f(1/\eta^2, \ell; -\eta\rho)`.
-/
theorem coulombF_eq_coulombEnergyF (ℓ : ℕ) {η : ℝ} (hη : η ≠ 0) (ρ : ℝ) :
    coulombF ℓ η ρ =
      (((2 * ℓ + 1)! * coulombC ℓ η / (-2 * η) ^ (ℓ + 1) *
        coulombEnergyF (1 / η ^ 2) ℓ (-η * ρ) : ℝ) : ℂ) := by
  rw [← coulombFComplex_ofReal, coulombFComplex_eq_pow_mul_coulombEnergyFReduced ℓ hη,
    ofReal_mul, ofReal_coulombEnergyF]
  push_cast
  ring

end TauCeti
