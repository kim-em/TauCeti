/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Product
public import Mathlib.NumberTheory.ModularForms.DedekindEta
import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.Legendre
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Siegel functions through the Weierstrass $`\sigma` function

For $`r = (r_1, r_2) \in \mathbb{R}^2`, $`\tau` in the upper half-plane, $`q = e^{2\pi i \tau}` and
$`z = r_1 \tau + r_2`, the Siegel function is a multiple of the Weierstrass $`\sigma` function of
the lattice $`\mathbb{Z} \tau + \mathbb{Z}`:

  $`g_r(\tau) = 2\pi i \eta_D(\tau)^2 e^{-\eta(z) z / 2} \sigma(z)`,

where $`\eta_D(\tau) = e^{2\pi i \tau / 24} \prod_{n \ge 1} (1 - q^n)` is the Dedekind eta function
({name}`ModularForm.eta`, {name}`TauCeti.ModularForm.eta_eq_exp_mul_tprod`), so that
$`\eta_D(\tau)^2 = e^{\pi i \tau / 6} \prod_{n \ge 1} (1 - q^n)^2`, and
$`\eta(z) = r_1 \eta(\tau) + r_2 \eta(1)` is the $`\mathbb{R}`-linear extension of the quasi-period
map. It follows from the product defining $`g_r`
({name}`TauCeti.ModularForm.siegelFunction_eq_qTheta`), the product formula for $`\sigma`
({name}`UpperHalfPlane.weierstrassSigma_periodPair_eq_qTheta`) and Legendre's relation
$`\eta(\tau) = \tau \eta(1) - 2\pi i` ({name}`UpperHalfPlane.quasiPeriod_ω₁_periodPair`).

## Main results

* {forward}`TauCeti.ModularForm.siegelFunction_eq_weierstrassSigma`: the Siegel function in terms of
  $`\sigma`.

## References

* D. Kubert and S. Lang, _Modular Units_ (Klein forms and Siegel functions).
-/

public section

open Complex
open scoped Real UpperHalfPlane ModularForm

namespace TauCeti.ModularForm

/-- *The Siegel function through the Weierstrass $`\sigma` function.* For
$`r = (r_1, r_2) \in \mathbb{R}^2`, {lean}`τ` in the upper half-plane, $`q = e^{2\pi i \tau}` and
$`z = r_1 \tau + r_2`, $`g_r(\tau) = 2\pi i \eta_D(\tau)^2 e^{-\eta(z) z / 2} \sigma(z)`, where
$`\eta_D` is the Dedekind eta function, $`\sigma` is the Weierstrass sigma function of
$`\mathbb{Z} \tau + \mathbb{Z}` and $`\eta(z) = r_1 \eta(\tau) + r_2 \eta(1)` extends its
quasi-period map $`\mathbb{R}`-linearly. -/
theorem siegelFunction_eq_weierstrassSigma (r : Fin 2 → ℝ) (τ : ℍ) :
    siegelFunction r τ = 2 * π * I * η τ ^ 2 *
      cexp (-(((r 0 : ℂ) * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₁_mem_lattice⟩ +
        (r 1 : ℂ) * τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩) *
          ((r 0 : ℂ) * τ + r 1) / 2)) *
      τ.periodPair.weierstrassSigma ((r 0 : ℂ) * τ + r 1) := by
  have h6 : cexp (2 * π * I * τ / 24) ^ 2 = cexp (π * I * τ / 6) := by
    rw [← exp_natCast_mul]
    ring_nf
  rw [eta_eq_exp_mul_tprod, mul_pow, h6]
  rw [siegelFunction_eq_qTheta, UpperHalfPlane.weierstrassSigma_periodPair_eq_qTheta,
    UpperHalfPlane.quasiPeriod_ω₁_periodPair, bernoulliFun_two]
  set e := τ.periodPair.quasiPeriod ⟨_, τ.periodPair.ω₂_mem_lattice⟩
  have hE := TauCeti.tprod_one_sub_pow_ne_zero (UpperHalfPlane.norm_exp_two_pi_I_lt_one τ)
  -- the exponents agree by Legendre's relation, already used to rewrite `η(τ)`
  have key : cexp (π * I * ((r 0 ^ 2 - r 0 + 6⁻¹ : ℝ) : ℂ) * τ) * cexp (π * I * r 1 * (r 0 - 1)) =
      cexp (π * I * τ / 6) * cexp (-((r 0 * (τ * e - 2 * π * I) + r 1 * e) *
        (r 0 * τ + r 1) / 2)) * cexp (e * (r 0 * τ + r 1) ^ 2 / 2 - π * I * (r 0 * τ + r 1)) := by
    simp only [← exp_add]
    congr 1
    push_cast
    ring
  have hk (c d x : ℂ) : 2 * π * I * (c * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2) * d *
      (x / (-(2 * π * I) * (∏' n : ℕ, (1 - cexp (2 * π * I * τ) ^ (n + 1))) ^ 2)) =
        -(c * d * x) := by
    field_simp
  rw [hk]
  linear_combination (-TauCeti.qTheta (cexp (2 * π * I * τ))
    (cexp (2 * π * I * (r 0 * τ + r 1)))) * key

end TauCeti.ModularForm
