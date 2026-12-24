/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.Regularized
public import TauCeti.Analysis.SpecialFunctions.Whittaker.W
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Relations
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Recurrences and derivatives of Whittaker's functions

Write
$`\mathbf{M}_{\kappa,\mu}(z) = e^{-z/2} z^{\frac{1}{2}+\mu} \mathbf{M}(\frac{1}{2} + \mu - \kappa, 1 + 2\mu, z)`
for the regularized Whittaker function ({name}`Complex.regularizedWhittakerM`),
$`M_{\kappa,\mu}(z) = \Gamma(1 + 2\mu) \mathbf{M}_{\kappa,\mu}(z)` for Whittaker's function of the
first kind ({name}`Complex.whittakerM`) and
$`W_{\kappa,\mu}(z) = e^{-z/2} z^{\frac{1}{2}+\mu} U(\frac{1}{2} + \mu - \kappa, 1 + 2\mu, z)` for
Whittaker's function of the second kind ({name}`Complex.whittakerW`), with principal powers. This
file proves the contiguous relations DLMF 13.15.1–13.15.14 and the derivative formulas DLMF
13.15.15–13.15.26.

The relations for $`\mathbf{M}_{\kappa,\mu}` hold for all complex $`\kappa`, $`\mu`, $`z` (at
$`z = 0` every term vanishes); the relations DLMF 13.15.1–13.15.7 for $`M_{\kappa,\mu}` follow with
the factors $`\Gamma(1 + 2\mu + 1) = (1 + 2\mu) \Gamma(1 + 2\mu)` and
$`\Gamma(1 + 2\mu) = 2\mu \Gamma(2\mu)`, under the hypotheses $`1 + 2\mu \ne 0` or $`\mu \ne 0`
where such a factor occurs. The relations for $`W_{\kappa,\mu}` hold for $`z \ne 0`. All of them are
the contiguous relations of Kummer's $`\mathbf{M}` (DLMF 13.3.1–13.3.6) and of Tricomi's $`U` (DLMF
13.3.8–13.3.11) multiplied by the prefactor $`e^{-z/2} z^{\frac{1}{2}+\mu}`. The derivative formulas
are stated for $`\mathbf{M}_{\kappa,\mu}`, for all complex $`\kappa`, $`\mu` and $`z` in the slit
plane ($`z \ne 0` for DLMF 13.15.16 and 13.15.19, where the powers cancel), where the operator
$`(z d/dz z)^n` is the $`n`-th iterate of $`g \mapsto (z \mapsto z (d/dz)(z g(z)))`; they are the
derivative formulas DLMF 13.3.16–13.3.21 of $`\mathbf{M}` read through the same prefactor. The
derivative formulas DLMF 13.15.21–13.15.26 for $`W_{\kappa,\mu}` hold on the slit plane, where $`U`
is holomorphic, and are the formulas DLMF 13.3.23–13.3.28 of $`U` read through the prefactor.

## Main results

* {forward}`Complex.regularizedWhittakerM_contiguous_kappa` (DLMF 13.15.1),
  {forward}`Complex.regularizedWhittakerM_contiguous_diagonal` (13.15.2),
  {forward}`Complex.regularizedWhittakerM_contiguous_mu_add_half` (13.15.3),
  {forward}`Complex.regularizedWhittakerM_contiguous_mu_sub_half` (13.15.4),
  {forward}`Complex.regularizedWhittakerM_contiguous_kappa_sub_half` (13.15.5),
  {forward}`Complex.regularizedWhittakerM_contiguous_antidiagonal` (13.15.6),
  {forward}`Complex.regularizedWhittakerM_contiguous_kappa_add_half` (13.15.7): the recurrences for
  $`\mathbf{M}_{\kappa,\mu}`, and {forward}`Complex.whittakerM_contiguous_kappa` through
  {forward}`Complex.whittakerM_contiguous_kappa_add_half`: the same relations for $`M_{\kappa,\mu}`.
* {forward}`Complex.whittakerW_contiguous_mu_add_half` (13.15.8),
  {forward}`Complex.whittakerW_contiguous_mu_sub_half` (13.15.9),
  {forward}`Complex.whittakerW_contiguous_kappa_add_half` (13.15.10),
  {forward}`Complex.whittakerW_contiguous_kappa` (13.15.11),
  {forward}`Complex.whittakerW_contiguous_kappa_sub_half` (13.15.12),
  {forward}`Complex.whittakerW_contiguous_diagonal` (13.15.13),
  {forward}`Complex.whittakerW_contiguous_antidiagonal` (13.15.14): the recurrences for
  $`W_{\kappa,\mu}`.
* {forward}`Complex.iteratedDeriv_exp_mul_cpow_sub_half_mul_regularizedWhittakerM` (13.15.15),
  {forward}`Complex.iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_regularizedWhittakerM` (13.15.16),
  {forward}`Complex.iterate_mul_deriv_mul_exp_mul_cpow_mul_regularizedWhittakerM` (13.15.17),
  {forward}`Complex.iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_regularizedWhittakerM` (13.15.18),
  {forward}`Complex.iteratedDeriv_exp_neg_mul_cpow_neg_sub_half_mul_regularizedWhittakerM`
  (13.15.19), {forward}`Complex.iterate_mul_deriv_mul_exp_neg_mul_cpow_mul_regularizedWhittakerM`
  (13.15.20): the derivative formulas for $`\mathbf{M}_{\kappa,\mu}`.
* {forward}`Complex.iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_whittakerW` (13.15.21),
  {forward}`Complex.iteratedDeriv_exp_mul_cpow_sub_half_mul_whittakerW` (13.15.22),
  {forward}`Complex.iterate_mul_deriv_mul_exp_mul_cpow_mul_whittakerW` (13.15.23),
  {forward}`Complex.iteratedDeriv_exp_neg_mul_cpow_neg_sub_half_mul_whittakerW` (13.15.24),
  {forward}`Complex.iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_whittakerW` (13.15.25),
  {forward}`Complex.iterate_mul_deriv_mul_exp_neg_mul_cpow_mul_whittakerW` (13.15.26): the
  derivative formulas for $`W_{\kappa,\mu}`.

## References

* NIST Digital Library of Mathematical Functions, §13.15, {url}`https://dlmf.nist.gov/13.15`.
* H. Buchholz, _The Confluent Hypergeometric Function_, Springer, 1969, §3.6, pp. 46–47, and
  §5.6, pp. 80–82.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, §§7.2.1–7.2.2, pp. 301–304.

The statements and the reduction to the relations of $`\mathbf{M}` and $`U` are adapted from B.
Braams, lean-DLMF ({url}`https://github.com/bjbraams/lean-DLMF`), files
[DLMF/Confluent/Recurrence/TricomiDerivatives.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Confluent/Recurrence/TricomiDerivatives.lean)
({forward (full := Complex.whittakerM_contiguous_kappa)}`whittakerM_contiguous_kappa`, the source's
$`\mu`-relation for $`M`, the source's shift relation for $`M`, the source's half-step relation for
$`M`, the source's mixed relation for $`M`, the source's raising relation for $`M`, the source's
shifted raising relation for $`M`, the source's raising relation for $`W`, the source's lowering
relation for $`W`, the source's $`\mu`-relation for $`W`) and
[DLMF/Confluent/Recurrence/Derivatives.lean](https://github.com/bjbraams/lean-DLMF/blob/main/DLMF/Confluent/Recurrence/Derivatives.lean)
({forward (full := Complex.whittakerW_contiguous_kappa)}`whittakerW_contiguous_kappa`, the source's
mixed relation for $`W`, the source's sum relation for $`W`, the source's difference relation for
$`W`, the source's $`n`-th derivative formula with $`e^{z/2}` for $`M`, its variant with $`-\mu`,
the source's $`(z\, d/dz\, z)^n` formula for $`M`, the source's $`n`-th derivative formula with
$`e^{-z/2}` for $`M`, its variant with $`-\mu` and $`e^{-z/2}`, the source's $`(z\, d/dz\, z)^n`
formula with $`e^{-z/2}` for $`M`), where the relations for $`M_{\kappa,\mu}` are stated for the
unregularized function with $`2\mu \notin \{0, -1, \ldots\}`.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Complex

/-! ### Rewriting the Whittaker functions at shifted parameters -/

/-- $`\mathbf{M}_{\kappa,\mu}(z)` with its parameters and its power given in a prescribed form. -/
private theorem regularizedWhittakerM_eq_of_eq (κ μ z : ℂ) {a b p : ℂ} (ha : 1 / 2 + μ - κ = a)
    (hb : 1 + 2 * μ = b) (hp : z ^ (1 / 2 + μ) = p) :
    regularizedWhittakerM κ μ z = cexp (-z / 2) * p * regularizedHGFun {a} {b} z := by
  rw [regularizedWhittakerM_def, ha, hb, hp]

/-- $`W_{\kappa,\mu}(z)` with its parameters and its power given in a prescribed form. -/
private theorem whittakerW_eq_of_eq (κ μ z : ℂ) {a b p : ℂ} (ha : 1 / 2 + μ - κ = a)
    (hb : 1 + 2 * μ = b) (hp : z ^ (1 / 2 + μ) = p) :
    whittakerW κ μ z = cexp (-z / 2) * p * kummerU a b z := by
  rw [whittakerW_def, ha, hb, hp]

/-! ### The power $`z^{\frac{1}{2} + \mu}` and the factor $`\Gamma(1 + 2\mu)` at shifted orders -/

/-- The power $`z^{\frac{1}{2} + \mu}` of the prefactor is $`z^{\mu} \sqrt{z}`, for $`z \ne 0`. -/
private theorem cpow_one_half_add {z : ℂ} (hz : z ≠ 0) (μ : ℂ) :
    z ^ (1 / 2 + μ) = z ^ μ * z ^ (1 / 2 : ℂ) :=
  (cpow_add _ _ hz).trans (mul_comm _ _)

/-- At order $`\mu + \frac{1}{2}` the power $`z^{\frac{1}{2} + \mu}` of the prefactor becomes
$`z^{\mu} z`, for $`z \ne 0`.
-/
private theorem cpow_one_half_add_add_half {z : ℂ} (hz : z ≠ 0) (μ : ℂ) :
    z ^ (1 / 2 + (μ + 1 / 2)) = z ^ μ * z := by
  rw [← TauCeti.cpow_add_one_of_ne_zero hz]
  ring_nf

/-- At order $`\mu - \frac{1}{2}` the power $`z^{\frac{1}{2} + \mu}` of the prefactor becomes
$`z^{\mu}`. -/
private theorem cpow_one_half_add_sub_half (z μ : ℂ) : z ^ (1 / 2 + (μ - 1 / 2)) = z ^ μ := by
  rw [add_sub_cancel]

/-- At order $`\mu + \frac{1}{2}` the factor $`\Gamma(1 + 2\mu)` becomes
$`(1 + 2\mu) \Gamma(1 + 2\mu)`, for $`1 + 2\mu \ne 0`. -/
private theorem Gamma_one_add_two_mul_add_half {μ : ℂ} (hμ : 1 + 2 * μ ≠ 0) :
    Gamma (1 + 2 * (μ + 1 / 2)) = (1 + 2 * μ) * Gamma (1 + 2 * μ) := by
  rw [← Gamma_add_one _ hμ]
  ring_nf

/-- The factor $`\Gamma(1 + 2\mu)` is $`2\mu` times its value $`\Gamma(1 + 2(\mu - \frac{1}{2}))` at
order $`\mu - \frac{1}{2}`, for $`\mu \ne 0`. -/
private theorem Gamma_one_add_two_mul_eq {μ : ℂ} (hμ : μ ≠ 0) :
    Gamma (1 + 2 * μ) = 2 * μ * Gamma (1 + 2 * (μ - 1 / 2)) := by
  rw [add_comm, Gamma_add_one _ (mul_ne_zero two_ne_zero hμ)]
  congr 2
  ring

/-! ### Recurrences for the regularized function $`\mathbf{M}_{\kappa,\mu}` -/

/-- *DLMF 13.15.1* for the regularized function:
$`(\kappa - \mu - \frac{1}{2}) \mathbf{M}_{\kappa-1,\mu}(z) + (z - 2\kappa) \mathbf{M}_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) \mathbf{M}_{\kappa+1,\mu}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_kappa (κ μ z : ℂ) :
    (κ - μ - 1 / 2) * regularizedWhittakerM (κ - 1) μ z +
      (z - 2 * κ) * regularizedWhittakerM κ μ z +
      (κ + μ + 1 / 2) * regularizedWhittakerM (κ + 1) μ z = 0 := by
  rw [regularizedWhittakerM_eq_of_eq (κ - 1) μ z (a := 1 / 2 + μ - κ + 1) (by ring) rfl rfl,
    regularizedWhittakerM_eq_of_eq κ μ z rfl rfl rfl,
    regularizedWhittakerM_eq_of_eq (κ + 1) μ z (a := 1 / 2 + μ - κ - 1) (by ring) rfl rfl]
  linear_combination cexp (-z / 2) * z ^ (1 / 2 + μ) *
    regularizedHGFun_singleton_contiguous_upper (1 / 2 + μ - κ) (1 + 2 * μ) z

/-- *DLMF 13.15.2* for the regularized function:
$`\sqrt{z} \mathbf{M}_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - (z + 2\mu) \mathbf{M}_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) \sqrt{z} \mathbf{M}_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_diagonal (κ μ z : ℂ) :
    z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ - 1 / 2) (μ - 1 / 2) z -
      (z + 2 * μ) * regularizedWhittakerM κ μ z +
      (κ + μ + 1 / 2) * z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 1 + 2 * μ - 1) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 1 + 2 * μ + 1) (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h := regularizedHGFun_singleton_contiguous_lower (1 / 2 + μ - κ) (1 + 2 * μ) z
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) * h

/-- *DLMF 13.15.3* for the regularized function:
$`(\kappa - \mu - \frac{1}{2}) \mathbf{M}_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) + \sqrt{z} \mathbf{M}_{\kappa,\mu}(z) - (\kappa + \mu + \frac{1}{2}) \mathbf{M}_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_mu_add_half (κ μ z : ℂ) :
    (κ - μ - 1 / 2) * regularizedWhittakerM (κ - 1 / 2) (μ + 1 / 2) z +
      z ^ (1 / 2 : ℂ) * regularizedWhittakerM κ μ z -
      (κ + μ + 1 / 2) * regularizedWhittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1)
      (b := 1 + 2 * μ + 1) (by ring) (by ring) (cpow_one_half_add_add_half hz μ),
    regularizedWhittakerM_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 1 + 2 * μ + 1) (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h := regularizedHGFun_singleton_eq_sub_mul_add_mul (1 / 2 + μ - κ) (1 + 2 * μ) z
  linear_combination cexp (-z / 2) * z ^ μ * z * h +
    cexp (-z / 2) * z ^ μ * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z *
      cpow_half_mul_self z

/-- *DLMF 13.15.4* for the regularized function:
$`\mathbf{M}_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - \mathbf{M}_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) - \sqrt{z} \mathbf{M}_{\kappa,\mu}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_mu_sub_half (κ μ z : ℂ) :
    regularizedWhittakerM (κ - 1 / 2) (μ - 1 / 2) z -
      regularizedWhittakerM (κ + 1 / 2) (μ - 1 / 2) z -
      z ^ (1 / 2 : ℂ) * regularizedWhittakerM κ μ z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 1 + 2 * μ - 1) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1)
      (b := 1 + 2 * μ - 1) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ)]
  have h := regularizedHGFun_add_one_singleton_sub (1 / 2 + μ - κ - 1) (1 + 2 * μ - 1) z
  rw [sub_add_cancel, sub_add_cancel] at h
  linear_combination cexp (-z / 2) * z ^ μ * h -
    cexp (-z / 2) * z ^ μ * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} z *
      cpow_half_mul_self z

/-- *DLMF 13.15.5* for the regularized function:
$`2\mu \mathbf{M}_{\kappa,\mu}(z) - \sqrt{z} \mathbf{M}_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - (\kappa - \mu - \frac{1}{2}) \sqrt{z} \mathbf{M}_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_kappa_sub_half (κ μ z : ℂ) :
    2 * μ * regularizedWhittakerM κ μ z -
      z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ - 1 / 2) (μ - 1 / 2) z -
      (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ - 1 / 2) (μ + 1 / 2) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq κ μ z rfl (b := 2 * μ + 1) (by ring) (cpow_one_half_add hz μ),
    regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 2 * μ) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1)
      (b := 2 * μ + 2) (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h := regularizedHGFun_singleton_sub_mul (1 / 2 + μ - κ) (2 * μ) z
  linear_combination -(cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ)) * h

/-- *DLMF 13.15.6* for the regularized function:
$`\sqrt{z} \mathbf{M}_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) + (z - 2\mu) \mathbf{M}_{\kappa,\mu}(z) + (\kappa - \mu - \frac{1}{2}) \sqrt{z} \mathbf{M}_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_antidiagonal (κ μ z : ℂ) :
    z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ + 1 / 2) (μ - 1 / 2) z +
      (z - 2 * μ) * regularizedWhittakerM κ μ z +
      (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ - 1 / 2) (μ + 1 / 2) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1)
      (b := 2 * μ) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq κ μ z rfl (b := 2 * μ + 1) (by ring) (cpow_one_half_add hz μ),
    regularizedWhittakerM_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1)
      (b := 2 * μ + 2) (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h₁ := regularizedHGFun_add_one_singleton_sub (1 / 2 + μ - κ - 1) (2 * μ) z
  have h₂ := regularizedHGFun_singleton_sub_mul (1 / 2 + μ - κ) (2 * μ) z
  rw [sub_add_cancel] at h₁
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) * (h₂ - h₁)

/-- *DLMF 13.15.7* for the regularized function:
$`\sqrt{z} \mathbf{M}_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) - 2\mu \mathbf{M}_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) \sqrt{z} \mathbf{M}_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and {lean}`z`. -/
theorem regularizedWhittakerM_contiguous_kappa_add_half (κ μ z : ℂ) :
    z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ + 1 / 2) (μ - 1 / 2) z -
      2 * μ * regularizedWhittakerM κ μ z +
      (κ + μ + 1 / 2) * z ^ (1 / 2 : ℂ) * regularizedWhittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [regularizedWhittakerM_zero_right]
  rw [regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1)
      (b := 1 + 2 * μ - 1) (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    regularizedWhittakerM_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    regularizedWhittakerM_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ)
      (b := 1 + 2 * μ + 1) (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h₁ := regularizedHGFun_add_one_singleton_sub (1 / 2 + μ - κ - 1) (1 + 2 * μ - 1) z
  have h₂ := regularizedHGFun_singleton_contiguous_lower (1 / 2 + μ - κ) (1 + 2 * μ) z
  rw [sub_add_cancel, sub_add_cancel] at h₁
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) * (h₂ - h₁)

/-! ### Recurrences for $`M_{\kappa,\mu}` -/

/-- *DLMF 13.15.1*:
$`(\kappa - \mu - \frac{1}{2}) M_{\kappa-1,\mu}(z) + (z - 2\kappa) M_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) M_{\kappa+1,\mu}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ`, {lean}`z`. -/
theorem whittakerM_contiguous_kappa (κ μ z : ℂ) :
    (κ - μ - 1 / 2) * whittakerM (κ - 1) μ z + (z - 2 * κ) * whittakerM κ μ z +
      (κ + μ + 1 / 2) * whittakerM (κ + 1) μ z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM]
  linear_combination Gamma (1 + 2 * μ) * regularizedWhittakerM_contiguous_kappa κ μ z

/-- *DLMF 13.15.2*:
$`2\mu (1 + 2\mu) \sqrt{z} M_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - (z + 2\mu)(1 + 2\mu) M_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) \sqrt{z} M_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for $`\mu \ne 0`, $`1 + 2\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_diagonal (κ : ℂ) {μ : ℂ} (hμ₀ : μ ≠ 0) (hμ₁ : 1 + 2 * μ ≠ 0)
    (z : ℂ) :
    2 * μ * (1 + 2 * μ) * z ^ (1 / 2 : ℂ) * whittakerM (κ - 1 / 2) (μ - 1 / 2) z -
      (z + 2 * μ) * (1 + 2 * μ) * whittakerM κ μ z +
      (κ + μ + 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM, Gamma_one_add_two_mul_add_half hμ₁]
  rw [Gamma_one_add_two_mul_eq hμ₀]
  linear_combination 2 * μ * (1 + 2 * μ) * Gamma (1 + 2 * (μ - 1 / 2)) *
    regularizedWhittakerM_contiguous_diagonal κ μ z

/-- *DLMF 13.15.3*:
$`(\kappa - \mu - \frac{1}{2}) M_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) + (1 + 2\mu) \sqrt{z} M_{\kappa,\mu}(z) - (\kappa + \mu + \frac{1}{2}) M_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for $`1 + 2\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_mu_add_half (κ : ℂ) {μ : ℂ} (hμ : 1 + 2 * μ ≠ 0) (z : ℂ) :
    (κ - μ - 1 / 2) * whittakerM (κ - 1 / 2) (μ + 1 / 2) z +
      (1 + 2 * μ) * z ^ (1 / 2 : ℂ) * whittakerM κ μ z -
      (κ + μ + 1 / 2) * whittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM, Gamma_one_add_two_mul_add_half hμ]
  linear_combination (1 + 2 * μ) * Gamma (1 + 2 * μ) *
    regularizedWhittakerM_contiguous_mu_add_half κ μ z

/-- *DLMF 13.15.4*:
$`2\mu M_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - 2\mu M_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) - \sqrt{z} M_{\kappa,\mu}(z) = 0`,
for $`\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_mu_sub_half (κ : ℂ) {μ : ℂ} (hμ : μ ≠ 0) (z : ℂ) :
    2 * μ * whittakerM (κ - 1 / 2) (μ - 1 / 2) z - 2 * μ * whittakerM (κ + 1 / 2) (μ - 1 / 2) z -
      z ^ (1 / 2 : ℂ) * whittakerM κ μ z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM]
  rw [Gamma_one_add_two_mul_eq hμ]
  linear_combination 2 * μ * Gamma (1 + 2 * (μ - 1 / 2)) *
    regularizedWhittakerM_contiguous_mu_sub_half κ μ z

/-- *DLMF 13.15.5*:
$`2\mu (1 + 2\mu) M_{\kappa,\mu}(z) - 2\mu (1 + 2\mu) \sqrt{z} M_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - (\kappa - \mu - \frac{1}{2}) \sqrt{z} M_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for $`\mu \ne 0`, $`1 + 2\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_kappa_sub_half (κ : ℂ) {μ : ℂ} (hμ₀ : μ ≠ 0)
    (hμ₁ : 1 + 2 * μ ≠ 0) (z : ℂ) :
    2 * μ * (1 + 2 * μ) * whittakerM κ μ z -
      2 * μ * (1 + 2 * μ) * z ^ (1 / 2 : ℂ) * whittakerM (κ - 1 / 2) (μ - 1 / 2) z -
      (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerM (κ - 1 / 2) (μ + 1 / 2) z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM, Gamma_one_add_two_mul_add_half hμ₁]
  rw [Gamma_one_add_two_mul_eq hμ₀]
  linear_combination 2 * μ * (1 + 2 * μ) * Gamma (1 + 2 * (μ - 1 / 2)) *
    regularizedWhittakerM_contiguous_kappa_sub_half κ μ z

/-- *DLMF 13.15.6*:
$`2\mu (1 + 2\mu) \sqrt{z} M_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) + (z - 2\mu)(1 + 2\mu) M_{\kappa,\mu}(z) + (\kappa - \mu - \frac{1}{2}) \sqrt{z} M_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for $`\mu \ne 0`, $`1 + 2\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_antidiagonal (κ : ℂ) {μ : ℂ} (hμ₀ : μ ≠ 0)
    (hμ₁ : 1 + 2 * μ ≠ 0) (z : ℂ) :
    2 * μ * (1 + 2 * μ) * z ^ (1 / 2 : ℂ) * whittakerM (κ + 1 / 2) (μ - 1 / 2) z +
      (z - 2 * μ) * (1 + 2 * μ) * whittakerM κ μ z +
      (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerM (κ - 1 / 2) (μ + 1 / 2) z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM, Gamma_one_add_two_mul_add_half hμ₁]
  rw [Gamma_one_add_two_mul_eq hμ₀]
  linear_combination 2 * μ * (1 + 2 * μ) * Gamma (1 + 2 * (μ - 1 / 2)) *
    regularizedWhittakerM_contiguous_antidiagonal κ μ z

/-- *DLMF 13.15.7*:
$`2\mu (1 + 2\mu) \sqrt{z} M_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) - 2\mu (1 + 2\mu) M_{\kappa,\mu}(z) + (\kappa + \mu + \frac{1}{2}) \sqrt{z} M_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for $`\mu \ne 0`, $`1 + 2\mu \ne 0` and all complex {lean}`κ`, {lean}`z`. -/
theorem whittakerM_contiguous_kappa_add_half (κ : ℂ) {μ : ℂ} (hμ₀ : μ ≠ 0)
    (hμ₁ : 1 + 2 * μ ≠ 0) (z : ℂ) :
    2 * μ * (1 + 2 * μ) * z ^ (1 / 2 : ℂ) * whittakerM (κ + 1 / 2) (μ - 1 / 2) z -
      2 * μ * (1 + 2 * μ) * whittakerM κ μ z +
      (κ + μ + 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerM (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  simp only [whittakerM_eq_Gamma_mul_regularizedWhittakerM, Gamma_one_add_two_mul_add_half hμ₁]
  rw [Gamma_one_add_two_mul_eq hμ₀]
  linear_combination 2 * μ * (1 + 2 * μ) * Gamma (1 + 2 * (μ - 1 / 2)) *
    regularizedWhittakerM_contiguous_kappa_add_half κ μ z

/-! ### Recurrences for $`W_{\kappa,\mu}` -/

/-- *DLMF 13.15.8*:
$`W_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) - \sqrt{z} W_{\kappa,\mu}(z) + (\kappa - \mu - \frac{1}{2}) W_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_mu_add_half (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (κ + 1 / 2) (μ + 1 / 2) z - z ^ (1 / 2 : ℂ) * whittakerW κ μ z +
      (κ - μ - 1 / 2) * whittakerW (κ - 1 / 2) (μ + 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ),
    whittakerW_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  have h := kummerU_contiguous_upper_add_one_lower_sub_one (1 / 2 + μ - κ) (1 + 2 * μ + 1) z
  rw [add_sub_cancel_right] at h
  linear_combination cexp (-z / 2) * z ^ μ * z * h -
    cexp (-z / 2) * z ^ μ * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) z * cpow_half_mul_self z

/-- *DLMF 13.15.9*:
$`W_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) - \sqrt{z} W_{\kappa,\mu}(z) + (\kappa + \mu - \frac{1}{2}) W_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_mu_sub_half (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (κ + 1 / 2) (μ - 1 / 2) z - z ^ (1 / 2 : ℂ) * whittakerW κ μ z +
      (κ + μ - 1 / 2) * whittakerW (κ - 1 / 2) (μ - 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1) (b := 2 * μ)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    whittakerW_eq_of_eq κ μ z rfl (b := 2 * μ + 1) (by ring) (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ) (b := 2 * μ)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ)]
  have h := kummerU_contiguous_upper_sub_one_lower_add_one (1 / 2 + μ - κ) (2 * μ) hz
  linear_combination cexp (-z / 2) * z ^ μ * h -
    cexp (-z / 2) * z ^ μ * kummerU (1 / 2 + μ - κ) (2 * μ + 1) z * cpow_half_mul_self z

/-- *DLMF 13.15.10*:
$`2\mu W_{\kappa,\mu}(z) - \sqrt{z} W_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) + \sqrt{z} W_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_kappa_add_half (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    2 * μ * whittakerW κ μ z - z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ + 1 / 2) z +
      z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ - 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ),
    whittakerW_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1) (b := 1 + 2 * μ - 1)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ)]
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one (1 / 2 + μ - κ) (1 + 2 * μ) hz
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one (1 / 2 + μ - κ - 1) (1 + 2 * μ) z
  rw [sub_add_cancel] at h₂
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) * (h₁ - h₂)

/-- *DLMF 13.15.11*:
$`W_{\kappa+1,\mu}(z) + (2\kappa - z) W_{\kappa,\mu}(z) + (\kappa - \mu - \frac{1}{2})(\kappa + \mu - \frac{1}{2}) W_{\kappa-1,\mu}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_kappa (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    whittakerW (κ + 1) μ z + (2 * κ - z) * whittakerW κ μ z +
      (κ - μ - 1 / 2) * (κ + μ - 1 / 2) * whittakerW (κ - 1) μ z = 0 := by
  rw [whittakerW_eq_of_eq (κ + 1) μ z (a := 1 / 2 + μ - κ - 1) (by ring) rfl rfl,
    whittakerW_eq_of_eq κ μ z rfl rfl rfl,
    whittakerW_eq_of_eq (κ - 1) μ z (a := 1 / 2 + μ - κ + 1) (by ring) rfl rfl]
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one (1 / 2 + μ - κ) (1 + 2 * μ) hz
  have h₂ := kummerU_contiguous_upper_add_one_lower_add_one (1 / 2 + μ - κ) (1 + 2 * μ) hz
  linear_combination cexp (-z / 2) * z ^ (1 / 2 + μ) * (h₁ - h₂)

/-- *DLMF 13.15.12*:
$`(\kappa - \mu - \frac{1}{2}) \sqrt{z} W_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) + 2\mu W_{\kappa,\mu}(z) - (\kappa + \mu - \frac{1}{2}) \sqrt{z} W_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_kappa_sub_half (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ + 1 / 2) z +
      2 * μ * whittakerW κ μ z -
      (κ + μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ - 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ),
    whittakerW_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ - 1)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ)]
  have h₁ := kummerU_contiguous_upper_sub_one_lower_add_one (1 / 2 + μ - κ + 1) (1 + 2 * μ) hz
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one (1 / 2 + μ - κ) (1 + 2 * μ) z
  rw [add_sub_cancel_right] at h₁
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) *
    ((1 / 2 + μ - κ) * h₁ + (μ + κ - 1 / 2) * h₂)

/-- *DLMF 13.15.13*:
$`(\kappa + \mu - \frac{1}{2}) \sqrt{z} W_{\kappa-\frac{1}{2},\mu-\frac{1}{2}}(z) - (z + 2\mu) W_{\kappa,\mu}(z) + \sqrt{z} W_{\kappa+\frac{1}{2},\mu+\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_diagonal (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (κ + μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ - 1 / 2) z -
      (z + 2 * μ) * whittakerW κ μ z +
      z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ + 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq (κ - 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ - 1)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ),
    whittakerW_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ + 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ)]
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) *
    kummerU_contiguous_lower (1 / 2 + μ - κ) (1 + 2 * μ) hz

/-- *DLMF 13.15.14*:
$`(\kappa - \mu - \frac{1}{2}) \sqrt{z} W_{\kappa-\frac{1}{2},\mu+\frac{1}{2}}(z) - (z - 2\mu) W_{\kappa,\mu}(z) + \sqrt{z} W_{\kappa+\frac{1}{2},\mu-\frac{1}{2}}(z) = 0`,
for all complex {lean}`κ`, {lean}`μ` and $`z \ne 0`. -/
theorem whittakerW_contiguous_antidiagonal (κ μ : ℂ) {z : ℂ} (hz : z ≠ 0) :
    (κ - μ - 1 / 2) * z ^ (1 / 2 : ℂ) * whittakerW (κ - 1 / 2) (μ + 1 / 2) z -
      (z - 2 * μ) * whittakerW κ μ z +
      z ^ (1 / 2 : ℂ) * whittakerW (κ + 1 / 2) (μ - 1 / 2) z = 0 := by
  rw [whittakerW_eq_of_eq (κ - 1 / 2) (μ + 1 / 2) z (a := 1 / 2 + μ - κ + 1) (b := 1 + 2 * μ + 1)
      (by ring) (by ring) (cpow_one_half_add_add_half hz μ),
    whittakerW_eq_of_eq κ μ z rfl rfl (cpow_one_half_add hz μ),
    whittakerW_eq_of_eq (κ + 1 / 2) (μ - 1 / 2) z (a := 1 / 2 + μ - κ - 1) (b := 1 + 2 * μ - 1)
      (by ring) (by ring) (cpow_one_half_add_sub_half z μ)]
  have h₁ := kummerU_contiguous_upper_add_one_lower_sub_one (1 / 2 + μ - κ) (1 + 2 * μ + 1) z
  have h₂ := kummerU_contiguous_upper_add_one_lower_sub_one (1 / 2 + μ - κ - 1) (1 + 2 * μ) z
  have h₃ := kummerU_contiguous_upper_sub_one_lower_add_one (1 / 2 + μ - κ) (1 + 2 * μ) hz
  rw [add_sub_cancel_right] at h₁
  rw [sub_add_cancel] at h₂
  linear_combination cexp (-z / 2) * z ^ μ * z ^ (1 / 2 : ℂ) * (z * h₁ - h₂ + h₃)

/-! ### The prefactor $`e^{-z/2} z^{\frac{1}{2}+\mu}` under the derivative formulas -/

/-- $`e^{z/2} z^c (e^{-z/2} z^{\frac{1}{2}+\mu} f) = z^{c+\frac{1}{2}+\mu} f` for $`z \ne 0`. -/
private theorem exp_mul_cpow_mul_exp_neg_mul_cpow_mul (μ c f : ℂ) {z : ℂ} (hz : z ≠ 0) :
    cexp (z / 2) * z ^ c * (cexp (-z / 2) * z ^ (1 / 2 + μ) * f) = z ^ (c + (1 / 2 + μ)) * f := by
  have he : cexp (z / 2) * cexp (-z / 2) = 1 := by
    rw [← exp_add, neg_div, add_neg_cancel, exp_zero]
  rw [cpow_add c (1 / 2 + μ) hz]
  linear_combination z ^ c * z ^ (1 / 2 + μ) * f * he

/-- $`e^{-z/2} z^c (e^{-z/2} z^{\frac{1}{2}+\mu} f) = z^{c+\frac{1}{2}+\mu} e^{-z} f` for
$`z \ne 0`. -/
private theorem exp_neg_mul_cpow_mul_exp_neg_mul_cpow_mul (μ c f : ℂ) {z : ℂ} (hz : z ≠ 0) :
    cexp (-z / 2) * z ^ c * (cexp (-z / 2) * z ^ (1 / 2 + μ) * f) =
      z ^ (c + (1 / 2 + μ)) * cexp (-z) * f := by
  have he : cexp (-z / 2) * cexp (-z / 2) = cexp (-z) := by
    rw [← exp_add]
    ring_nf
  rw [cpow_add c (1 / 2 + μ) hz]
  linear_combination z ^ c * z ^ (1 / 2 + μ) * f * he

/-! ### Derivatives of the regularized function $`\mathbf{M}_{\kappa,\mu}` -/

/-- $`e^{z/2} z^c \mathbf{M}_{\kappa,\mu}(z)` as a power times Kummer's $`\mathbf{M}`, with its
exponent and parameters given in a prescribed form, for $`z \ne 0`. -/
private theorem exp_mul_cpow_mul_regularizedWhittakerM (κ μ c : ℂ) {z : ℂ} (hz : z ≠ 0)
    {p a b : ℂ} (hp : c + (1 / 2 + μ) = p) (ha : 1 / 2 + μ - κ = a) (hb : 1 + 2 * μ = b) :
    cexp (z / 2) * z ^ c * regularizedWhittakerM κ μ z = z ^ p * regularizedHGFun {a} {b} z := by
  rw [regularizedWhittakerM_def, ha, hb, ← hp, exp_mul_cpow_mul_exp_neg_mul_cpow_mul _ _ _ hz]

/-- $`e^{-z/2} z^c \mathbf{M}_{\kappa,\mu}(z)` as a power times $`e^{-z}` times Kummer's
$`\mathbf{M}`, with its exponent and parameters given in a prescribed form, for $`z \ne 0`. -/
private theorem exp_neg_mul_cpow_mul_regularizedWhittakerM (κ μ c : ℂ) {z : ℂ} (hz : z ≠ 0)
    {p a b : ℂ} (hp : c + (1 / 2 + μ) = p) (ha : 1 / 2 + μ - κ = a) (hb : 1 + 2 * μ = b) :
    cexp (-z / 2) * z ^ c * regularizedWhittakerM κ μ z =
      z ^ p * cexp (-z) * regularizedHGFun {a} {b} z := by
  rw [regularizedWhittakerM_def, ha, hb, ← hp, exp_neg_mul_cpow_mul_exp_neg_mul_cpow_mul _ _ _ hz]

/-- *DLMF 13.15.15* for the regularized function:
$`(d/dz)^n (e^{z/2} z^{\mu-\frac{1}{2}} \mathbf{M}_{\kappa,\mu}(z)) = e^{z/2} z^{\mu-(n+1)/2} \mathbf{M}_{\kappa-n/2,\mu-n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_mul_cpow_sub_half_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (w / 2) * w ^ (μ - 1 / 2) * regularizedWhittakerM κ μ w) z =
      cexp (z / 2) * z ^ (μ - (n + 1) / 2) * regularizedWhittakerM (κ - n / 2) (μ - n / 2) z := by
  have h : (fun w => cexp (w / 2) * w ^ (μ - 1 / 2) * regularizedWhittakerM κ μ w) =ᶠ[𝓝 z]
      fun t => t ^ (1 + 2 * μ - 1) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact exp_mul_cpow_mul_regularizedWhittakerM κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  rw [h.iteratedDeriv_eq, iteratedDeriv_cpow_mul_regularizedHGFun_singleton n _ _ hz,
    exp_mul_cpow_mul_regularizedWhittakerM _ _ _ (slitPlane_ne_zero hz)
      (p := 1 + 2 * μ - n - 1) (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ - n) (by ring) (by ring)
      (by ring)]

/-- *DLMF 13.15.16* for the regularized function:
$`(d/dz)^n (e^{z/2} z^{-\mu-\frac{1}{2}} \mathbf{M}_{\kappa,\mu}(z)) = (\frac{1}{2} + \mu - \kappa)_n e^{z/2} z^{-\mu-(n+1)/2} \mathbf{M}_{\kappa-n/2,\mu+n/2}(z)`
for all complex {lean}`κ`, {lean}`μ`, $`z \ne 0` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv n (fun w => cexp (w / 2) * w ^ (-μ - 1 / 2) * regularizedWhittakerM κ μ w) z =
      (ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * cexp (z / 2) * z ^ (-μ - (n + 1) / 2) *
        regularizedWhittakerM (κ - n / 2) (μ + n / 2) z := by
  have h : (fun w => cexp (w / 2) * w ^ (-μ - 1 / 2) * regularizedWhittakerM κ μ w) =ᶠ[𝓝 z]
      regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [exp_mul_cpow_mul_regularizedWhittakerM κ μ _ hw (p := 0) (by ring)
      rfl rfl, cpow_zero, one_mul]
  have h₁ := exp_mul_cpow_mul_regularizedWhittakerM (κ - n / 2) (μ + n / 2) (-μ - (n + 1) / 2)
    hz (p := 0) (a := 1 / 2 + μ - κ + n) (b := 1 + 2 * μ + n) (by ring)
    (by ring) (by ring)
  rw [cpow_zero, one_mul] at h₁
  rw [h.iteratedDeriv_eq, iteratedDeriv_regularizedHGFun_singleton]
  linear_combination -(ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * h₁

/-- *DLMF 13.15.17* for the regularized function:
$`(z\, d/dz\, z)^n (e^{z/2} z^{-\kappa-1} \mathbf{M}_{\kappa,\mu}(z)) = (\frac{1}{2} + \mu - \kappa)_n e^{z/2} z^{n-\kappa-1} \mathbf{M}_{\kappa-n,\mu}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`; here
$`(z(d)/\operatorname{dz}(z))` is the operator $`g \mapsto (z \mapsto z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_exp_mul_cpow_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun w => cexp (w / 2) * w ^ (-κ - 1) * regularizedWhittakerM κ μ w) z =
      (ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * cexp (z / 2) * z ^ (n - κ - 1) *
        regularizedWhittakerM (κ - n) μ z := by
  obtain ⟨a, rfl⟩ : ∃ a, κ = 1 / 2 + μ - a := ⟨1 / 2 + μ - κ, by ring⟩
  rw [sub_sub_cancel]
  have h := TauCeti.iterate_smul_deriv_smul_eqOn_of_tower (n := n)
    (F := fun k w => (ascPochhammer ℂ k).eval a * cexp (w / 2) * w ^ (k - (1 / 2 + μ - a) - 1) *
      regularizedWhittakerM (1 / 2 + μ - a - k) μ w) isOpen_slitPlane fun k _ x hx => by
    have hx₀ := slitPlane_ne_zero hx
    have heq : (fun t => t • ((ascPochhammer ℂ k).eval a * cexp (t / 2) *
        t ^ (k - (1 / 2 + μ - a) - 1) * regularizedWhittakerM (1 / 2 + μ - a - k) μ t)) =ᶠ[𝓝 x]
        fun t => (ascPochhammer ℂ k).eval a *
          (t * (t ^ (a + k - 1) * regularizedHGFun {a + k} {1 + 2 * μ} t)) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hx] with t ht
      rw [smul_eq_mul]
      linear_combination t * (ascPochhammer ℂ k).eval a *
        exp_mul_cpow_mul_regularizedWhittakerM (1 / 2 + μ - a - k) μ (k - (1 / 2 + μ - a) - 1)
          (slitPlane_ne_zero ht) (p := a + k - 1) (a := a + k) (by ring) (by ring) rfl
    rw [heq.deriv_eq, ((hasDerivAt_mul_cpow_mul_regularizedHGFun_singleton (1 + 2 * μ) (a + k)
      hx).const_mul _).deriv, smul_eq_mul]
    have h₁ := exp_mul_cpow_mul_regularizedWhittakerM (1 / 2 + μ - a - (k + 1 : ℕ)) μ
      ((k + 1 : ℕ) - (1 / 2 + μ - a) - 1) hx₀ (p := a + k) (a := a + k + 1) (by push_cast; ring)
      (by push_cast; ring) rfl
    linear_combination (ascPochhammer ℂ k).eval a * (a + k) *
        regularizedHGFun {a + k + 1} {1 + 2 * μ} x * mul_cpow_sub_one hx₀ (a + k) -
      (ascPochhammer ℂ (k + 1)).eval a * h₁ -
      x ^ (a + k) * regularizedHGFun {a + k + 1} {1 + 2 * μ} x * ascPochhammer_succ_eval k a
  simpa only [smul_eq_mul, Nat.cast_zero, zero_sub, sub_zero, ascPochhammer_zero,
    Polynomial.eval_one, one_mul] using h hz

/-- *DLMF 13.15.18* for the regularized function:
$`(d/dz)^n (e^{-z/2} z^{\mu-\frac{1}{2}} \mathbf{M}_{\kappa,\mu}(z)) = e^{-z/2} z^{\mu-(n+1)/2} \mathbf{M}_{\kappa+n/2,\mu-n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ)
    {z : ℂ} (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (-w / 2) * w ^ (μ - 1 / 2) * regularizedWhittakerM κ μ w) z =
      cexp (-z / 2) * z ^ (μ - (n + 1) / 2) * regularizedWhittakerM (κ + n / 2) (μ - n / 2) z := by
  have h : (fun w => cexp (-w / 2) * w ^ (μ - 1 / 2) * regularizedWhittakerM κ μ w) =ᶠ[𝓝 z]
      fun t => t ^ (1 + 2 * μ - 1) * cexp (-t) *
        regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact exp_neg_mul_cpow_mul_regularizedWhittakerM κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  rw [h.iteratedDeriv_eq, iteratedDeriv_cpow_mul_exp_neg_mul_regularizedHGFun_singleton n _ _ hz,
    exp_neg_mul_cpow_mul_regularizedWhittakerM _ _ _ (slitPlane_ne_zero hz)
      (p := 1 + 2 * μ - n - 1) (a := 1 / 2 + μ - κ - n) (b := 1 + 2 * μ - n) (by ring) (by ring)
      (by ring)]

/-- *DLMF 13.15.19* for the regularized function:
$`(d/dz)^n (e^{-z/2} z^{-\mu-\frac{1}{2}} \mathbf{M}_{\kappa,\mu}(z)) = (-1)^n (\frac{1}{2} + \mu + \kappa)_n e^{-z/2} z^{-\mu-(n+1)/2} \mathbf{M}_{\kappa+n/2,\mu+n/2}(z)`,
for all complex {lean}`κ`, {lean}`μ`, $`z \ne 0` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_neg_mul_cpow_neg_sub_half_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    iteratedDeriv n (fun w => cexp (-w / 2) * w ^ (-μ - 1 / 2) * regularizedWhittakerM κ μ w) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 + μ + κ) * cexp (-z / 2) *
        z ^ (-μ - (n + 1) / 2) * regularizedWhittakerM (κ + n / 2) (μ + n / 2) z := by
  have h : (fun w => cexp (-w / 2) * w ^ (-μ - 1 / 2) * regularizedWhittakerM κ μ w) =ᶠ[𝓝 z]
      fun t => cexp (-t) * regularizedHGFun {1 / 2 + μ - κ} {1 + 2 * μ} t := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [exp_neg_mul_cpow_mul_regularizedWhittakerM κ μ _ hw (p := 0)
      (by ring) rfl rfl, cpow_zero, one_mul]
  have h₁ := exp_neg_mul_cpow_mul_regularizedWhittakerM (κ + n / 2) (μ + n / 2)
    (-μ - (n + 1) / 2) hz (p := 0) (a := 1 / 2 + μ - κ)
    (b := 1 + 2 * μ + n) (by ring) (by ring) (by ring)
  rw [cpow_zero, one_mul] at h₁
  rw [h.iteratedDeriv_eq, iteratedDeriv_exp_neg_mul_regularizedHGFun_singleton]
  -- The Pochhammer argument `b - a` of the Kummer relation is `½ + μ + κ` of the statement;
  -- `ring_nf` would also rewrite the other parameters, so normalize this one term only.
  rw [show 1 + 2 * μ - (1 / 2 + μ - κ) = 1 / 2 + μ + κ by ring]
  linear_combination -(-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 + μ + κ) * h₁

/-- *DLMF 13.15.20* for the regularized function:
$`(z\, d/dz\, z)^n (e^{-z/2} z^{\kappa-1} \mathbf{M}_{\kappa,\mu}(z)) = (\frac{1}{2} + \mu + \kappa)_n e^{-z/2} z^{\kappa+n-1} \mathbf{M}_{\kappa+n,\mu}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`; here
$`(z(d)/\operatorname{dz}(z))` is the operator $`g \mapsto (z \mapsto z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_exp_neg_mul_cpow_mul_regularizedWhittakerM (n : ℕ) (κ μ : ℂ)
    {z : ℂ} (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun w => cexp (-w / 2) * w ^ (κ - 1) * regularizedWhittakerM κ μ w) z =
      (ascPochhammer ℂ n).eval (1 / 2 + μ + κ) * cexp (-z / 2) * z ^ (κ + n - 1) *
        regularizedWhittakerM (κ + n) μ z := by
  obtain ⟨a, rfl⟩ : ∃ a, κ = 1 / 2 + μ - a := ⟨1 / 2 + μ - κ, by ring⟩
  -- Write the Pochhammer argument `½ + μ + κ` as `b - a` with `b = 1 + 2μ`, the form the
  -- tower below is stated in; `ring_nf` would also rewrite the other parameters.
  rw [show 1 / 2 + μ + (1 / 2 + μ - a) = 1 + 2 * μ - a by ring]
  have h := TauCeti.iterate_smul_deriv_smul_eqOn_of_tower (n := n)
    (F := fun k w => (ascPochhammer ℂ k).eval (1 + 2 * μ - a) * cexp (-w / 2) *
      w ^ (1 / 2 + μ - a + k - 1) * regularizedWhittakerM (1 / 2 + μ - a + k) μ w)
    isOpen_slitPlane fun k _ x hx => by
    have hx₀ := slitPlane_ne_zero hx
    have heq : (fun t => t • ((ascPochhammer ℂ k).eval (1 + 2 * μ - a) * cexp (-t / 2) *
        t ^ (1 / 2 + μ - a + k - 1) * regularizedWhittakerM (1 / 2 + μ - a + k) μ t)) =ᶠ[𝓝 x]
        fun t => (ascPochhammer ℂ k).eval (1 + 2 * μ - a) * (t * (t ^ (1 + 2 * μ - (a - k) - 1) *
          cexp (-t) * regularizedHGFun {a - k} {1 + 2 * μ} t)) := by
      filter_upwards [isOpen_slitPlane.mem_nhds hx] with t ht
      rw [smul_eq_mul]
      linear_combination t * (ascPochhammer ℂ k).eval (1 + 2 * μ - a) *
        exp_neg_mul_cpow_mul_regularizedWhittakerM (1 / 2 + μ - a + k) μ (1 / 2 + μ - a + k - 1)
          (slitPlane_ne_zero ht) (p := 1 + 2 * μ - (a - k) - 1) (a := a - k) (by ring) (by ring) rfl
    rw [heq.deriv_eq, ((hasDerivAt_mul_cpow_mul_exp_neg_mul_regularizedHGFun_singleton (1 + 2 * μ)
      (a - k) hx).const_mul _).deriv, smul_eq_mul]
    have h₁ := exp_neg_mul_cpow_mul_regularizedWhittakerM (1 / 2 + μ - a + (k + 1 : ℕ)) μ
      (1 / 2 + μ - a + (k + 1 : ℕ) - 1) hx₀ (p := 1 + 2 * μ - (a - k)) (a := a - k - 1)
      (by push_cast; ring) (by push_cast; ring) rfl
    linear_combination (ascPochhammer ℂ k).eval (1 + 2 * μ - a) * (1 + 2 * μ - (a - k)) *
        cexp (-x) * regularizedHGFun {a - k - 1} {1 + 2 * μ} x *
        mul_cpow_sub_one hx₀ (1 + 2 * μ - (a - k)) -
      (ascPochhammer ℂ (k + 1)).eval (1 + 2 * μ - a) * h₁ -
      x ^ (1 + 2 * μ - (a - k)) * cexp (-x) * regularizedHGFun {a - k - 1} {1 + 2 * μ} x *
        ascPochhammer_succ_eval k (1 + 2 * μ - a)
  simpa only [smul_eq_mul, Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one,
    one_mul] using h hz

/-! ### Derivatives of $`W_{\kappa,\mu}` -/

/-- $`e^{z/2} z^c W_{\kappa,\mu}(z)` as a power times Tricomi's $`U`, with its exponent and
parameters given in a prescribed form, for $`z \ne 0`. -/
private theorem exp_mul_cpow_mul_whittakerW (κ μ c : ℂ) {z : ℂ} (hz : z ≠ 0)
    {p a b : ℂ} (hp : c + (1 / 2 + μ) = p) (ha : 1 / 2 + μ - κ = a) (hb : 1 + 2 * μ = b) :
    cexp (z / 2) * z ^ c * whittakerW κ μ z = z ^ p * kummerU a b z := by
  rw [whittakerW_def, ha, hb, ← hp, exp_mul_cpow_mul_exp_neg_mul_cpow_mul _ _ _ hz]

/-- $`e^{-z/2} z^c W_{\kappa,\mu}(z)` as a power times $`e^{-z}` times Tricomi's $`U`, with its
exponent and parameters given in a prescribed form, for $`z \ne 0`. -/
private theorem exp_neg_mul_cpow_mul_whittakerW (κ μ c : ℂ) {z : ℂ} (hz : z ≠ 0)
    {p a b : ℂ} (hp : c + (1 / 2 + μ) = p) (ha : 1 / 2 + μ - κ = a) (hb : 1 + 2 * μ = b) :
    cexp (-z / 2) * z ^ c * whittakerW κ μ z = z ^ p * cexp (-z) * kummerU a b z := by
  rw [whittakerW_def, ha, hb, ← hp, exp_neg_mul_cpow_mul_exp_neg_mul_cpow_mul _ _ _ hz]

/-- *DLMF 13.15.21*:
$`(d/dz)^n (e^{z/2} z^{-\mu-\frac{1}{2}} W_{\kappa,\mu}(z)) = (-1)^n (\frac{1}{2} + \mu - \kappa)_n e^{z/2} z^{-\mu-(n+1)/2} W_{\kappa-n/2,\mu+n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_mul_cpow_neg_sub_half_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * cexp (z / 2) *
        z ^ (-μ - (n + 1) / 2) * whittakerW (κ - n / 2) (μ + n / 2) z := by
  have h : (fun w => cexp (w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      kummerU (1 / 2 + μ - κ) (1 + 2 * μ) := by
    filter_upwards [isOpen_ne.mem_nhds (slitPlane_ne_zero hz)] with w hw
    rw [exp_mul_cpow_mul_whittakerW κ μ _ hw (p := 0) (by ring) rfl rfl, cpow_zero, one_mul]
  have h₁ := exp_mul_cpow_mul_whittakerW (κ - n / 2) (μ + n / 2) (-μ - (n + 1) / 2)
    (slitPlane_ne_zero hz) (p := 0) (a := 1 / 2 + μ - κ + n) (b := 1 + 2 * μ + n) (by ring)
    (by ring) (by ring)
  rw [cpow_zero, one_mul] at h₁
  rw [h.iteratedDeriv_eq, iteratedDeriv_kummerU n _ _ hz]
  linear_combination -(-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * h₁

/-- *DLMF 13.15.22*:
$`(d/dz)^n (e^{z/2} z^{\mu-\frac{1}{2}} W_{\kappa,\mu}(z)) = (-1)^n (\frac{1}{2} - \mu - \kappa)_n e^{z/2} z^{\mu-(n+1)/2} W_{\kappa-n/2,\mu-n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_mul_cpow_sub_half_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) z =
      (-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 - μ - κ) * cexp (z / 2) *
        z ^ (μ - (n + 1) / 2) * whittakerW (κ - n / 2) (μ - n / 2) z := by
  have h : (fun w => cexp (w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      fun t => t ^ (1 + 2 * μ - 1) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact exp_mul_cpow_mul_whittakerW κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  have h₁ := exp_mul_cpow_mul_whittakerW (κ - n / 2) (μ - n / 2) (μ - (n + 1) / 2)
    (slitPlane_ne_zero hz) (p := 1 + 2 * μ - n - 1) (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ - n)
    (by ring) (by ring) (by ring)
  rw [h.iteratedDeriv_eq, iteratedDeriv_cpow_mul_kummerU n _ _ hz,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  beta_reduce
  linear_combination -(-1) ^ n * (ascPochhammer ℂ n).eval (1 / 2 - μ - κ) * h₁

/-- *DLMF 13.15.23*:
$`(z\, d/dz\, z)^n (e^{z/2} z^{-\kappa-1} W_{\kappa,\mu}(z)) = (\frac{1}{2} + \mu - \kappa)_n (\frac{1}{2} - \mu - \kappa)_n e^{z/2} z^{n-\kappa-1} W_{\kappa-n,\mu}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`; here
$`(z(d)/\operatorname{dz}(z))` is the operator $`g \mapsto (z \mapsto z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_exp_mul_cpow_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun w => cexp (w / 2) * w ^ (-κ - 1) * whittakerW κ μ w) z =
      (ascPochhammer ℂ n).eval (1 / 2 + μ - κ) * (ascPochhammer ℂ n).eval (1 / 2 - μ - κ) *
        cexp (z / 2) * z ^ (n - κ - 1) * whittakerW (κ - n) μ z := by
  have h : EqOn (fun w => cexp (w / 2) * w ^ (-κ - 1) * whittakerW κ μ w)
      (fun t => t ^ (1 / 2 + μ - κ - 1) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t) slitPlane :=
    fun w hw => exp_mul_cpow_mul_whittakerW κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  have h₁ := h.iterate_smul_deriv_smul_of_isOpen isOpen_slitPlane n hz
  simp only [smul_eq_mul] at h₁
  have h₂ := exp_mul_cpow_mul_whittakerW (κ - n) μ (n - κ - 1) (slitPlane_ne_zero hz)
    (p := 1 / 2 + μ - κ + n - 1) (a := 1 / 2 + μ - κ + n) (by ring) (by ring) rfl
  rw [h₁, iterate_mul_deriv_mul_cpow_mul_kummerU n _ _ hz,
    show 1 / 2 + μ - κ - (1 + 2 * μ) + 1 = 1 / 2 - μ - κ by ring]
  beta_reduce
  linear_combination -(ascPochhammer ℂ n).eval (1 / 2 + μ - κ) *
    (ascPochhammer ℂ n).eval (1 / 2 - μ - κ) * h₂

/-- *DLMF 13.15.24*:
$`(d/dz)^n (e^{-z/2} z^{-\mu-\frac{1}{2}} W_{\kappa,\mu}(z)) = (-1)^n e^{-z/2} z^{-\mu-(n+1)/2} W_{\kappa+n/2,\mu+n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_neg_mul_cpow_neg_sub_half_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) z =
      (-1) ^ n * cexp (-z / 2) * z ^ (-μ - (n + 1) / 2) *
        whittakerW (κ + n / 2) (μ + n / 2) z := by
  have h : (fun w => cexp (-w / 2) * w ^ (-μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      fun t => cexp (-t) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t := by
    filter_upwards [isOpen_ne.mem_nhds (slitPlane_ne_zero hz)] with w hw
    rw [exp_neg_mul_cpow_mul_whittakerW κ μ _ hw (p := 0) (by ring) rfl rfl, cpow_zero, one_mul]
  have h₁ := exp_neg_mul_cpow_mul_whittakerW (κ + n / 2) (μ + n / 2) (-μ - (n + 1) / 2)
    (slitPlane_ne_zero hz) (p := 0) (a := 1 / 2 + μ - κ) (b := 1 + 2 * μ + n) (by ring)
    (by ring) (by ring)
  rw [cpow_zero, one_mul] at h₁
  rw [h.iteratedDeriv_eq, iteratedDeriv_exp_neg_mul_kummerU n _ _ hz]
  linear_combination -(-1) ^ n * h₁

/-- *DLMF 13.15.25*:
$`(d/dz)^n (e^{-z/2} z^{\mu-\frac{1}{2}} W_{\kappa,\mu}(z)) = (-1)^n e^{-z/2} z^{\mu-(n+1)/2} W_{\kappa+n/2,\mu-n/2}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`. -/
theorem iteratedDeriv_exp_neg_mul_cpow_sub_half_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    iteratedDeriv n (fun w => cexp (-w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) z =
      (-1) ^ n * cexp (-z / 2) * z ^ (μ - (n + 1) / 2) *
        whittakerW (κ + n / 2) (μ - n / 2) z := by
  have h : (fun w => cexp (-w / 2) * w ^ (μ - 1 / 2) * whittakerW κ μ w) =ᶠ[𝓝 z]
      fun t => t ^ (1 + 2 * μ - 1) * cexp (-t) * kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with w hw
    exact exp_neg_mul_cpow_mul_whittakerW κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  have h₁ := exp_neg_mul_cpow_mul_whittakerW (κ + n / 2) (μ - n / 2) (μ - (n + 1) / 2)
    (slitPlane_ne_zero hz) (p := 1 + 2 * μ - n - 1) (a := 1 / 2 + μ - κ - n)
    (b := 1 + 2 * μ - n) (by ring) (by ring) (by ring)
  rw [h.iteratedDeriv_eq, iteratedDeriv_cpow_mul_exp_neg_mul_kummerU n _ _ hz]
  beta_reduce
  linear_combination -(-1) ^ n * h₁

/-- *DLMF 13.15.26*:
$`(z\, d/dz\, z)^n (e^{-z/2} z^{\kappa-1} W_{\kappa,\mu}(z)) = (-1)^n e^{-z/2} z^{\kappa+n-1} W_{\kappa+n,\mu}(z)`
on the slit plane, for all complex {lean}`κ`, {lean}`μ` and $`n : \mathbb{N}`; here
$`(z(d)/\operatorname{dz}(z))` is the operator $`g \mapsto (z \mapsto z (d/dz)(z g(z)))`. -/
theorem iterate_mul_deriv_mul_exp_neg_mul_cpow_mul_whittakerW (n : ℕ) (κ μ : ℂ) {z : ℂ}
    (hz : z ∈ slitPlane) :
    (fun g : ℂ → ℂ => fun z => z * deriv (fun t => t * g t) z)^[n]
        (fun w => cexp (-w / 2) * w ^ (κ - 1) * whittakerW κ μ w) z =
      (-1) ^ n * cexp (-z / 2) * z ^ (κ + n - 1) * whittakerW (κ + n) μ z := by
  have h : EqOn (fun w => cexp (-w / 2) * w ^ (κ - 1) * whittakerW κ μ w)
      (fun t => t ^ (1 + 2 * μ - (1 / 2 + μ - κ) - 1) * cexp (-t) *
        kummerU (1 / 2 + μ - κ) (1 + 2 * μ) t) slitPlane :=
    fun w hw => exp_neg_mul_cpow_mul_whittakerW κ μ _ (slitPlane_ne_zero hw) (by ring) rfl rfl
  have h₁ := h.iterate_smul_deriv_smul_of_isOpen isOpen_slitPlane n hz
  simp only [smul_eq_mul] at h₁
  have h₂ := exp_neg_mul_cpow_mul_whittakerW (κ + n) μ (κ + n - 1) (slitPlane_ne_zero hz)
    (p := 1 + 2 * μ - (1 / 2 + μ - κ) + n - 1) (a := 1 / 2 + μ - κ - n) (by ring) (by ring) rfl
  rw [h₁, iterate_mul_deriv_mul_cpow_mul_exp_neg_mul_kummerU n _ _ hz]
  beta_reduce
  linear_combination -(-1) ^ n * h₂

end Complex
