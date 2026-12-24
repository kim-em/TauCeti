/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import TauCeti.Analysis.SpecialFunctions.Coulomb.RegularSolution
import scripts.DocRoles

set_option doc.verso true

/-!
# The coefficients of the series of the irregular Coulomb function $`h(\varepsilon, \mathcal{l}; r)`

The irregular Coulomb function $`h(\varepsilon, \mathcal{l}; r)` of the variables
$`(\varepsilon, r)` has, for $`r \ne 0`, an expansion (DLMF 33.19.3) consisting of a finite sum
$`\sum_{k=0}^{2\mathcal{l}} (2\mathcal{l} - k)! \gamma_k/k! \cdot (2r)^{k-\mathcal{l}}`, a power
series $`\sum_k \delta_k r^{k+\mathcal{l}+1}`, and a logarithmic multiple of the regular function
$`f(\varepsilon, \mathcal{l}; r)`. This file defines the three coefficient sequences that enter it,
for real $`\varepsilon` and $`\mathcal{l} : \mathbb{N}`:

* $`\gamma_0 = \gamma_1 = 1` and
  $`\gamma_k = \gamma_{k-1} - \frac{1}{4} (k - 1)(k - 2\mathcal{l} - 2) \varepsilon \gamma_{k-2}`
  for $`k \ge 2` (DLMF 33.19.4);
* $`\beta_0 = \beta_1 = 0` and
  $`\beta_k = \beta_{k-1} - \frac{1}{4} (k - 1)(k - 2\mathcal{l} - 2) \varepsilon \beta_{k-2} - \frac{1}{2} (k - 1) \varepsilon \gamma_{k-2}`
  for $`k \ge 2` (DLMF 33.19.7);
* $`\delta_0 = (\beta_{2\mathcal{l}+1} - 2(\psi(2\mathcal{l} + 2) + \psi(1)) A) \alpha_0`,
  $`\delta_1 = (\beta_{2\mathcal{l}+2} - 2(\psi(2\mathcal{l} + 3) + \psi(2)) A) \alpha_1` and
  $`k(k + 2\mathcal{l} + 1) \delta_k + 2\delta_{k-1} + \varepsilon \delta_{k-2} + 2(2k + 2\mathcal{l} + 1) A \alpha_k = 0`
  for $`k \ge 2` (DLMF 33.19.5–33.19.6),

where $`\alpha_k` are the coefficients of $`f` ({name}`TauCeti.coulombEnergyCoeff`),
$`A = A(\varepsilon, \mathcal{l})` ({name}`TauCeti.coulombEnergyA`) and $`\psi` is the digamma
function, real at the positive integers. The sequences are defined for every real $`\varepsilon` and
have no junk values.

## Main declarations

* {forward}`TauCeti.coulombEnergyGammaCoeff`: the coefficients $`\gamma_k`, with $`\gamma_k = 1` at
  $`\varepsilon = 0` ({forward}`TauCeti.coulombEnergyGammaCoeff_zero_left`).
* {forward}`TauCeti.coulombEnergyBetaCoeff`: the coefficients $`\beta_k`, with $`\beta_k = 0` at
  $`\varepsilon = 0` ({forward}`TauCeti.coulombEnergyBetaCoeff_zero_left`).
* {forward}`TauCeti.coulombEnergyDeltaCoeff`: the coefficients $`\delta_k`, with their recurrence
  ({forward}`TauCeti.coulombEnergyDeltaCoeff_recurrence`).

## References

* _NIST Digital Library of Mathematical Functions_, [§33.19](https://dlmf.nist.gov/33.19).

The definitions are adapted from the lean-DLMF project (B. Braams, lean-DLMF,
{url}`https://github.com/bjbraams/lean-DLMF`), the file DLMF/Coulomb/Energy/Basic.lean (the source's
definition of $`\gamma_k`, of $`\beta_k`, of $`\delta_k` and their evaluation lemmas) and the file
DLMF/Coulomb/Energy/Series.lean (the source's recurrence lemma for $`\delta_k`).
-/

public section

noncomputable section

open scoped Nat

namespace TauCeti

/-! ### The coefficients $`\gamma_k` -/

/-- The coefficients $`\gamma_k` of the finite part of the series of the irregular Coulomb function
$`h(\varepsilon, \mathcal{l}; r)` (DLMF 33.19.4): $`\gamma_0 = \gamma_1 = 1` and
$`\gamma_k = \gamma_{k-1} - \frac{1}{4} (k - 1)(k - 2\mathcal{l} - 2) \varepsilon \gamma_{k-2}` for
$`k \ge 2`. -/
def coulombEnergyGammaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 =>
      coulombEnergyGammaCoeff ε ℓ (k + 1) -
        ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyGammaCoeff ε ℓ k / 4

/-- $`\gamma_0 = 1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombEnergyGammaCoeff ε ℓ 0 = 1 := by
  rw [coulombEnergyGammaCoeff]

/-- $`\gamma_1 = 1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombEnergyGammaCoeff ε ℓ 1 = 1 := by
  rw [coulombEnergyGammaCoeff]

/-- The recurrence of the $`\gamma_k` (DLMF 33.19.4) at $`k + 2`:
$`\gamma_{k+2} = \gamma_{k+1} - \frac{1}{4} (k + 1)(k - 2\mathcal{l}) \varepsilon \gamma_k`. -/
theorem coulombEnergyGammaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyGammaCoeff ε ℓ (k + 2) =
      coulombEnergyGammaCoeff ε ℓ (k + 1) -
        ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyGammaCoeff ε ℓ k / 4 := by
  rw [coulombEnergyGammaCoeff]

/-- At $`\varepsilon = 0` every $`\gamma_k` is $`1`. -/
@[simp]
theorem coulombEnergyGammaCoeff_zero_left (ℓ k : ℕ) : coulombEnergyGammaCoeff 0 ℓ k = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact coulombEnergyGammaCoeff_zero 0 ℓ
    | 1 => exact coulombEnergyGammaCoeff_one 0 ℓ
    | k + 2 => rw [coulombEnergyGammaCoeff_add_two, ih (k + 1) (by omega), mul_zero, zero_mul,
        zero_div, sub_zero]

/-! ### The coefficients $`\beta_k` -/

/-- The auxiliary coefficients $`\beta_k` of the series of the irregular Coulomb function
$`h(\varepsilon, \mathcal{l}; r)` (DLMF 33.19.7): $`\beta_0 = \beta_1 = 0` and
$`\beta_k = \beta_{k-1} - \frac{1}{4} (k - 1)(k - 2\mathcal{l} - 2) \varepsilon \beta_{k-2} - \frac{1}{2} (k - 1) \varepsilon \gamma_{k-2}`
for $`k \ge 2`. -/
def coulombEnergyBetaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | k + 2 =>
      coulombEnergyBetaCoeff ε ℓ (k + 1) -
          ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyBetaCoeff ε ℓ k / 4 -
        ((k : ℝ) + 1) * ε * coulombEnergyGammaCoeff ε ℓ k / 2

/-- $`\beta_0 = 0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_zero (ε : ℝ) (ℓ : ℕ) : coulombEnergyBetaCoeff ε ℓ 0 = 0 := by
  rw [coulombEnergyBetaCoeff]

/-- $`\beta_1 = 0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_one (ε : ℝ) (ℓ : ℕ) : coulombEnergyBetaCoeff ε ℓ 1 = 0 := by
  rw [coulombEnergyBetaCoeff]

/-- The recurrence of the $`\beta_k` (DLMF 33.19.7) at $`k + 2`:
$`\beta_{k+2} = \beta_{k+1} - \frac{1}{4} (k + 1)(k - 2\mathcal{l}) \varepsilon \beta_k - \frac{1}{2} (k + 1) \varepsilon \gamma_k`.
-/
theorem coulombEnergyBetaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyBetaCoeff ε ℓ (k + 2) =
      coulombEnergyBetaCoeff ε ℓ (k + 1) -
          ((k : ℝ) + 1) * ((k : ℝ) - 2 * ℓ) * ε * coulombEnergyBetaCoeff ε ℓ k / 4 -
        ((k : ℝ) + 1) * ε * coulombEnergyGammaCoeff ε ℓ k / 2 := by
  rw [coulombEnergyBetaCoeff]

/-- At $`\varepsilon = 0` every $`\beta_k` is $`0`. -/
@[simp]
theorem coulombEnergyBetaCoeff_zero_left (ℓ k : ℕ) : coulombEnergyBetaCoeff 0 ℓ k = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact coulombEnergyBetaCoeff_zero 0 ℓ
    | 1 => exact coulombEnergyBetaCoeff_one 0 ℓ
    | k + 2 => rw [coulombEnergyBetaCoeff_add_two, ih (k + 1) (by omega)]; ring

/-! ### The coefficients $`\delta_k` -/

/-- The coefficients $`\delta_k` of the power series part of the irregular Coulomb function
$`h(\varepsilon, \mathcal{l}; r)` (DLMF 33.19.5–33.19.6):
$`\delta_0 = (\beta_{2\mathcal{l}+1} - 2(\psi(2\mathcal{l} + 2) + \psi(1)) A) \alpha_0`,
$`\delta_1 = (\beta_{2\mathcal{l}+2} - 2(\psi(2\mathcal{l} + 3) + \psi(2)) A) \alpha_1` and
$`k(k + 2\mathcal{l} + 1) \delta_k + 2\delta_{k-1} + \varepsilon \delta_{k-2} + 2(2k + 2\mathcal{l} + 1) A \alpha_k = 0`
for $`k \ge 2`, with $`A = A(\varepsilon, \mathcal{l})`, the coefficients $`\alpha_k` of
$`f(\varepsilon, \mathcal{l}; r)` and the digamma function $`\psi`, which is real at the positive
integers. -/
def coulombEnergyDeltaCoeff (ε : ℝ) (ℓ : ℕ) : ℕ → ℝ
  | 0 =>
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 1) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 2)).re + (Complex.digamma 1).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 0
  | 1 =>
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 2) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 3)).re + (Complex.digamma 2).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 1
  | k + 2 =>
      -(2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
          2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2)) /
        (((k + 2) * (k + 2 * ℓ + 3) : ℕ) : ℝ)

/-- $`\delta_0 = (\beta_{2\mathcal{l}+1} - 2(\psi(2\mathcal{l} + 2) + \psi(1))`
$`A(\varepsilon, \mathcal{l})) \alpha_0`.
-/
@[simp]
theorem coulombEnergyDeltaCoeff_zero (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ 0 =
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 1) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 2)).re + (Complex.digamma 1).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 0 := by
  rw [coulombEnergyDeltaCoeff]

/-- $`\delta_1 = (\beta_{2\mathcal{l}+2} - 2(\psi(2\mathcal{l} + 3) + \psi(2))`
$`A(\varepsilon, \mathcal{l})) \alpha_1`.
-/
@[simp]
theorem coulombEnergyDeltaCoeff_one (ε : ℝ) (ℓ : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ 1 =
      (coulombEnergyBetaCoeff ε ℓ (2 * ℓ + 2) -
          2 * ((Complex.digamma (2 * (ℓ : ℂ) + 3)).re + (Complex.digamma 2).re) *
            coulombEnergyA ε ℓ) *
        coulombEnergyCoeff ε ℓ 1 := by
  rw [coulombEnergyDeltaCoeff]

/-- The recurrence of the $`\delta_k` (DLMF 33.19.5) at $`k + 2`, solved for $`\delta_{k+2}`. -/
theorem coulombEnergyDeltaCoeff_add_two (ε : ℝ) (ℓ k : ℕ) :
    coulombEnergyDeltaCoeff ε ℓ (k + 2) =
      -(2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
          2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2)) /
        (((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3)) := by
  rw [coulombEnergyDeltaCoeff]
  push_cast
  ring

/-- The recurrence of the coefficients $`\delta_k` (DLMF 33.19.5), in the form
$`(k + 2)(k + 2\mathcal{l} + 3) \delta_{k+2} + 2 \delta_{k+1} + \varepsilon \delta_k + 2(2k + 2\mathcal{l} + 5) A(\varepsilon, \mathcal{l}) \alpha_{k+2} = 0`.
-/
theorem coulombEnergyDeltaCoeff_recurrence (ε : ℝ) (ℓ k : ℕ) :
    ((k : ℝ) + 2) * ((k : ℝ) + 2 * ℓ + 3) * coulombEnergyDeltaCoeff ε ℓ (k + 2) +
        2 * coulombEnergyDeltaCoeff ε ℓ (k + 1) + ε * coulombEnergyDeltaCoeff ε ℓ k +
      2 * (2 * (k : ℝ) + 2 * ℓ + 5) * coulombEnergyA ε ℓ * coulombEnergyCoeff ε ℓ (k + 2) = 0 := by
  rw [coulombEnergyDeltaCoeff_add_two]
  field_simp
  ring

end TauCeti
