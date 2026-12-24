/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Neville
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import scripts.DocRoles

set_option doc.verso true

/-!
# Periods of the Jacobian elliptic functions of a complex variable

For $`0 < \operatorname{Im}(\tau)`, with $`K = K(\tau) = (\pi/2) \theta_3^2(0|\tau)` and
$`iK' = \tau K`, a translation of $`u` by a point $`2mK + 2niK'` of the theta quasi-period lattice
in the $`u` coordinate translates the theta argument $`\zeta = u/\theta_3^2(0|\tau)` by
$`(m + n\tau)\pi`. The four Neville thetas are therefore quasi-periodic with the common multiplier
$`q^{-n^2} e^{-2in\zeta}` ($`q^{-n^2} = e^{-i\pi\tau n^2}`) and the signs $`(-1)^{m+n}`, $`(-1)^m`,
$`1`, $`(-1)^n` of $`\theta_1, \ldots, \theta_4` (DLMF 20.2.6–20.2.9). The multiplier cancels in
each quotient, so for all integers $`m`, $`n` and every $`u` (also at the poles, where both sides
are the junk value $`0`)

  $`\operatorname{sn}(u + 2mK + 2niK') = (-1)^m \operatorname{sn}(u)`,
  $`\operatorname{cn}(u + 2mK + 2niK') = (-1)^{m+n} \operatorname{cn}(u)`,
  $`\operatorname{dn}(u + 2mK + 2niK') = (-1)^n \operatorname{dn}(u)`.

In particular $`\operatorname{sn}(u + 2K) = -\operatorname{sn}(u)`,
$`\operatorname{sn}(u + 2iK') = \operatorname{sn}(u)`,
$`\operatorname{cn}(u + 2K) = -\operatorname{cn}(u)`,
$`\operatorname{cn}(u + 2iK') = -\operatorname{cn}(u)`,
$`\operatorname{dn}(u + 2K) = \operatorname{dn}(u)` and
$`\operatorname{dn}(u + 2iK') = -\operatorname{dn}(u)` (DLMF Table 22.4.3), and $`\operatorname{sn}`
has the periods $`4K` and $`2iK'`, $`\operatorname{cn}` the periods $`4K` and $`2K + 2iK'`, and
$`\operatorname{dn}` the periods $`2K` and $`4iK'` (DLMF Table 22.4.1). For
$`\operatorname{Im}(\tau) \le 0` all these functions are the junk value $`0`, and every statement
holds trivially.

## Main results

* {forward}`TauCeti.JacobiLetter.latticeExponent`: the sign exponents of the four Neville thetas.
* {forward}`TauCeti.nevilleTheta_add_lattice`: quasi-periodicity on the theta quasi-period lattice
  $`2K\mathbb{Z} + 2iK'\mathbb{Z}` in the $`u` coordinate.
* {forward}`TauCeti.jacobiGlaisherTau_add_lattice`: lattice translations of every Glaisher quotient.
* {forward}`TauCeti.jacobiSnTau_add_lattice`, {forward}`TauCeti.jacobiCnTau_add_lattice`,
  {forward}`TauCeti.jacobiDnTau_add_lattice`: the lattice translations of $`\operatorname{sn}`,
  $`\operatorname{cn}`, $`\operatorname{dn}`.
* {forward}`TauCeti.jacobiSnTau_add_two_mul_jacobiK`: the translations by $`2K` and $`2iK'`.
* {forward}`TauCeti.jacobiSnTau_periodic`, {forward}`TauCeti.jacobiCnTau_periodic`,
  {forward}`TauCeti.jacobiDnTau_periodic`: the two periods of each function.

## References

* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, (2.2.4)–(2.2.6), p. 27,
  and (2.2.11)–(2.2.13), p. 28.
* E. T. Whittaker, G. N. Watson, _A Course of Modern Analysis_, 4th ed., §22.35, pp. 504–505.
* NIST _Digital Library of Mathematical Functions_, 20.2.6–20.2.9 and Tables 22.4.1, 22.4.3.
-/

public section

open Complex
open scoped Real

namespace TauCeti

/-! ### The Neville thetas on the theta quasi-period lattice -/

/-- For {lean}`0 < τ.im`, a lattice point $`2mK + 2niK'` in the variable {lean}`u` is the lattice
point $`(m + n\tau)\pi` in the theta argument $`\zeta = u/\theta_3^2(0|\tau)`. -/
private theorem add_lattice_div_jacobiThetaThree_sq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) (m n : ℤ) :
    (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) / jacobiThetaThree 0 τ ^ 2 =
      u / jacobiThetaThree 0 τ ^ 2 + (m + n * τ) * π := by
  have := jacobiThetaThree_zero_ne_zero hτ
  rw [jacobiK_def]
  field_simp

/-- The exponent of the sign acquired by $`\theta_p` under translation by $`2mK + 2niK'`:
$`m + n`, $`m`, $`0`, or $`n` for the letters $`s`, $`c`, $`d`, or $`n`, respectively. -/
def JacobiLetter.latticeExponent : JacobiLetter → ℤ → ℤ → ℤ
  | .s, a, b => a + b
  | .c, a, _ => a
  | .d, _, _ => 0
  | .n, _, b => b

/-- The lattice sign exponent for $`\theta_s`. -/
@[simp]
theorem JacobiLetter.latticeExponent_s (m n : ℤ) : latticeExponent .s m n = m + n := (rfl)

/-- The lattice sign exponent for $`\theta_c`. -/
@[simp]
theorem JacobiLetter.latticeExponent_c (m n : ℤ) : latticeExponent .c m n = m := (rfl)

/-- The lattice sign exponent for $`\theta_d`. -/
@[simp]
theorem JacobiLetter.latticeExponent_d (m n : ℤ) : latticeExponent .d m n = 0 := (rfl)

/-- The lattice sign exponent for $`\theta_n`. -/
@[simp]
theorem JacobiLetter.latticeExponent_n (m n : ℤ) : latticeExponent .n m n = n := (rfl)

/-- Quasi-periodicity of every Neville theta on the theta quasi-period lattice in the {lean}`u`
coordinate. The common exponential multiplier is nonzero, and the sign is determined by the letter's
lattice exponent. The identity holds for every {lean}`τ`, including the zero-value domain. -/
theorem nevilleTheta_add_lattice (p : JacobiLetter) (τ u : ℂ) (m n : ℤ) :
    nevilleTheta p τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ p.latticeExponent m n * cexp (-(π * I * τ * n ^ 2)) *
        cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2))) * nevilleTheta p τ u := by
  rcases le_or_gt τ.im 0 with hτ | hτ
  · simp [nevilleTheta_undef _ hτ]
  cases p
  · simp only [JacobiLetter.latticeExponent_s, nevilleTheta_s,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaOne_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_c, nevilleTheta_c,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaTwo_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_d, zpow_zero, one_mul, nevilleTheta_d,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaThree_add_lattice]
    ring
  · simp only [JacobiLetter.latticeExponent_n, nevilleTheta_n,
      add_lattice_div_jacobiThetaThree_sq hτ, jacobiThetaFour_add_lattice]
    ring

/-! ### The lattice translations of $`\operatorname{sn}`, $`\operatorname{cn}`, $`\operatorname{dn}`
-/

/-- Lattice translations of every Glaisher quotient: the common nonzero exponential
multiplier cancels, leaving the difference of the two lattice sign exponents. The identity
holds at denominator zeros and for every {lean}`τ`. -/
theorem jacobiGlaisherTau_add_lattice (p q : JacobiLetter) (τ u : ℂ) (m n : ℤ) :
    jacobiGlaisherTau p q τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (p.latticeExponent m n - q.latticeExponent m n) *
        jacobiGlaisherTau p q τ u := by
  let E := cexp (-(π * I * τ * n ^ 2)) *
    cexp (-(2 * I * n * (u / jacobiThetaThree 0 τ ^ 2)))
  simp only [jacobiGlaisherTau_def, nevilleTheta_add_lattice]
  calc
    _ = ((-1) ^ p.latticeExponent m n * nevilleTheta p τ u) * E /
        (((-1) ^ q.latticeExponent m n * nevilleTheta q τ u) * E) := by
      dsimp [E]
      congr 1 <;> ac_rfl
    _ = ((-1) ^ p.latticeExponent m n * nevilleTheta p τ u) /
        ((-1) ^ q.latticeExponent m n * nevilleTheta q τ u) :=
      mul_div_mul_right _ _ (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))
    _ = _ := by rw [mul_div_mul_comm, zpow_sub₀ (by norm_num)]

/-- *Lattice translations of $`\operatorname{sn}`*:
$`\operatorname{sn}(u + 2mK + 2niK') = (-1)^m \operatorname{sn}(u)` for all integers {lean}`m`,
{lean}`n`, every {lean}`u` and every {lean}`τ`. -/
theorem jacobiSnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiSnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ m * jacobiSnTau τ u := by
  simpa only [JacobiLetter.latticeExponent_s, JacobiLetter.latticeExponent_n,
    add_sub_cancel_right] using jacobiGlaisherTau_add_lattice .s .n τ u m n

/-- *Lattice translations of $`\operatorname{cn}`*:
$`\operatorname{cn}(u + 2mK + 2niK') = (-1)^{m+n} \operatorname{cn}(u)` for all integers {lean}`m`,
{lean}`n`, every {lean}`u` and every {lean}`τ`. -/
theorem jacobiCnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiCnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ (m + n) * jacobiCnTau τ u := by
  simpa [sub_eq_add_neg, zpow_add₀, ← inv_zpow] using
    jacobiGlaisherTau_add_lattice .c .n τ u m n

/-- *Lattice translations of $`\operatorname{dn}`*:
$`\operatorname{dn}(u + 2mK + 2niK') = (-1)^n \operatorname{dn}(u)` for all integers {lean}`m`,
{lean}`n`, every {lean}`u` and every {lean}`τ`. -/
theorem jacobiDnTau_add_lattice (τ u : ℂ) (m n : ℤ) :
    jacobiDnTau τ (u + (2 * m * jacobiK τ + 2 * n * τ * jacobiK τ)) =
      (-1) ^ n * jacobiDnTau τ u := by
  simpa [← inv_zpow] using jacobiGlaisherTau_add_lattice .d .n τ u m n

/-! ### Translation by $`2K` and $`2iK'`, and the periods -/

/-- $`sn(\cdot|\tau)` changes sign under translation by $`2K`, for every {lean}`τ`. -/
theorem jacobiSnTau_antiperiodic_two_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiSnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiSnTau_add_lattice τ u 1 0

/-- $`2iK' = 2\tau K` is a period of $`sn(\cdot|\tau)`, for every {lean}`τ`. -/
theorem jacobiSnTau_periodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Periodic (jacobiSnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiSnTau_add_lattice τ u 0 1

/-- $`cn(\cdot|\tau)` changes sign under translation by $`2K`, for every {lean}`τ`. -/
theorem jacobiCnTau_antiperiodic_two_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiCnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiCnTau_add_lattice τ u 1 0

/-- $`cn(\cdot|\tau)` changes sign under translation by $`2iK' = 2\tau K`, for every {lean}`τ`. -/
theorem jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiCnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiCnTau_add_lattice τ u 0 1

/-- $`2K` is a period of $`dn(\cdot|\tau)`, for every {lean}`τ`. -/
theorem jacobiDnTau_periodic_two_mul_jacobiK (τ : ℂ) :
    Function.Periodic (jacobiDnTau τ) (2 * jacobiK τ) := by
  intro u
  simpa using jacobiDnTau_add_lattice τ u 1 0

/-- $`dn(\cdot|\tau)` changes sign under translation by $`2iK' = 2\tau K`, for every {lean}`τ`. -/
theorem jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK (τ : ℂ) :
    Function.Antiperiodic (jacobiDnTau τ) (2 * τ * jacobiK τ) := by
  intro u
  simpa using jacobiDnTau_add_lattice τ u 0 1

/-- *Translations by $`2K` and $`2iK'`* (DLMF Table 22.4.3), with $`iK' = \tau K`:
$`\operatorname{sn}(u + 2K) = -\operatorname{sn}(u)`,
$`\operatorname{sn}(u + 2iK') = \operatorname{sn}(u)`,
$`\operatorname{cn}(u + 2K) = -\operatorname{cn}(u)`,
$`\operatorname{cn}(u + 2iK') = -\operatorname{cn}(u)`,
$`\operatorname{dn}(u + 2K) = \operatorname{dn}(u)` and
$`\operatorname{dn}(u + 2iK') = -\operatorname{dn}(u)`, for every {lean}`u` and every {lean}`τ`. -/
@[simp]
theorem jacobiSnTau_add_two_mul_jacobiK (τ u : ℂ) :
    jacobiSnTau τ (u + 2 * jacobiK τ) = -jacobiSnTau τ u ∧
      jacobiSnTau τ (u + 2 * τ * jacobiK τ) = jacobiSnTau τ u ∧
      jacobiCnTau τ (u + 2 * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiCnTau τ (u + 2 * τ * jacobiK τ) = -jacobiCnTau τ u ∧
      jacobiDnTau τ (u + 2 * jacobiK τ) = jacobiDnTau τ u ∧
      jacobiDnTau τ (u + 2 * τ * jacobiK τ) = -jacobiDnTau τ u := by
  exact ⟨jacobiSnTau_antiperiodic_two_mul_jacobiK τ u,
    jacobiSnTau_periodic_two_mul_tau_mul_jacobiK τ u,
    jacobiCnTau_antiperiodic_two_mul_jacobiK τ u,
    jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK τ u,
    jacobiDnTau_periodic_two_mul_jacobiK τ u,
    jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK τ u⟩

/-- *The periods of $`\operatorname{sn}`*: $`4K` and $`2iK' = 2\tau K` are periods of
$`sn(\cdot|\tau)`, for every {lean}`τ`. -/
theorem jacobiSnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiSnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiSnTau τ) (2 * τ * jacobiK τ) := by
  refine ⟨?_, jacobiSnTau_periodic_two_mul_tau_mul_jacobiK τ⟩
  convert (jacobiSnTau_antiperiodic_two_mul_jacobiK τ).periodic_two_mul using 1
  ring

/-- *The periods of $`\operatorname{cn}`*: $`4K` and $`2K + 2iK' = 2K + 2\tau K` are periods of
$`cn(\cdot|\tau)`, for every {lean}`τ`. -/
theorem jacobiCnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiCnTau τ) (4 * jacobiK τ) ∧
      Function.Periodic (jacobiCnTau τ) (2 * jacobiK τ + 2 * τ * jacobiK τ) := by
  refine ⟨?_, (jacobiCnTau_antiperiodic_two_mul_jacobiK τ).add
    (jacobiCnTau_antiperiodic_two_mul_tau_mul_jacobiK τ)⟩
  convert (jacobiCnTau_antiperiodic_two_mul_jacobiK τ).periodic_two_mul using 1
  ring

/-- *The periods of $`\operatorname{dn}`*: $`2K` and $`4iK' = 4\tau K` are periods of
$`dn(\cdot|\tau)`, for every {lean}`τ`. -/
theorem jacobiDnTau_periodic (τ : ℂ) :
    Function.Periodic (jacobiDnTau τ) (2 * jacobiK τ) ∧
      Function.Periodic (jacobiDnTau τ) (4 * τ * jacobiK τ) := by
  refine ⟨jacobiDnTau_periodic_two_mul_jacobiK τ, ?_⟩
  convert (jacobiDnTau_antiperiodic_two_mul_tau_mul_jacobiK τ).periodic_two_mul using 1
  ring

end TauCeti
