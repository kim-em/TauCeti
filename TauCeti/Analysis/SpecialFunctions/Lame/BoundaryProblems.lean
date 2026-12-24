/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Hill.Reflection
public import TauCeti.Analysis.SpecialFunctions.Lame.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# The four boundary problems for Lamé's equation on $`[0, K]`

For a real modulus $`k` with $`k^2 < 1`, real $`\nu` and $`K = \operatorname{legendreK}(k)`, the
coefficient {forward_lean (ns := TauCeti)}`Q = lamePotential ν k` of Lamé's equation
$`w'' + (h + Q) w = 0` is even and $`2K`-periodic. The eigenvalues $`a^m_{\nu}`, $`b^m_{\nu}` of
Lamé's equation are defined (DLMF Table 29.3.2) by the four separated boundary problems on
$`[0, K]`, as the roots $`h` of

* $`w_I'(K; h) = 0` ($`w'(0) = 0`, $`w'(K) = 0`; the eigenvalues $`a^{2m}_{\nu}`),
* $`w_I(K; h) = 0` ($`w'(0) = 0`, $`w(K) = 0`; the eigenvalues $`b^{2m+1}_{\nu}`),
* $`w_{II}'(K; h) = 0` ($`w(0) = 0`, $`w'(K) = 0`; the eigenvalues $`a^{2m+1}_{\nu}`),
* $`w_{II}(K; h) = 0` ($`w(0) = 0`, $`w(K) = 0`; the eigenvalues $`b^{2m+2}_{\nu}`),

where $`w_I = \operatorname{hillWI}(Q, h)` and $`w_{II} = \operatorname{hillWII}(Q, h)` are the
basic solutions. This file identifies each root set with the set of $`h` for which Lamé's equation
has a nonzero solution on $`\mathbb{R}` of the parity and period listed in DLMF Table 29.3.2: even
of period $`2K`, even of antiperiod $`2K`, odd of antiperiod $`2K`, and odd of period $`2K`
respectively. In the forward direction the solution is the basic solution itself, so each
eigenfunction on $`[0, K]` extends to a solution on $`\mathbb{R}` of the stated parity and period;
conversely every such solution belongs to the corresponding family.

## Main results

* {forward}`TauCeti.deriv_hillWI_lamePotential_eq_zero_iff`
* {forward}`TauCeti.hillWI_lamePotential_eq_zero_iff`
* {forward}`TauCeti.deriv_hillWII_lamePotential_eq_zero_iff`
* {forward}`TauCeti.hillWII_lamePotential_eq_zero_iff`

These are the Lamé cases of the corresponding facts for an even periodic potential in
{module}`TauCeti.Analysis.ODE.Hill.Reflection`.

## References

* NIST _Digital Library of Mathematical Functions_, §29.3(i), Tables 29.3.1–29.3.2,
  {url}`https://dlmf.nist.gov/29.3`.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, §23.5.
-/

public section

namespace TauCeti

open TauCeti.Real (legendreK)

variable {k : ℝ}

/-- *Lamé functions of period $`2K`, even.* For $`k^2 < 1`, $`w_I'(K; h) = 0` if and only if Lamé's
equation with eigenvalue {lean}`h` has a nonzero even solution of period $`2K`. The first condition
is the boundary problem whose eigenvalues are the $`a^{2m}_{\nu}` of DLMF Table 29.3.2. -/
theorem deriv_hillWI_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    deriv (hillWI (lamePotential ν k) h) (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Even w ∧
        Function.Periodic w (2 * legendreK k) :=
  deriv_hillWI_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- *Lamé functions of antiperiod $`2K`, even.* For $`k^2 < 1`, $`w_I(K; h) = 0` if and only if
Lamé's equation with eigenvalue {lean}`h` has a nonzero even solution of antiperiod $`2K`. The first
condition is the boundary problem whose eigenvalues are the $`b^{2m+1}_{\nu}` of DLMF Table 29.3.2.
-/
theorem hillWI_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    hillWI (lamePotential ν k) h (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Even w ∧
        Function.Antiperiodic w (2 * legendreK k) :=
  hillWI_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- *Lamé functions of antiperiod $`2K`, odd.* For $`k^2 < 1`, $`w_{II}'(K; h) = 0` if and only if
Lamé's equation with eigenvalue {lean}`h` has a nonzero odd solution of antiperiod $`2K`. The first
condition is the boundary problem whose eigenvalues are the $`a^{2m+1}_{\nu}` of DLMF Table 29.3.2.
-/
theorem deriv_hillWII_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    deriv (hillWII (lamePotential ν k) h) (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Odd w ∧
        Function.Antiperiodic w (2 * legendreK k) :=
  deriv_hillWII_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

/-- *Lamé functions of period $`2K`, odd.* For $`k^2 < 1`, $`w_{II}(K; h) = 0` if and only if Lamé's
equation with eigenvalue {lean}`h` has a nonzero odd solution of period $`2K`. The first condition
is the boundary problem whose eigenvalues are the $`b^{2m+2}_{\nu}` of DLMF Table 29.3.2. -/
theorem hillWII_lamePotential_eq_zero_iff (hk : k ^ 2 < 1) (ν : ℝ) (h : ℂ) :
    hillWII (lamePotential ν k) h (legendreK k) = 0 ↔
      ∃ w, IsHillSolution (lamePotential ν k) h w ∧ w ≠ 0 ∧ Function.Odd w ∧
        Function.Periodic w (2 * legendreK k) :=
  hillWII_eq_zero_iff h (continuous_lamePotential ν k)
    (fun x ↦ by simp [lamePotential_def]) (lamePotential_periodic_two_mul_legendreK hk ν)

end TauCeti
