/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Li.Coefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# Li coefficients as limits of sums over discs

Li's original definition of his coefficients is the sum $`\sum_{\rho} (1 - (1 - 1 / \rho)^n)` over
the nontrivial zeros of the Riemann zeta function. This sum does not converge absolutely, because
$`\sum_{\rho} 1 / \|\rho\|` diverges, so it is not a {name}`tsum`, and
{forward_lean (ns := TauCeti.LFunctions)}`liCoeff` is defined through a symmetric, absolutely
convergent form instead. Here Li's sum is recovered as the limit of its finite partial sums over the
discs $`\|\rho\| \le T`.

Each disc is invariant under complex conjugation, which preserves the zero multiset and conjugates
each summand, so the partial sums are real. Their real parts form an absolutely summable family
whose sum is {forward_lean (ns := TauCeti.LFunctions)}`liCoeff n`, and the partial sums over the
exhausting discs converge to it
({name}`TauCeti.LFunctions.tendsto_finsum_norm_le_zetaZeroMult_mul`).

## Main results

* {forward}`TauCeti.LFunctions.tendsto_liCoeff`: the sums of
  {forward_lean (ns := TauCeti.LFunctions)}`zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)` over the zeros
  with $`\|\rho\| \le T` tend to {forward_lean (ns := TauCeti.LFunctions)}`liCoeff n` as
  $`T \to \infty`; by {forward}`TauCeti.LFunctions.tendsto_liCoeff_div_sub_one`, so do the sums with
  exponent $`-n`.

## References

* J. C. Lagarias, _Li coefficients for automorphic L-functions_, arXiv:math/0404394v4, (1.1),
  p. 1.
* X.-J. Li, _The positivity of a sequence of numbers and the Riemann hypothesis_, J. Number
  Theory 65 (1997).
-/

public section

open Complex Filter Set Topology
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- *Li's coefficients as limits over discs.* The finite sums of
{forward_lean}`zetaZeroMult ρ * (1 - (1 - 1 / ρ) ^ n)` over the zeros with $`\|\rho\| \le T` tend to
{lean}`liCoeff n` as $`T \to \infty`. -/
theorem tendsto_liCoeff (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (1 - 1 / ρ) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum_re_one_sub_one_sub_one_div_pow]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_one_sub_one_div_pow n)

/-- The finite sums of {forward_lean}`zetaZeroMult ρ * (1 - (ρ / (ρ - 1)) ^ n)` over the zeros with
$`\|\rho\| \le T` tend to {lean}`liCoeff n` as $`T \to \infty`. These are Li's sums with the
exponent $`-n`, since $`\rho / (\rho - 1) = (1 - 1 / \rho)^{-1}` at every zero. -/
theorem tendsto_liCoeff_div_sub_one (n : ℕ) :
    Tendsto (fun T : ℝ ↦ ∑ᶠ ρ ∈ {z : ℂ | ‖z‖ ≤ T}, (zetaZeroMult ρ : ℂ) * (1 - (ρ / (ρ - 1)) ^ n))
      atTop (𝓝 (liCoeff n : ℂ)) := by
  rw [liCoeff_eq_tsum]
  exact tendsto_finsum_norm_le_zetaZeroMult_mul (fun z ↦ by simp)
    (summable_zetaZeroMult_mul_re_one_sub_div_sub_one_pow n)

end TauCeti.LFunctions
