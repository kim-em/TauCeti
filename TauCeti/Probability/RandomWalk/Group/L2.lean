/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.Basic
import TauCeti.Analysis.Normed.Lp.L2Norm
import TauCeti.Topology.Algebra.InfiniteSum.Real
import scripts.DocRoles

set_option doc.verso true

/-!
# The Cauchy–Schwarz inequality for the return probabilities of a step distribution

For a summable symmetric step distribution $`\mu` on a group, the $`\mathcal{l}^2` pairing of the
convolution powers $`\mu^{\cdot j}` and $`\mu^{\cdot n}` is the return probability
$`p_{j+n} = \mu^{\cdot(j+n)}(1)` ({name}`TauCeti.tsum_convPow_mul_convPow`). The Cauchy–Schwarz
inequality {name}`TauCeti.abs_tsum_mul_le_l2Norm_mul_l2Norm` then gives
$`p_{j+n}^2 \le p_{2j} p_{2n}` ({forward}`TauCeti.sq_returnProb_add_le`). With $`n` and $`n + 2` in
place of $`j` and $`n`, this says that the ratios $`p_{2n+2} / p_{2n}` increase: it is the
log-convexity of the even return probabilities used to identify the spectral radius with the norm of
convolution by $`\mu` on $`\mathcal{l}^2`.

## References

* R. Lyons and Y. Peres, _Probability on Trees and Networks_, Cambridge University Press, 2016,
  §6.1 and the proof of Proposition 6.6.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G] {μ : G → ℝ}

/-- For summable symmetric {lean}`μ`, the return probabilities satisfy
$`p_{j+n}^2 \le p_{2j} p_{2n}`, by the Cauchy–Schwarz inequality for $`\mu^{\cdot j}` and
$`\mu^{\cdot n}`. -/
theorem sq_returnProb_add_le (hμ : Summable μ) (hs : ∀ g, μ g⁻¹ = μ g) (j n : ℕ) :
    returnProb μ (j + n) ^ 2 ≤ returnProb μ (2 * j) * returnProb μ (2 * n) := by
  have h := abs_tsum_mul_le_l2Norm_mul_l2Norm (hμ.convPow j).sq (hμ.convPow n).sq
  rw [tsum_convPow_mul_convPow hμ hs] at h
  rw [returnProb_two_mul hμ hs, returnProb_two_mul hμ hs, ← sq_l2Norm, ← sq_l2Norm, ← mul_pow,
    ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

end TauCeti
