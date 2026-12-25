/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LFunctions.Zeros.ZeroFreeRegion.RiemannZeta
import scripts.DocRoles

set_option doc.verso true

/-!
# The zero-free region for the zero multiset of the completed Riemann zeta function

The classical zero-free region of de la Vallée Poussin bounds the zeros of $`\zeta` away from the
line $`\operatorname{Re} s = 1`. Since the zero multiset
{forward_lean (ns := TauCeti.LFunctions)}`zetaZeroMult` is invariant under $`\rho \mapsto 1 - \rho`,
the same bound holds near the line $`\operatorname{Re} s = 0`, so the points of positive
multiplicity lie in the region
$`c / \log (|\operatorname{Im} \rho| + 3) \le \operatorname{Re} \rho \le 1 - c / \log (|\operatorname{Im} \rho| + 3)`.

## Main results

* {forward}`TauCeti.LFunctions.exists_div_log_le_re_of_zetaZeroMult_ne_zero`: the zero-free region
  on both sides of the critical strip, for the points of positive zero multiplicity.

## References

* H. Davenport, _Multiplicative Number Theory_, 3rd ed., §13.
-/

public section

open Complex

namespace TauCeti.LFunctions

/-- *The zero-free region on both sides of the critical strip.* There is $`c > 0` such that every
point $`\rho` of positive zero multiplicity satisfies
$`c / \log (|\operatorname{Im} \rho| + 3) \le \operatorname{Re} \rho \le 1 - c / \log (|\operatorname{Im} \rho| + 3)`.
-/
theorem exists_div_log_le_re_of_zetaZeroMult_ne_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, zetaZeroMult ρ ≠ 0 →
      c / Real.log (|ρ.im| + 3) ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log (|ρ.im| + 3) := by
  obtain ⟨c, hc, hζ⟩ := riemannZeta_zeroFreeRegion
  have hre {ρ : ℂ} (hρ : zetaZeroMult ρ ≠ 0) : ρ.re < 1 - c / Real.log (|ρ.im| + 3) := by
    obtain ⟨h0, -, h1⟩ := zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hρ
    by_contra h
    exact hζ ρ h1 (not_lt.mp h) h0
  refine ⟨c, hc, fun ρ hρ ↦ ⟨?_, (hre hρ).le⟩⟩
  -- The left bound is the right bound at the reflected zero `1 - ρ`.
  have h := hre (ρ := 1 - ρ) (by rwa [zetaZeroMult_one_sub])
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, abs_neg] at h
  linarith

end TauCeti.LFunctions
