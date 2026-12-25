/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LFunction
public import TauCeti.NumberTheory.ModularForms.LevelOne.Eigenbasis

import TauCeti.NumberTheory.ModularForms.LFunction.EulerProduct
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonvanishing of L-functions on the level-one newform basis

At level one, the canonical Hecke eigenbasis {forward_lean}`TauCeti.levelOneNewformBasis k` of
$`\operatorname{CuspForm}(\mathcal{SL}, k)` transports each $`f \in \operatorname{Newform}(1, k)`
along
$`\operatorname{map}(\operatorname{mapGL}(\mathbb{R}), \operatorname{Gamma1}(1)) = \mathcal{SL}`
without changing the underlying function on $`\mathbb{H}`, and the cusp at $`\infty` has strict
width $`1`. Consequently, on the Euler-product half-plane $`\operatorname{Re} s > k / 2 + 1`,
Mathlib's {name}`ModularForm.L` of {forward_lean (ns := TauCeti)}`levelOneNewformBasis k f`
coincides with the $`q`-expansion {name}`LSeries` of the cusp form underlying $`f` and therefore
does not vanish.

## Main results

* {forward}`TauCeti.L_levelOneNewformBasis_ne_zero`: for $`0 < k`,
  $`f \in \operatorname{Newform}(1, k)`, and
  {forward_lean (ns := TauCeti)}`(k : ℝ) / 2 + 1 < (s : ℂ).re`,
  $`\operatorname{L}(\operatorname{levelOneNewformBasis}(k, f), s) \ne 0` (with $`hk` the proof of
  $`0 < k`).

## References

* {cite "diamondshurman2005"}[F. Diamond and J. Shurman, _A first course in modular forms_],
  Proposition 5.8.5 and §5.9.
-/

public section

open CongruenceSubgroup HeckeRing.GL2 Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups

namespace TauCeti

/-- On the Euler-product half-plane $`\operatorname{Re} s > k / 2 + 1`, {name}`ModularForm.L` of the
level-one newform basis vector {lean}`levelOneNewformBasis k f` does not vanish. -/
theorem L_levelOneNewformBasis_ne_zero {k : ℤ} (hk : 0 < k) (f : Newform 1 k) {s : ℂ}
    (hs : (k : ℝ) / 2 + 1 < s.re) :
    ModularForm.L hk (levelOneNewformBasis k f) s ≠ 0 := by
  have hwidth : Subgroup.strictWidthInfty 𝒮ℒ = 1 := by
    rw [← Gamma1_one_map_eq_SL, strictWidthInfty_Gamma1]
  have hL := CuspForm.LSeries_qExpansion_coeff_eq hk (levelOneNewformBasis k f) hs
  rw [hwidth, Complex.ofReal_one, Complex.one_cpow, one_mul, coe_levelOneNewformBasis_apply] at hL
  rw [← hL]
  exact f.LSeries_ne_zero_of_lt_re (by linarith)

end TauCeti
