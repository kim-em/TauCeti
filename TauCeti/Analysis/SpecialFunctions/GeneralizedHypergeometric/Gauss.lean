/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Basic
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Clausen
import scripts.DocRoles

set_option doc.verso true

/-!
# The Gauss function as a generalized hypergeometric function, and Clausen's formula

The principal branch $`\mathbf{F}(\{a, b\}; \{c\}; \cdot)` $`=`
{forward_lean (ns := Complex)}`Complex.regularizedGeneralizedHypergeometric ({a, b} : Multiset ℂ) ({c} : Multiset ℂ)`
with two upper parameters and one lower parameter is the principal branch
{forward_lean}`Complex.regularizedGaussHypergeometric a b c` of the regularized Gauss function, and
likewise $`F(\{a, b\}; \{c\}; \cdot) = F(a, b; c; \cdot)`. Both functions are holomorphic on the cut
plane {forward_lean (ns := Complex)}`{z | 1 - z ∈ slitPlane}`, have the same power series on the
unit disk, and have the junk value $`0` off the cut plane, so they are equal everywhere, for all
parameters.

Clausen's formula (DLMF 16.12.2)

```
F(a, b; a + b + ½; z)² = F(2a, 2b, a + b; a + b + ½, 2a + 2b; z)
```

then extends by the identity theorem from the unit disk, where it is
{name}`TauCeti.ordinaryHypergeometric_sq_eq_regularizedHGFun`, to the cut plane.

## Main results

* {forward}`Complex.isPrincipalContinuation_regularizedGaussHypergeometric`,
  {forward}`Complex.regularizedGeneralizedHypergeometric_pair_singleton`,
  {forward}`Complex.generalizedHypergeometric_pair_singleton`: agreement with the Gauss function.
* {forward}`Complex.gaussHypergeometric_sq_clausen`: Clausen's formula on the cut plane.

## References

* NIST Digital Library of Mathematical Functions, 16.12.2, {url}`https://dlmf.nist.gov/16.12.E2`.
* G. E. Andrews, R. Askey, R. Roy, _Special Functions_, Cambridge University Press, 1999,
  Chapter 2, Exercise 13, p. 116.
* D. Duverney, _An Introduction to Hypergeometric Functions_, Birkhäuser, 2024, (4.40), p. 117.
-/

public section

namespace Complex

/-! ### Agreement with the Gauss function -/

/-- The principal branch of the regularized Gauss function is the principal continuation of the
series $`\mathbf{F}(a, b; c; \cdot)`. -/
theorem isPrincipalContinuation_regularizedGaussHypergeometric (a b c : ℂ) :
    IsPrincipalContinuation {a, b} {c} (regularizedGaussHypergeometric a b c) where
  differentiableOn := (analyticOnNhd_regularizedGaussHypergeometric a b c).differentiableOn
  eqOn_ball _ hz :=
    regularizedGaussHypergeometric_eq_regularizedGaussHGFun a b c (mem_ball_zero_iff.1 hz)

/-- *Agreement with the Gauss function*: $`\mathbf{F}(\{a, b\}; \{c\}; z) = \mathbf{F}(a, b; c; z)`,
for all parameters. On the cut plane both sides are the principal branch, and off it both are $`0`.
-/
@[simp↓] theorem regularizedGeneralizedHypergeometric_pair_singleton (a b c z : ℂ) :
    regularizedGeneralizedHypergeometric {a, b} {c} z = regularizedGaussHypergeometric a b c z := by
  have h : Multiset.card ({a, b} : Multiset ℂ) = Multiset.card ({c} : Multiset ℂ) + 1 := by simp
  by_cases hz : 1 - z ∈ slitPlane
  · exact (isPrincipalContinuation_regularizedGaussHypergeometric a b
      c).eqOn_regularizedGeneralizedHypergeometric h hz
  · rw [regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane h hz,
      regularizedGaussHypergeometric_of_one_sub_notMem_slitPlane hz]

/-- *Agreement with the Gauss function*: $`F(\{a, b\}; \{c\}; z) = F(a, b; c; z)`. For
$`c \in \{0, -1, -2, \ldots\}` both sides are $`0` by convention. -/
@[simp↓] theorem generalizedHypergeometric_pair_singleton (a b c z : ℂ) :
    generalizedHypergeometric {a, b} {c} z = gaussHypergeometric a b c z := by
  rw [generalizedHypergeometric_def, regularizedGeneralizedHypergeometric_pair_singleton,
    gaussHypergeometric_def]
  simp

/-! ### Clausen's formula -/

/-- *Clausen's formula* (DLMF 16.12.2) on the cut plane:
$`F(a, b; a + b + \tfrac{1}{2}; z)^2 = F(2a, 2b, a + b; a + b + \tfrac{1}{2}, 2a + 2b; z)` when
$`2a + 2b` is not in $`\{0, -1, -2, \ldots\}`. Then $`a + b + \tfrac{1}{2}` is not in that set
either, so both functions are defined. -/
theorem gaussHypergeometric_sq_clausen {a b : ℂ} (h : ∀ k : ℕ, 2 * a + 2 * b ≠ -k) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    generalizedHypergeometric {a, b} {a + b + 1 / 2} z ^ 2 =
      generalizedHypergeometric {2 * a, 2 * b, a + b} {a + b + 1 / 2, 2 * a + 2 * b} z := by
  have hc (k : ℕ) : a + b + 1 / 2 ≠ -k := fun hk =>
    h (2 * k + 1) (by push_cast; linear_combination 2 * hk)
  have hP := isPrincipalContinuation_regularizedGeneralizedHypergeometric
    (a := {2 * a, 2 * b, a + b}) (b := {a + b + 1 / 2, 2 * a + 2 * b}) (by simp)
  have hG := analyticOnNhd_regularizedGaussHypergeometric a b (a + b + 1 / 2)
  rw [generalizedHypergeometric_pair_singleton, gaussHypergeometric_def,
    generalizedHypergeometric_def]
  refine eqOn_setOf_one_sub_mem_slitPlane_of_eqOn_ball
    (f := fun w => (Gamma (a + b + 1 / 2) *
      regularizedGaussHypergeometric a b (a + b + 1 / 2) w) ^ 2) (g := fun w => _ * _)
    ((analyticOnNhd_const.mul hG).pow 2) (analyticOnNhd_const.mul (hP.differentiableOn.analyticOnNhd
      isOpen_setOf_one_sub_mem_slitPlane)) (fun w hw => ?_) hz
  have hw' := mem_ball_zero_iff.1 hw
  have hs := TauCeti.ordinaryHypergeometric_sq_eq_regularizedHGFun a b
    (fun k hk => h k (by rw [hk, neg_neg])) hw'
  rw [← gaussHypergeometric_eq_ordinaryHypergeometric a b hc hw', gaussHypergeometric_def] at hs
  beta_reduce
  rw [hs, hP.eqOn_ball hw, Multiset.pair_comm (a + b + 1 / 2)]
  simp

end Complex
