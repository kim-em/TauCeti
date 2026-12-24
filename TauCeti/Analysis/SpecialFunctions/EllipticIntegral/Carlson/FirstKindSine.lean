/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.JointAnalytic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Connection
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Pow
import scripts.DocRoles

set_option doc.verso true

/-!
# The integral of the first kind as a function of $`\sin \varphi`

For a complex modulus $`k`, Carlson's form of the incomplete integral of the first kind as a
function of $`x = \sin \varphi` is

$`g(x) = x R_F(1 - x^2, 1 - k^2 x^2, 1)`,

defined on the domain
$`D_k = \{x \mid 1 - x^2 \in \operatorname{slitPlane}, 1 - k^2 x^2 \in \operatorname{slitPlane}\}`.
For real $`|\varphi| \le \pi / 2` and $`k^2 \sin^2 \varphi < 1`, $`g(\sin \varphi) = F(\varphi, k)`
({name (scope := "TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Carlson.Legendre")}`TauCeti.Real.ofReal_legendreF_eq_carlsonRF`).
This file proves that $`g` is a primitive of $`(1 - x^2)^{-1/2} (1 - k^2 x^2)^{-1/2}` on $`D_k`
(DLMF 19.25.33 with $`p = n`, and 22.15.11 for real arguments), which is the differential equation
of the inverse of Jacobi's $`sn(\cdot, k)`, and that $`D_k` is open and star-shaped about $`0`, the
setting for the identity theorem on $`D_k`.

By the chain rule {name}`HasDerivAt.carlsonRF`, $`g'(x)` is $`R_F(1 - x^2, 1 - k^2 x^2, 1)` plus
$`1/3` of $`S = x^2 (R_D(1 - k^2 x^2, 1, 1 - x^2) + k^2 R_D(1 - x^2, 1, 1 - k^2 x^2))`. The
connection formula {name}`Complex.sub_mul_carlsonRD_add_sub_mul_carlsonRD` (DLMF 19.21.8) at
$`(1 - x^2, 1, 1 - k^2 x^2)` evaluates $`S` as
$`3 (1 - x^2)^{-1/2} (1 - k^2 x^2)^{-1/2} - 3 R_F(1 - x^2, 1 - k^2 x^2, 1)`.

## Main results

* {forward}`Complex.hasDerivAt_mul_carlsonRF`: $`g'(x) = (1 - x^2)^{-1/2} (1 - k^2 x^2)^{-1/2}` on
  $`D_k`.
* {forward}`Complex.analyticOnNhd_mul_carlsonRF`: $`g` is holomorphic on $`D_k`.
* {forward}`Complex.isOpen_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane`,
  {forward}`Complex.starConvex_zero_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane`:
  $`D_k` is open and star-shaped about $`0`.

## References

* NIST _Digital Library of Mathematical Functions_, §19.25(v) and §22.15(ii),
  {url}`https://dlmf.nist.gov/19.25.v` and {url}`https://dlmf.nist.gov/22.15.ii`.
* D. F. Lawden, _Elliptic Functions and Applications_, Springer, 1989, §8.14.
-/

public section

open Set

namespace Complex

/-- *The integral of the first kind as a function of $`\sin \varphi`* has derivative
$`(1 - x^2)^{-1/2} (1 - k^2 x^2)^{-1/2}` (DLMF 19.25.33 with $`p = n`): for every complex {lean}`k`
and every {lean}`x` with $`1 - x^2` and $`1 - k^2 x^2` in the slit plane,
$`x \mapsto x R_F(1 - x^2, 1 - k^2 x^2, 1)` has this derivative at {lean}`x`. -/
theorem hasDerivAt_mul_carlsonRF {k x : ℂ} (hx : 1 - x ^ 2 ∈ slitPlane)
    (hkx : 1 - k ^ 2 * x ^ 2 ∈ slitPlane) :
    HasDerivAt (fun y ↦ y * carlsonRF (1 - y ^ 2) (1 - k ^ 2 * y ^ 2) 1)
      ((1 - x ^ 2) ^ (-1 / 2 : ℂ) * (1 - k ^ 2 * x ^ 2) ^ (-1 / 2 : ℂ)) x := by
  have ha : HasDerivAt (fun y : ℂ ↦ 1 - y ^ 2) (-(2 * x)) x := by
    simpa using ((hasDerivAt_pow 2 x).const_sub 1)
  have hb : HasDerivAt (fun y : ℂ ↦ 1 - k ^ 2 * y ^ 2) (-(k ^ 2 * (2 * x))) x := by
    simpa using (((hasDerivAt_pow 2 x).const_mul (k ^ 2)).const_sub 1)
  have hR := (hasDerivAt_id x).mul
    (ha.carlsonRF hb (hasDerivAt_const x (1 : ℂ)) hx hkx one_mem_slitPlane)
  refine hR.congr_deriv ?_
  have hconn := sub_mul_carlsonRD_add_sub_mul_carlsonRD hx (Or.inl one_mem_slitPlane) hkx
  rw [carlsonRF_comm_right, carlsonRD_comm 1, one_cpow, one_mul] at hconn
  have hexp : (-1 / 2 : ℂ) = -(1 / 2) := by norm_num
  rw [hexp]
  simp only [id_eq, one_mul]
  linear_combination (-1 / 3 : ℂ) * hconn

/-- The domain
$`\{x \mid 1 - x^2 \in \operatorname{slitPlane}, 1 - k^2 x^2 \in \operatorname{slitPlane}\}` of
$`x \mapsto x R_F(1 - x^2, 1 - k^2 x^2, 1)` is open. -/
theorem isOpen_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane (k : ℂ) :
    IsOpen {x : ℂ | 1 - x ^ 2 ∈ slitPlane ∧ 1 - k ^ 2 * x ^ 2 ∈ slitPlane} :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

/-- The domain
$`\{x \mid 1 - x^2 \in \operatorname{slitPlane}, 1 - k^2 x^2 \in \operatorname{slitPlane}\}` of
$`x \mapsto x R_F(1 - x^2, 1 - k^2 x^2, 1)` is star-shaped about $`0`: if $`x^2 \notin [1, \infty)`
and $`k^2 x^2 \notin [1, \infty)`, the same holds for $`t x` with $`0 \le t \le 1`. -/
theorem starConvex_zero_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane (k : ℂ) :
    StarConvex ℝ 0 {x : ℂ | 1 - x ^ 2 ∈ slitPlane ∧ 1 - k ^ 2 * x ^ 2 ∈ slitPlane} := by
  have h := starConvex_zero_setOf_one_sub_pow_mem_slitPlane 2
  -- The second condition is the first one pulled back along `x ↦ k x`.
  have hk := StarConvex.linear_preimage ((LinearMap.mulLeft ℂ k).restrictScalars ℝ)
    (by rwa [map_zero])
  simp only [preimage, LinearMap.restrictScalars_apply, LinearMap.mulLeft_apply, mul_pow,
    mem_ofPred_eq] at hk
  exact h.inter hk

/-- The integral of the first kind as a function of $`\sin \varphi`,
$`x \mapsto x R_F(1 - x^2, 1 - k^2 x^2, 1)`, is holomorphic on its domain
$`\{x \mid 1 - x^2 \in \operatorname{slitPlane}, 1 - k^2 x^2 \in \operatorname{slitPlane}\}`. -/
theorem analyticOnNhd_mul_carlsonRF (k : ℂ) :
    AnalyticOnNhd ℂ (fun y ↦ y * carlsonRF (1 - y ^ 2) (1 - k ^ 2 * y ^ 2) 1)
      {x : ℂ | 1 - x ^ 2 ∈ slitPlane ∧ 1 - k ^ 2 * x ^ 2 ∈ slitPlane} :=
  DifferentiableOn.analyticOnNhd (fun _ hx ↦
    (hasDerivAt_mul_carlsonRF hx.1 hx.2).differentiableAt.differentiableWithinAt)
    (isOpen_setOf_one_sub_sq_mem_slitPlane_and_one_sub_mul_sq_mem_slitPlane k)

end Complex
