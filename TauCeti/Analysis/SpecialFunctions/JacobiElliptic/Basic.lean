/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Legendre
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# The Jacobi elliptic functions of a real variable

For a modulus $`k` with $`k^2 < 1`, the integral of the first kind $`\varphi \mapsto F(\varphi, k)`
is an order isomorphism of $`\mathbb{R}` ({name}`TauCeti.Real.legendreFOrderIso`). This file defines
its inverse, the *Jacobi amplitude* {forward_lean (ns := TauCeti.Real)}`jacobiAm k`, and the three
basic Jacobi elliptic functions (DLMF §22.16(i))

* {forward_lean (ns := TauCeti.Real)}`jacobiSn k u = Real.sin (jacobiAm k u)`;
* {forward_lean (ns := TauCeti.Real)}`jacobiCn k u = Real.cos (jacobiAm k u)`;
* {forward_lean (ns := TauCeti.Real)}`jacobiDn k u = √(1 - k ^ 2 * jacobiSn k u ^ 2)`,

as functions $`\mathbb{R} \to \mathbb{R}` with the modulus as first argument. For $`k^2 \ge 1` the
amplitude is the junk value {name}`id`; theorems that need $`k^2 < 1` say so.

We prove the basic theory:

* the amplitude inverts $`F`, is odd, continuous and strictly increasing, satisfies
  $`am(u + 2 n K) = am(u) + n \pi` and $`am(K) = \pi / 2`, has derivative $`\operatorname{dn}`, and
  is nonexpansive in its argument;
* the identities $`sn^2 + cn^2 = 1` and $`dn^2 + k^2 sn^2 = 1`, positivity of $`\operatorname{dn}`,
  and the parities of $`\operatorname{sn}`, $`\operatorname{cn}` and $`\operatorname{dn}` in the
  argument and in the modulus;
* the derivatives $`sn' = cn dn`, $`cn' = -sn dn`, $`dn' = -k^2 sn cn`, $`(sn^2)' = 2 sn cn dn`, and
  $`(\operatorname{cn} \operatorname{dn})' = -\operatorname{sn} (1 + k^2 - 2 k^2 \operatorname{sn}^2)`,
  and the first-order identity $`(sn')^2 = (cn dn)^2 = (1 - sn^2)(1 - k^2 sn^2)`, with
  {forward (full := TauCeti.Real.hasDerivAt_deriv_jacobiSn_sq)}`hasDerivAt_deriv_jacobiSn_sq` giving
  the second derivative of $`sn^2`;
* the antiperiods $`2K` of $`\operatorname{sn}` and $`\operatorname{cn}`, hence their period $`4K`,
  the period $`2K` of $`\operatorname{dn}`, the reflections
  $`\operatorname{sn}(2K - u) = \operatorname{sn}(u)`,
  $`\operatorname{cn}(2K - u) = -\operatorname{cn}(u)`,
  $`\operatorname{dn}(2K - u) = \operatorname{dn}(u)`, and the values at $`u = K`;
* the points where $`\operatorname{sn} = 1`, and hence that $`4K` is the least positive period of
  $`\operatorname{sn}`; $`\operatorname{sn}` maps the principal interval $`(-K, K)` into $`(-1, 1)`
  and is strictly increasing on $`[-K, K]`, $`sn^2` is strictly increasing on $`[0, K]`,
  $`\operatorname{sn}` is positive on $`(0, 2K)` and $`\operatorname{cn}` is positive on $`(-K, K)`;
* the degeneration at modulus $`0`: $`\operatorname{am} = \operatorname{id}`,
  $`\operatorname{sn} = \sin`, $`\operatorname{cn} = \cos`, $`\operatorname{dn} = 1`.

Here {forward_lean (ns := TauCeti.Real)}`K = legendreK k` is the complete integral of the first
kind.

## References

* NIST _Digital Library of Mathematical Functions_, Chapter 22, {url}`https://dlmf.nist.gov/22`.
* E. T. Whittaker and G. N. Watson, _A Course of Modern Analysis_, Chapter XXII.
-/

public section

noncomputable section

namespace TauCeti.Real

open _root_.Real Filter Set

/-! ### Definitions -/

/-- *The Jacobi amplitude* $`\operatorname{am}(u, k)` (DLMF §22.16(i)): for $`k^2 < 1`, the inverse
of the integral of the first kind $`\varphi \mapsto F(\varphi, k)`, so that
$`F(\operatorname{am}(u, k), k) = u`. For $`k^2 \ge 1` it is the junk value {name}`id`. -/
def jacobiAm (k : ℝ) : ℝ → ℝ :=
  if hk : k ^ 2 < 1 then (legendreFOrderIso hk).symm else id

/-- *The Jacobi elliptic function* $`\operatorname{sn}(u, k) = \sin(\operatorname{am}(u, k))`. -/
def jacobiSn (k u : ℝ) : ℝ := sin (jacobiAm k u)

/-- *The Jacobi elliptic function* $`\operatorname{cn}(u, k) = \cos(\operatorname{am}(u, k))`. -/
def jacobiCn (k u : ℝ) : ℝ := cos (jacobiAm k u)

/-- *The Jacobi elliptic function*
$`\operatorname{dn}(u, k) = \sqrt{1 - k^2 \operatorname{sn}^2(u, k)}`. -/
def jacobiDn (k u : ℝ) : ℝ := √(1 - k ^ 2 * jacobiSn k u ^ 2)

theorem jacobiSn_def (k u : ℝ) : jacobiSn k u = sin (jacobiAm k u) := (rfl)

theorem jacobiCn_def (k u : ℝ) : jacobiCn k u = cos (jacobiAm k u) := (rfl)

theorem jacobiDn_def (k u : ℝ) : jacobiDn k u = √(1 - k ^ 2 * jacobiSn k u ^ 2) := (rfl)

/-! ### The amplitude -/

/-- For $`k^2 < 1`, the inverse of the order isomorphism $`\varphi \mapsto F(\varphi, k)` is the
amplitude. -/
@[simp]
theorem coe_legendreFOrderIso_symm {k : ℝ} (hk : k ^ 2 < 1) :
    ⇑(legendreFOrderIso hk).symm = jacobiAm k := by
  simp only [jacobiAm, hk, ↓reduceDIte]

/-- For $`k^2 \ge 1` the amplitude is the junk value {name}`id`. -/
theorem jacobiAm_of_one_le_sq {k : ℝ} (hk : 1 ≤ k ^ 2) : jacobiAm k = id := by
  simp only [jacobiAm, hk.not_gt, ↓reduceDIte]

@[simp]
theorem legendreF_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : legendreF (jacobiAm k u) k = u := by
  simpa using (legendreFOrderIso hk).apply_symm_apply u

@[simp]
theorem jacobiAm_legendreF {k : ℝ} (hk : k ^ 2 < 1) (φ : ℝ) : jacobiAm k (legendreF φ k) = φ := by
  simpa using (legendreFOrderIso hk).symm_apply_apply φ

/-- For $`k^2 < 1`, $`am(u, k) = \varphi` exactly when $`F(\varphi, k) = u`. -/
theorem jacobiAm_eq_iff {k : ℝ} (hk : k ^ 2 < 1) {u φ : ℝ} :
    jacobiAm k u = φ ↔ legendreF φ k = u := by
  have h := (legendreFOrderIso hk).symm_apply_eq (x := φ) (y := u)
  simp only [coe_legendreFOrderIso_symm, coe_legendreFOrderIso] at h
  rw [h, eq_comm]

/-- The amplitude is strictly increasing, for every modulus. -/
theorem strictMono_jacobiAm (k : ℝ) : StrictMono (jacobiAm k) := by
  by_cases hk : k ^ 2 < 1
  · rw [← coe_legendreFOrderIso_symm hk]
    exact (legendreFOrderIso hk).symm.strictMono
  · rw [jacobiAm_of_one_le_sq (not_lt.1 hk)]
    exact strictMono_id

/-- The amplitude is continuous, for every modulus. -/
theorem continuous_jacobiAm (k : ℝ) : Continuous (jacobiAm k) := by
  by_cases hk : k ^ 2 < 1
  · rw [← coe_legendreFOrderIso_symm hk]
    exact (legendreFOrderIso hk).symm.continuous
  · rw [jacobiAm_of_one_le_sq (not_lt.1 hk)]
    exact continuous_id

@[simp]
theorem jacobiAm_zero (k : ℝ) : jacobiAm k 0 = 0 := by
  by_cases hk : k ^ 2 < 1
  · rw [jacobiAm_eq_iff hk, legendreF_zero]
  · rw [jacobiAm_of_one_le_sq (not_lt.1 hk), id]

/-- The amplitude is odd: $`\operatorname{am}(-u, k) = -\operatorname{am}(u, k)`. -/
@[simp]
theorem jacobiAm_neg (k u : ℝ) : jacobiAm k (-u) = -jacobiAm k u := by
  by_cases hk : k ^ 2 < 1
  · rw [jacobiAm_eq_iff hk, legendreF_neg, legendreF_jacobiAm hk]
  · simp [jacobiAm_of_one_le_sq (not_lt.1 hk)]

/-- The amplitude is even in the modulus. -/
@[simp]
theorem jacobiAm_neg_modulus (k : ℝ) : jacobiAm (-k) = jacobiAm k := by
  by_cases hk : k ^ 2 < 1
  · ext u
    rw [jacobiAm_eq_iff (by rwa [neg_sq]), legendreF_neg_modulus, legendreF_jacobiAm hk]
  · rw [jacobiAm_of_one_le_sq (by rw [neg_sq]; exact not_lt.1 hk),
      jacobiAm_of_one_le_sq (not_lt.1 hk)]

/-- At modulus $`0` the amplitude is the identity. -/
@[simp]
theorem jacobiAm_zero_modulus : jacobiAm 0 = id := by
  ext u
  rw [jacobiAm_eq_iff (by norm_num), id, legendreF_zero_modulus]

/-- *Quasi-periodicity of the amplitude*: $`am(u + 2 n K, k) = am(u, k) + n \pi` for every integer
{lean}`n`. -/
theorem jacobiAm_add_two_mul_int_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) (n : ℤ) :
    jacobiAm k (u + 2 * n * legendreK k) = jacobiAm k u + n * π := by
  rw [jacobiAm_eq_iff hk, legendreF_add_int_mul_pi hk, legendreF_jacobiAm hk]

theorem jacobiAm_add_two_mul_legendreK {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiAm k (u + 2 * legendreK k) = jacobiAm k u + π := by
  simpa using jacobiAm_add_two_mul_int_mul_legendreK hk u 1

/-- The amplitude at a quarter period is $`\pi / 2`: $`am(K, k) = \pi / 2`. -/
@[simp]
theorem jacobiAm_legendreK {k : ℝ} (hk : k ^ 2 < 1) : jacobiAm k (legendreK k) = π / 2 := by
  rw [jacobiAm_eq_iff hk, legendreK_def]

/-! ### Algebraic identities -/

@[simp]
theorem jacobiSn_sq_add_jacobiCn_sq (k u : ℝ) : jacobiSn k u ^ 2 + jacobiCn k u ^ 2 = 1 := by
  rw [jacobiSn_def, jacobiCn_def, sin_sq_add_cos_sq]

/-- For $`k^2 \le 1`, the radicand defining $`\operatorname{dn}` is nonnegative. -/
theorem one_sub_sq_mul_jacobiSn_sq_nonneg {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    0 ≤ 1 - k ^ 2 * jacobiSn k u ^ 2 := by
  rw [jacobiSn_def]
  exact (sub_nonneg.2 hk).trans (one_sub_sq_le_one_sub_sq_mul_sin_sq k _)

/-- For $`k^2 < 1`, the radicand defining $`\operatorname{dn}` is positive. -/
theorem one_sub_sq_mul_jacobiSn_sq_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    0 < 1 - k ^ 2 * jacobiSn k u ^ 2 := by
  rw [jacobiSn_def]
  exact one_sub_mul_sin_sq_pos hk _

theorem jacobiDn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    jacobiDn k u ^ 2 = 1 - k ^ 2 * jacobiSn k u ^ 2 := by
  rw [jacobiDn_def, sq_sqrt (one_sub_sq_mul_jacobiSn_sq_nonneg hk u)]

theorem jacobiDn_sq_add_sq_mul_jacobiSn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    jacobiDn k u ^ 2 + k ^ 2 * jacobiSn k u ^ 2 = 1 := by
  rw [jacobiDn_sq hk]
  ring

theorem jacobiDn_nonneg (k u : ℝ) : 0 ≤ jacobiDn k u := by
  rw [jacobiDn_def]
  exact sqrt_nonneg _

theorem jacobiDn_pos {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) : 0 < jacobiDn k u := by
  rw [jacobiDn_def]
  exact sqrt_pos.2 (one_sub_sq_mul_jacobiSn_sq_pos hk u)

theorem jacobiDn_le_one (k u : ℝ) : jacobiDn k u ≤ 1 := by
  rw [jacobiDn_def, jacobiSn_def]
  exact sqrt_le_one.2 (one_sub_sq_mul_sin_sq_le_one k _)

/-! ### Values at zero and parity -/

@[simp]
theorem jacobiSn_zero (k : ℝ) : jacobiSn k 0 = 0 := by simp [jacobiSn_def]

@[simp]
theorem jacobiCn_zero (k : ℝ) : jacobiCn k 0 = 1 := by simp [jacobiCn_def]

@[simp]
theorem jacobiDn_zero (k : ℝ) : jacobiDn k 0 = 1 := by simp [jacobiDn_def]

/-- $`\operatorname{sn}` is odd. -/
@[simp]
theorem jacobiSn_neg (k u : ℝ) : jacobiSn k (-u) = -jacobiSn k u := by
  simp [jacobiSn_def]

/-- $`\operatorname{cn}` is even. -/
@[simp]
theorem jacobiCn_neg (k u : ℝ) : jacobiCn k (-u) = jacobiCn k u := by
  simp [jacobiCn_def]

/-- $`\operatorname{dn}` is even. -/
@[simp]
theorem jacobiDn_neg (k u : ℝ) : jacobiDn k (-u) = jacobiDn k u := by
  simp [jacobiDn_def]

@[simp]
theorem jacobiSn_neg_modulus (k : ℝ) : jacobiSn (-k) = jacobiSn k := by
  ext u
  simp [jacobiSn_def]

@[simp]
theorem jacobiCn_neg_modulus (k : ℝ) : jacobiCn (-k) = jacobiCn k := by
  ext u
  simp [jacobiCn_def]

@[simp]
theorem jacobiDn_neg_modulus (k : ℝ) : jacobiDn (-k) = jacobiDn k := by
  ext u
  simp [jacobiDn_def]

/-! ### The degenerate modulus $`k = 0` -/

@[simp]
theorem jacobiSn_zero_modulus : jacobiSn 0 = sin := by
  ext u
  simp [jacobiSn_def]

@[simp]
theorem jacobiCn_zero_modulus : jacobiCn 0 = cos := by
  ext u
  simp [jacobiCn_def]

@[simp]
theorem jacobiDn_zero_modulus : jacobiDn 0 = 1 := by
  ext u
  simp [jacobiDn_def]

/-! ### Continuity and derivatives -/

theorem continuous_jacobiSn (k : ℝ) : Continuous (jacobiSn k) :=
  continuous_sin.comp (continuous_jacobiAm k)

theorem continuous_jacobiCn (k : ℝ) : Continuous (jacobiCn k) :=
  continuous_cos.comp (continuous_jacobiAm k)

theorem continuous_jacobiDn (k : ℝ) : Continuous (jacobiDn k) :=
  (continuous_const.sub (continuous_const.mul ((continuous_jacobiSn k).pow 2))).sqrt

/-- The derivative of the amplitude is $`\operatorname{dn}`: $`am'(u, k) = dn(u, k)` (DLMF
§22.16(i)). -/
theorem hasDerivAt_jacobiAm {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiAm k) (jacobiDn k u) u := by
  have hF := hasDerivAt_legendreF hk (jacobiAm k u)
  rw [legendreF_integrand_eq_inv_sqrt, ← jacobiSn_def, ← jacobiDn_def] at hF
  have h := hF.of_local_left_inverse (continuous_jacobiAm k).continuousAt
    (inv_ne_zero (jacobiDn_pos hk u).ne') (Eventually.of_forall (legendreF_jacobiAm hk))
  rwa [inv_inv] at h

/-- The Jacobi amplitude is nonexpansive in its real argument. -/
theorem lipschitzWith_jacobiAm (k : ℝ) : LipschitzWith 1 (jacobiAm k) := by
  by_cases hk : k ^ 2 < 1
  · refine lipschitzWith_of_nnNorm_deriv_le
      (fun u ↦ (hasDerivAt_jacobiAm hk u).differentiableAt) fun u ↦ ?_
    rw [(hasDerivAt_jacobiAm hk u).deriv]
    have hnorm : ‖jacobiDn k u‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (jacobiDn_nonneg k u)]
      exact jacobiDn_le_one k u
    exact_mod_cast hnorm
  · rw [jacobiAm_of_one_le_sq (le_of_not_gt hk)]
    exact LipschitzWith.id

/-- $`sn' = cn \cdot dn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiSn k) (jacobiCn k u * jacobiDn k u) u := by
  rw [show jacobiSn k = fun v ↦ sin (jacobiAm k v) from funext (jacobiSn_def k), jacobiCn_def]
  exact (hasDerivAt_jacobiAm hk u).sin

/-- $`cn' = -sn \cdot dn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiCn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiCn k) (-jacobiSn k u * jacobiDn k u) u := by
  rw [show jacobiCn k = fun v ↦ cos (jacobiAm k v) from funext (jacobiCn_def k), jacobiSn_def]
  exact (hasDerivAt_jacobiAm hk u).cos

/-- $`dn' = -k^2 \cdot sn \cdot cn` (DLMF §22.13(i)). -/
theorem hasDerivAt_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (jacobiDn k) (-k ^ 2 * jacobiSn k u * jacobiCn k u) u := by
  have h := (((hasDerivAt_jacobiSn hk u).pow 2).const_mul (k ^ 2)).const_sub 1 |>.sqrt
    (one_sub_sq_mul_jacobiSn_sq_pos hk u).ne'
  convert h using 1
  · exact funext fun v ↦ by rw [jacobiDn_def, Pi.pow_apply]
  · rw [Pi.pow_apply, ← jacobiDn_def,
      eq_div_iff (mul_ne_zero two_ne_zero (jacobiDn_pos hk u).ne')]
    ring

/-- The derivative of $`sn^2` is $`2 \cdot sn \cdot (cn \cdot dn)` for $`k^2 < 1` (DLMF §22.13(i)).
-/
theorem hasDerivAt_jacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun v ↦ jacobiSn k v ^ 2)
      (2 * jacobiSn k u * (jacobiCn k u * jacobiDn k u)) u := by
  simpa only [Nat.reduceSub, pow_one, Nat.cast_ofNat] using (hasDerivAt_jacobiSn hk u).fun_pow 2

/-- For $`k^2 \le 1`, the product $`cn \cdot dn` has square $`(1 - sn^2)(1 - k^2 sn^2)`. -/
theorem jacobiCn_mul_jacobiDn_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (u : ℝ) :
    (jacobiCn k u * jacobiDn k u) ^ 2 =
      (1 - jacobiSn k u ^ 2) * (1 - k ^ 2 * jacobiSn k u ^ 2) := by
  rw [mul_pow, jacobiDn_sq hk, ← jacobiSn_sq_add_jacobiCn_sq k u]
  ring

/-- *The first-order differential equation of $`\operatorname{sn}`* (DLMF §22.13(ii)):
$`(sn')^2 = (1 - sn^2)(1 - k^2 sn^2)`. -/
theorem deriv_jacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    deriv (jacobiSn k) u ^ 2 = (1 - jacobiSn k u ^ 2) * (1 - k ^ 2 * jacobiSn k u ^ 2) := by
  rw [(hasDerivAt_jacobiSn hk u).deriv, jacobiCn_mul_jacobiDn_sq hk.le]

/-- The derivative of $`\operatorname{cn} \operatorname{dn}`, written in $`\operatorname{sn}` alone:
for $`k^2 < 1`,
$`(\operatorname{cn} \operatorname{dn})' = -\operatorname{sn} (1 + k^2 - 2 k^2 \operatorname{sn}^2)`.
-/
theorem hasDerivAt_jacobiCn_mul_jacobiDn {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (fun v ↦ jacobiCn k v * jacobiDn k v)
      (-jacobiSn k u * (1 + k ^ 2 - 2 * k ^ 2 * jacobiSn k u ^ 2)) u := by
  convert (hasDerivAt_jacobiCn hk u).mul (hasDerivAt_jacobiDn hk u) using 1
  linear_combination jacobiSn k u * jacobiDn_sq_add_sq_mul_jacobiSn_sq hk.le u +
    k ^ 2 * jacobiSn k u * jacobiSn_sq_add_jacobiCn_sq k u

/-- For $`k^2 < 1`, the second derivative of $`sn^2` is
$`2 (1 - 2 (1 + k^2) sn^2 + 3 k^2 sn^4)` (DLMF §22.13). -/
theorem hasDerivAt_deriv_jacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    HasDerivAt (deriv fun v ↦ jacobiSn k v ^ 2)
      (2 * (1 - 2 * (1 + k ^ 2) * jacobiSn k u ^ 2 + 3 * k ^ 2 * (jacobiSn k u ^ 2) ^ 2)) u := by
  simp only [funext fun v ↦ (hasDerivAt_jacobiSn_sq hk v).deriv]
  convert ((hasDerivAt_jacobiSn hk u).const_mul 2).mul
    (hasDerivAt_jacobiCn_mul_jacobiDn hk u) using 1
  linear_combination -2 * jacobiCn_mul_jacobiDn_sq hk.le u

/-! ### Periods and values at the quarter period -/

/-- $`\operatorname{sn}` changes sign under a shift by $`2K`:
$`\operatorname{sn}(u + 2K) = -\operatorname{sn}(u)` (DLMF §22.4(iii)). -/
theorem jacobiSn_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiSn k) (2 * legendreK k) := fun u ↦ by
  rw [jacobiSn_def, jacobiAm_add_two_mul_legendreK hk, sin_add_pi, jacobiSn_def]

/-- $`\operatorname{cn}` changes sign under a shift by $`2K`:
$`\operatorname{cn}(u + 2K) = -\operatorname{cn}(u)` (DLMF §22.4(iii)). -/
theorem jacobiCn_antiperiodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Antiperiodic (jacobiCn k) (2 * legendreK k) := fun u ↦ by
  rw [jacobiCn_def, jacobiAm_add_two_mul_legendreK hk, cos_add_pi, jacobiCn_def]

/-- $`\operatorname{sn}` has period $`4K`. -/
theorem jacobiSn_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiSn k) (4 * legendreK k) := by
  have h := (jacobiSn_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- $`\operatorname{cn}` has period $`4K`. -/
theorem jacobiCn_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiCn k) (4 * legendreK k) := by
  have h := (jacobiCn_antiperiodic hk).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- $`\operatorname{dn}` has period $`2K`. -/
theorem jacobiDn_periodic {k : ℝ} (hk : k ^ 2 < 1) :
    Function.Periodic (jacobiDn k) (2 * legendreK k) := fun u ↦ by
  rw [jacobiDn_def, jacobiSn_antiperiodic hk, neg_sq, jacobiDn_def]

/-- $`\operatorname{sn}` is symmetric about $`K`:
$`\operatorname{sn}(2K - u) = \operatorname{sn}(u)`. -/
theorem jacobiSn_two_mul_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiSn k (2 * legendreK k - u) = jacobiSn k u := by
  rw [sub_eq_neg_add, jacobiSn_antiperiodic hk, jacobiSn_neg, neg_neg]

/-- $`\operatorname{cn}` is antisymmetric about $`K`:
$`\operatorname{cn}(2K - u) = -\operatorname{cn}(u)`. -/
theorem jacobiCn_two_mul_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiCn k (2 * legendreK k - u) = -jacobiCn k u := by
  rw [sub_eq_neg_add, jacobiCn_antiperiodic hk, jacobiCn_neg]

/-- $`\operatorname{dn}` is symmetric about $`K`:
$`\operatorname{dn}(2K - u) = \operatorname{dn}(u)`. -/
theorem jacobiDn_two_mul_legendreK_sub {k : ℝ} (hk : k ^ 2 < 1) (u : ℝ) :
    jacobiDn k (2 * legendreK k - u) = jacobiDn k u := by
  rw [sub_eq_neg_add, jacobiDn_periodic hk, jacobiDn_neg]

@[simp]
theorem jacobiSn_legendreK {k : ℝ} (hk : k ^ 2 < 1) : jacobiSn k (legendreK k) = 1 := by
  rw [jacobiSn_def, jacobiAm_legendreK hk, sin_pi_div_two]

@[simp]
theorem jacobiCn_legendreK {k : ℝ} (hk : k ^ 2 < 1) : jacobiCn k (legendreK k) = 0 := by
  rw [jacobiCn_def, jacobiAm_legendreK hk, cos_pi_div_two]

/-- $`dn(K, k) = \sqrt{1 - k^2}`, the complementary modulus. -/
@[simp]
theorem jacobiDn_legendreK {k : ℝ} (hk : k ^ 2 < 1) : jacobiDn k (legendreK k) = √(1 - k ^ 2) := by
  rw [jacobiDn_def, jacobiSn_legendreK hk, one_pow, mul_one]

/-- For $`k^2 < 1`, on the principal interval $`(-K, K)`, $`\operatorname{sn}` takes values in
$`(-1, 1)`. -/
theorem mapsTo_jacobiSn_Ioo {k : ℝ} (hk : k ^ 2 < 1) :
    MapsTo (jacobiSn k) (Ioo (-legendreK k) (legendreK k)) (Ioo (-1) 1) := by
  have h := (strictMono_jacobiAm k).mapsTo_Ioo (a := -legendreK k) (b := legendreK k)
  rw [jacobiAm_neg, jacobiAm_legendreK hk] at h
  exact fun u hu ↦ (jacobiSn_def k u).symm ▸ mapsTo_sin_Ioo (h hu)

/-- For $`k^2 < 1`, $`\operatorname{sn}` is strictly increasing on the closed principal interval
$`[-K, K]`. -/
theorem strictMonoOn_jacobiSn {k : ℝ} (hk : k ^ 2 < 1) :
    StrictMonoOn (jacobiSn k) (Icc (-legendreK k) (legendreK k)) := by
  have h := (strictMono_jacobiAm k).monotone.mapsTo_Icc (a := -legendreK k) (b := legendreK k)
  rw [jacobiAm_neg, jacobiAm_legendreK hk] at h
  intro x hx y hy hxy
  simpa only [jacobiSn_def] using strictMonoOn_sin (h hx) (h hy) (strictMono_jacobiAm k hxy)

/-- For $`k^2 < 1`, $`sn^2` is strictly increasing on $`[0, K]`. -/
theorem strictMonoOn_jacobiSn_sq {k : ℝ} (hk : k ^ 2 < 1) :
    StrictMonoOn (fun u ↦ jacobiSn k u ^ 2) (Icc 0 (legendreK k)) := by
  have hsub : Icc 0 (legendreK k) ⊆ Icc (-legendreK k) (legendreK k) :=
    Icc_subset_Icc_left (by linarith [legendreK_pos hk])
  have h0 : (0 : ℝ) ∈ Icc (-legendreK k) (legendreK k) :=
    hsub (left_mem_Icc.2 (legendreK_pos hk).le)
  intro x hx y hy hxy
  refine pow_lt_pow_left₀ (strictMonoOn_jacobiSn hk (hsub hx) (hsub hy) hxy) ?_ two_ne_zero
  simpa using (strictMonoOn_jacobiSn hk).monotoneOn h0 (hsub hx) hx.1

/-- For $`k^2 < 1`, $`\operatorname{sn}` is positive on $`(0, 2K)`. -/
theorem jacobiSn_pos {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} (hu : u ∈ Ioo 0 (2 * legendreK k)) :
    0 < jacobiSn k u := by
  have h2K : jacobiAm k (2 * legendreK k) = π := by
    simpa using jacobiAm_add_two_mul_legendreK hk 0
  rw [jacobiSn_def]
  exact sin_pos_of_pos_of_lt_pi (jacobiAm_zero k ▸ strictMono_jacobiAm k hu.1)
    (h2K ▸ strictMono_jacobiAm k hu.2)

/-- For $`k^2 < 1`, $`\operatorname{cn}` is positive on the principal interval $`(-K, K)`. -/
theorem jacobiCn_pos {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ}
    (hu : u ∈ Ioo (-legendreK k) (legendreK k)) : 0 < jacobiCn k u := by
  have h := (strictMono_jacobiAm k).mapsTo_Ioo (a := -legendreK k) (b := legendreK k)
  rw [jacobiAm_neg, jacobiAm_legendreK hk] at h
  exact (jacobiCn_def k u).symm ▸ cos_pos_of_mem_Ioo (h hu)

/-- $`\operatorname{sn}` attains the value $`1` exactly at the points $`K + 4 n K`,
$`n \in \mathbb{Z}`. -/
theorem jacobiSn_eq_one_iff {k : ℝ} (hk : k ^ 2 < 1) {u : ℝ} :
    jacobiSn k u = 1 ↔ ∃ n : ℤ, legendreK k + n * (4 * legendreK k) = u := by
  rw [jacobiSn_def, sin_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  have h := legendreF_add_int_mul_pi hk (π / 2) (2 * n)
  push_cast at h
  have hn : π / 2 + n * (2 * π) = π / 2 + 2 * n * π := by ring
  rw [eq_comm, jacobiAm_eq_iff hk, hn, h,
    ← legendreK_def]
  constructor <;> rintro rfl <;> ring

/-- $`4K` is the least positive period of $`\operatorname{sn}` (DLMF §22.4(i)). For $`k = 0` it is
the least positive period $`2\pi` of {name}`sin`. -/
theorem isLeast_jacobiSn_period {k : ℝ} (hk : k ^ 2 < 1) :
    IsLeast {p | 0 < p ∧ Function.Periodic (jacobiSn k) p} (4 * legendreK k) := by
  have hK := legendreK_pos hk
  refine ⟨⟨by positivity, jacobiSn_periodic hk⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := (jacobiSn_eq_one_iff hk).1 ((hper _).trans (jacobiSn_legendreK hk))
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have := Int.cast_pos.1 hn0
    exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  nlinarith

end TauCeti.Real
