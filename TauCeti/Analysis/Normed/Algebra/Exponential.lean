/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import TauCeti.Analysis.Normed.Algebra.QuadraticRemainder
import TauCeti.Topology.Algebra.Field
import scripts.DocRoles

set_option doc.verso true

/-!
# The normed-algebra exponential

For an algebra $`A` over a field, with $`A` a topological ring, the third partial sum of
{name}`NormedSpace.expSeries` is $`1 + x + 2^{-1} \cdot x^2`. This identity needs no norm or
completeness assumption. In a complete normed algebra, the exponential agrees with this quadratic
truncation to third order at the origin; this file records that estimate in
{name}`Asymptotics.IsBigO` form. The exponential is also multiplicative on scalar multiples of a
fixed element ({forward}`NormedSpace.exp_add_smul`). The file also bounds the norm of the
exponential by a scalar exponential, comparing the exponential series termwise with the series of
{name}`Real.exp`.

The exponential is analytic at $`0` with power series {name}`NormedSpace.expSeries`, so the
statement is the Taylor formula {name}`HasFPowerSeriesAt.isBigO_sub_partialSum_pow` at $`n = 3`,
once the third partial sum of {forward_lean (ns := NormedSpace)}`expSeries` is evaluated. The
quadratic order pins down the second-order term of the Baker--Campbell--Hausdorff expansion.

## Main results

* {forward}`RCLike.exp_ofReal`: the exponential on real scalars in real or complex normed fields.
* {forward}`RCLike.norm_exp`: the norm of the exponential of a real or complex scalar is the real
  exponential of its real part.
* {forward}`IsIdempotentElem.hasSum_exp_series_mul`: for an idempotent $`P` commuting with $`a`, a
  sum $`s` of the exponential series of $`a` gives the sum $`P \cdot s + 1 - P` of the series of
  $`P \cdot a`, with no completeness assumption.
* {forward}`IsIdempotentElem.exp_mul`: for an idempotent $`P` commuting with $`a`,
  $`\exp (P \cdot a) = P \cdot \exp a + 1 - P`.
* {forward}`IsIdempotentElem.exp_smul`: for an idempotent $`e`,
  $`\exp (z \cdot e) = \exp z \cdot e + (1 - e)`; in particular $`\exp(2\pi i \cdot e) = 1`
  ({forward}`IsIdempotentElem.exp_two_pi_I_smul`).
* {forward}`NormedSpace.exp_smul_of_mul_self_eq_smul`: if $`x \cdot x = c \cdot x` with $`c \ne 0`,
  then $`\exp (z \cdot x) = 1 + ((\exp (c \cdot z) - 1) / c) \cdot x`.
* {forward}`NormedSpace.exp_real_smul_one`: the exponential of a real scalar multiple of the unit.
* {forward}`NormedSpace.contDiff_exp`: the exponential is smooth of every order, including analytic.
* {forward}`NormedSpace.tendsto_exp_nhds_zero_nhds_one`: the exponential tends to $`1` at the
  origin.
* {forward}`Topology.IsInducing.exists_mem_nhds_preimage_image_exp_subset` controls the preimage of
  the exponential image of a small neighborhood under an inducing map that sends one to one.
* {forward}`NormedSpace.expSeries_partialSum_three`: the third partial sum of the exponential series
  is $`1 + x + 2^{-1} \cdot x^2`.
* {forward}`NormedSpace.isBigO_exp_comp_sub_sum_range`: if $`f \to 0` along a filter, then
  $`\exp(f(x))` agrees with the $`n`-th partial sum of the exponential series at $`f(x)` up to
  $`O(\|f x\|^n)`.
* {forward}`NormedSpace.isBigO_exp_sub_quadratic`: $`\exp x - (1 + x + 2^{-1} \cdot x^2)` is
  $`O(\|x\|^3)` at the origin.
* {forward}`NormedSpace.hasSum_exp_sub_one`: $`\exp x - 1 = \sum_n ((n + 1)!)^{-1} \cdot x^{n + 1}`.
* {forward}`NormedSpace.exp_add_smul`: $`\exp` is multiplicative on scalar multiples of a fixed
  element.
* {forward}`NormedSpace.exp_add_real_smul_one`: $`\exp(a + c \cdot 1) = e^c \cdot \exp a` for
  real $`c`.
* {forward}`TauCeti.norm_exp_le_mul_exp_of_norm_pow_le`: if $`\|x^n\| \le M \cdot r^n` for every
  $`n`, then $`\|\exp x\| \le M \cdot e^r`; in particular $`\|\exp x\| \le e^{\|x\|}` when
  $`\|1\| \le 1` ({forward}`TauCeti.norm_exp_le_exp_norm`, with the scalar-multiple form
  {forward}`TauCeti.norm_exp_smul_le`), and $`\|\exp x - 1\| \le e^{\|x\|} - 1` in a complete
  algebra ({forward}`TauCeti.norm_exp_sub_one_le`), and power-bounded elements satisfy
  $`\|\exp(s \cdot b)\| \le M \cdot e^{\|s\|}`
  ({forward}`TauCeti.norm_exp_smul_le_mul_exp_of_norm_pow_le`).
* {forward}`TauCeti.norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le`: if the powers of $`\exp x`
  are bounded by $`C`, then $`\|\exp(t \cdot x)\| \le C \cdot e^{\|x\|}` uniformly in $`t \ge 0`.
* {forward}`TauCeti.norm_exp_smul_one_le`: $`\|\exp(c \cdot 1)\| \le e^c` for real $`c` when
  $`\|1\| \le 1`.
* {forward}`TauCeti.exists_exp_eq_add_mul`: quadratic truncation remainder
  $`\exp x = 1 + x + x^2/2 + x \cdot r` with $`\|r\| \le \|x\|^2` for $`\|x\| \le 1 / 2`.

## Provenance

{forward}`TauCeti.exists_exp_eq_add_mul` is adapted from
[New.DiscreteSeries.exists_exp_eq_add_mul][MinorSecondOrder-40] in [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(commit [72fead1][grhlean-72fead1],
[src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean][MinorSecondOrder], Apache 2.0, Copyright
2026 Anthropic, PBC), generalized from complex matrices to complete normed algebras over an
{name}`RCLike` field, with its series-tail estimate factored out as
{name}`HasSum.exists_eq_sum_range_three_add_mul`.

[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[MinorSecondOrder]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean
[MinorSecondOrder-40]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean#L40
-/

public section

open Asymptotics Filter Topology
open scoped Nat ContDiff

noncomputable section

namespace NormedSpace

/-- The scalar series with inverse factorial coefficients has infinite radius in every normed
algebra over a characteristic-zero normed field with continuous rational scalar action. -/
@[simp]
theorem _root_.FormalMultilinearSeries.ofScalars_factorial_inv_radius_eq_top
    (𝕂 A : Type*) [NontriviallyNormedField 𝕂] [CharZero 𝕂] [ContinuousSMul ℚ 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] :
    (FormalMultilinearSeries.ofScalars A fun n ↦ (n.factorial⁻¹ : 𝕂)).radius = ⊤ := by
  rw [← expSeries_eq_ofScalars, expSeries_radius_eq_top]

section Algebra

variable (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A]
  [TopologicalSpace A] [IsTopologicalRing A]

/-- For an algebra {lean}`A` over a field, with {lean}`A` a topological ring, the third partial sum
of the exponential series is the quadratic truncation $`1 + x + 2^{-1} \cdot x^2`. -/
@[simp]
theorem expSeries_partialSum_three (x : A) :
    (expSeries 𝕂 A).partialSum 3 x = 1 + x + (2⁻¹ : 𝕂) • x ^ 2 := by
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial]

end Algebra

/-- Exponentiating a real scalar multiple of the unit gives the real exponential
multiple of the unit in every real normed algebra. -/
@[simp]
theorem exp_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (x : ℝ) :
    exp (x • (1 : A)) = Real.exp x • 1 := by
  simpa only [Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ] using
    (NormedSpace.algebraMap_exp_comm (𝔸 := A) x).symm

/-- The exponential of a real scalar in a real or complex normed field is its real exponential. -/
@[simp]
theorem _root_.RCLike.exp_ofReal {𝕜 : Type*} [RCLike 𝕜] (x : ℝ) :
    exp (x : 𝕜) = (Real.exp x : 𝕜) := by
  simpa only [RCLike.real_smul_eq_coe_mul, mul_one] using (exp_real_smul_one (A := 𝕜) x)

/-- The norm of the exponential of a real or complex scalar is the real exponential of its real
part. -/
theorem _root_.RCLike.norm_exp {𝕜 : Type*} [RCLike 𝕜] (w : 𝕜) :
    ‖exp w‖ = Real.exp (RCLike.re w) := by
  have hconj : (starRingEnd 𝕜) (exp w) = exp ((starRingEnd 𝕜) w) :=
    map_exp _ RCLike.continuous_conj w
  have hsq : (‖exp w‖ : 𝕜) ^ 2 = ((Real.exp (RCLike.re w) ^ 2 : ℝ) : 𝕜) := by
    rw [← RCLike.mul_conj, hconj, ← exp_add, RCLike.add_conj, ← Real.exp_natCast_mul,
      ← RCLike.exp_ofReal]
    push_cast
    ring_nf
  have h := congrArg RCLike.re hsq
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re, RCLike.ofReal_re] at h
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le two_ne_zero).1 h

variable (𝕂 : Type*) {A : Type*} [NontriviallyNormedField 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [ContinuousSMul ℚ 𝕂] [CompleteSpace A]

/-- The exponential on a complete normed algebra is smooth of every order, including analytic. -/
theorem contDiff_exp {k : ℕ∞ω} : ContDiff 𝕂 k (exp : A → A) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  exact AnalyticOnNhd.contDiff fun x _ ↦ exp_analytic x

include 𝕂 in
/-- The exponential on a complete normed algebra is continuous at $`0`, with value $`1`. -/
theorem tendsto_exp_nhds_zero_nhds_one : Tendsto (exp : A → A) (𝓝 (0 : A)) (𝓝 (1 : A)) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa only [exp_zero] using (exp_analytic (𝕂 := 𝕂) (0 : A)).continuousAt.tendsto

/-- *The Taylor estimate for the exponential along a filter.* If {lean}`f` tends to $`0` along
{lean}`l` in a complete normed algebra, then $`\exp(f(x))` agrees with the partial sum
$`\sum_{j \in \operatorname{range}(n)} (j!)^{-1} \cdot f(x)^j` of the exponential series up to
$`O(\|f x\|^n)`. -/
theorem isBigO_exp_comp_sub_sum_range {α : Type*} {l : Filter α} {f : α → A}
    (hf : Tendsto f l (𝓝 0)) (n : ℕ) :
    (fun x ↦ exp (f x) - ∑ j ∈ Finset.range n, ((j ! : 𝕂))⁻¹ • f x ^ j) =O[l]
      fun x ↦ ‖f x‖ ^ n := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa [Function.comp_def, FormalMultilinearSeries.partialSum, expSeries_apply_eq] using
    ((exp_hasFPowerSeriesAt_zero (𝕂 := 𝕂) (𝔸 := A)).isBigO_sub_partialSum_pow n).comp_tendsto hf

/-- *The quadratic Taylor estimate for the exponential.*  In a complete normed algebra,
$`\exp x - (1 + x + 2^{-1} \cdot x^2)` is $`O(\|x\|^3)` as $`x \to 0`. -/
theorem isBigO_exp_sub_quadratic :
    (fun x : A ↦ exp x - (1 + x + (2⁻¹ : 𝕂) • x ^ 2)) =O[𝓝 (0 : A)] fun x ↦ ‖x‖ ^ 3 := by
  simpa [Finset.sum_range_succ, add_assoc] using
    isBigO_exp_comp_sub_sum_range 𝕂 (A := A) tendsto_id 3

/-- *The exponential series without its constant term.* In a complete normed algebra,
$`\exp x - 1 = \sum_n ((n + 1)!)^{-1} \cdot x^{n + 1}`, the form a power series without constant
term takes. -/
theorem hasSum_exp_sub_one (x : A) :
    HasSum (fun n : ℕ ↦ (((n + 1)! : 𝕂))⁻¹ • x ^ (n + 1)) (exp x - 1) := by
  let _ : CharZero 𝕂 := DivisionRing.charZero_of_continuousSMul_rat
  simpa using (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := 𝕂) x)

/-! ### Additivity and cancellation in a complete normed algebra -/

section Normed

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]
  [CompleteSpace A]

/-- The exponential is multiplicative on scalar multiples of a fixed element:
{lean}`exp ((s + t) • a) = exp (s • a) * exp (t • a)`. -/
theorem exp_add_smul (a : A) (s t : 𝕂) :
    exp ((s + t) • a) = exp (s • a) * exp (t • a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ 𝕂 A
  rw [add_smul, exp_add_of_commute (((Commute.refl a).smul_left _).smul_right _)]

end Normed

/-- Adding a real scalar multiple of the unit scales the exponential by the real exponential:
{lean}`exp (a + c • 1) = Real.exp c • exp a`. -/
theorem exp_add_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (a : A) (c : ℝ) : exp (a + c • (1 : A)) = Real.exp c • exp a := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
  rw [exp_add_of_commute ((Commute.one_right a).smul_right c), exp_real_smul_one, mul_smul_comm,
    mul_one]

/-- If a map preserves one and induces the topology, every neighborhood of one
contains the preimage of the exponential image of some neighborhood of zero. -/
theorem _root_.Topology.IsInducing.exists_mem_nhds_preimage_image_exp_subset
    {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [CompleteSpace A]
    {G : Type*} [One G] [TopologicalSpace G] {f : G → A}
    (hf : Topology.IsInducing f) (h1 : f 1 = 1) {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (0 : A), f ⁻¹' (exp '' U) ⊆ V := by
  rw [hf.nhds_eq_comap, h1] at hV
  obtain ⟨W, hw, hs⟩ := mem_comap.mp hV
  have ht := tendsto_exp_nhds_zero_nhds_one ℚ (A := A)
  exact ⟨exp ⁻¹' W, ht hw, (Set.preimage_mono (Set.image_preimage_subset exp W)).trans hs⟩

end NormedSpace

namespace TauCeti

open NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸]

/-! ### The exponential along an idempotent -/

/-- For an idempotent {lean}`P` commuting with {lean}`a`, a sum {lean}`s` of the exponential series
$`\sum_n (n!)^{-1} \cdot a^n` of {lean}`a` gives the sum $`P \cdot s + 1 - P` of the exponential
series of $`P \cdot a`. This needs no completeness: it is the series form of
{forward}`IsIdempotentElem.exp_mul`. -/
theorem _root_.IsIdempotentElem.hasSum_exp_series_mul {𝕂 : Type*} [Field 𝕂] [Algebra 𝕂 𝔸]
    {P a s : 𝔸} (hP : IsIdempotentElem P) (hPa : Commute P a)
    (hs : HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • a ^ n) s) :
    HasSum (fun n : ℕ ↦ (n !⁻¹ : 𝕂) • (P * a) ^ n) (P * s + 1 - P) := by
  have h := (hs.mul_left P).update 0 1
  have hf : Function.update (fun n : ℕ ↦ P * ((n !⁻¹ : 𝕂) • a ^ n)) 0 1 =
      fun n ↦ (n !⁻¹ : 𝕂) • (P * a) ^ n := by
    funext n
    rcases n with _ | n
    · simp
    · rw [hPa.mul_pow, hP.pow_succ_eq]
      simp
  rw [hf] at h
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, mul_one] at h
  rwa [show (1 : 𝔸) - P + P * s = P * s + 1 - P by abel] at h

/-- For an idempotent {lean}`P` commuting with {lean}`a`, the exponential of $`P \cdot a` is
{lean}`exp a` on the range of {lean}`P` and the identity on the range of $`1 - P`. -/
theorem _root_.IsIdempotentElem.exp_mul [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] {P a : 𝔸}
    (hP : IsIdempotentElem P) (hPa : Commute P a) : exp (P * a) = P * exp a + 1 - P :=
  (exp_series_hasSum_exp' (𝕂 := ℚ) (P * a)).unique
    (hP.hasSum_exp_series_mul hPa (exp_series_hasSum_exp' (𝕂 := ℚ) a))

/-- The exponential of a scalar multiple of an idempotent {lean}`e` is the scalar exponential on the
range of {lean}`e` and the identity on the range of $`1 - e`:
{lean}`exp (z • e) = exp z • e + (1 - e)`. -/
theorem _root_.IsIdempotentElem.exp_smul {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CharZero 𝕂]
    [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {e : 𝔸}
    (he : IsIdempotentElem e) (z : 𝕂) : exp (z • e) = exp z • e + (1 - e) := by
  have hz := (exp_series_hasSum_exp' (𝕂 := 𝕂) z).map (algebraMap 𝕂 𝔸) (continuous_algebraMap 𝕂 𝔸)
  simp only [Function.comp_def, smul_eq_mul, map_mul, map_pow, ← Algebra.smul_def] at hz
  have h := he.hasSum_exp_series_mul (Algebra.commutes z e).symm hz
  rw [← Algebra.commutes z e, ← Algebra.smul_def z e] at h
  rw [congrFun (exp_eq_tsum 𝕂) (z • e), h.tsum_eq, Algebra.smul_def (exp z), Algebra.commutes,
    add_sub_assoc]

/-- If $`x \cdot x = c \cdot x` for a nonzero scalar {lean}`c`, then
{lean}`exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x` for every scalar {lean}`z`. The element
$`c^{-1} \cdot x` is idempotent, so this is {name}`IsIdempotentElem.exp_smul` at $`c^{-1} \cdot x`,
whose series argument follows {name}`IsIdempotentElem.exp_mul`. -/
theorem _root_.NormedSpace.exp_smul_of_mul_self_eq_smul {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [CompleteSpace 𝕂] [NormedAlgebra 𝕂 𝔸] {x : 𝔸} {c : 𝕂}
    (hc : c ≠ 0) (hx : x * x = c • x) (z : 𝕂) :
    exp (z • x) = 1 + ((exp (c * z) - 1) / c) • x := by
  have he : IsIdempotentElem (c⁻¹ • x) := by
    rw [IsIdempotentElem, smul_mul_smul_comm, hx]
    simp [smul_smul, hc]
  have hzx : z • x = (c * z) • (c⁻¹ • x) := by
    simp [smul_smul, mul_right_comm c z, hc]
  have hcoef : ((exp (c * z) - 1) / c) • x = exp (c * z) • (c⁻¹ • x) - c⁻¹ • x := by
    simp [div_eq_mul_inv, sub_mul, sub_smul, smul_smul]
  rw [hzx, he.exp_smul, hcoef]
  abel

/-- The exponential of $`2\pi i` times an idempotent is $`1`. -/
theorem _root_.IsIdempotentElem.exp_two_pi_I_smul [NormedAlgebra ℂ 𝔸] {e : 𝔸}
    (he : IsIdempotentElem e) : exp ((2 * Real.pi * Complex.I) • e) = 1 := by
  rw [he.exp_smul, ← Complex.exp_eq_exp_ℂ, Complex.exp_two_pi_mul_I, one_smul, add_sub_cancel]

/-! ### Norm bounds by a scalar exponential -/

/-- In a normed $`\mathbb{Q}`-algebra, if the powers of {lean}`x` satisfy
$`\|x^n\| \le M \cdot r^n`, then {lean}`‖exp x‖ ≤ M * Real.exp r`. -/
theorem norm_exp_le_mul_exp_of_norm_pow_le [NormedAlgebra ℚ 𝔸] {x : 𝔸} {M r : ℝ}
    (h : ∀ n : ℕ, ‖x ^ n‖ ≤ M * r ^ n) : ‖exp x‖ ≤ M * Real.exp r := by
  rw [exp_eq_tsum ℚ, Real.exp_eq_exp_ℝ]
  refine tsum_of_norm_bounded ((exp_series_hasSum_exp' (𝕂 := ℝ) r).mul_left M) fun n ↦ ?_
  rw [norm_smul, smul_eq_mul, mul_left_comm, ← Rat.norm_cast_real]
  gcongr
  · simp
  · exact h n

/-- In a normed $`\mathbb{Q}`-algebra whose unit has norm at most one, the exponential is
norm-bounded by the scalar exponential of the norm: {lean}`‖exp x‖ ≤ Real.exp ‖x‖`. -/
theorem norm_exp_le_exp_norm [NormedAlgebra ℚ 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (x : 𝔸) :
    ‖exp x‖ ≤ Real.exp ‖x‖ := by
  have hpow (n : ℕ) : ‖x ^ n‖ ≤ 1 * ‖x‖ ^ n := by
    rw [one_mul]
    cases n with
    | zero => simpa only [pow_zero] using h_one
    | succ m => exact norm_pow_le' x m.succ_pos
  simpa only [one_mul] using norm_exp_le_mul_exp_of_norm_pow_le hpow

/-- In a complete normed $`\mathbb{Q}`-algebra, the exponential is within {lean}`Real.exp ‖x‖ - 1`
of the unit: {lean}`‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1`. No bound on $`\|1\|` is needed, since the
constant term cancels. -/
theorem norm_exp_sub_one_le [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸] (x : 𝔸) :
    ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  refine (hasSum_exp_sub_one ℚ x).norm_le_of_bounded
    (by simpa only [← Real.exp_eq_exp_ℝ] using hasSum_exp_sub_one ℝ ‖x‖) fun n ↦ ?_
  rw [norm_smul, smul_eq_mul, ← Rat.norm_cast_real]
  gcongr
  · simp
  · exact norm_pow_le' x n.succ_pos

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 𝔸]

/-- In a normed algebra whose unit has norm at most one, the exponential of a scalar multiple
satisfies {lean}`‖exp (t • a)‖ ≤ Real.exp (‖a‖ * ‖t‖)`. -/
theorem norm_exp_smul_le (h_one : ‖(1 : 𝔸)‖ ≤ 1) (a : 𝔸) (t : 𝕜) :
    ‖exp (t • a)‖ ≤ Real.exp (‖a‖ * ‖t‖) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  rw [mul_comm, ← norm_smul]
  exact norm_exp_le_exp_norm h_one _

/-- If every power of {lean}`b` has norm at most {lean}`M`, then
{lean}`‖exp (s • b)‖ ≤ M * Real.exp ‖s‖`. -/
theorem norm_exp_smul_le_mul_exp_of_norm_pow_le {b : 𝔸} {M : ℝ} (s : 𝕜)
    (hpow : ∀ n : ℕ, ‖b ^ n‖ ≤ M) : ‖exp (s • b)‖ ≤ M * Real.exp ‖s‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  refine norm_exp_le_mul_exp_of_norm_pow_le fun n => ?_
  rw [smul_pow, norm_smul, norm_pow, mul_comm]
  gcongr
  exact hpow n

/-- If every power of {lean}`exp x` has norm at most {lean}`C`, then
{lean}`‖exp ((t : 𝕜) • x)‖ ≤ C * Real.exp ‖x‖` for every real $`t \ge 0`. -/
theorem norm_exp_smul_le_mul_exp_norm_of_norm_exp_pow_le [CompleteSpace 𝔸]
    (h_one : ‖(1 : 𝔸)‖ ≤ 1) {x : 𝔸} {C : ℝ} (hC : ∀ n : ℕ, ‖exp x ^ n‖ ≤ C) {t : ℝ}
    (ht : 0 ≤ t) : ‖exp ((t : 𝕜) • x)‖ ≤ C * Real.exp ‖x‖ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ 𝕜 𝔸
  -- Write `t = n + s` with `n = ⌊t⌋₊` and `0 ≤ s ≤ 1`, so that
  -- `exp (t • x) = (exp x) ^ n * exp (s • x)`.
  have hs0 : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.mpr (Nat.floor_le ht)
  have hs1 : t - ⌊t⌋₊ ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hsplit : (t : 𝕜) = (⌊t⌋₊ : 𝕜) + ((t - ⌊t⌋₊ : ℝ) : 𝕜) := by push_cast; ring
  rw [hsplit, add_smul, exp_add_of_commute (((Commute.refl x).smul_left _).smul_right _),
    Nat.cast_smul_eq_nsmul, exp_nsmul]
  refine (norm_mul_le _ _).trans (mul_le_mul (hC _) ?_ (norm_nonneg _)
    ((norm_nonneg _).trans (hC 0)))
  refine (norm_exp_smul_le h_one x _).trans ?_
  rw [Real.exp_le_exp, RCLike.norm_ofReal, abs_of_nonneg hs0]
  nlinarith [norm_nonneg x]

end RCLike

/-- If the unit has norm at most one, then the norm of the exponential of a real scalar multiple
of the unit is at most the corresponding scalar exponential. -/
theorem norm_exp_smul_one_le [NormedAlgebra ℝ 𝔸] (h_one : ‖(1 : 𝔸)‖ ≤ 1) (c : ℝ) :
    ‖exp (c • (1 : 𝔸))‖ ≤ Real.exp c := by
  rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
    norm_algebraMap, Real.norm_of_nonneg (Real.exp_nonneg c)]
  exact mul_le_of_le_one_right (Real.exp_nonneg c) h_one

/-- In a complete normed algebra over an {name}`RCLike` field {lean}`𝕂`, for $`\|x\| \le 1 / 2`, the
exponential series after its quadratic truncation $`1 + x + 2^{-1} \cdot (x \cdot x)` factors as
$`x \cdot r` with $`\|r\| \le \|x\|^2`. -/
theorem exists_exp_eq_add_mul {𝕂 : Type*} [RCLike 𝕂] [NormedAlgebra 𝕂 𝔸] [CompleteSpace 𝔸]
    {x : 𝔸} (hx : ‖x‖ ≤ 1 / 2) :
    ∃ r : 𝔸, exp x = 1 + x + (2⁻¹ : 𝕂) • (x * x) + x * r ∧ ‖r‖ ≤ ‖x‖ ^ 2 := by
  have hc (k : ℕ) : ‖(((k + 3)! : 𝕂))⁻¹‖ ≤ 2⁻¹ := by
    rw [norm_inv, RCLike.norm_natCast]
    exact inv_anti₀ two_pos (by exact_mod_cast Nat.factorial_le (show 2 ≤ k + 3 by omega))
  obtain ⟨r, h_eq, hr⟩ := HasSum.exists_eq_sum_range_three_add_mul
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕂) x) hc (by rwa [one_div] at hx)
  have h_sum3 : ∑ i ∈ Finset.range 3, ((i ! : 𝕂)⁻¹ • x ^ i) = 1 + x + (2⁻¹ : 𝕂) • (x * x) := by
    simpa only [FormalMultilinearSeries.partialSum, expSeries_apply_eq, pow_two] using
      NormedSpace.expSeries_partialSum_three 𝕂 x
  exact ⟨r, h_sum3 ▸ h_eq, by linarith⟩

end TauCeti
