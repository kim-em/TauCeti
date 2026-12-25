/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import scripts.DocRoles

set_option doc.verso true

/-!
# The distortion coefficients $`\sigma_{K,N}^{(t)}(\theta)` and $`\tau_{K,N}^{(t)}(\theta)`

The curvature-dimension conditions $`\operatorname{CD}(K, N)` and $`\operatorname{CD}^*(K, N)` of
Sturm and Lott–Villani, and the measure-contraction property $`\operatorname{MCP}(K, N)`, compare
the reference measure along a Wasserstein geodesic with the model space of constant curvature
$`K / N` (or $`K / (N - 1)`) through two families of _distortion coefficients_. For a curvature
bound $`K : \mathbb{R}`, a dimension bound $`N`, a time $`t` and a distance $`\theta`, put
$`D = K \theta^2 / N`. Then

* $`\sigma_{K,N}^{(t)}(\theta) = \infty` if $`D \ge \pi^2`,
* $`\sigma_{K,N}^{(t)}(\theta) = \sin (t \sqrt{D}) / \sin \sqrt{D}` if $`0 < D < \pi^2`,
* $`\sigma_{K,N}^{(t)}(\theta) = t` if $`D = 0`,
* $`\sigma_{K,N}^{(t)}(\theta) = \operatorname{sinh}(t(\sqrt{-D})) / \operatorname{sinh}(\sqrt{-D})`
  if $`D < 0`,

and, for $`N > 1`, $`\tau_{K,N}^{(t)}(\theta) = \infty` if $`(N - 1) \pi^2 \le K \theta^2` (exactly
when $`\sigma_{K,N-1}^{(t)}(\theta) = \infty`) and
$`\tau_{K,N}^{(t)}(\theta) = t^{1 / N} \sigma_{K,N-1}^{(t)}(\theta)^{1 - 1 / N}` otherwise, with
$`\tau_{K,1}^{(t)}(\theta) = \infty` for $`K \theta^2 > 0` and $`\tau_{K,1}^{(t)}(\theta) = t` for
$`K \theta^2 \le 0`. This $`N = 1` case deviates from Sturm at distance zero: Sturm puts
$`\tau_{K,1}^{(t)}(\theta) = \infty` for every $`K > 0`, including $`\theta = 0`, whereas here
$`\tau_{K,1}^{(t)}(0) = t`, the limit of $`\tau_{K,N}^{(t)}(0) = t` as $`N \downarrow 1`. The two
conventions agree whenever $`\theta \ne 0` or $`K \le 0`. For $`0 < D < \pi^2` and $`\theta \ge 0`,
$`\sqrt{D} = \theta \sqrt{K / N}`, so the second case of $`\sigma` is the familiar
$`\sin (t \theta \sqrt{K / N}) / \sin (\theta \sqrt{K / N})`.

Both families take values in $`[0, \infty]` for $`t \in [0, 1]`, so they are
$`\mathbb{R}\ge0\infty`-valued here. The value $`\infty` records the Bonnet–Myers phenomenon: under
$`\operatorname{CD}(K, N)` with $`K > 0` no two points are at distance more than
$`\pi \sqrt{(N - 1) / K}`. As in Sturm, the critical-distance case of $`\tau` is $`\infty` for every
$`t`, including $`t = 0`, rather than the $`\mathbb{R}\ge0\infty` product $`0 \cdot \infty = 0`.
Outside $`t \in [0, 1]`, $`N > 0` for $`\sigma` and $`N \ge 1` for $`\tau`, the values are junk
values carrying no meaning.

The basic theory is the dependence on the parameters. For $`t \in [0, 1]` the coefficient
$`\sigma_{K,N}^{(t)}(\theta)` depends on $`(K, N, \theta)` only through $`D` and is monotone in $`D`
({forward}`TauCeti.distortionSigma_mono`). This rests on the monotonicity of the model ratios
{name}`Real.monotoneOn_sin_mul_div_sin` and {name}`Real.antitoneOn_sinh_mul_div_sinh`, and on the
comparisons {name}`Real.mul_sin_le_sin_mul` and {name}`Real.sinh_mul_le_mul_sinh` with the flat
value $`t`. Hence both coefficients increase with the curvature bound $`K`. In particular they are
at least $`t` for $`K \ge 0` and at most $`t` for $`K \le 0`, with equality
$`\sigma_{0,N}^{(t)}(\theta) = \tau_{0,N}^{(t)}(\theta) = t` in the flat case. This monotonicity is
what makes the curvature-dimension conditions weaker as $`K` decreases, as in the implication from
$`\operatorname{CD}(K, N)` to $`\operatorname{CD}(K', N)` for $`K' \le K`.

## Main definitions

* {forward_lean}`TauCeti.distortionSigma K N t θ`: the distortion coefficient
  $`\sigma_{K,N}^{(t)}(\theta)`.
* {forward_lean}`TauCeti.distortionTau K N t θ`: the distortion coefficient
  $`\tau_{K,N}^{(t)}(\theta)`.

## Main statements

* {forward}`TauCeti.distortionSigma_mono`: for $`t \in [0, 1]`,
  $`\sigma_{K,N}^{(t)}(\theta) \le \sigma_{K',N'}^{(t)}(\theta')` whenever
  $`K \theta^2 / N \le K' \theta'^2 / N'`.
* {forward}`TauCeti.distortionSigma_left_monotone`, {forward}`TauCeti.distortionTau_left_monotone`:
  both coefficients are monotone in the curvature bound $`K`.
* {forward}`TauCeti.antitoneOn_distortionSigma_of_nonneg`,
  {forward}`TauCeti.monotoneOn_distortionSigma_of_nonpos`: $`\sigma_{K,N}` decreases with $`N` for
  $`K \ge 0` and increases with $`N` for $`K \le 0`.
* {forward}`TauCeti.distortionSigma_zero_left`, {forward}`TauCeti.distortionTau_zero_left`: the flat
  coefficients are $`t`.
* {forward}`TauCeti.ofReal_le_distortionSigma`, {forward}`TauCeti.distortionSigma_le_ofReal` and
  their $`\tau` analogues: comparison with the flat value $`t` for $`K \ge 0` and for $`K \le 0`.
* {forward}`TauCeti.distortionSigma_eq_top_iff`, {forward}`TauCeti.distortionTau_eq_top_iff`: for
  $`N > 0`, $`\sigma_{K,N}^{(t)}(\theta)` is infinite exactly when $`N \pi^2 \le K \theta^2`; for
  $`N > 1`, $`\tau_{K,N}^{(t)}(\theta)` is infinite exactly when $`(N - 1) \pi^2 \le K \theta^2`.
* {forward}`TauCeti.distortionTau_eq_top_of_lt`: for $`K > 0`, $`\tau_{K,N}^{(t)}(\theta)` is
  infinite beyond the Bonnet–Myers distance $`\pi \sqrt{(N - 1) / K}`, and
  {forward}`TauCeti.distortionSigma_eq_top_of_lt`: for $`K > 0` and $`N > 0`,
  $`\sigma_{K,N}^{(t)}(\theta)` is infinite beyond $`\pi \sqrt{N / K}`.
* {forward}`TauCeti.distortionSigma_time_one`, {forward}`TauCeti.distortionTau_time_one`: below the
  critical distance both coefficients equal $`1` at time $`1`.

## References

* K.-T. Sturm, _On the geometry of metric measure spaces. II_, Acta Math. 196 (2006), 133–177.
* K. Bacher and K.-T. Sturm, *Localization and tensorization properties of the
  curvature-dimension condition for metric measure spaces*, J. Funct. Anal. 259 (2010), 28–56.
* C. Villani, _Optimal Transport: Old and New_, Springer 2009, Chapters 14 and 29.
-/

public section

open Real Set
open scoped ENNReal

namespace TauCeti

/-- The *distortion coefficient* $`\sigma_{K,N}^{(t)}(\theta)` of the curvature-dimension condition
$`\operatorname{CD}^*(K, N)`. With $`D = K \theta^2 / N`, it is $`\infty` if $`\pi^2 \le D`,
$`\sin (t \sqrt{D}) / \sin \sqrt{D}` if $`0 < D < \pi^2`, {lean}`t` if $`D = 0`, and
$`\operatorname{sinh}(t(\sqrt{-D})) / \operatorname{sinh}(\sqrt{-D})` if $`D < 0`. It is meaningful
for $`N > 0` and $`t \in [0, 1]`. -/
noncomputable def distortionSigma (K N t θ : ℝ) : ℝ≥0∞ :=
  if π ^ 2 ≤ K * θ ^ 2 / N then ⊤
  else if 0 < K * θ ^ 2 / N then
    ENNReal.ofReal (sin (t * √(K * θ ^ 2 / N)) / sin √(K * θ ^ 2 / N))
  else if K * θ ^ 2 / N = 0 then ENNReal.ofReal t
  else ENNReal.ofReal (sinh (t * √(-(K * θ ^ 2 / N))) / sinh √(-(K * θ ^ 2 / N)))

/-- The *distortion coefficient* $`\tau_{K,N}^{(t)}(\theta)` of the curvature-dimension condition
$`\operatorname{CD}(K, N)`. For $`N > 1` it is $`\infty` if $`(N - 1) \pi^2 \le K \theta^2` and
$`t^{1 / N} \sigma_{K,N-1}^{(t)}(\theta)^{1 - 1 / N}` otherwise, while $`\tau_{K,1}^{(t)}(\theta)`
is $`\infty` for $`K \theta^2 > 0` and {lean}`t` for $`K \theta^2 \le 0`; unlike Sturm, who puts
$`\tau_{K,1}^{(t)}(\theta) = \infty` for every $`K > 0`, this gives $`\tau_{K,1}^{(t)}(0) = t`, the
limit of $`\tau_{K,N}^{(t)}(0)` as $`N \downarrow 1`. It is meaningful for $`N \ge 1` and
$`t \in [0, 1]`. -/
noncomputable def distortionTau (K N t θ : ℝ) : ℝ≥0∞ :=
  if 1 < N then
    if (N - 1) * π ^ 2 ≤ K * θ ^ 2 then ⊤
    else ENNReal.ofReal t ^ (1 / N) * distortionSigma K (N - 1) t θ ^ (1 - 1 / N)
  else if 0 < K * θ ^ 2 then ⊤ else ENNReal.ofReal t

/-! ### The coefficient $`\sigma` -/

section Sigma

variable {K N t θ : ℝ}

/-- The coefficient $`\sigma` as a function of the time {lean}`t` and of $`D = K \theta^2 / N`. -/
private noncomputable def sigmaOf (t D : ℝ) : ℝ≥0∞ :=
  if π ^ 2 ≤ D then ⊤
  else if 0 < D then ENNReal.ofReal (sin (t * √D) / sin √D)
  else if D = 0 then ENNReal.ofReal t
  else ENNReal.ofReal (sinh (t * √(-D)) / sinh √(-D))

private theorem distortionSigma_eq_sigmaOf (K N t θ : ℝ) :
    distortionSigma K N t θ = sigmaOf t (K * θ ^ 2 / N) :=
  rfl

private theorem sigmaOf_of_le {D : ℝ} (h : π ^ 2 ≤ D) : sigmaOf t D = ⊤ :=
  ite_eq_left h

private theorem sigmaOf_of_pos {D : ℝ} (h₀ : 0 < D) (h : D < π ^ 2) :
    sigmaOf t D = ENNReal.ofReal (sin (t * √D) / sin √D) := by
  rw [sigmaOf, ite_eq_right h.not_ge, ite_eq_left h₀]

private theorem sigmaOf_zero : sigmaOf t 0 = ENNReal.ofReal t := by
  rw [sigmaOf, ite_eq_right (not_le.2 (pow_pos pi_pos 2)), ite_eq_right (lt_irrefl 0),
    ite_eq_left rfl]

private theorem sigmaOf_of_neg {D : ℝ} (h : D < 0) :
    sigmaOf t D = ENNReal.ofReal (sinh (t * √(-D)) / sinh √(-D)) := by
  rw [sigmaOf, ite_eq_right (by nlinarith [sq_nonneg π]), ite_eq_right h.not_gt,
    ite_eq_right h.ne]

private theorem sigmaOf_of_nonpos {D : ℝ} (ht : t ≤ 0) (hD : D ≤ 0) : sigmaOf t D = 0 := by
  rcases hD.eq_or_lt with rfl | hD
  · rw [sigmaOf_zero]
    exact ENNReal.ofReal_of_nonpos ht
  · rw [sigmaOf_of_neg hD]
    exact ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sinh_nonpos_iff.2 (mul_nonpos_of_nonpos_of_nonneg ht (sqrt_nonneg _)))
      (sinh_nonneg_iff.2 (sqrt_nonneg _)))

/-- At or beyond the critical distance, $`N \pi^2 \le K \theta^2`, the coefficient is infinite. -/
@[simp]
theorem distortionSigma_eq_top_of_le (hN : 0 < N) (h : N * π ^ 2 ≤ K * θ ^ 2) :
    distortionSigma K N t θ = ⊤ :=
  sigmaOf_of_le ((le_div_iff₀' hN).2 h)

/-- The spherical formula, for $`0 < K \theta^2 < N \pi^2`. -/
@[simp]
theorem distortionSigma_of_pos (h₀ : 0 < K * θ ^ 2) (h : K * θ ^ 2 < N * π ^ 2) :
    distortionSigma K N t θ =
      ENNReal.ofReal (sin (t * √(K * θ ^ 2 / N)) / sin √(K * θ ^ 2 / N)) :=
  have hN : 0 < N := by
    by_contra hn
    nlinarith [pow_pos pi_pos 2, not_lt.1 hn]
  sigmaOf_of_pos (div_pos h₀ hN) ((div_lt_iff₀' hN).2 h)

/-- The hyperbolic formula, for $`K \theta^2 < 0`. -/
@[simp]
theorem distortionSigma_of_neg (hN : 0 < N) (h : K * θ ^ 2 < 0) :
    distortionSigma K N t θ =
      ENNReal.ofReal (sinh (t * √(-(K * θ ^ 2 / N))) / sinh √(-(K * θ ^ 2 / N))) :=
  sigmaOf_of_neg (div_neg_of_neg_of_pos h hN)

/-- The flat coefficient $`\sigma_{0,N}^{(t)}(\theta)` is {lean}`t`. -/
@[simp]
theorem distortionSigma_zero_left : distortionSigma 0 N t θ = ENNReal.ofReal t := by
  rw [distortionSigma_eq_sigmaOf, zero_mul, zero_div, sigmaOf_zero]

/-- At distance $`0` the coefficient $`\sigma_{K,N}^{(t)}(0)` is {lean}`t`. -/
@[simp]
theorem distortionSigma_zero_right : distortionSigma K N t 0 = ENNReal.ofReal t := by
  rw [distortionSigma_eq_sigmaOf, zero_pow two_ne_zero, mul_zero, zero_div, sigmaOf_zero]

/-- For $`t \le 0`, $`K \le 0` and $`0 \le N` the coefficient $`\sigma_{K,N}^{(t)}(\theta)`
vanishes. -/
@[simp]
theorem distortionSigma_eq_zero_of_nonpos (ht : t ≤ 0) (hK : K ≤ 0) (hN : 0 ≤ N) :
    distortionSigma K N t θ = 0 := by
  rw [distortionSigma_eq_sigmaOf]
  exact sigmaOf_of_nonpos ht
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg θ)) hN)

/-- Below $`\pi^2`, the coefficient at a nonnegative {lean}`D` is at least the flat value {lean}`t`.
-/
private theorem ofReal_le_sigmaOf (ht₁ : t ≤ 1) {D : ℝ} (h₀ : 0 ≤ D)
    (h : D < π ^ 2) : ENNReal.ofReal t ≤ sigmaOf t D := by
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · rw [ENNReal.ofReal_of_nonpos ht₀.le]
    exact zero_le
  rcases h₀.eq_or_lt with rfl | h₀
  · rw [sigmaOf_zero]
  have hs : √D < π := (sqrt_lt' pi_pos).2 h
  rw [sigmaOf_of_pos h₀ h]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ (sin_pos_of_pos_of_lt_pi (sqrt_pos.2 h₀) hs)).2 ?_)
  exact mul_sin_le_sin_mul ht₀ ht₁ (sqrt_nonneg D) hs.le

/-- At a negative {lean}`D`, the coefficient is at most the flat value {lean}`t`. -/
private theorem sigmaOf_le_ofReal (ht₁ : t ≤ 1) {D : ℝ} (h : D < 0) :
    sigmaOf t D ≤ ENNReal.ofReal t := by
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · rw [sigmaOf_of_nonpos ht₀.le h.le, ENNReal.ofReal_of_nonpos ht₀.le]
  rw [sigmaOf_of_neg h]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (sinh_pos_iff.2 (sqrt_pos.2 (neg_pos.2 h)))).2 ?_)
  exact sinh_mul_le_mul_sinh ht₀ ht₁ (sqrt_nonneg _)

/-- For $`t \in [0, 1]` the coefficient is monotone in {lean}`D`. Within the spherical and the
hyperbolic regimes this is the monotonicity of the model ratios; across regimes the flat value
{lean}`t` separates the hyperbolic values from the spherical ones. -/
private theorem sigmaOf_mono (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {D D' : ℝ} (h : D ≤ D') :
    sigmaOf t D ≤ sigmaOf t D' := by
  by_cases hπ : π ^ 2 ≤ D'
  · rw [sigmaOf_of_le hπ]
    exact le_top
  rw [not_le] at hπ
  rcases lt_or_ge D 0 with hD | hD
  · rcases lt_or_ge D' 0 with hD' | hD'
    · rw [sigmaOf_of_neg hD, sigmaOf_of_neg hD']
      exact ENNReal.ofReal_le_ofReal (antitoneOn_sinh_mul_div_sinh ht₀ ht₁
        (sqrt_pos.2 (neg_pos.2 hD')) (sqrt_pos.2 (neg_pos.2 hD)) (sqrt_le_sqrt (neg_le_neg h)))
    · exact (sigmaOf_le_ofReal ht₁ hD).trans (ofReal_le_sigmaOf ht₁ hD' hπ)
  rcases hD.eq_or_lt with rfl | hD
  · rw [sigmaOf_zero]
    exact ofReal_le_sigmaOf ht₁ h hπ
  have hD' : 0 < D' := hD.trans_le h
  rw [sigmaOf_of_pos hD (h.trans_lt hπ), sigmaOf_of_pos hD' hπ]
  exact ENNReal.ofReal_le_ofReal (monotoneOn_sin_mul_div_sin ht₀ ht₁
    ⟨sqrt_pos.2 hD, (sqrt_lt' pi_pos).2 (h.trans_lt hπ)⟩ ⟨sqrt_pos.2 hD', (sqrt_lt' pi_pos).2 hπ⟩
    (sqrt_le_sqrt h))

/-- *Monotonicity of $`\sigma`.* For $`t \in [0, 1]`, $`\sigma_{K,N}^{(t)}(\theta)` is a monotone
function of $`K \theta^2 / N`. -/
theorem distortionSigma_mono {K' N' θ' : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : K * θ ^ 2 / N ≤ K' * θ' ^ 2 / N') :
    distortionSigma K N t θ ≤ distortionSigma K' N' t θ' := by
  simpa only [distortionSigma_eq_sigmaOf] using sigmaOf_mono ht₀ ht₁ h

/-- For $`t \in [0, 1]` and $`N \ge 0`, $`\sigma_{K,N}^{(t)}(\theta)` is monotone in the curvature
bound $`K`. -/
theorem distortionSigma_left_monotone (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hN : 0 ≤ N) :
    Monotone fun K ↦ distortionSigma K N t θ := fun _ _ hK ↦
  distortionSigma_mono ht₀ ht₁ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (sq_nonneg θ)) hN)

/-- For $`t \in [0, 1]` and $`K \ge 0`, $`\sigma_{K,N}^{(t)}(\theta)` decreases with the dimension
bound $`N > 0`.
-/
theorem antitoneOn_distortionSigma_of_nonneg (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (hK : 0 ≤ K) :
    AntitoneOn (fun N ↦ distortionSigma K N t θ) (Ioi 0) := fun _ hN _ _ hNN' ↦
  distortionSigma_mono ht₀ ht₁ (div_le_div_of_nonneg_left (mul_nonneg hK (sq_nonneg θ)) hN hNN')

/-- For $`t \le 1` and $`K \le 0`, $`\sigma_{K,N}^{(t)}(\theta)` increases with the dimension bound
$`N > 0`.
-/
theorem monotoneOn_distortionSigma_of_nonpos (ht₁ : t ≤ 1) (hK : K ≤ 0) :
    MonotoneOn (fun N ↦ distortionSigma K N t θ) (Ioi 0) := fun N hN N' hN' hNN' ↦ by
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · simp only [distortionSigma_eq_zero_of_nonpos ht₀.le hK (le_of_lt hN),
      distortionSigma_eq_zero_of_nonpos ht₀.le hK (le_of_lt hN'), le_refl]
  refine distortionSigma_mono ht₀ ht₁ ?_
  have := div_le_div_of_nonneg_left
    (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg hK (sq_nonneg θ))) hN hNN'
  rw [neg_div, neg_div] at this
  linarith

/-- For $`K \ge 0` the coefficient $`\sigma_{K,N}^{(t)}(\theta)` is at least the flat value
{lean}`t`. -/
theorem ofReal_le_distortionSigma (ht₁ : t ≤ 1) (hN : 0 ≤ N) (hK : 0 ≤ K) :
    ENNReal.ofReal t ≤ distortionSigma K N t θ := by
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · rw [ENNReal.ofReal_of_nonpos ht₀.le]
    exact zero_le
  simpa using distortionSigma_left_monotone (θ := θ) ht₀ ht₁ hN hK

/-- For $`K \le 0` the coefficient $`\sigma_{K,N}^{(t)}(\theta)` is at most the flat value
{lean}`t`. -/
theorem distortionSigma_le_ofReal (ht₁ : t ≤ 1) (hN : 0 ≤ N) (hK : K ≤ 0) :
    distortionSigma K N t θ ≤ ENNReal.ofReal t := by
  rcases lt_or_ge t 0 with ht₀ | ht₀
  · exact (distortionSigma_eq_zero_of_nonpos ht₀.le hK hN).trans_le zero_le
  · simpa using distortionSigma_left_monotone (θ := θ) ht₀ ht₁ hN hK

/-- The coefficient $`\sigma_{K,N}^{(t)}(\theta)` is infinite exactly when
$`N \pi^2 \le K \theta^2`. -/
theorem distortionSigma_eq_top_iff (hN : 0 < N) :
    distortionSigma K N t θ = ⊤ ↔ N * π ^ 2 ≤ K * θ ^ 2 := by
  rw [distortionSigma_eq_sigmaOf, ← le_div_iff₀' hN]
  refine ⟨fun h ↦ ?_, sigmaOf_of_le⟩
  by_contra hπ
  rw [not_le] at hπ
  rcases lt_trichotomy (K * θ ^ 2 / N) 0 with hD | hD | hD
  · simp [sigmaOf_of_neg hD] at h
  · simp [hD, sigmaOf_zero] at h
  · simp [sigmaOf_of_pos hD hπ] at h

/-- For $`K > 0` and $`N > 0`, the coefficient $`\sigma_{K,N}^{(t)}(\theta)` is infinite beyond the
critical distance $`\pi \sqrt{N / K}`. -/
theorem distortionSigma_eq_top_of_lt (hK : 0 < K) (hN : 0 < N) (h : π * √(N / K) < θ) :
    distortionSigma K N t θ = ⊤ := by
  refine distortionSigma_eq_top_of_le hN ?_
  have hsq := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt (div_nonneg hN.le hK.le), mul_div_assoc', div_lt_iff₀ hK] at hsq
  linarith

/-- Below the critical distance, $`\sigma_{K,N}^{(1)}(\theta) = 1`. -/
@[simp]
theorem distortionSigma_time_one (hN : 0 < N) (h : K * θ ^ 2 < N * π ^ 2) :
    distortionSigma K N 1 θ = 1 := by
  rw [distortionSigma_eq_sigmaOf]
  have hπ : K * θ ^ 2 / N < π ^ 2 := (div_lt_iff₀' hN).2 h
  rcases lt_trichotomy (K * θ ^ 2 / N) 0 with hD | hD | hD
  · rw [sigmaOf_of_neg hD, one_mul, div_self (sinh_pos_iff.2 (sqrt_pos.2 (neg_pos.2 hD))).ne',
      ENNReal.ofReal_one]
  · rw [hD, sigmaOf_zero, ENNReal.ofReal_one]
  · rw [sigmaOf_of_pos hD hπ, one_mul, div_self (sin_pos_of_pos_of_lt_pi (sqrt_pos.2 hD)
      ((sqrt_lt' pi_pos).2 hπ)).ne', ENNReal.ofReal_one]

/-- Below the critical distance, $`\sigma_{K,N}^{(0)}(\theta) = 0`. -/
@[simp]
theorem distortionSigma_time_zero (hN : 0 < N) (h : K * θ ^ 2 < N * π ^ 2) :
    distortionSigma K N 0 θ = 0 := by
  rw [distortionSigma_eq_sigmaOf]
  have hπ : K * θ ^ 2 / N < π ^ 2 := (div_lt_iff₀' hN).2 h
  rcases lt_trichotomy (K * θ ^ 2 / N) 0 with hD | hD | hD
  · simp [sigmaOf_of_neg hD]
  · simp [hD, sigmaOf_zero]
  · simp [sigmaOf_of_pos hD hπ]

end Sigma

/-! ### The coefficient $`\tau` -/

section Tau

variable {K N t θ : ℝ}

/-- For $`N > 1` and $`(N - 1) \pi^2 \le K \theta^2`, the coefficient $`\tau_{K,N}^{(t)}(\theta)` is
infinite. -/
@[simp]
theorem distortionTau_eq_top_of_le (hN : 1 < N) (h : (N - 1) * π ^ 2 ≤ K * θ ^ 2) :
    distortionTau K N t θ = ⊤ := by
  rw [distortionTau, ite_eq_left hN, ite_eq_left h]

/-- For $`N > 1` and $`K \theta^2 < (N - 1) \pi^2`,
$`\tau_{K,N}^{(t)}(\theta) = t^{1 / N} \sigma_{K,N-1}^{(t)}(\theta)^{1 - 1 / N}`. -/
@[simp]
theorem distortionTau_of_one_lt (hN : 1 < N) (h : K * θ ^ 2 < (N - 1) * π ^ 2) :
    distortionTau K N t θ =
      ENNReal.ofReal t ^ (1 / N) * distortionSigma K (N - 1) t θ ^ (1 - 1 / N) := by
  rw [distortionTau, ite_eq_left hN, ite_eq_right h.not_ge]

/-- For $`N \le 1` the coefficient $`\tau_{K,N}^{(t)}(\theta)` is $`\infty` if $`K \theta^2 > 0` and
{lean}`t` otherwise. -/
private theorem distortionTau_of_le_one (hN : N ≤ 1) :
    distortionTau K N t θ = if 0 < K * θ ^ 2 then ⊤ else ENNReal.ofReal t := by
  rw [distortionTau, ite_eq_right hN.not_gt]

/-- For $`N = 1` and $`K \theta^2 > 0`, the coefficient $`\tau_{K,1}^{(t)}(\theta)` is infinite. -/
@[simp]
theorem distortionTau_one_eq_top_of_pos (h : 0 < K * θ ^ 2) : distortionTau K 1 t θ = ⊤ := by
  rw [distortionTau, ite_eq_right (lt_irrefl 1), ite_eq_left h]

/-- For $`N = 1` and $`K \theta^2 \le 0`, the coefficient $`\tau_{K,1}^{(t)}(\theta)` is {lean}`t`.
-/
@[simp]
theorem distortionTau_one_of_nonpos (h : K * θ ^ 2 ≤ 0) :
    distortionTau K 1 t θ = ENNReal.ofReal t := by
  rw [distortionTau, ite_eq_right (lt_irrefl 1), ite_eq_right h.not_gt]

/-- The flat coefficient $`\tau_{0,N}^{(t)}(\theta)` is {lean}`t`. -/
@[simp]
theorem distortionTau_zero_left : distortionTau 0 N t θ = ENNReal.ofReal t := by
  rcases lt_or_ge 1 N with hN | hN
  · rw [distortionTau_of_one_lt hN (by rw [zero_mul]; have := sub_pos.2 hN; positivity),
      distortionSigma_zero_left, ENNReal.rpow_mul_rpow_one_sub _
      (one_div_nonneg.2 (zero_le_one.trans hN.le)) ((div_le_one (zero_lt_one.trans hN)).2 hN.le)]
  · rw [distortionTau_of_le_one hN, zero_mul, ite_eq_right (lt_irrefl 0)]

/-- At distance $`0` the coefficient $`\tau_{K,N}^{(t)}(0)` is {lean}`t`. -/
@[simp]
theorem distortionTau_zero_right : distortionTau K N t 0 = ENNReal.ofReal t := by
  rcases lt_or_ge 1 N with hN | hN
  · rw [distortionTau_of_one_lt hN
      (by rw [zero_pow two_ne_zero, mul_zero]; have := sub_pos.2 hN; positivity),
      distortionSigma_zero_right, ENNReal.rpow_mul_rpow_one_sub _
      (one_div_nonneg.2 (zero_le_one.trans hN.le)) ((div_le_one (zero_lt_one.trans hN)).2 hN.le)]
  · rw [distortionTau_of_le_one hN, zero_pow two_ne_zero, mul_zero, ite_eq_right (lt_irrefl 0)]

/-- For $`t \le 1`, $`\tau_{K,N}^{(t)}(\theta)` is monotone in the curvature bound $`K`. -/
theorem distortionTau_left_monotone (ht₁ : t ≤ 1) :
    Monotone fun K ↦ distortionTau K N t θ := by
  intro K K' hK
  rcases lt_or_ge 1 N with hN | hN
  · dsimp only
    rcases le_or_gt ((N - 1) * π ^ 2) (K' * θ ^ 2) with hK' | hK'
    · rw [distortionTau_eq_top_of_le hN hK']
      exact le_top
    rw [distortionTau_of_one_lt hN hK',
      distortionTau_of_one_lt hN ((mul_le_mul_of_nonneg_right hK (sq_nonneg θ)).trans_lt hK')]
    rcases lt_or_ge t 0 with ht₀ | ht₀
    · rw [ENNReal.ofReal_of_nonpos ht₀.le, ENNReal.zero_rpow_of_pos (by positivity),
        zero_mul, zero_mul]
    gcongr
    · exact sub_nonneg.2 ((div_le_one (zero_lt_one.trans hN)).2 hN.le)
    · exact distortionSigma_left_monotone ht₀ ht₁ (sub_nonneg.2 hN.le) hK
  · dsimp only
    rw [distortionTau_of_le_one hN, distortionTau_of_le_one hN]
    rcases lt_or_ge 0 (K' * θ ^ 2) with hK' | hK'
    · rw [ite_eq_left hK']
      exact le_top
    · rw [ite_eq_right ((mul_le_mul_of_nonneg_right hK (sq_nonneg θ)).trans hK').not_gt,
        ite_eq_right hK'.not_gt]

/-- For $`K \ge 0` the coefficient $`\tau_{K,N}^{(t)}(\theta)` is at least the flat value {lean}`t`.
-/
theorem ofReal_le_distortionTau (ht₁ : t ≤ 1) (hK : 0 ≤ K) :
    ENNReal.ofReal t ≤ distortionTau K N t θ := by
  simpa using distortionTau_left_monotone (N := N) (θ := θ) ht₁ hK

/-- For $`K \le 0` the coefficient $`\tau_{K,N}^{(t)}(\theta)` is at most the flat value {lean}`t`.
-/
theorem distortionTau_le_ofReal (ht₁ : t ≤ 1) (hK : K ≤ 0) :
    distortionTau K N t θ ≤ ENNReal.ofReal t := by
  simpa using distortionTau_left_monotone (N := N) (θ := θ) ht₁ hK

/-- For $`N > 1`, the coefficient $`\tau_{K,N}^{(t)}(\theta)` is infinite exactly when
$`(N - 1) \pi^2 \le K \theta^2`. -/
theorem distortionTau_eq_top_iff (hN : 1 < N) :
    distortionTau K N t θ = ⊤ ↔ (N - 1) * π ^ 2 ≤ K * θ ^ 2 := by
  refine ⟨fun h ↦ ?_, distortionTau_eq_top_of_le hN⟩
  by_contra hπ
  rw [not_le] at hπ
  have hσ : distortionSigma K (N - 1) t θ ≠ ⊤ :=
    mt (distortionSigma_eq_top_iff (sub_pos.2 hN)).1 hπ.not_ge
  have hN₀ : 0 < N := zero_lt_one.trans hN
  have hNi : N⁻¹ < 1 := inv_lt_one_of_one_lt₀ hN
  rw [distortionTau_of_one_lt hN hπ, ENNReal.mul_eq_top] at h
  simp [ENNReal.rpow_eq_top_iff, hσ, hN₀, hN₀.not_gt, hNi.not_gt] at h

/-- For $`K > 0`, the coefficient $`\tau_{K,N}^{(t)}(\theta)` is infinite beyond the Bonnet–Myers
distance $`\pi \sqrt{(N - 1) / K}`, which is $`0` for $`N \le 1`. -/
theorem distortionTau_eq_top_of_lt (hK : 0 < K) (h : π * √((N - 1) / K) < θ) :
    distortionTau K N t θ = ⊤ := by
  have hθ : 0 < θ := (by positivity : 0 ≤ π * √((N - 1) / K)).trans_lt h
  rcases lt_or_ge 1 N with hN | hN
  · refine distortionTau_eq_top_of_le hN ?_
    have hsq := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_pos.2 hN).le hK.le), mul_div_assoc', div_lt_iff₀ hK]
      at hsq
    linarith
  · rw [distortionTau_of_le_one hN, ite_eq_left (by positivity)]

/-- Below the critical distance, $`\tau_{K,N}^{(1)}(\theta) = 1`. -/
@[simp]
theorem distortionTau_time_one (h : K * θ ^ 2 < (N - 1) * π ^ 2) :
    distortionTau K N 1 θ = 1 := by
  rcases lt_or_ge 1 N with hN | hN
  · rw [distortionTau_of_one_lt hN h, distortionSigma_time_one (sub_pos.2 hN) h]
    simp
  · rw [distortionTau_of_le_one hN, ite_eq_right (h.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hN) (sq_nonneg π))).not_gt, ENNReal.ofReal_one]

/-- Below the critical distance, $`\tau_{K,N}^{(0)}(\theta) = 0`. -/
@[simp]
theorem distortionTau_time_zero (h : K * θ ^ 2 < (N - 1) * π ^ 2) :
    distortionTau K N 0 θ = 0 := by
  rcases lt_or_ge 1 N with hN | hN
  · rw [distortionTau_of_one_lt hN h, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by have := zero_lt_one.trans hN; positivity), zero_mul]
  · rw [distortionTau_of_le_one hN, ite_eq_right (h.trans_le (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 hN) (sq_nonneg π))).not_gt, ENNReal.ofReal_zero]

end Tau

end TauCeti
