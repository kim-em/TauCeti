/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup
public import TauCeti.MeasureTheory.Group.NormBall
public import TauCeti.MeasureTheory.Integral.Lebesgue.SublevelGrowth
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Topology.Algebra.Group.Units

set_option doc.verso true

/-!
# Norm balls in groups of matrices: polynomial volume growth and integrable inverse powers

Let $`\nu` be a left-invariant measure on a group $`S` and $`j : S \to E^\times` a homomorphism to
the units of a finite-dimensional real normed algebra $`E` of dimension $`d`. For
$`y \in E^\times`, the points $`s` where $`\|y\, j(s)\| \le R` and $`\|(y\, j(s))^{-1}\| \le R'`
have measure at most $`(1 + 2 R R' / \varepsilon)^d` times the measure of the ball
$`B = \{s \mid \|j(s) - 1\| \le \varepsilon\}`, for every $`\varepsilon > 0`. Indeed, the matrices
$`y\, j(s)` of these points lie in the ball of radius $`R` of $`E`, so a volume count gives an
$`\varepsilon / R'`-net of them with at most $`(1 + 2 R R' / \varepsilon)^d` points $`y\, j(k)`; if
$`y\, j(s)` lies within $`\varepsilon / R'` of $`y\, j(k)`, then

$$`j(k^{-1} s) - 1 = (y\, j(k))^{-1} (y\, j(s) - y\, j(k))`

has norm at most $`\varepsilon`, so the left translates $`k B` cover the set.
For a right-invariant measure the same bounds hold with $`j(s)\, y`.

For the unitary group {name}`Matrix.unitaryGroupOf` of a unitary Gram matrix $`J`, with the
operator norm, $`\|g^{-1}\| = \|g\|` and $`\|g\| \ge 1`
({name}`Matrix.norm_val_inv_of_mem_unitaryGroupOf`,
{name}`Matrix.one_le_norm_val_of_mem_unitaryGroupOf`). Hence the sets
$`\{s \mid \|y\, j(s)\| \le R\}` have measure at most $`(3 R^2)^d \nu(B)` for $`R \ge 1` and
$`\varepsilon = 1`, where $`d = \dim_{\mathbb{R}} M_n(\Bbbk)`, which is $`2 n^2` over $`\mathbb{C}`
and $`n^2` over $`\mathbb{R}`. By the layer-cake bound of
{name}`TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow`, the lower integral of
$`s \mapsto \|y\, j(s)\|^{-A}` is bounded uniformly in $`y` for every $`A > 2 d`, and likewise for
$`s \mapsto \|j(s)\, y\|^{-A}` with a right-invariant measure. For continuous $`j` and $`B` of
finite measure, these functions are integrable. In particular, for a Haar measure on
{name}`Matrix.unitaryGroupOf` of $`J` itself, such as $`U(p, q)` with
$`J = \operatorname{diag}(1, \ldots, 1, -1, \ldots, -1)`, every inverse power $`\|g\|^{-A}` with
$`A > 2 d` of the operator norm is integrable. The threshold $`2 d` comes from the crude covering
argument and is not sharp. Writing $`(2 / \|j(s)\|)^c = 2^c \|j(s)\|^{-c}` turns the bounds with
$`y = 1` into a bound on the Bochner integral of $`(2 / \|j(s)\|)^c` for integers $`c > 2 d` under
either invariance hypothesis.

## Main results

* {name}`MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le`: the covering bound for a
  homomorphism to the units of a finite-dimensional normed algebra.
* {forward}`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le`: for a unitary Gram matrix $`J`,
  $`\nu\{s \mid \|y\, j(s)\| \le R\} \le (1 + 2 R^2 / \varepsilon)^d \, \nu\{s \mid \|j(s) - 1\| \le \varepsilon\}`.
* {forward}`Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le`: for $`A > 2 d`,
  $`\int^- \|y\, j(s)\|^{-A} \, d\nu \le 3^d A / (A - 2 d) \cdot \nu\{s \mid \|j(s) - 1\| \le 1\}`.
* {forward}`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le_of_isMulRightInvariant` and
  {forward}`Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant`: the
  corresponding right-invariant bounds for $`j(s)\, y`.
* {forward}`Matrix.unitaryGroupOf.integrable_and_integral_norm_mul_rpow_neg_le`: if the translated
  norm is a.e. measurable and $`B` has finite measure, the inverse power is integrable and the same
  bound holds for its real integral.
* {forward}`Matrix.unitaryGroupOf.integrable_and_integral_rpow_mul_norm_le_of_decay`: a kernel with
  a.e. measurable norm, bounded a.e. by $`C \|y\, j(s)\|^{-a}`, has an integrable
  $`\|y\, j(s)\|^k`-weighted absolute moment, with the same kind of bound, when $`a - k > 2 d`.
* {forward}`Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg` and
  {forward}`Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg_of_isMulRightInvariant`:
  integrability of inverse norm powers for continuous $`j` when the ball
  $`\{s \mid \|j(s) - 1\| \le 1\}` has finite measure.
* {forward}`Matrix.unitaryGroupOf.integral_div_norm_pow_le` and
  {forward}`Matrix.unitaryGroupOf.integral_div_norm_pow_le_of_isMulRightInvariant`: for an integer
  $`c > 2 d`,
  $`\int (2 / \|j(s)\|)^c \, d\nu \le 2^c 3^d c / (c - 2 d) \cdot \nu_{\mathbb{R}}\{s \mid \|j(s) - 1\| \le 1\}`
  under left and right invariance, respectively.
* {forward}`Matrix.unitaryGroupOf.integrable_div_norm_pow` and
  {forward}`Matrix.unitaryGroupOf.integrable_div_norm_pow_of_isMulRightInvariant`: if that ball has
  finite measure, $`s \mapsto (2 / \|j(s)\|)^c` is integrable, for left invariance with an a.e.
  measurable norm or for right invariance with continuous $`j`.
* {forward}`Matrix.unitaryGroupOf.integrable_norm_rpow_neg`: for a left-invariant measure on
  {name}`Matrix.unitaryGroupOf` of $`J` that is finite on compact sets, $`g \mapsto \|g\|^{-A}` is
  integrable for $`A > 2 d`.

## Provenance

{name}`MeasureTheory.measure_setOf_norm_le_and_norm_inv_le_le`,
{forward}`Matrix.unitaryGroupOf.measure_setOf_norm_mul_le_le`,
{forward}`Matrix.unitaryGroupOf.lintegral_norm_mul_rpow_neg_le`,
{forward}`Matrix.unitaryGroupOf.integrable_norm_mul_rpow_neg` and
{forward}`Matrix.unitaryGroupOf.integrable_norm_rpow_neg` are adapted from
[New.DiscreteSeries.measure\_ball\_le\_covering][TotalMass-373],
[New.DiscreteSeries.integral\_decay\_le][TotalMass-427],
[New.DiscreteSeries.lintegral\_decay\_le][TotalMass-466] and
[New.DiscreteSeries.measure\_ball\_ne\_top\_of\_isProperMap][TotalMass-416]
(file [src/Lib/DiscreteSeries/Haar/TotalMass.lean][TotalMass]) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). The source
treats right-invariant measures, Hermitian involutions $`J` and natural exponents $`c > 8 n^2`, and
counts a maximal separated family. Here the measure may be left- or right-invariant and $`J`
may be any unitary matrix. The covering bound is stated for units of any finite-dimensional
normed algebra. The net comes from the volumetric covering bound
{name}`TauCeti.exists_finset_isCover_of_subset_closedBall`, and the exponent is any real
$`A > 2 d` ($`A > 4 n^2` over $`\mathbb{C}`).

The one-place majorants in {forward}`Matrix.unitaryGroupOf.integral_div_norm_pow_le` and
{forward}`Matrix.unitaryGroupOf.integrable_and_integral_rpow_mul_norm_le_of_decay` follow the
factor bound in [New.Exchange.integral\_typeKernelMajorant\_le][DeepLevel-231]. The weight
absorption in the latter follows the step [integrand\_le][DeepLevel-560] in
[New.Exchange.norm\_le\_half\_of\_le\_firstMinimum][DeepLevel-510]. Both sources are in
[grh-lean, New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean at 72fead1][reference]
(Apache 2.0, Copyright 2026 Anthropic, PBC). The weighted moment bound ports the approach of
@sqrt-of-2, [Tau Ceti PR #50924](https://github.com/TauCetiProject/TauCeti/pull/50924).

[reference]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
[DeepLevel-231]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean#L231
[DeepLevel-510]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean#L510
[DeepLevel-560]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean#L560
[TotalMass]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean
[TotalMass-373]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean#L373
[TotalMass-416]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean#L416
[TotalMass-427]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean#L427
[TotalMass-466]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/DiscreteSeries/Haar/TotalMass.lean#L466

## References

* R. Vershynin, _High-Dimensional Probability_, Cambridge University Press (2018), §4.2 (the
  volumetric bound on nets).
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator

namespace Matrix.unitaryGroupOf

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] {J : Matrix n n 𝕜}

section Covering

variable {S : Type*} [Group S] [MeasurableSpace S] [MeasurableMul S]

/-- *Polynomial covering bound in {lean}`unitaryGroupOf J`.* Let {name}`J` be a unitary matrix,
{lean}`ν` a left-invariant measure on a group {lean}`S`, {lean}`j : S →* unitaryGroupOf J` and
$`y \in \operatorname{unitaryGroupOf}(J)`. For $`\varepsilon > 0`, the set where
$`\|y \cdot j(s)\| \le R` in the operator norm has measure at most $`(1 + 2 R^2 / \varepsilon)^d`
times the measure of the ball where $`\|j s - 1\| \le \varepsilon`, where $`d` is the real dimension
of the matrices. -/
theorem measure_setOf_norm_mul_le_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {ε R : ℝ} (hε : 0 < ε) :
    ν {s | ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / ε) ^ finrank ℝ (Matrix n n 𝕜)) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ ε} := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hinv (s : S) := norm_val_inv_of_mem_unitaryGroupOf hJ (y * j s).property
  simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, ← Subgroup.coe_mul,
    hinv, and_self, sq, ← mul_assoc] using
    measure_setOf_norm_le_and_norm_inv_le_le ν
      ((unitaryGroupOf J).subtype.comp j) (y : GL n 𝕜) (R := R) (R' := R) hε

/-- The polynomial covering bound for the right translates $`j(s) \cdot y` under a right-invariant
measure. -/
theorem measure_setOf_norm_mul_le_le_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {ε R : ℝ} (hε : 0 < ε) :
    ν {s | ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / ε) ^ finrank ℝ (Matrix n n 𝕜)) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ ε} := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hinv (s : S) := norm_val_inv_of_mem_unitaryGroupOf hJ (j s * y).property
  simpa only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, ← Subgroup.coe_mul,
    hinv, and_self, sq, ← mul_assoc] using
    measure_setOf_norm_le_and_norm_inv_le_le_of_isMulRightInvariant ν
      ((unitaryGroupOf J).subtype.comp j) (y : GL n 𝕜) (R := R) (R' := R) hε

private theorem normBallFactor_le_rpow (d : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal ((1 + 2 * R ^ 2 / 1) ^ d) ≤
      ENNReal.ofReal (R ^ (2 * d : ℝ)) * ENNReal.ofReal ((3 : ℝ) ^ d) := by
  rw [← ENNReal.ofReal_mul (by positivity), div_one]
  gcongr
  have hexp : (2 * d : ℝ) = ((2 * d : ℕ) : ℝ) := by norm_cast
  rw [hexp, Real.rpow_natCast, pow_mul, ← mul_pow]
  gcongr
  nlinarith [one_le_pow₀ (n := 2) hR]

private theorem lintegral_norm_rpow_neg_le_of_cover
    {α : Type*} [MeasurableSpace α] (ν : Measure α) (hJ : J ∈ unitary (Matrix n n 𝕜))
    (f : α → unitaryGroupOf J) {C : ENNReal}
    (hcover : ∀ R : ℝ, 1 ≤ R → ν {s | ‖((f s : GL n 𝕜) : Matrix n n 𝕜)‖ ≤ R} ≤
      ENNReal.ofReal ((1 + 2 * R ^ 2 / 1) ^ finrank ℝ (Matrix n n 𝕜)) * C)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖((f s : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        C := by
  have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
  cases isEmpty_or_nonempty n
  · simp [Subsingleton.elim (_ : Matrix n n 𝕜) 0, Real.zero_rpow (neg_ne_zero.2 hA₀.ne')]
  refine (TauCeti.lintegral_ofReal_rpow_neg_le_of_measure_le_rpow
    (C := ENNReal.ofReal ((3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜)) * C)
    (.of_forall fun s ↦ one_le_norm_val_of_mem_unitaryGroupOf hJ (f s).property) hA₀ hA
    (fun R hR ↦ (hcover R hR).trans ?_)).trans_eq ?_
  · rw [← mul_assoc]
    exact mul_le_mul_left (normBallFactor_le_rpow _ hR) C
  · rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm (A / _), mul_div_assoc]

/-- For a unitary Gram matrix {name}`J`, a right-invariant measure {lean}`ν` on a group {lean}`S`,
{lean}`j : S →* unitaryGroupOf J` and {lean}`y : unitaryGroupOf J`, for $`A > 2 d`,

$`\int^{-} \|j(s) \cdot y\|^{-A} \, d\nu \le 3^d A / (A - 2 d) \cdot \nu(\{s \mid \|j(s) - 1\| \le 1\})`,

where $`d` is the real matrix dimension. The bound is uniform in {lean}`y`. -/
theorem lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  exact lintegral_norm_rpow_neg_le_of_cover ν hJ (fun s ↦ j s * y)
    (fun _ _ ↦ measure_setOf_norm_mul_le_le_of_isMulRightInvariant ν hJ j y one_pos) hA

/-- *Inverse powers of the norm on {lean}`unitaryGroupOf J`.* Let {name}`J` be a unitary matrix,
{lean}`ν` a left-invariant measure on a group {lean}`S`, {lean}`j : S →* unitaryGroupOf J` and
{lean}`y : unitaryGroupOf J`. For a real $`A > 2 d`, where $`d` is the real dimension of the
matrices,

$`\int^{-} \|y \cdot j(s)\|^{-A} \, d\nu \le 3^d A / (A - 2 d) \cdot \nu(\{s \mid \|j(s) - 1\| \le 1\})`

in the operator norm. The bound does not depend on {lean}`y`. -/
theorem lintegral_norm_mul_rpow_neg_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    ∫⁻ s, ENNReal.ofReal (‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ∂ν ≤
      ENNReal.ofReal (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  exact lintegral_norm_rpow_neg_le_of_cover ν hJ (fun s ↦ y * j s)
    (fun _ _ ↦ measure_setOf_norm_mul_le_le ν hJ j y one_pos) hA

/-- For {lean}`A > 2 * finrank ℝ (Matrix n n 𝕜)`, the inverse power of the translated matrix
operator norm is integrable if that norm is a.e. measurable and the left-invariant measure {lean}`ν`
has finite mass on the pulled-back radius-one ball about the identity. Its integral is bounded by
the mass of that ball times the covering constant, uniformly in the translate. -/
theorem integrable_and_integral_norm_mul_rpow_neg_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (g : unitaryGroupOf J)
    (hj : AEMeasurable (fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖) ν)
    (hν : ν {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A)) ν ∧
      ∫ r, ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A) ∂ν ≤
        (3 ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜))) *
          ν.real {r | ‖((j r : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hnonneg : 0 ≤ᵐ[ν] fun r ↦ ‖((g * j r : unitaryGroupOf J) : GL n 𝕜).val‖ ^ (-A) :=
    .of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hle := lintegral_norm_mul_rpow_neg_le ν hJ j g hA
  have hm := (hj.pow_const (-A)).aestronglyMeasurable
  have hlt := hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lt_top)
  refine ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnonneg).2 hlt⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hm]
  have hA₀ : 0 < A := lt_of_le_of_lt (by positivity) hA
  have hC : 0 ≤ (3 : ℝ) ^ finrank ℝ (Matrix n n 𝕜) * A / (A - 2 * finrank ℝ (Matrix n n 𝕜)) :=
    div_nonneg (by positivity) (sub_pos.mpr hA).le
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hle

/-- A kernel whose norm is a.e. measurable and bounded almost everywhere by
$`C \cdot \|y \cdot j(s)\|^{-a}` has an integrable absolute moment with weight $`\|y \cdot j(s)\|^k`
provided $`a - k` exceeds twice the real dimension of the matrices. The moment bound is uniform in
the translating matrix {lean}`y`. Instead of continuity of {lean}`j`, only a.e. measurability of the
translated norm is required, together with finite mass of the unit ball about $`1`. -/
theorem integrable_and_integral_rpow_mul_norm_le_of_decay {E : Type*} [SeminormedAddCommGroup E]
    (μ : Measure S) [μ.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) (y : unitaryGroupOf J)
    (hj : AEMeasurable (fun s ↦ ‖((y * j s : unitaryGroupOf J) : GL n 𝕜).val‖) μ)
    (hμ : μ {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    {f : S → E} (hf : AEMeasurable (fun s ↦ ‖f s‖) μ) (C : NNReal) {a k : ℝ}
    (hak : 2 * finrank ℝ (Matrix n n 𝕜) < a - k)
    (hdecay : ∀ᵐ s ∂μ, ‖f s‖ ≤ (C : ℝ) *
      ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-a)) :
    Integrable (fun s ↦
        ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖) μ ∧
      ∫ s, ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ k * ‖f s‖ ∂μ ≤
        (C : ℝ) * (3 ^ finrank ℝ (Matrix n n 𝕜) * (a - k) /
          (a - k - 2 * finrank ℝ (Matrix n n 𝕜))) *
          μ.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  let r (s : S) := ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖
  have hbound : (fun s ↦ r s ^ k * ‖f s‖) ≤ᵐ[μ] fun s ↦ (C : ℝ) * r s ^ (-(a - k)) := by
    filter_upwards [hdecay] with s hs
    calc
      _ ≤ r s ^ k * ((C : ℝ) * r s ^ (-a)) :=
        mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg (norm_nonneg _) _)
      _ = _ := by
        rw [mul_left_comm, ← Real.rpow_add' (norm_nonneg _) (by linarith : k + -a ≠ 0)]
        congr 2
        ring
  obtain ⟨hint₀, hle⟩ := integrable_and_integral_norm_mul_rpow_neg_le μ hJ j y hj hμ hak
  have hmajor := hint₀.const_mul (C : ℝ)
  have hint : Integrable (fun s ↦ r s ^ k * ‖f s‖) μ := by
    refine hmajor.mono' ((hj.pow_const k).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hbound] with s hs
    rwa [Real.norm_of_nonneg (by positivity)]
  refine ⟨hint, (integral_mono_ae hint hmajor hbound).trans ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle C.coe_nonneg

/-- The natural-power form of a scaled real inverse power. -/
private theorem div_norm_pow_eq_mul_rpow_neg (r : ℝ) (c : ℕ) :
    (2 / r) ^ c = 2 ^ c * r ^ (-(c : ℝ)) := by
  rw [div_pow, Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow, div_eq_mul_inv]

omit [Group S] [MeasurableMul S] in
/-- Convert a lower-integral bound into the natural inverse-power Bochner bound. In the
integrable case the pulled-back unit ball has finite measure; otherwise the integral is zero. -/
private theorem integral_div_norm_pow_le_of_lintegral_le (ν : Measure S) (f : S → GL n 𝕜)
    {c : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hle : ∫⁻ s, ENNReal.ofReal (‖(f s : Matrix n n 𝕜)‖ ^ (-(c : ℝ))) ∂ν ≤
      ENNReal.ofReal K * ν {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1}) :
    ∫ s, (2 / ‖(f s : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * K * ν.real {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  by_cases h_int : Integrable (fun s ↦ (2 / ‖(f s : Matrix n n 𝕜)‖) ^ c) ν
  swap
  · rw [integral_undef h_int]
    positivity
  by_cases hempty : IsEmpty n ∧ c ≠ 0
  · have := hempty.1
    simp only [Subsingleton.elim (_ : Matrix n n 𝕜) 0, norm_zero, div_zero,
      zero_pow hempty.2, integral_zero]
    positivity
  have hν : ν {s | ‖(f s : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (h_int.measure_norm_ge_lt_top one_pos).ne (measure_mono ?_)
    intro s (hs : _ ≤ _)
    by_cases hc : c = 0
    · simp [hc]
    have : Nonempty n := not_isEmpty_iff.mp fun hn ↦ hempty ⟨hn, hc⟩
    have h₀ : 0 < ‖(f s : Matrix n n 𝕜)‖ := norm_pos_iff.mpr (f s).ne_zero
    have h₂ : ‖(f s : Matrix n n 𝕜)‖ ≤ 1 + 1 := by
      simpa only [norm_one] using norm_le_of_mem_closedBall (mem_closedBall_iff_norm.2 hs)
    rw [Set.mem_ofPred_eq, norm_pow, Real.norm_of_nonneg (div_nonneg zero_le_two h₀.le)]
    exact one_le_pow₀ ((one_le_div h₀).2 (by linarith))
  simp only [div_norm_pow_eq_mul_rpow_neg _ c] at h_int ⊢
  rw [integral_const_mul, mul_assoc]
  gcongr
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ by positivity)
    ((integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1
      h_int).aestronglyMeasurable, measureReal_def, ← ENNReal.toReal_ofReal hK,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν) hle

/-- Let {name}`J` be a unitary matrix, {lean}`ν` a left-invariant measure on a group {lean}`S` and
{lean}`j : S →* unitaryGroupOf J` a homomorphism. For every natural $`c > 2 d`, where $`d` is the
real matrix dimension, the integral of $`(2 / \|j s\|)^c` is bounded by the mass of the pulled-back
operator-norm unit ball about $`1` times $`2^c \cdot (3^d \cdot c / (c - 2 d))`. If the integrand is
not integrable, its Bochner integral is $`0`. -/
theorem integral_div_norm_pow_le (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hc' : 2 * finrank ℝ (Matrix n n 𝕜) < (c : ℝ) := by exact_mod_cast hc
  refine integral_div_norm_pow_le_of_lintegral_le ν (fun s ↦ (j s : GL n 𝕜))
    (div_nonneg (by positivity) (sub_pos.mpr hc').le) ?_
  simpa only [one_mul] using lintegral_norm_mul_rpow_neg_le ν hJ j 1 hc'

/-- Let {name}`J` be a unitary matrix, {lean}`ν` a right-invariant measure on a group {lean}`S` and
{lean}`j : S →* unitaryGroupOf J` a homomorphism. For every integer $`c > 2 d`, where $`d` is the
real dimension of the matrices,

$`\int (2 / \|j(s)\|)^c \, d\nu \le 2^c \, 3^d c / (c - 2 d) \, \nu(\{s \mid \|j(s) - 1\| \le 1\})`

in the operator norm. No finiteness assumption is needed: if the integrand is not integrable,
its integral is $`0`. -/
theorem integral_div_norm_pow_le_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) (j : S →* unitaryGroupOf J) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    ∫ s, (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c ∂ν ≤
      2 ^ c * (3 ^ finrank ℝ (Matrix n n 𝕜) * c / (c - 2 * finrank ℝ (Matrix n n 𝕜))) *
        ν.real {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} := by
  have hc' : 2 * finrank ℝ (Matrix n n 𝕜) < (c : ℝ) := by exact_mod_cast hc
  refine integral_div_norm_pow_le_of_lintegral_le ν (fun s ↦ (j s : GL n 𝕜))
    (div_nonneg (by positivity) (sub_pos.mpr hc').le) ?_
  simpa only [mul_one] using lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j 1 hc'

/-- For a unitary matrix {name}`J` and a left-invariant measure {lean}`ν`, the scaled inverse power
$`s \mapsto (2 / \|j s\|)^c` is integrable when the matrix operator norm of $`j(s)` is a.e.
measurable, the pulled-back unit ball about $`1` has finite measure, and $`c > 2 d`, where $`d` is
the real matrix dimension. -/
theorem integrable_div_norm_pow (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J}
    (hj : AEMeasurable (fun s ↦ ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ν)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν := by
  simp only [div_norm_pow_eq_mul_rpow_neg _ c]
  simpa only [one_mul] using (integrable_and_integral_norm_mul_rpow_neg_le ν hJ j 1
    (by simpa only [one_mul] using hj) hν (A := c) (by exact_mod_cast hc)).1.const_mul (2 ^ c)

variable [TopologicalSpace S]

omit [MeasurableSpace S] [MeasurableMul S] in
/-- For continuous {lean}`j`, the norm $`s \mapsto \|y \cdot j(s)\|` is continuous. -/
private theorem continuous_norm_val_mul {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (y : unitaryGroupOf J) :
    Continuous fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ :=
  (Units.continuous_val.comp (continuous_subtypeVal.comp (continuous_const.mul hj))).norm

omit [MeasurableSpace S] [MeasurableMul S] in
/-- For continuous {lean}`j`, the norm $`s \mapsto \|j(s) \cdot y\|` is continuous. -/
private theorem continuous_norm_val_mul_right {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (y : unitaryGroupOf J) :
    Continuous fun s ↦ ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ :=
  (Units.continuous_val.comp (continuous_subtypeVal.comp (hj.mul continuous_const))).norm

variable [OpensMeasurableSpace S]

/-- *Integrability of inverse powers of the norm on {lean}`unitaryGroupOf J`.* Let {name}`J` be a
unitary matrix, {lean}`ν` a left-invariant measure on a topological group {lean}`S` and
{lean}`j : S →* unitaryGroupOf J` continuous, such that the ball $`\{s \mid \|j(s) - 1\| \le 1\}`
has finite measure. Then for every $`y \in \operatorname{unitaryGroupOf}(J)` and every real
$`A > 2 d`, where $`d` is the real dimension of the matrices, $`s \mapsto \|y \cdot j(s)\|^{-A}` is
integrable, in the operator norm. -/
theorem integrable_norm_mul_rpow_neg (ν : Measure S) [ν.IsMulLeftInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun s ↦ ‖(((y * j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ν := by
  exact (integrable_and_integral_norm_mul_rpow_neg_le ν hJ j y
    (continuous_norm_val_mul hj y).aemeasurable hν hA).1

/-- *Integrability of inverse norm powers under a right-invariant measure.* Let {lean}`S` be a group
with a topology whose open sets are measurable, {lean}`ν` a right-invariant measure on {lean}`S`,
and {lean}`j : S →* unitaryGroupOf J` continuous, with {name}`J` unitary. If the ball
$`\{s \mid \|j(s) - 1\| \le 1\}` has finite measure, then $`s \mapsto \|j(s) \cdot y\|^{-A}` is
integrable for every $`A > 2 d`, where $`d` is the real matrix dimension. -/
theorem integrable_norm_mul_rpow_neg_of_isMulRightInvariant
    (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤)
    (y : unitaryGroupOf J) {A : ℝ} (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun s ↦ ‖(((j s * y : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) ν := by
  refine ⟨((continuous_norm_val_mul_right hj y).aemeasurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun s ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  exact (lintegral_norm_mul_rpow_neg_le_of_isMulRightInvariant ν hJ j y hA).trans_lt
    (by finiteness)

/-- Let {name}`J` be a unitary matrix, {lean}`ν` a right-invariant measure on a group {lean}`S` and
{lean}`j : S →* unitaryGroupOf J` continuous, such that the ball $`\{s \mid \|j(s) - 1\| \le 1\}`
has finite measure. For every integer $`c > 2 d`, where $`d` is the real dimension of the matrices,
$`s \mapsto (2 / \|j s\|)^c` is integrable, in the operator norm. -/
theorem integrable_div_norm_pow_of_isMulRightInvariant (ν : Measure S) [ν.IsMulRightInvariant]
    (hJ : J ∈ unitary (Matrix n n 𝕜)) {j : S →* unitaryGroupOf J} (hj : Continuous j)
    (hν : ν {s | ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜) - 1‖ ≤ 1} ≠ ⊤) {c : ℕ}
    (hc : 2 * finrank ℝ (Matrix n n 𝕜) < c) :
    Integrable (fun s ↦ (2 / ‖(((j s : unitaryGroupOf J) : GL n 𝕜) : Matrix n n 𝕜)‖) ^ c) ν := by
  simp only [div_norm_pow_eq_mul_rpow_neg _ c]
  simpa only [mul_one] using (integrable_norm_mul_rpow_neg_of_isMulRightInvariant ν hJ hj hν 1
    (A := c) (by exact_mod_cast hc)).const_mul (2 ^ c)

end Covering

variable [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]

/-- *Inverse powers of the norm are integrable for a Haar measure on {lean}`unitaryGroupOf J`.* For
a unitary matrix {name}`J`, such as $`\operatorname{diag}(1, \ldots, 1, -1, \ldots, -1)` for
$`U(p, q)`, and a left-invariant measure {lean}`μ` on {lean}`unitaryGroupOf J` that is finite on
compact sets, $`g \mapsto \|g\|^{-A}` is integrable in the operator norm for every real $`A > 2 d`,
where $`d` is the real dimension of the matrices. -/
theorem integrable_norm_rpow_neg (μ : Measure (unitaryGroupOf J)) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] (hJ : J ∈ unitary (Matrix n n 𝕜)) {A : ℝ}
    (hA : 2 * finrank ℝ (Matrix n n 𝕜) < A) :
    Integrable (fun g : unitaryGroupOf J ↦ ‖((g : GL n 𝕜) : Matrix n n 𝕜)‖ ^ (-A)) μ := by
  have hcpt := isCompact_setOf_norm_sub_le (Unitary.isUnit_coe (U := ⟨J, hJ⟩)) 1 1
  simpa using integrable_norm_mul_rpow_neg μ hJ (j := .id _) continuous_id
    hcpt.measure_ne_top 1 hA

end Matrix.unitaryGroupOf
