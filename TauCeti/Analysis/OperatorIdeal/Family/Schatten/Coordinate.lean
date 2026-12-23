/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Projection
import Mathlib.Order.Interval.Set.Nat
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import scripts.DocRoles

set_option doc.verso true

/-!
# Coordinate projections and the compact endpoint

For a Hilbert basis $`b` of $`E` and a finite set $`s` of indices, the coordinate projection
{name}`HilbertBasis.projection` of $`b` onto $`s` has extended Schatten gauge
$`(\operatorname{ncard}(s))^{1/p}` for $`p < \infty`
({forward}`HilbertBasis.schattenGauge_projection_of_ne_top`) and $`1` at $`p = \infty` when $`s` is
nonempty ({forward}`HilbertBasis.schattenGauge_top_projection`).

For a Hilbert basis $`(b_j)_{j \in \mathbb{N}}` of $`E`, for instance the standard basis of
$`\mathcal{l}^2(\mathbb{N})`, the coordinate projections
$`P_k = \operatorname{projection}_b(\operatorname{Iio}(k))` onto the first $`k` basis vectors are
finite-rank orthogonal projections increasing strongly to the identity (cf.
{name (scope := "TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic")}`HilbertBasis.tendsto_finiteProjection`
for the projections
{name (scope := "TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic")}`HilbertBasis.finiteProjection`
of $`b` at $`n` onto the first $`n + 1` basis vectors). Their extended Schatten gauges are
$`\|P_k\|_p = k^{1/p}` for $`p < \infty`, which tends to $`\infty = \|1\|_p`
({forward}`HilbertBasis.schattenGauge_projection_Iio_of_ne_top`,
{forward}`HilbertBasis.tendsto_schattenGauge_projection_Iio`), and $`\|P_k\|_{\infty} = 1` for
$`k \ge 1` ({forward}`HilbertBasis.schattenGauge_top_projection_Iio`), while the identity, which is
not compact, has $`\|1\|_{\infty} = \infty`.

So the compression bound $`\|X\|_p \le \liminf \|P_k X P_k\|_p` stops at $`p < \infty`: on an
infinite-dimensional space it fails at $`p = \infty` for $`X = 1` and every family of finite-rank
orthogonal projections ({name}`TauCeti.not_schattenGauge_top_id_le_liminf`), in particular for the
coordinate projections ({forward}`HilbertBasis.not_schattenGauge_top_id_le_liminf_projection_Iio`).
-/

public section

noncomputable section

open Filter Module
open scoped ENNReal NNReal Topology

namespace HilbertBasis

open TauCeti

variable {ι 𝕜 : Type*} [RCLike 𝕜] {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

section Finite

variable (b : HilbertBasis ι 𝕜 E)

/-- For $`p < \infty`, the coordinate projection onto a finite set {lean}`s` of basis vectors of a
Hilbert basis has extended Schatten {lean}`p`-gauge $`(\operatorname{ncard}(s))^{1/p}`. -/
theorem schattenGauge_projection_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞) (s : Set ι)
    [Finite s] : schattenGauge p (b.projection s) = (s.ncard : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [projection_eq_starProjection_of_finite, schattenGauge_starProjection, finrank_span_image]
  simp only [hp', ↓reduceIte]

/-- The coordinate projection onto a finite nonempty set {lean}`s` of basis vectors of a Hilbert
basis has extended Schatten $`\infty`-gauge $`1`. -/
theorem schattenGauge_top_projection {s : Set ι} [Finite s] (hs : s.Nonempty) :
    schattenGauge ∞ (b.projection s) = 1 := by
  rw [projection_eq_starProjection_of_finite, schattenGauge_starProjection, finrank_span_image]
  simp only [↓reduceIte, (Set.ncard_pos s.toFinite).2 hs]

end Finite

variable (b : HilbertBasis ℕ 𝕜 E)

/-- For $`p < \infty`, the coordinate projection onto the first {lean}`k` vectors of a Hilbert basis
has extended Schatten {lean}`p`-gauge $`k^{1/p}`. -/
theorem schattenGauge_projection_Iio_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞)
    (k : ℕ) : schattenGauge p (b.projection (Set.Iio k)) = (k : ℝ≥0∞) ^ (1 / p.toReal) := by
  rw [schattenGauge_projection_of_ne_top b p hp', Set.ncard_Iio_nat]

/-- For $`k \ge 1`, the coordinate projection onto the first {lean}`k` vectors of a Hilbert basis
has extended Schatten $`\infty`-gauge $`1`. -/
theorem schattenGauge_top_projection_Iio {k : ℕ} (hk : 0 < k) :
    schattenGauge ∞ (b.projection (Set.Iio k)) = 1 :=
  b.schattenGauge_top_projection ⟨0, hk⟩

/-- For $`p < \infty`, the extended Schatten {lean}`p`-gauges $`k^{1/p}` of the coordinate
projections onto the first $`k` basis vectors tend to $`\infty`, the gauge of the identity. -/
theorem tendsto_schattenGauge_projection_Iio (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ∞) :
    Tendsto (fun k ↦ schattenGauge p (b.projection (Set.Iio k))) atTop (𝓝 ∞) := by
  have hq : 0 < 1 / p.toReal :=
    one_div_pos.2 (ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp')
  simp only [b.schattenGauge_projection_Iio_of_ne_top p hp']
  exact (ENNReal.tendsto_rpow_at_top hq).comp (ENNReal.tendsto_nat_nhds_top)

/-- *The compression bound fails at $`p = \infty` for the coordinate projections.* The coordinate
projections $`P_k` onto the first $`k` basis vectors increase strongly to the identity (cf.
{name (scope := "TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic")}`HilbertBasis.tendsto_finiteProjection`
for the projections
{name (scope := "TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Basic")}`HilbertBasis.finiteProjection`
of $`b` at $`n` onto the first $`n + 1` basis vectors), but $`\|1\|_{\infty} = \infty` while
$`\|P_k 1 P_k\|_{\infty} \le 1`. -/
theorem not_schattenGauge_top_id_le_liminf_projection_Iio :
    ¬schattenGauge ∞ (ContinuousLinearMap.id 𝕜 E) ≤
      liminf (fun k ↦ schattenGauge ∞ ((b.projection (Set.Iio k)).comp
        ((ContinuousLinearMap.id 𝕜 E).comp (b.projection (Set.Iio k))))) atTop := by
  simp only [projection_eq_starProjection_of_finite]
  exact not_schattenGauge_top_id_le_liminf (b.infinite_iff_not_finiteDimensional.1 inferInstance)
    (fun k ↦ Submodule.span 𝕜 (b '' Set.Iio k))

end HilbertBasis
