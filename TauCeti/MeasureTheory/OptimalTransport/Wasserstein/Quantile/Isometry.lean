/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
public import TauCeti.Topology.MetricSpace.CBBZero
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import scripts.DocRoles

set_option doc.verso true

/-!
# The quantile isometry of the one-dimensional Wasserstein space

A probability law $`\mu` on $`\mathbb{R}` is the law of its quantile function $`Q_{\mu}` under the
uniform law on $`(0, 1)`, and for every exponent $`1 \le p \le \infty` the $`p`-Wasserstein distance
of two real laws is the $`L^p(0, 1)` distance of their quantile functions
({name}`TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`). This file reads that formula as a
statement about the Wasserstein space $`P_p(\mathbb{R})`. A law has finite $`p`-th moment exactly
when its quantile function lies in $`L^p(0, 1)`, so $`\mu \mapsto Q_{\mu}` is a map

{forward}`TauCeti.WassersteinSpace.quantileLp` $`: P_p(\mathbb{R}) \to L^p(0, 1)`,

and it is an isometry. Its image is the cone of classes of nondecreasing functions: every
nondecreasing function of $`L^p(0, 1)` is, almost everywhere, the quantile function of the law into
which it pushes the uniform law. So $`P_p(\mathbb{R})` is isometric to the set of nondecreasing
classes of $`L^p(0, 1)`, with no density or moment assumption beyond the one defining
$`P_p(\mathbb{R})`.

For $`p = 2` the target $`L^2(0, 1)` is a Hilbert space, and the isometry makes $`P_2(\mathbb{R})`
flat: it is both a CAT(0) space and a space of nonnegative curvature in the sense of Alexandrov, so
along every geodesic segment $`t \mapsto \mu_t` of $`P_2(\mathbb{R})` the squared distance from any
law $`\sigma` is exactly the Euclidean expression
$`W_2(\sigma, \mu_t)^2 = (1 - t) W_2(\sigma, \mu_0)^2 + t W_2(\sigma, \mu_1)^2 - t (1 - t) W_2(\mu_0, \mu_1)^2`
({name}`TauCeti.IsGeodesicSegment.dist_sq_eq`).

## Main definitions

* {forward}`TauCeti.WassersteinSpace.quantileLp` — the quantile function of a law of
  $`P_p(\mathbb{R})`, as an element of $`L^p(0, 1)`.

## Main statements

* {forward}`TauCeti.hasFiniteMoment_iff_memLp_quantile` — a real law has finite $`p`-th moment
  exactly when its quantile function lies in $`L^p(0, 1)`.
* {forward}`TauCeti.WassersteinSpace.isometry_quantileLp` — the quantile map is an isometry from
  $`P_p(\mathbb{R})` into $`L^p(0, 1)`.
* {forward}`TauCeti.WassersteinSpace.range_quantileLp` — its image consists of the classes of the
  nondecreasing functions on $`(0, 1)`.
* {forward}`TauCeti.WassersteinSpace.instIsCATZeroSpace` and
  {forward}`TauCeti.WassersteinSpace.instIsCBBZeroSpace` — $`P_2(\mathbb{R})` is CAT(0) and CBB(0).

## References

* F. Santambrogio, _Optimal Transport for Applied Mathematicians_, Birkhäuser 2015, §2.2, for the
  quantile description of one-dimensional transport.
* B. Kloeckner, _A geometric study of Wasserstein spaces: Euclidean spaces_, Ann. Sc. Norm. Super.
  Pisa Cl. Sci. (5) 9 (2010), 297--323, where $`P_2(\mathbb{R})` is identified with a convex subset
  of $`L^2(0, 1)`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {p : ℝ≥0∞}

/-- *Finite moments are integrable quantiles.* A real probability law has finite {lean}`p`-th moment
exactly when its quantile function lies in $`L^p(0, 1)`. At $`p = \infty` both sides say that the
law has bounded support. -/
theorem hasFiniteMoment_iff_memLp_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasFiniteMoment p μ ↔ MemLp μ.quantile p (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hQ := Measure.measurable_quantile μ
  conv_lhs => rw [← Measure.map_quantile_volume_Ioo μ]
  rw [hasFiniteMoment_map_iff_memLp_edist hQ.aemeasurable 0]
  exact memLp_congr_eNorm (hQ.edist measurable_const).aestronglyMeasurable hQ.aestronglyMeasurable
    (.of_forall fun t ↦ by simp [eDist_eq_eNorm_sub])

namespace WassersteinSpace

/-- The *quantile map* of the one-dimensional Wasserstein space: a law of $`P_p(\mathbb{R})`, sent
to its quantile function as an element of $`L^p(0, 1)`. It is an isometry for $`1 \le p`
({forward}`TauCeti.WassersteinSpace.isometry_quantileLp`). -/
def quantileLp (μ : WassersteinSpace p ℝ) : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ((hasFiniteMoment_iff_memLp_quantile _).1 μ.hasFiniteMoment).toLp _

/-- The quantile map sends a law to the class of its quantile function. -/
theorem coeFn_quantileLp (μ : WassersteinSpace p ℝ) :
    quantileLp μ =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).quantile :=
  MemLp.coeFn_toLp _

/-- The image of the quantile map is the set of classes of nondecreasing functions on $`(0, 1)`:
a nondecreasing function of $`L^p(0, 1)` is almost everywhere the quantile function of the law into
which it pushes the uniform law. -/
theorem range_quantileLp :
    range (quantileLp : WassersteinSpace p ℝ → Lp ℝ p (volume.restrict (Ioo (0 : ℝ) 1))) =
      {f : Lp ℝ p (volume.restrict (Ioo (0 : ℝ) 1)) |
        ∃ g : ℝ → ℝ, MonotoneOn g (Ioo 0 1) ∧ f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g} := by
  ext f
  refine ⟨?_, fun ⟨g, hg, hfg⟩ ↦ ?_⟩
  · rintro ⟨μ, rfl⟩
    exact ⟨_, Measure.monotoneOn_quantile _, coeFn_quantileLp μ⟩
  obtain ⟨ν, hν⟩ := exists_coe_eq_map_of_memLp
    (ν := ⟨volume.restrict (Ioo (0 : ℝ) 1), inferInstance⟩) ((Lp.memLp f).ae_eq hfg)
  refine ⟨ν, Lp.ext ?_⟩
  filter_upwards [coeFn_quantileLp ν, Measure.quantile_map_volume_Ioo_ae hg, hfg] with t hν' hg' hf
  rw [hν', hν, hf]
  exact hg'

variable [Fact (1 ≤ p)]

/-- The quantile map preserves the extended distance: the {lean}`p`-Wasserstein distance of two laws
on $`\mathbb{R}` is the $`L^p(0, 1)` distance of their quantile functions. -/
@[simp]
theorem edist_quantileLp (μ ν : WassersteinSpace p ℝ) :
    edist (quantileLp μ) (quantileLp ν) = edist μ ν := by
  rw [Lp.edist_def, edist_def, wassersteinEDist_eq_eLpNorm_quantile_sub Fact.out]
  exact eLpNorm_congr_ae ((coeFn_quantileLp μ).sub (coeFn_quantileLp ν))

/-- *The quantile isometry.* For $`1 \le p \le \infty`, sending a law to its quantile function is an
isometry from the Wasserstein space $`P_p(\mathbb{R})` into $`L^p(0, 1)`. -/
theorem isometry_quantileLp :
    Isometry (quantileLp : WassersteinSpace p ℝ → Lp ℝ p (volume.restrict (Ioo (0 : ℝ) 1))) :=
  edist_quantileLp

/-- The quantile map preserves the distance: the {lean}`p`-Wasserstein distance of two laws on
$`\mathbb{R}` is the $`L^p(0, 1)` distance of their quantile functions. -/
@[simp]
theorem dist_quantileLp (μ ν : WassersteinSpace p ℝ) :
    dist (quantileLp μ) (quantileLp ν) = dist μ ν :=
  isometry_quantileLp.dist_eq μ ν

/-- *$`P_2(\mathbb{R})` is CAT(0).* The quadratic Wasserstein space of the line is a geodesic space
that embeds isometrically in the Hilbert space $`L^2(0, 1)`, so it satisfies the CN inequality. -/
instance instIsCATZeroSpace : IsCATZeroSpace (WassersteinSpace 2 ℝ) :=
  IsCATZeroSpace.of_isometry isometry_quantileLp

/-- *$`P_2(\mathbb{R})` is CBB(0).* The quadratic Wasserstein space of the line is a geodesic space
that embeds isometrically in the Hilbert space $`L^2(0, 1)`, so it satisfies the reverse CN
inequality. With {name}`TauCeti.WassersteinSpace.instIsCATZeroSpace` this makes its geodesic
triangles flat ({name}`TauCeti.IsGeodesicSegment.dist_sq_eq`). -/
instance instIsCBBZeroSpace : IsCBBZeroSpace (WassersteinSpace 2 ℝ) :=
  IsCBBZeroSpace.of_isometry isometry_quantileLp

end WassersteinSpace

end TauCeti
