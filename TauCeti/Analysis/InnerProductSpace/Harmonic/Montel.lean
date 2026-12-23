/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContDiff.Compactness
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Montel's theorem for harmonic functions

Let $`E` be a finite-dimensional real inner product space and $`U \subseteq E` open. This file
proves that a sequence of harmonic functions on $`U`, with values in a finite-dimensional real
normed space, that is bounded on each compact subset of $`U` has a subsequence converging locally
uniformly on $`U`; the limit is harmonic on $`U`
({forward}`IsOpen.exists_strictMono_harmonicOnNhd_tendstoLocallyUniformlyOn_of_norm_le`). The same
holds when the sequence is only bounded in $`L^1` on each compact subset of $`U`
({forward}`IsOpen.exists_strictMono_harmonicOnNhd_tendstoLocallyUniformlyOn_of_integral_norm_le`),
since the mean-value property bounds a harmonic function at a point by its $`L^1` norm on a ball
around it. In both statements the bounds need only hold for all large indices. The derivatives of
every order of the subsequence then converge locally uniformly as well, to those of the limit
({name}`TendstoLocallyUniformlyOn.iteratedFDeriv_of_harmonicOnNhd`).

The $`L^1` form is the compactness statement for harmonic functions that Hartogs' lemma for
subharmonic functions uses: there the harmonic parts of a sequence of subharmonic functions are
known to be bounded in $`L^1_{\mathrm{loc}}`, and a subsequence of them has to converge.

## The argument

On a compact $`K \subseteq U`, choose $`\delta > 0` with the closed $`\delta`-thickening of $`K`
inside $`U`. The interior derivative estimates
({name}`InnerProductSpace.HarmonicOnNhd.norm_iteratedFDeriv_le_of_norm_le`) on the balls
$`\operatorname{ball}(x, \delta)`, $`x \in K`, bound every derivative of the sequence on $`K` by its
supremum on the thickening. Harmonic functions are smooth, so the Arzelà–Ascoli extraction for
smooth maps ({name}`IsOpen.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv`) gives a subsequence
converging uniformly on compact subsets of $`U`, and a locally uniform limit of harmonic functions
is harmonic ({name}`TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn`). For the $`L^1` form, the
mean-value bound ({name}`InnerProductSpace.HarmonicOnNhd.norm_le_inv_measureReal_mul_integral_norm`)
on the balls $`\operatorname{closedBall}(x, \delta)`, $`x \in K`, turns $`L^1` bounds on the
thickening into bounds on $`K`.

## References

* S. Axler, P. Bourdon, W. Ramey, _Harmonic Function Theory_, 2nd ed., Theorem 2.6.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators I_, Theorem 4.1.9.
-/

public section

namespace TauCeti

open InnerProductSpace MeasureTheory Metric Module Set Filter Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {U : Set E} {u : ℕ → E → F}

/-- *Montel's theorem for harmonic functions.* Let $`u_j` be harmonic on an open set {lean}`U`, with
values in a finite-dimensional real normed space, and bounded on each compact subset of {lean}`U`
for all large $`j`. Then a subsequence $`u(\varphi(j))` converges locally uniformly on {lean}`U` to
a function harmonic on {lean}`U`. -/
theorem _root_.IsOpen.exists_strictMono_harmonicOnNhd_tendstoLocallyUniformlyOn_of_norm_le
    (hU : IsOpen U) (hu : ∀ j, HarmonicOnNhd (u j) U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K, ‖u j x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F, HarmonicOnNhd g U ∧
      TendstoLocallyUniformlyOn (fun j ↦ u (φ j)) g atTop U := by
  -- The interior estimates bound every derivative on `K` by the bound on a thickening of `K`.
  have hder (K : Set E) (hK : IsCompact K) (hKU : K ⊆ U) (m : ℕ) :
      ∃ B : ℝ, ∀ᶠ j in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ m (u j) x‖ ≤ B := by
    obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
    obtain ⟨M, hM⟩ := hbdd _ hδU hK.cthickening
    refine ⟨(2 ^ (finrank ℝ E + 1) * finrank ℝ E * m / δ) ^ m * M, ?_⟩
    filter_upwards [hM] with j hj x hx
    have hball : ball x δ ⊆ cthickening δ K :=
      ball_subset_closedBall.trans (closedBall_subset_cthickening hx δ)
    exact ((hu j).mono (hball.trans hδU)).norm_iteratedFDeriv_le_of_norm_le
      (fun y hy ↦ hj y (hball hy)) hδ m
  obtain ⟨φ, hφ, g, -, hlim⟩ := hU.exists_strictMono_tendstoUniformlyOn_iteratedFDeriv
    (fun j ↦ (hu j).analyticOnNhd.contDiffOn_of_completeSpace) hder
  -- The derivatives of order zero are the functions themselves.
  have hlim₀ : TendstoLocallyUniformlyOn (fun j ↦ u (φ j)) g atTop U :=
    hU.tendstoLocallyUniformlyOn_of_forall_isCompact_iteratedFDeriv_zero (hlim 0)
  exact ⟨φ, hφ, g, harmonicOnNhd_of_tendstoLocallyUniformlyOn hU (.of_forall fun _ ↦ hu _) hlim₀,
    hlim₀⟩

/-- *Montel's theorem for harmonic functions, $`L^1` form.* Let $`u_j` be harmonic on an open set
{lean}`U`, with values in a finite-dimensional real normed space, and bounded in $`L^1(K)` for an
additive Haar measure, for each compact $`K \subseteq U` and all large $`j`. Then a subsequence
$`u(\varphi(j))` converges locally uniformly on {lean}`U` to a function harmonic on {lean}`U`. -/
theorem _root_.IsOpen.exists_strictMono_harmonicOnNhd_tendstoLocallyUniformlyOn_of_integral_norm_le
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] (hU : IsOpen U)
    (hu : ∀ j, HarmonicOnNhd (u j) U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ M : ℝ, ∀ᶠ j in atTop, ∫ x in K, ‖u j x‖ ∂μ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : E → F, HarmonicOnNhd g U ∧
      TendstoLocallyUniformlyOn (fun j ↦ u (φ j)) g atTop U := by
  refine hU.exists_strictMono_harmonicOnNhd_tendstoLocallyUniformlyOn_of_norm_le hu
    fun K hKU hK ↦ ?_
  -- The mean-value property bounds `u j` on `K` by its `L¹` norm on a thickening of `K`.
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨M, hM⟩ := hbdd _ hδU hK.cthickening
  refine ⟨(μ.real (ball (0 : E) δ))⁻¹ * M, ?_⟩
  filter_upwards [hM] with j hj x hx
  have hi : IntegrableOn (u j) (cthickening δ K) μ :=
    ((hu j).continuousOn.mono hδU).integrableOn_compact hK.cthickening
  exact (((hu j).mono hδU).norm_le_inv_measureReal_mul_integral_norm hi hδ
    (closedBall_subset_cthickening hx δ)).trans (by gcongr)

end TauCeti
