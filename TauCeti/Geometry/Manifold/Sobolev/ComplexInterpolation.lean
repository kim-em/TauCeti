/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.ComplexMethod.Retract
public import TauCeti.Geometry.Manifold.Sobolev.Completion
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import scripts.DocRoles

set_option doc.verso true

/-!
# Complex interpolation of the Sobolev spaces of a compact manifold

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`\psi_i` finitely many cutoffs in charts
$`e_i` whose readings $`\psi_i \circ e_i` on $`M` add up to $`1`. The Sobolev space $`H^s(M)` of
these data ({name}`TauCeti.chartSobolevSpace`) is the closure of the chart readings
$`(\psi_i \cdot (u \circ e_i^{-1}))_i` of the smooth functions in the Hilbert sum
$`\bigoplus_i H^s(\mathbb{R}^n)`. This file proves that the scale $`H^s(M)` is stable under
Calderón's complex interpolation: for real orders $`s_0`, $`s_1` and $`0 \le \theta \le 1`,

$`[H^{s_0}(M), H^{s_1}(M)]_{\theta} = H^{s_{\theta}}(M)`,
$`s_{\theta} = (1 - \theta) s_0 + \theta s_1`,

with equivalent norms ({forward}`TauCeti.chartSobolevComplexMethodEquiv`). Here
$`(H^{s_0}(M), H^{s_1}(M))` is the compatible couple of both spaces included in
$`H^{\min s_0 s_1}(M)` ({forward}`TauCeti.chartSobolevCouple`), and the isomorphism is compatible
with these inclusions. In membership form, an element of $`H^{s_0}(M) + H^{s_1}(M)` lies in
$`[H^{s_0}(M), H^{s_1}(M)]_{\theta}` exactly when it lies in $`H^{s_{\theta}}(M)`
({forward}`TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion`). Through
the interpolation of operators
({name (scope := "TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Map")}`TauCeti.CompatibleCouple.ComplexMethodSpace.map`),
this passes bounds proved at two orders, for instance at the integer orders of the powers of an
elliptic operator, to every intermediate real order.

## The argument

This is the Euclidean identity
$`[H^{s_0}(\mathbb{R}^n), H^{s_1}(\mathbb{R}^n)]_{\theta} = H^{s_{\theta}}(\mathbb{R}^n)`
({name}`TauCeti.CompatibleCouple.besselPotentialSpaceComplexMethodEquiv`) transported to $`M` along
retractions (Bergh–Löfström, Theorem 6.4.2), as in Triebel's construction of function spaces on
manifolds. Choose cutoffs $`\chi_i` in the charts $`e_i` equal to $`1` on the supports of the
$`\psi_i` ({name}`TestFunction.exists_forall_eq_one_of_mem_tsupport`). The *reconstruction*
({name}`TauCeti.chartSobolevReconstruction`)

$`(w_i)_i \mapsto \sum_i (\chi_i w_i) \circ e_i`, $`\bigoplus_i H^s(\mathbb{R}^n) \to H^s(M)`,

built from the pullbacks from the charts ({name}`TauCeti.chartSobolevPullback`), is a left inverse
of the inclusion $`H^s(M) \subseteq \bigoplus_i H^s(\mathbb{R}^n)`
({name}`TauCeti.chartSobolevReconstruction_coe`): on a smooth function $`u` it gives
$`\sum_i (\psi_i \circ e_i) u = u`. The same $`\chi_i` serve for every order $`s`, and the
reconstructions of different orders commute with the inclusions
({name}`TauCeti.chartSobolevInclusion_chartSobolevReconstruction`). So $`(H^{s_0}(M), H^{s_1}(M))`
is a retract of the couple
$`(\bigoplus_i H^{s_0}(\mathbb{R}^n), \bigoplus_i H^{s_1}(\mathbb{R}^n))`, and the interpolation of
such retracts ({name}`TauCeti.CompatibleCouple.besselPotentialRangeClosureComplexMethodEquiv`) gives
the isomorphism.

## Main declarations

* {forward}`TauCeti.chartSobolevCouple`: the compatible couple $`(H^{s_0}(M), H^{s_1}(M))`.
* {forward}`TauCeti.chartSobolevComplexMethodEquiv`: the isomorphism
  $`[H^{s_0}(M), H^{s_1}(M)]_{\theta} \simeq H^{s_{\theta}}(M)`, a continuous $`\mathbb{C}`-linear
  equivalence.
* {forward}`TauCeti.exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion`:
  membership in $`[H^{s_0}(M), H^{s_1}(M)]_{\theta}` is membership in $`H^{s_{\theta}}(M)`.

## References

* J. Bergh and J. Löfström, _Interpolation Spaces. An Introduction_, Grundlehren 223, Springer,
  1976, Theorem 6.4.2 (interpolation of retracts) and Theorem 6.4.5 (7).
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts, and their interpolation).
* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds through a partition of unity and charts).
-/

public section

noncomputable section

open Set OpenPartialHomeomorph TauCeti.CompatibleCouple
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-! ### The couple $`(H^{s_0}(M), H^{s_1}(M))` -/

section Couple

variable (s₀ s₁ : ℝ)

/-- The compatible couple $`(H^{s_0}(M), H^{s_1}(M))` of the Sobolev spaces of the cutoffs $`\psi_i`
in the charts $`e_i`, both included in $`H^{\min s_0 s_1}(M)`
({name}`TauCeti.chartSobolevInclusion`). -/
def chartSobolevCouple :
    CompatibleCouple ℂ (chartSobolevSpace he ψ s₀) (chartSobolevSpace he ψ s₁)
      (chartSobolevSpace he ψ (min s₀ s₁)) :=
  besselPotentialRangeClosure (chartReading he ψ) (piMap_inclusion_chartReading he ψ) s₀ s₁

variable {s₀ s₁}

@[simp]
theorem chartSobolevCouple_embed₀_apply (x : chartSobolevSpace he ψ s₀) :
    (chartSobolevCouple he ψ s₀ s₁).embed₀ x = chartSobolevInclusion he ψ (min_le_left s₀ s₁) x :=
  besselPotentialRangeClosure_embed₀_apply _ _ x

@[simp]
theorem chartSobolevCouple_embed₁_apply (x : chartSobolevSpace he ψ s₁) :
    (chartSobolevCouple he ψ s₀ s₁).embed₁ x = chartSobolevInclusion he ψ (min_le_right s₀ s₁) x :=
  besselPotentialRangeClosure_embed₁_apply _ _ x

end Couple

/-! ### Complex interpolation -/

section ComplexMethod

variable [T2Space M] {s₀ s₁ θ : ℝ}

/-- The reconstruction $`\bigoplus_i H^s(\mathbb{R}^n) \to H^s(M)` at chosen cutoffs $`\chi_i = 1`
on the supports of the $`\psi_i`: the retraction onto $`H^s(M)` that the complex interpolation is
transported along. -/
private abbrev chartSobolevRetraction (s : ℝ) :=
  chartSobolevReconstruction he ψ (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose s

private theorem chartSobolevInclusion_chartSobolevRetraction {r s : ℝ} (h : r ≤ s)
    (w : PiLp 2 fun _ : ι ↦ H^{s}(CoordinateSpace n)) :
    chartSobolevInclusion he ψ h (chartSobolevRetraction he ψ s w) =
      chartSobolevRetraction he ψ r (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w) :=
  chartSobolevInclusion_chartSobolevReconstruction he ψ _ h w

private theorem chartSobolevRetraction_coe
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (s : ℝ)
    (x : chartSobolevSpace he ψ s) : chartSobolevRetraction he ψ s x = x :=
  chartSobolevReconstruction_coe he ψ _ hψ
    (TestFunction.exists_forall_eq_one_of_mem_tsupport ψ).choose_spec x

variable (s₀ s₁) in
/-- *Complex interpolation of the Sobolev spaces of a compact manifold.* For a chart partition
$`\psi_i`, real orders {lean}`s₀`, {lean}`s₁` and $`0 \le \theta \le 1`, Calderón's complex
interpolation space $`[H^{s_0}(M), H^{s_1}(M)]_{\theta}` of the couple
{name}`TauCeti.chartSobolevCouple` is the Sobolev space $`H^{s_{\theta}}(M)`,
$`s_{\theta} = (1 - \theta) s_0 + \theta s_1`, with equivalent norms. The isomorphism is compatible
with the inclusions into $`H^{\min s_0 s_1}(M)`
({forward}`TauCeti.chartSobolevInclusion_chartSobolevComplexMethodEquiv`). -/
def chartSobolevComplexMethodEquiv (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hθ : θ ∈ Icc 0 1) :
    (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ ≃L[ℂ]
      chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁) :=
  besselPotentialRangeClosureComplexMethodEquiv (chartReading he ψ)
    (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) s₀ s₁ hθ

/-- The inverse of {name}`TauCeti.chartSobolevComplexMethodEquiv` lies over the inclusion
$`H^{s_{\theta}}(M) \subseteq H^{\min s_0 s_1}(M)`. -/
@[simp]
theorem sumSpaceEmbed_toSum_chartSobolevComplexMethodEquiv_symm_apply
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    (x : chartSobolevSpace he ψ ((1 - θ) * s₀ + θ * s₁)) :
    (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed
        (ComplexMethodSpace.toSum ((chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ).symm x)) =
      chartSobolevInclusion he ψ
        (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)) x :=
  sumSpaceEmbed_toSum_besselPotentialRangeClosureComplexMethodEquiv_symm_apply
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ x

/-- {name}`TauCeti.chartSobolevComplexMethodEquiv` is compatible with the inclusions into
$`H^{\min s_0 s_1}(M)`: it does not change the element of $`H^{\min s_0 s_1}(M)` represented. -/
@[simp]
theorem chartSobolevInclusion_chartSobolevComplexMethodEquiv
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    (h : min s₀ s₁ ≤ (1 - θ) * s₀ + θ * s₁)
    (u : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ) :
    chartSobolevInclusion he ψ h (chartSobolevComplexMethodEquiv he ψ s₀ s₁ hψ hθ u) =
      (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed (ComplexMethodSpace.toSum u) :=
  rangeClosureMap_besselPotentialRangeClosureComplexMethodEquiv
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ h u

/-- *Complex interpolation of the Sobolev spaces of a compact manifold*, membership form: for a
chart partition and $`0 \le \theta \le 1`, an element {lean}`w` of $`H^{s_0}(M) + H^{s_1}(M)` lies
in $`[H^{s_0}(M), H^{s_1}(M)]_{\theta}` exactly when, as an element of $`H^{\min s_0 s_1}(M)`, it
lies in $`H^{s_{\theta}}(M)`, where $`s_{\theta} = (1 - \theta) s_0 + \theta s_1`. -/
theorem exists_complexMethodSpace_toSum_eq_iff_mem_range_chartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1) (hθ : θ ∈ Icc 0 1)
    {w : (chartSobolevCouple he ψ s₀ s₁).SumSpace} :
    (∃ v : (chartSobolevCouple he ψ s₀ s₁).ComplexMethodSpace θ,
        ComplexMethodSpace.toSum v = w) ↔
      (chartSobolevCouple he ψ s₀ s₁).sumSpaceEmbed w ∈
        range (chartSobolevInclusion he ψ
          (Convex.min_le_combo s₀ s₁ (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))) :=
  exists_complexMethodSpace_toSum_eq_iff_mem_range_rangeClosureMap
    (chartReading he ψ) (piMap_inclusion_chartReading he ψ)
    (chartSobolevRetraction he ψ) (chartSobolevInclusion_chartSobolevRetraction he ψ)
    (chartSobolevRetraction_coe he ψ hψ) hθ

end ComplexMethod

end TauCeti
