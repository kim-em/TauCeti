/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Reconstruction and density in the Sobolev spaces of a square chart partition

Let $`A` be a square chart partition of a smooth real vector bundle $`V \to M`
({name}`TauCeti.SquareChartPartition`): finitely many charts $`c_i` with frames $`t_i` over their
sources and cutoffs $`\chi_i` with $`\sum_i \chi_i^2 = 1`. The Sobolev space $`H^s` of $`A`
({name}`TauCeti.SquareChartPartition.sobolevSpace`) is the closed subspace of the Hilbert sum
$`\bigoplus_{ij} H^s(E, \mathbb{C})` made of the tuples of localizations $`\chi_i T_{ij}` of the
real functionals $`T` on the bundle tests of $`V` that are $`H^s` with respect to $`A`.

This file shows that the *reconstruction*
$`(u_{ij}) \mapsto (s \mapsto \sum_{ij} \operatorname{Re} u_{ij}(s_{ij}))`
({name}`TauCeti.SquareChartPartition.reconstruction`) of an arbitrary tuple in
$`\bigoplus_{ij} H^s(E, \mathbb{C})` is $`H^s` with respect to $`A`
({forward}`TauCeti.SquareChartPartition.memSobolev_reconstruction`), so that localizing it is a
bounded projection of $`\bigoplus_{ij} H^s(E, \mathbb{C})` onto $`H^s`
({forward}`TauCeti.SquareChartPartition.sobolevReconstruction`, which fixes the elements of $`H^s`,
{forward}`TauCeti.SquareChartPartition.sobolevReconstruction_coe`). Since Schwartz functions are
dense in $`H^s(E, \mathbb{C})`, the functionals reconstructed from tuples of Schwartz functions are
dense in $`H^s`
({forward}`TauCeti.SquareChartPartition.denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM`).
They are $`H^t` with respect to $`A` for every $`t`
({forward}`TauCeti.SquareChartPartition.memSobolev_reconstruction_schwartzMap`): they are the
functionals $`s \mapsto \sum_{ij} \operatorname{Re} \int f_{ij} s_{ij}`, integrals of the chart
readings of $`s` against smooth rapidly decreasing functions. Consequently, for $`r \le s`, the
inclusion $`H^s \subseteq H^r` has dense range
({forward}`TauCeti.SquareChartPartition.denseRange_inclusion`). For the identification of Schwartz
reconstructions with smooth sections of the underlying bundle, see
{module -checked}`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.BesselPotential.Smooth`.

## The argument

Everything here is the case $`p = 2` of the corresponding statements for the Bessel-potential spaces
$`H^{s,p}` of $`A` ({name}`TauCeti.SquareChartPartition.memBesselPotential_reconstruction`,
{name}`TauCeti.SquareChartPartition.besselPotentialReconstruction`,
{name}`TauCeti.SquareChartPartition.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM`
and {name}`TauCeti.SquareChartPartition.denseRange_besselPotentialInclusion`), transported along the
isomorphism $`H^{s,2} \simeq H^s`
({name}`TauCeti.SquareChartPartition.besselPotentialSpaceTwoEquivSobolevSpace`), which is the
identity on components and does not change the represented functional.

## Main declarations

* {forward}`TauCeti.SquareChartPartition.memSobolev_reconstruction`: the reconstruction of a tuple
  of $`H^s` tempered distributions is $`H^s` with respect to $`A`.
* {forward}`TauCeti.SquareChartPartition.sobolevReconstruction`: the reconstruction as a bounded
  operator from $`\bigoplus_{ij} H^s(E, \mathbb{C})` onto $`H^s`, and
  {forward}`TauCeti.SquareChartPartition.sobolevReconstruction_coe`: it fixes the elements of
  $`H^s`.
* {forward}`TauCeti.SquareChartPartition.memSobolev_reconstruction_schwartzMap`: reconstructions of
  tuples of Schwartz functions are $`H^t` for every $`t`.
* {forward}`TauCeti.SquareChartPartition.denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM`:
  they are dense in $`H^s`.
* {forward}`TauCeti.SquareChartPartition.denseRange_inclusion`: the inclusion $`H^s \subseteq H^r`
  has dense range.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces on compact manifolds, defined through a partition of unity and charts).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  Appendix B.1 (Sobolev spaces on manifolds).
-/

public section

noncomputable section

open Bundle Set TopologicalSpace Complex ContMDiffSection Distribution
open scoped Manifold ContDiff Distributions SchwartzMap CompactConvergenceCLM BesselPotentialSpace

namespace TauCeti

namespace SquareChartPartition

attribute [local instance] ContMDiffSection.ChartTestData.memTrivializationAtlas

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

variable (A : SquareChartPartition ι I F V)

variable [MeasurableSpace E] [BorelSpace E]

/-! ### The reconstruction as a bounded projection -/

/-- *Reconstructions of $`H^s` tuples are $`H^s`.* For tempered distributions $`v_{ij}` in
$`H^s(E, \mathbb{C})`, one for each chart and each basis vector of the model fibre, the
reconstructed functional $`s \mapsto \sum_{ij} \operatorname{Re} v_{ij}(s_{ij})` is $`H^s` with
respect to {lean}`A`, although its localizations need not be the $`v_{ij}`. This is the case
$`p = 2` of {name}`TauCeti.SquareChartPartition.memBesselPotential_reconstruction`. -/
theorem memSobolev_reconstruction {s : ℝ} {v : ι × Fin (Module.finrank ℝ F) → 𝓢'(E, ℂ)}
    (hv : ∀ k, TemperedDistribution.MemSobolev s 2 (v k)) :
    A.MemSobolev s (A.reconstruction v) :=
  A.memBesselPotential_two_iff_memSobolev.1
    (A.memBesselPotential_reconstruction ENNReal.one_lt_two ENNReal.ofNat_ne_top hv)

variable (s : ℝ)

/-- The *reconstruction* of a tuple $`u` in the Hilbert sum $`\bigoplus_{ij} H^s(E, \mathbb{C})`, as
a bounded operator into the Sobolev space $`H^s` of {lean}`A`: the element of $`H^s` representing
the functional $`s \mapsto \sum_{ij} \operatorname{Re} u_{ij}(s_{ij})`
({forward}`TauCeti.SquareChartPartition.toDistribution_sobolevReconstruction`). It fixes the
elements of $`H^s` ({forward}`TauCeti.SquareChartPartition.sobolevReconstruction_coe`), so it is a
bounded projection of the Hilbert sum onto $`H^s`. It is the case $`p = 2` of
{name}`TauCeti.SquareChartPartition.besselPotentialReconstruction`, transported along
{name}`TauCeti.SquareChartPartition.besselPotentialSpaceTwoEquivSobolevSpace`. -/
def sobolevReconstruction :
    (PiLp 2 fun _ : ι × Fin (Module.finrank ℝ F) ↦ H^{s}(E, ℂ)) →L[ℝ] A.sobolevSpace s :=
  (A.besselPotentialSpaceTwoEquivSobolevSpace s).toContinuousLinearMap ∘L
    A.besselPotentialReconstruction s ENNReal.one_lt_two ENNReal.ofNat_ne_top ∘L
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι × Fin (Module.finrank ℝ F) ↦
      H^{s}(E, ℂ)).toContinuousLinearMap.restrictScalars ℝ

/-- The reconstruction represents the functional
$`s \mapsto \sum_{ij} \operatorname{Re} u_{ij}(s_{ij})`. -/
@[simp]
theorem toDistribution_sobolevReconstruction
    (u : PiLp 2 fun _ : ι × Fin (Module.finrank ℝ F) ↦ H^{s}(E, ℂ)) :
    A.toDistribution s (A.sobolevReconstruction s u) = A.reconstruction fun k ↦ (u k).toDistr := by
  simp [sobolevReconstruction, PiLp.coe_continuousLinearEquiv]

/-- The reconstruction fixes the elements of the Sobolev space: an element of $`H^s` is the tuple
of localizations of the functional it represents. -/
@[simp]
theorem sobolevReconstruction_coe (u : A.sobolevSpace s) : A.sobolevReconstruction s u = u :=
  A.toDistribution_injective s (by rw [toDistribution_sobolevReconstruction, toDistribution_apply])

/-- The reconstruction maps the Hilbert sum $`\bigoplus_{ij} H^s(E, \mathbb{C})` onto the Sobolev
space $`H^s`. -/
theorem sobolevReconstruction_surjective : Function.Surjective (A.sobolevReconstruction s) :=
  fun u ↦ ⟨u, A.sobolevReconstruction_coe s u⟩

/-! ### Density -/

/-- *Reconstructions of Schwartz tuples lie in every $`H^t`.* The functional
$`s \mapsto \sum_{ij} \operatorname{Re} \int f_{ij} s_{ij}` reconstructed from Schwartz functions
$`f_{ij}` is $`H^t` with respect to {lean}`A` for every {lean}`t`. This is the case $`p = 2` of
{name}`TauCeti.SquareChartPartition.memBesselPotential_reconstruction_schwartzMap`. -/
theorem memSobolev_reconstruction_schwartzMap (t : ℝ)
    (f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ)) :
    A.MemSobolev t (A.reconstruction fun k ↦ (f k : 𝓢'(E, ℂ))) :=
  A.memBesselPotential_two_iff_memSobolev.1
    (A.memBesselPotential_reconstruction_schwartzMap ENNReal.one_lt_two ENNReal.ofNat_ne_top t f)

/-- The element of $`H^s` representing the reconstruction of a tuple of Schwartz functions. -/
theorem sobolevReconstruction_toBesselPotentialSpaceCLM
    (f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ)) :
    A.sobolevReconstruction s
        (WithLp.toLp 2 fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (f k)) =
      A.ofMemSobolev s (A.memSobolev_reconstruction_schwartzMap s f) :=
  A.toDistribution_injective s (by simp)

/-- *Density of reconstructions of Schwartz tuples.* The functionals reconstructed from tuples of
Schwartz functions are dense in the Sobolev space $`H^s` of {lean}`A`. This is the case $`p = 2` of
{name}`TauCeti.SquareChartPartition.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM`,
transported along {name}`TauCeti.SquareChartPartition.besselPotentialSpaceTwoEquivSobolevSpace`. -/
theorem denseRange_sobolevReconstruction_toBesselPotentialSpaceCLM :
    DenseRange fun f : ι × Fin (Module.finrank ℝ F) → 𝓢(E, ℂ) ↦
      A.sobolevReconstruction s
        (WithLp.toLp 2 fun k ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 (f k)) :=
  (A.besselPotentialSpaceTwoEquivSobolevSpace s).surjective.denseRange.comp
    (A.denseRange_besselPotentialReconstruction_toBesselPotentialSpaceCLM s ENNReal.one_lt_two
      ENNReal.ofNat_ne_top)
    (A.besselPotentialSpaceTwoEquivSobolevSpace s).continuous

/-- *Density of the smaller Sobolev spaces.* For $`r \le s`, the inclusion $`H^s \subseteq H^r` of
the Sobolev spaces of {lean}`A` has dense range. This is the case $`p = 2` of
{name}`TauCeti.SquareChartPartition.denseRange_besselPotentialInclusion`, transported along
{name}`TauCeti.SquareChartPartition.besselPotentialSpaceTwoEquivSobolevSpace`, which commutes with
the inclusions. -/
theorem denseRange_inclusion {r : ℝ} (h : r ≤ s) : DenseRange (A.inclusion h) :=
  ((A.besselPotentialSpaceTwoEquivSobolevSpace r).surjective.denseRange.comp
    (A.denseRange_besselPotentialInclusion s ENNReal.one_lt_two ENNReal.ofNat_ne_top h)
    (A.besselPotentialSpaceTwoEquivSobolevSpace r).continuous).mono <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨A.besselPotentialSpaceTwoEquivSobolevSpace s u, A.toDistribution_injective r (by simp)⟩

end SquareChartPartition

end TauCeti
