/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
public import TauCeti.Analysis.Sobolev.BesselPotential.Inclusion
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Schwartz
public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.Analysis.Distribution.SchwartzSpace.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.BesselPotential.MatrixMultiplier
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich.Basic
import TauCeti.Geometry.Manifold.Sobolev.ChartReading
import TauCeti.Geometry.Manifold.Sobolev.Completion
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev spaces of sections of a vector bundle as completions of smooth sections

Let $`M` be a manifold modelled on $`\mathbb{R}^n` and $`E \to M` a smooth complex vector bundle
with model fibre $`V` and a basis $`(b_k)` of $`V`. A smooth section $`u` of $`E` is read in a chart
$`e_i` of the maximal atlas, a trivialization $`t_i` of $`E` and a cutoff $`\psi_i` with compact
support in the chart target through its frame coefficients: the Schwartz functions

$`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})`

on $`\mathbb{R}^n`, where $`\rho_i(b_k)\cdot(t_i(u))` is the cut-off frame coefficient
$`x \mapsto \rho_i(x)\, b_k^*(t_{i,x}(u(x)))` ({name}`Bundle.Trivialization.cutoffFrameCoeff`) for a
smooth function $`\rho_i` supported in the base set of $`t_i`. When $`\rho_i = 1` on
$`e_i^{-1}(\operatorname{supp}(\psi_i))` the reading does not depend on $`\rho_i`. For a real order
$`s`, the *chart readings* of $`u` are the tuple of these readings in the Hilbert sum
$`\bigoplus_{i,k} H^s(\mathbb{R}^n)` ({forward}`TauCeti.sectionChartReading`), whose norm is
$`\left(\sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i u) \circ e_i^{-1})\|_{H^s}^2\right)^{1/2}`.

The *Sobolev space* $`H^s(M; E)` of these data is the closure of the chart readings of all smooth
sections ({forward}`TauCeti.sectionChartSobolevSpace`), an instance of the closure of the range of a
linear map ({name}`LinearMap.rangeClosure`): a closed subspace of
$`\bigoplus_{i,k} H^s(\mathbb{R}^n)`, hence a Hilbert space, in which the smooth sections are dense
({name}`LinearMap.denseRange_toRangeClosure`). When the readings $`\psi_i \circ e_i` of the cutoffs
on $`M` add up to $`1`, which forces $`M` to be compact, it is the completion of the smooth sections
in Taylor's norm for the Sobolev spaces of sections of a vector bundle over a compact manifold. This
is the bundle version of the Sobolev space {name}`TauCeti.chartSobolevSpace` of functions, and the
space on which operators between sections of bundles, such as pseudodifferential operators, act once
they satisfy an a priori estimate in the chart-reading norms
({forward}`TauCeti.sectionChartSobolevExtension`).

* For $`r \le s`, the inclusions $`H^s(\mathbb{R}^n) \subseteq H^r(\mathbb{R}^n)` give the inclusion
  $`H^s(M; E) \subseteq H^r(M; E)` ({forward}`TauCeti.sectionChartSobolevInclusion`), which
  restricts to the identity on smooth sections. It is injective
  ({forward}`TauCeti.sectionChartSobolevInclusion_injective`) with dense range
  ({name}`LinearMap.denseRange_rangeClosureMap`), and does not increase norms
  ({forward}`TauCeti.norm_sectionChartSobolevInclusion_apply_le`).
* *Rellich's theorem.* For $`r < s` this inclusion is compact
  ({forward}`TauCeti.isCompactOperator_sectionChartSobolevInclusion`): the component of index
  $`(i, k)` of every chart reading is fixed by a Schwartz function equal to $`1` on the support of
  $`\psi_i` ({name}`TauCeti.smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz`), so
  componentwise the inclusion is multiplication by that function, compact by the Euclidean Rellich
  theorem for a common compact support in a finite Hilbert sum
  ({name}`BesselPotentialSpace.isCompactOperator_rangeClosureMap_piMap_inclusion`).
* *Pulling back from a chart.* For a cutoff $`\theta` in a chart $`c` and a smooth section $`\sigma`
  of $`E`, the map sending a Schwartz function $`u` to the section $`((\theta u) \circ c) \sigma`,
  with $`(\theta u) \circ c` extended by $`0`, extends to $`H^s(\mathbb{R}^n) \to H^s(M; E)`
  ({forward}`TauCeti.sectionChartSobolevPullback`): each frame coefficient of $`\sigma`, read in
  $`c`, acts on $`u` as a Schwartz multiplier. Together with the reading of $`H^s(M; E)` in a chart
  and a frame
  ({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev")}`TauCeti.sectionChartSobolevReading`,
  defined with the Sobolev estimates for pseudodifferential operators since it needs the estimate
  for the identity), this compares an operator between sections with its matrix entries in charts.
* *Reconstruction.* For cutoffs $`\chi_i` in the charts $`e_i`, the sum of the pullbacks
  $`(w_{ik})_{ik} \mapsto \sum_{i,k} ((\chi_i w_{ik}) \circ e_i) \rho_i t_i^{-1} b_k` along the
  cut-off frame sections is a map $`\bigoplus_{i,k} H^s(\mathbb{R}^n) \to H^s(M; E)`
  ({forward}`TauCeti.sectionChartSobolevReconstruction`) commuting with the inclusions
  ({forward}`TauCeti.sectionChartSobolevInclusion_sectionChartSobolevReconstruction`). For a chart
  partition, $`\chi_i = 1` on the support of $`\psi_i` and $`\rho_i = 1` on
  $`e_i^{-1}(\operatorname{supp}(\psi_i))`, it is a left inverse of the inclusion
  $`H^s(M; E) \subseteq \bigoplus_{i,k} H^s(\mathbb{R}^n)`
  ({forward}`TauCeti.sectionChartSobolevReconstruction_coe`), so $`H^s(M; E)` is a retract of
  $`\bigoplus_{i,k} H^s(\mathbb{R}^n)`, with the same retraction for every order.
* *Extension of operators.* A linear map $`P` from the smooth sections of $`E` to those of a second
  bundle $`F` extends to a continuous linear map $`H^s(M; E) \to H^q(M; F)` when it satisfies an a
  priori estimate $`\|P u\|_{H^q} \le C \|u\|_{H^s}` in the chart-reading norms
  ({name}`LinearMap.rangeClosureExtension_toRangeClosure`); the extension is unique
  ({name}`LinearMap.rangeClosureExtension_eq`), and extensions add and compose
  ({name}`LinearMap.rangeClosureExtension_add`, {name}`LinearMap.rangeClosureExtension_comp`).

Such data exist on every compact manifold
({name}`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`). Up to isomorphism the space
does not depend on them
({name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev")}`TauCeti.sectionChartSobolevSpaceCongr`);
this follows from the Sobolev estimate for the identity, a pseudodifferential operator of order
$`0`, and is proved next to that estimate.

## Main definitions

* {forward}`TauCeti.sectionChartReading`: the chart readings of a smooth section, in
  $`\bigoplus_{i,k} H^s(\mathbb{R}^n)`.
* {forward}`TauCeti.sectionChartSobolevSpace`: the closure of the chart readings of smooth sections.
* {forward}`TauCeti.toSectionChartSobolevSpace`: a smooth section as an element of $`H^s(M; E)`.
* {forward}`TauCeti.sectionChartSobolevInclusion`: the inclusion $`H^s(M; E) \subseteq H^r(M; E)`
  for $`r \le s`.
* {forward}`TauCeti.sectionChartSobolevPullback`: the pullback $`H^s(\mathbb{R}^n) \to H^s(M; E)`
  through a cutoff in a chart, along a smooth section.
* {forward}`TauCeti.sectionChartSobolevReconstruction`: the reconstruction
  $`\bigoplus_{i,k} H^s(\mathbb{R}^n) \to H^s(M; E)` from cutoffs in the charts.
* {forward}`TauCeti.sectionChartSobolevExtension`: the continuous extension
  $`H^s(M; E) \to H^q(M; F)` of an operator on smooth sections satisfying an a priori estimate.

## Main results

* {forward}`TauCeti.denseRange_toSectionChartSobolevSpace`: smooth sections are dense in
  $`H^s(M; E)`, so continuous maps on $`H^s(M; E)` agreeing on them are equal
  ({forward}`TauCeti.ext_toSectionChartSobolevSpace`).
* {forward}`TauCeti.toSectionChartSobolevSpace_injective`: for a chart partition, a smooth section
  is determined by its element of $`H^s(M; E)`.
* {forward}`TauCeti.sectionChartSobolevInclusion_injective`: the inclusion
  $`H^s(M; E) \subseteq H^r(M; E)` is injective.
* {forward}`TauCeti.norm_sectionChartReading_le_of_le`: the chart-reading norms increase with the
  order.
* {forward}`TauCeti.isCompactOperator_sectionChartSobolevInclusion`: the Rellich theorem,
  $`H^s(M; E) \subseteq H^r(M; E)` is compact for $`r < s`.
* {forward}`TauCeti.exists_norm_sectionChartReading_complexCutoffPullback_smul_le`: the chart
  readings of $`((\theta u) \circ c) \sigma` are bounded by the $`H^s` norm of the Schwartz function
  $`u`.
* {forward}`TauCeti.sectionChartSobolevReconstruction_coe`: the reconstruction is a left inverse of
  the inclusion $`H^s(M; E) \subseteq \bigoplus_{i,k} H^s(\mathbb{R}^n)`.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set TauCeti OpenPartialHomeomorph
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {ι κ : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)

/-- The *chart readings* of a smooth section $`u` of {lean}`E` of order {lean}`s`: the tuple of its
readings $`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})` in the charts $`e_i`,
trivializations $`t_i` and basis vectors $`b_k`, in the Hilbert sum
$`\bigoplus_{i,k} H^s(\mathbb{R}^n)`. -/
def sectionChartReading (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n) where
  toFun u := WithLp.toLp 2 fun ik ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
    ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1)
      ((t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u))
  map_add' u v := by
    ext1 ik
    simp
  map_smul' c u := by
    ext1 ik
    simp

@[simp]
theorem sectionChartReading_apply (s : ℝ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (ik : ι × κ) :
    sectionChartReading he ψ t ρ hρ b s u ik = SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((e ik.1).cutoffPushforwardSchwartz (he ik.1) (ψ ik.1)
        ((t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap u)) :=
  (rfl)

/-- The componentwise inclusion
$`\bigoplus_{i,k} H^s(\mathbb{R}^n) \subseteq \bigoplus_{i,k} H^r(\mathbb{R}^n)` sends the chart
readings of order {lean}`s` to those of order {lean}`r`. -/
theorem piMap_inclusion_sectionChartReading {r s : ℝ} (h : r ≤ s)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h)
        (sectionChartReading he ψ t ρ hρ b s u) =
      sectionChartReading he ψ t ρ hρ b r u := by
  ext1 ik
  simp

variable [Fintype ι] [Fintype κ]

/-- The *Sobolev space* $`H^s(M; E)` of the charts $`e_i`, cutoffs $`\psi_i`, trivializations $`t_i`
and the basis $`(b_k)`: the closure in the Hilbert sum $`\bigoplus_{i,k} H^s(\mathbb{R}^n)` of the
chart readings of the smooth sections of {lean}`E` ({name}`LinearMap.rangeClosure`). It is closed,
hence a Hilbert space.
-/
abbrev sectionChartSobolevSpace (s : ℝ) :
    Submodule ℂ (PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosure

/-- A smooth section $`u` of {lean}`E` as an element of the Sobolev space $`H^s(M; E)`: its chart
readings. Smooth sections are dense in $`H^s(M; E)`
({forward}`TauCeti.denseRange_toSectionChartSobolevSpace`). -/
abbrev toSectionChartSobolevSpace (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  (sectionChartReading he ψ t ρ hρ b s).toRangeClosure

/-- *Smooth sections are dense in $`H^s(M; E)`.* -/
theorem denseRange_toSectionChartSobolevSpace (s : ℝ) :
    DenseRange (toSectionChartSobolevSpace he ψ t ρ hρ b s) :=
  (sectionChartReading he ψ t ρ hρ b s).denseRange_toRangeClosure

variable {he ψ t ρ hρ b} in
/-- Two continuous maps from $`H^s(M; E)` to a Hausdorff space that agree on the smooth sections are
equal, since smooth sections are dense. -/
theorem ext_toSectionChartSobolevSpace {s : ℝ} {X : Type*} [TopologicalSpace X] [T2Space X]
    {f g : sectionChartSobolevSpace he ψ t ρ hρ b s → X} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ u, f (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      g (toSectionChartSobolevSpace he ψ t ρ hρ b s u)) : f = g :=
  (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).equalizer hf hg (funext h)

/-- *A smooth section is determined by its element of $`H^s(M; E)`* when the readings
$`\psi_i \circ e_i` of the cutoffs on {lean}`M`, extended by $`0`, add up to $`1` and each $`\rho_i`
is $`1` on $`e_i^{-1}(\operatorname{supp}(\psi_i))`: its readings
$`\psi_i \cdot (\rho_i(b_k)\cdot(t_i(u)) \circ e_i^{-1})` are then its components, and they
determine $`u`. -/
theorem toSectionChartSobolevSpace_injective [T2Space M]
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ) :
    Function.Injective (toSectionChartSobolevSpace he ψ t ρ hρ b s) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦
    eq_zero_of_forall_cutoffPushforwardSchwartz_cutoffFrameCoeff_eq_zero he ψ hψ t ρ hρ hρψ b
      fun i k ↦ SchwartzMap.toBesselPotentialSpaceCLM_injective s 2 ?_
  simpa using congrArg (fun z : sectionChartSobolevSpace he ψ t ρ hρ b s ↦
    (z : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) (i, k)) hu

/-! ### The inclusions between the Sobolev spaces -/

variable {r s : ℝ}

/-- The inclusion $`H^s(M; E) \subseteq H^r(M; E)` for $`r \le s`: the inclusion
$`H^s(\mathbb{R}^n) \subseteq H^r(\mathbb{R}^n)` ({name}`BesselPotentialSpace.inclusion`) in every
component, which sends the chart readings of order {lean}`s` of a smooth section to those of order
{lean}`r` ({name}`TauCeti.piMap_inclusion_sectionChartReading`). -/
abbrev sectionChartSobolevInclusion (h : r ≤ s) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b r :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureMap (sectionChartReading he ψ t ρ hρ b r)
    (PiLp.piMap 2 fun _ ↦ BesselPotentialSpace.inclusion h)
    (piMap_inclusion_sectionChartReading he ψ t ρ hρ b h)

/-- The inclusion $`H^s(M; E) \subseteq H^r(M; E)` does not increase norms. -/
theorem norm_sectionChartSobolevInclusion_apply_le (h : r ≤ s)
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    ‖sectionChartSobolevInclusion he ψ t ρ hρ b h x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using (sectionChartSobolevInclusion he ψ t ρ hρ b h).le_of_opNorm_le
    ((LinearMap.norm_rangeClosureMap_le _).trans
      (PiLp.norm_piMap_le zero_le_one fun _ ↦ BesselPotentialSpace.norm_inclusion_le h)) x

/-- *The chart-reading norms increase with the order.* For $`r \le s` and every smooth section
{lean}`u`, $`\|u\|_{H^r(M; E)} \le \|u\|_{H^s(M; E)}`. -/
theorem norm_sectionChartReading_le_of_le (h : r ≤ s) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖sectionChartReading he ψ t ρ hρ b r u‖ ≤ ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  rw [← piMap_inclusion_sectionChartReading he ψ t ρ hρ b h]
  exact (ContinuousLinearMap.le_of_opNorm_le _
    (PiLp.norm_piMap_le zero_le_one fun _ ↦ BesselPotentialSpace.norm_inclusion_le h) _).trans_eq
      (one_mul _)

/-- The inclusion $`H^s(M; E) \subseteq H^r(M; E)` is injective. -/
theorem sectionChartSobolevInclusion_injective (h : r ≤ s) :
    Function.Injective (sectionChartSobolevInclusion he ψ t ρ hρ b h) :=
  LinearMap.rangeClosureMap_injective _
    (PiLp.piMap_injective 2 fun _ ↦ BesselPotentialSpace.inclusion_injective h)

/-- The inclusion $`H^s(M; E) \subseteq H^s(M; E)` is the identity. -/
@[simp]
theorem sectionChartSobolevInclusion_self :
    sectionChartSobolevInclusion he ψ t ρ hρ b (le_refl s) = 1 :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The inclusions $`H^s(M; E) \subseteq H^r(M; E) \subseteq H^q(M; E)` compose to the inclusion
$`H^s(M; E) \subseteq H^q(M; E)`. -/
@[simp]
theorem sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion {q : ℝ} (h₁ : r ≤ s)
    (h₂ : q ≤ r) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h₂ ∘L sectionChartSobolevInclusion he ψ t ρ hρ b h₁ =
      sectionChartSobolevInclusion he ψ t ρ hρ b (h₂.trans h₁) :=
  LinearMap.rangeClosure_ext _ fun u ↦ by simp

/-- The inclusions $`H^s(M; E) \subseteq H^r(M; E) \subseteq H^q(M; E)`, applied in turn to
{lean}`x`, give the inclusion $`H^s(M; E) \subseteq H^q(M; E)` applied to {lean}`x`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply {q : ℝ} (h₁ : r ≤ s)
    (h₂ : q ≤ r) (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h₂
        (sectionChartSobolevInclusion he ψ t ρ hρ b h₁ x) =
      sectionChartSobolevInclusion he ψ t ρ hρ b (h₂.trans h₁) x := by
  rw [← ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_comp_sectionChartSobolevInclusion]

/-! ### The Rellich theorem -/

/-- *The Rellich theorem.* For real orders $`r < s`, the inclusion $`H^s(M; E) \subseteq H^r(M; E)`
is a compact operator: the component of index $`(i, k)` of every chart reading is fixed by a
Schwartz function equal to $`1` on the support of $`\psi_i`. -/
theorem isCompactOperator_sectionChartSobolevInclusion (h : r < s) :
    IsCompactOperator (sectionChartSobolevInclusion he ψ t ρ hρ b h.le) := by
  -- A Schwartz function `θ` equal to `1` on the finitely many compact supports of the `ψᵢ`.
  obtain ⟨θ, -, -, hθ1⟩ := (isCompact_iUnion fun i ↦
    (ψ i).hasCompactSupport.isCompact).exists_schwartzMap_cutoff isOpen_univ (subset_univ _)
  exact BesselPotentialSpace.isCompactOperator_rangeClosureMap_piMap_inclusion θ h
    (fun u ik ↦ smulLeftCLM_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz (he ik.1)
      (fun y hy ↦ hθ1.self_of_nhdsSet y (mem_iUnion_of_mem ik.1 hy)) s _)
    (piMap_inclusion_sectionChartReading he ψ t ρ hρ b h.le)

/-! ### Pulling back from a chart along a section -/

section Chart

variable [T2Space M] {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)

/-- *The readings of a function pulled back from a chart along a section.* For a cutoff {lean}`θ` in
a chart {lean}`c`, a smooth section {lean}`σ` of {lean}`E` and every real {lean}`s` there is a
constant $`C` such that for every Schwartz function $`u`, the smooth section
$`((\theta u) \circ c) \sigma` of {lean}`E`, with $`(\theta u) \circ c` extended by $`0`, has chart
readings

$`\|(\psi_i \cdot (\rho_i b_k^*(t_i(((\theta u) \circ c) \sigma)) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^s} \le C \|u\|_{H^s}`.
-/
theorem exists_norm_sectionChartReading_complexCutoffPullback_smul_le (s : ℝ) :
    ∃ C, ∀ u : 𝓢(CoordinateSpace n, ℂ),
      ‖sectionChartReading he ψ t ρ hρ b s
          (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
  -- A cutoff `θ₁` equal to `1` near the support of `θ`, through which the frame coefficients
  -- `g ik` of `σ` are read in `c` as the Schwartz functions `w ik`.
  obtain ⟨θ₁, hθ₁, -⟩ := TestFunction.exists_eventually_eq_one (Ω := ⟨c.target, c.open_target⟩)
    (n := ⊤) θ.hasCompactSupport.isCompact θ.tsupport_subset
  set g : ι × κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ := fun ik ↦
    (t ik.1).cutoffFrameCoeff (ρ ik.1) (hρ ik.1) (b.coord ik.2).toContinuousLinearMap σ
  set w : ι × κ → 𝓢(CoordinateSpace n, ℂ) := fun ik ↦ c.cutoffPushforwardSchwartz hc θ₁ (g ik)
  obtain ⟨C, hC⟩ := exists_norm_chartReading_complexCutoffPullback_le he ψ hc θ s
  refine ⟨∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖, fun u ↦ ?_⟩
  set U := ContMDiffMap.ofContDiff u (u.smooth ⊤)
  -- The coefficient `g ik` times `(θ u) ∘ c` is `(θ (w ik u)) ∘ c`, since `θ₁ = 1` on `supp θ`.
  have hpull (ik : ι × κ) : g ik * c.complexCutoffPullback hc θ U =
      c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff
        (SchwartzMap.smulLeftCLM ℂ (w ik : CoordinateSpace n → ℂ) u)
        ((SchwartzMap.smulLeftCLM ℂ (w ik : CoordinateSpace n → ℂ) u).smooth ⊤)) := by
    ext x
    by_cases hx : x ∈ c.source
    · by_cases hθx : θ (c x) = 0
      · simp [complexCutoffPullback_apply_of_mem hc _ _ hx, hθx]
      · simp [complexCutoffPullback_apply_of_mem hc _ _ hx,
          SchwartzMap.smulLeftCLM_apply_apply (w ik).hasTemperateGrowth, w, U, c.left_inv hx,
          hθ₁.self_of_nhdsSet _ (subset_tsupport _ hθx), mul_left_comm]
    · simp [complexCutoffPullback_apply_of_notMem hc _ _ hx]
  have hik (ik : ι × κ) : ‖sectionChartReading he ψ t ρ hρ b s
      (c.complexCutoffPullback hc θ U • σ) ik‖ ≤
        |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := by
    rw [sectionChartReading_apply, Trivialization.cutoffFrameCoeff_smul_of_normedAlgebra,
      mul_comm, hpull, ← chartReading_apply he ψ s _ ik.1, mul_assoc]
    refine (PiLp.norm_apply_le _ ik.1).trans ((hC _).trans ?_)
    rw [← BesselPotentialSpace.smulLeftCLM_toBesselPotentialSpaceCLM]
    exact mul_le_mul (le_abs_self C) (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      (abs_nonneg C)
  calc ‖sectionChartReading he ψ t ρ hρ b s (c.complexCutoffPullback hc θ U • σ)‖
      ≤ ∑ ik, ‖sectionChartReading he ψ t ρ hρ b s (c.complexCutoffPullback hc θ U • σ) ik‖ :=
        PiLp.norm_le_sum_norm _
    _ ≤ ∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖ *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := Finset.sum_le_sum fun ik _ ↦ hik ik
    _ = (∑ ik, |C| * ‖BesselPotentialSpace.smulLeftCLM (F := ℂ) s (w ik)‖) *
          ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 u‖ := (Finset.sum_mul ..).symm

/-- *Pulling back from a chart into $`H^s(M; E)` along a section.* The continuous linear map
$`H^s(\mathbb{R}^n) \to H^s(M; E)` extending the map that sends a Schwartz function $`u` to the
smooth section $`((\theta u) \circ c) \sigma` of {lean}`E`, where $`(\theta u) \circ c` is extended
by $`0` outside the chart source ({name}`OpenPartialHomeomorph.complexCutoffPullback`), for a cutoff
{lean}`θ` in a chart {lean}`c` and a smooth section {lean}`σ`
({forward}`TauCeti.sectionChartSobolevPullback_toBesselPotentialSpaceCLM`). -/
def sectionChartSobolevPullback (s : ℝ) :
    H^{s}(CoordinateSpace n) →L[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ({ toFun u := toSectionChartSobolevSpace he ψ t ρ hρ b s
       (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ)
     map_add' u v := by
       rw [← map_add, ← add_smul, ← map_add]
       congr 3
       ext
       simp
     map_smul' a u := by
       rw [RingHom.id_apply, ← map_smul, ← smul_assoc, ← map_smul]
       congr 3
       ext
       simp } :
      𝓢(CoordinateSpace n, ℂ) →ₗ[ℂ] sectionChartSobolevSpace he ψ t ρ hρ b s).extendOfNorm
    (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap

/-- The pullback $`H^s(\mathbb{R}^n) \to H^s(M; E)` through the cutoff {lean}`θ` in the chart
{lean}`c` along the section {lean}`σ` sends a Schwartz function {lean}`u` to the smooth section
$`((\theta u) \circ c) \sigma` of {lean}`E`. -/
@[simp]
theorem sectionChartSobolevPullback_toBesselPotentialSpaceCLM (s : ℝ)
    (u : 𝓢(CoordinateSpace n, ℂ)) :
    sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ s
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s
        (c.complexCutoffPullback hc θ (ContMDiffMap.ofContDiff u (u.smooth ⊤)) • σ) := by
  obtain ⟨C, hC⟩ :=
    exists_norm_sectionChartReading_complexCutoffPullback_smul_le he ψ t ρ hρ b hc θ σ s
  refine LinearMap.extendOfNorm_eq
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨C, fun v ↦ ?_⟩ u
  rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.norm_toRangeClosure]
  exact hC v

/-- The pullback from a chart along a section commutes with the inclusions: for $`r \le s`, pulling
back $`v \in H^s(\mathbb{R}^n)` into $`H^s(M; E)` and including the result in $`H^r(M; E)` is
pulling back {lean}`v`, included in $`H^r(\mathbb{R}^n)`, into $`H^r(M; E)`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevPullback {r s : ℝ} (h : r ≤ s)
    (v : H^{s}(CoordinateSpace n)) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ s v) =
      sectionChartSobolevPullback he ψ t ρ hρ b hc θ σ r (BesselPotentialSpace.inclusion h v) := by
  refine (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s
    ENNReal.ofNat_ne_top).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp

end Chart

/-! ### Reconstruction from the chart readings -/

section Reconstruction

variable [T2Space M] (χ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))

/-- The *reconstruction* $`\bigoplus_{i,k} H^s(\mathbb{R}^n) \to H^s(M; E)` through cutoffs
$`\chi_i` in the charts $`e_i`: the sum of the pullbacks
$`w_{ik} \mapsto ((\chi_i w_{ik}) \circ e_i) \rho_i t_i^{-1} b_k` of the components along the
cut-off frame sections of the trivializations $`t_i` ({name}`TauCeti.sectionChartSobolevPullback`,
{name}`Bundle.Trivialization.cutoffFrameSection`). When the readings $`\psi_i \circ e_i` add up to
$`1`, $`\chi_i = 1` on the support of $`\psi_i` and $`\rho_i = 1` on
$`e_i^{-1}(\operatorname{supp}(\psi_i))`, it is a left inverse of the inclusion
$`H^s(M; E) \subseteq \bigoplus_{i,k} H^s(\mathbb{R}^n)`
({forward}`TauCeti.sectionChartSobolevReconstruction_coe`). -/
def sectionChartSobolevReconstruction (s : ℝ) :
    (PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) →L[ℂ]
      sectionChartSobolevSpace he ψ t ρ hρ b s :=
  ∑ ik : ι × κ, sectionChartSobolevPullback he ψ t ρ hρ b (he ik.1) (χ ik.1)
      ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2)) s ∘L
    PiLp.proj 2 (fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) ik

theorem sectionChartSobolevReconstruction_apply (s : ℝ)
    (w : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s w =
      ∑ ik : ι × κ, sectionChartSobolevPullback he ψ t ρ hρ b (he ik.1) (χ ik.1)
        ((t ik.1).cutoffFrameSection (ρ ik.1) (hρ ik.1) (b ik.2)) s (w ik) := by
  simp [sectionChartSobolevReconstruction]

/-- The reconstructions of different orders commute with the inclusions: for $`r \le s`, including
the reconstruction of $`w \in \bigoplus_{i,k} H^s(\mathbb{R}^n)` in $`H^r(M; E)` is reconstructing
{lean}`w`, included in $`\bigoplus_{i,k} H^r(\mathbb{R}^n)`. -/
@[simp]
theorem sectionChartSobolevInclusion_sectionChartSobolevReconstruction {r s : ℝ} (h : r ≤ s)
    (w : PiLp 2 fun _ : ι × κ ↦ H^{s}(CoordinateSpace n)) :
    sectionChartSobolevInclusion he ψ t ρ hρ b h
        (sectionChartSobolevReconstruction he ψ t ρ hρ b χ s w) =
      sectionChartSobolevReconstruction he ψ t ρ hρ b χ r
        (PiLp.piMap 2 (fun _ ↦ BesselPotentialSpace.inclusion h) w) := by
  simp [sectionChartSobolevReconstruction_apply]

/-- For a chart partition, cutoffs $`\chi_i = 1` on the supports of the $`\psi_i` and $`\rho_i = 1`
on $`e_i^{-1}(\operatorname{supp}(\psi_i))`, the reconstruction of the chart readings
$`(\psi_i \cdot (\rho_i b_k^*(t_i u) \circ e_i^{-1}))_{ik}` of a smooth section {lean}`u` is
{lean}`u`: the pieces $`(\psi_i \circ e_i)(\rho_i, b_k)\cdot(t_i(u))(\rho_i, t_i^{-1}, b_k)` add up
over $`k` to $`(\psi_i \circ e_i) u`, and these add up to {lean}`u`. -/
theorem sectionChartSobolevReconstruction_sectionChartReading
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s (sectionChartReading he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s u := by
  simp only [sectionChartSobolevReconstruction_apply, sectionChartReading_apply,
    sectionChartSobolevPullback_toBesselPotentialSpaceCLM, ← map_sum, Fintype.sum_prod_type]
  congr 1
  -- `ρᵢ = 1` wherever `Ψᵢ = ψᵢ ∘ eᵢ` does not vanish.
  have hΨρ (i : ι) (x : M) (hx : (e i).cutoffPullback (he i) (ψ i) 1 x ≠ 0) : ρ i x = 1 := by
    obtain ⟨y, hy, rfl⟩ :=
      (e i).tsupport_cutoffPullback_subset (he i) (ψ i) 1 (subset_tsupport _ hx)
    exact hρψ i y hy
  calc _ = ∑ i, ContMDiffMap.ofReal ((e i).cutoffPullback (he i) (ψ i) 1) • u := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [(t i).smul_eq_sum_cutoffFrameCoeff_smul_cutoffFrameSection (ρ i) (hρ i) _ (hΨρ i) b u]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [mulLeft_ofReal_cutoffPullback_one_eq_complexCutoffPullback (he i) (hχ i)]
    _ = u := by
        rw [← Finset.sum_smul]
        ext x
        rw [ContMDiffSection.smul_apply_of_normedAlgebra]
        simp [← Complex.ofReal_sum, hψ x]

/-- *The reconstruction is a retraction.* For a chart partition, cutoffs $`\chi_i = 1` on the
supports of the $`\psi_i` and $`\rho_i = 1` on $`e_i^{-1}(\operatorname{supp}(\psi_i))`, the
reconstruction $`\bigoplus_{i,k} H^s(\mathbb{R}^n) \to H^s(M; E)` is a left inverse of the inclusion
$`H^s(M; E) \subseteq \bigoplus_{i,k} H^s(\mathbb{R}^n)`. Such cutoffs exist
({name}`TestFunction.exists_forall_eq_one_of_mem_tsupport`). -/
@[simp]
theorem sectionChartSobolevReconstruction_coe
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hχ : ∀ i, ∀ y ∈ tsupport (ψ i), χ i y = 1) {s : ℝ}
    (x : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevReconstruction he ψ t ρ hρ b χ s x = x := by
  refine (LinearMap.denseRange_toRangeClosure _).induction_on x
    (isClosed_eq (by fun_prop) continuous_id) fun u ↦ ?_
  rw [LinearMap.coe_toRangeClosure,
    sectionChartSobolevReconstruction_sectionChartReading he ψ t ρ hρ b χ hψ hρψ hχ]

end Reconstruction

/-! ### Extending operators by continuity -/

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)

/-- The *extension of an operator* {lean}`P` from the smooth sections of {lean}`E` to those of
{lean}`F` to a continuous linear map $`H^s(M; E) \to H^q(M; F)`, from the Sobolev space of the data
$`e_i`, $`\psi_i`, $`t_i`, $`\rho_i`, $`(b_k)` to that of the data $`e'_j`, $`\varphi_j`, $`t'_j`,
$`\chi_j`, $`(b'_l)`, by continuity from the dense smooth sections
({name}`LinearMap.rangeClosureExtension`). It extends {lean}`P` exactly when {lean}`P` satisfies an
a priori estimate $`\|P u\|_{H^q} \le C \|u\|_{H^s}` in the chart-reading norms
({name}`LinearMap.rangeClosureExtension_toRangeClosure`), and it is then the unique continuous
extension ({name}`LinearMap.rangeClosureExtension_eq`); extensions add and compose. -/
abbrev sectionChartSobolevExtension
    (P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (s q : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureExtension
    (sectionChartReading he' φ t' χ hχ b' q) P

end TauCeti
