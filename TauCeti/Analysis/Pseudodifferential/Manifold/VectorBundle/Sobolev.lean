/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Sobolev.Basic
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization
public import TauCeti.Analysis.Pseudodifferential.UniformSobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Pseudodifferential.Lp.BesselPotentialSpace
import TauCeti.Analysis.Sobolev.BesselPotential.FiniteDimensional
import TauCeti.Analysis.Sobolev.BesselPotential.LocalizedChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev estimates for pseudodifferential operators between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector bundles
over $`M` with model fibres $`V` (finite-dimensional) and $`W`, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). A smooth section $`u` of $`E` is read
in a chart $`e'` of the maximal atlas, a trivialization $`t` of $`E` and a cutoff $`\psi` in the
chart target through its frame coefficients: for a basis $`(b_k)` of $`V` with coordinate
functionals $`b_k^*`, these are the Schwartz functions

$`\psi \cdot (b_k\cdot(t(u)) \circ e'^{-1})`

on $`\mathbb{R}^n`. Here $`b_k\cdot(t(u))` is the cut-off frame coefficient
$`\rho \cdot b_k\cdot(t(u))` ({name}`Bundle.Trivialization.cutoffFrameCoeff`) for a smooth $`\rho`
supported in the base set of $`t` and equal to $`1` on $`e'^{-1}(\operatorname{supp}(\psi))`, so the
reading does not depend on $`\rho`. Following Taylor, a Sobolev norm of $`u` on a compact manifold
is $`\sum_i \sum_k \|\psi_i \cdot (b_k^*(t_i(u)) \circ {e'_i}^{-1})\|_{H^s}` for finitely many
charts $`e'_i`, trivializations $`t_i` and cutoffs $`\psi_i` whose readings $`\psi_i \circ e'_i` on
$`M` add up to $`1`. These are the coordinates of the readings
$`\psi_i \cdot (t_i(u) \circ {e'_i}^{-1})` with values in $`V`. Such data, together with the
functions $`\rho_i`, exist on every compact manifold
({name}`TauCeti.exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff`).

This file proves that $`P` loses $`m` orders in these norms: for every real $`s` and
$`1 < p < \infty` there is a constant $`C` such that

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1})\|_{H^{s - m,p}} \le`
$`C \sum_i \sum_k \|\psi_i \cdot (b_k^*(t_i(u)) \circ {e'_i}^{-1})\|_{H^{s,p}}`

for every smooth section $`u` of $`E`, where $`(e_j, t'_j, \chi_j, \varphi_j)` is any finite family
of charts, trivializations of $`F`, smooth functions $`\chi_j` supported in their base sets and
cutoffs, and $`\mathcal{l}_l` any finite family of functionals on $`W` (the theorem
{forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`).
The remaining estimates of this file are stated for $`p = 2`. This is the a priori estimate through
which $`P` extends to a bounded operator $`H^s(M; E) \to H^{s - m}(M; F)`, the starting point of the
Fredholm theory of elliptic operators between bundles on a compact manifold. It is the bundle form
of the scalar estimate
{name}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`.

When $`W` is finite-dimensional as well, the same estimate holds for the readings with values in the
model fibres. In a chart $`e`, a trivialization $`t` of $`E` and a cutoff $`\psi` with
$`e^{-1}(\operatorname{supp}(\psi))` in the base set of $`t`, the section $`u` is read as the
Schwartz function $`y \mapsto \psi(y) t(u(e^{-1} y))` with values in $`V`
({name}`OpenPartialHomeomorph.sectionCutoffPushforwardSchwartz`), and

$`\sum_j \|\varphi_j \cdot t'_j(P(u) \circ e_j^{-1})\|_{H^{s - m}} \le C \sum_i \|\psi_i \cdot t_i(u \circ {e'_i}^{-1})\|_{H^s}`

({forward}`TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum`).
Here no auxiliary functions $`\rho_i`, $`\chi_j` or functionals enter the statement: the $`H^{s,p}`
norm of a reading is comparable with those of its frame coefficients
({forward}`TauCeti.norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le` and
{forward}`TauCeti.norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum`), and the
matrix entries of $`P` act on these coefficients
({name}`TauCeti.cutoffFrameCoeff_map_smul_eq_sum_sectionEntry`).

*Extension to Sobolev spaces.* With $`H^s(M; E)` the closure of the chart readings of smooth
sections in the Hilbert sum $`\bigoplus_{i,k} H^s(\mathbb{R}^n)`
({name}`TauCeti.sectionChartSobolevSpace`), the estimate in its Hilbert norm
({forward}`TauCeti.exists_norm_sectionChartReading_apply_le`) makes the continuous extension
{name}`TauCeti.sectionChartSobolevExtension` of $`P` to $`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`,
agree with $`P` on smooth sections
({forward}`TauCeti.sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem`). These
extensions compose ({forward}`TauCeti.sectionChartSobolevExtension_comp_of_mem`), and by Rellich's
theorem they are compact when $`q < s - m`
({forward}`TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem`), in particular for
operators of negative order. Applied to the identity, an operator of order $`0`, the estimate shows
that $`H^s(M; E)` does not depend on the charts, trivializations, cutoffs and basis used to read
sections, up to an isomorphism that is the identity on smooth sections
({forward}`TauCeti.sectionChartSobolevSpaceCongr`). It also bounds the reading
$`\theta \cdot (\rho_0 \mathcal{l}(t_0 u) \circ c^{-1})` of one frame coefficient of $`u` in any
chart $`c` by the norm of $`u`, so this reading extends to $`H^s(M; E) \to H^s(\mathbb{R}^n)`
({forward}`TauCeti.sectionChartSobolevReading`).

## The argument

The estimates are instances of the patching theorems of
{module}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching`. For the general
estimate
{forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`
the source norm is $`H^{s,p}` and the target norm $`H^{s - m,p}`, $`1 < p < \infty`; the $`p = 2`
estimates use $`H^s` and $`H^{s - m}`. The hypotheses hold because the inclusion of Schwartz
functions in $`H^{s,p}` is injective ({name}`SchwartzMap.toBesselPotentialSpaceCLM_injective`),
localized changes of variables are bounded on $`H^{s,p}`
({name}`BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp`), and
$`\operatorname{Op}(a)` is bounded $`H^{s,p} \to H^{s - m,p}` for every uniform symbol $`a` of order
$`m` ({name}`TauCeti.Symbol.IsUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le`;
for $`p = 2`, {name}`TauCeti.Symbol.hasSobolevExtension_quantizeUniformCLM`).

## Main results

* {forward (full := TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le)}`exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`:
  the estimate between two charts.
* {forward (full := TauCeti.exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum)}`exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`:
  one frame coefficient of $`P(u)`, read in one chart, is bounded in $`H^{s - m}` by the $`H^s` norm
  of $`u` for a partition.
* {forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum)}`exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`:
  the Sobolev estimate $`\|P(u)\|_{H^{s - m,p}} \le C \|u\|_{H^{s,p}}` in these norms, for
  $`1 < p < \infty`. Its left side is such a Sobolev norm of $`P(u)` when the $`\varphi_j \circ e_j`
  add up to $`1`, each $`\chi_j` equals $`1` on $`e_j^{-1}(\operatorname{supp}(\varphi_j))` and the
  $`\mathcal{l}_l` are the coordinate functionals of a basis of $`W` (so $`W` is
  finite-dimensional). For other data it bounds the readings
  $`\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1})` of $`P(u)`, without being a norm of
  $`P(u)` (for an empty family of $`\mathcal{l}_l` it is $`0`).
* {forward (full := TauCeti.norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le)}`norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le`
  and
  {forward (full := TauCeti.norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum)}`norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum`:
  the $`H^{s,p}` norm of the reading of a section compared with those of its cut-off frame
  coefficients.
* {forward (full := TauCeti.exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le)}`exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le`,
  {forward (full := TauCeti.exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum)}`exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum`
  and
  {forward (full := TauCeti.exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum)}`exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum`:
  the estimates between two charts, in one chart and on $`M`, for the readings with values in $`V`
  and $`W`.
* {forward (full := TauCeti.sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem)}`sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem`:
  $`P` extends to a bounded operator $`H^s(M; E) \to H^q(M; F)` for $`q \le s - m`.
* {forward (full := TauCeti.isCompactOperator_sectionChartSobolevExtension_of_mem)}`isCompactOperator_sectionChartSobolevExtension_of_mem`:
  the extension is compact for $`q < s - m`.
* {forward (full := TauCeti.sectionChartSobolevExtension_comp_of_mem)}`sectionChartSobolevExtension_comp_of_mem`:
  extensions compose.
* {forward (full := TauCeti.sectionChartSobolevExtension_add_of_mem)}`sectionChartSobolevExtension_add_of_mem`,
  {forward (full := TauCeti.sectionChartSobolevExtension_sub_of_mem)}`sectionChartSobolevExtension_sub_of_mem`,
  {forward (full := TauCeti.sectionChartSobolevExtension_smul_of_mem)}`sectionChartSobolevExtension_smul_of_mem`
  and
  {forward (full := TauCeti.sectionChartSobolevExtension_sum_of_mem)}`sectionChartSobolevExtension_sum_of_mem`:
  the extension is linear in the operator.
* {forward (full := TauCeti.continuous_sectionChartSobolevExtension_sum_smul)}`continuous_sectionChartSobolevExtension_sum_smul`
  and
  {forward (full := TauCeti.continuous_inverse_sectionChartSobolevExtension_sum_smul)}`continuous_inverse_sectionChartSobolevExtension_sum_smul`:
  along a continuous finite-dimensional family $`\sum_k f_k(y) A_k` of operators, the extensions
  and, when they are bijective, their inverses depend continuously on the parameter in operator
  norm.
* {forward (full := TauCeti.exists_norm_chartReading_cutoffFrameCoeff_le)}`exists_norm_chartReading_cutoffFrameCoeff_le`
  and
  {forward (full := TauCeti.exists_norm_sectionChartReading_smul_le)}`exists_norm_sectionChartReading_smul_le`:
  frame coefficients $`H^s(M; E) \to H^s(M)` and multiplication by a smooth section
  $`H^q(M) \to H^q(M; F)` are bounded.
* {forward (full := TauCeti.exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le)}`exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le`:
  a bound on the Fourier side, in one chart, between the readings of a section $`D` of $`F` living
  where the cutoff is $`1` and of a section $`\sigma` of $`E` gives
  $`\|D\|_{H^q(M; F)} \le K A \|\sigma\|_{H^r(M; E)}`.
* {forward (full := TauCeti.exists_norm_chartReading_sectionEntry_apply_le)}`exists_norm_chartReading_sectionEntry_apply_le`:
  the matrix entries of an operator bounded $`H^r(M; E) \to H^s(M; F)` are bounded
  $`H^r(M) \to H^s(M)`.
* {forward (full := TauCeti.sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff)}`sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`:
  the extension of a scalar operator tensored with cut-off frames factors through the scalar
  extension.
* {forward (full := TauCeti.continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff)}`continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff`:
  a continuous family of scalar extensions gives a continuous family of bundle extensions.
* {forward (full := TauCeti.sectionChartSobolevSpaceCongr)}`sectionChartSobolevSpaceCongr`: the
  Sobolev spaces of two choices of chart and frame data are isomorphic.
* {forward (full := TauCeti.sectionChartSobolevReading)}`sectionChartSobolevReading`: the reading
  $`H^s(M; E) \to H^s(\mathbb{R}^n)` of a frame coefficient in a chart, with
  {forward (full := TauCeti.sectionChartSobolevReading_toSectionChartSobolevSpace)}`sectionChartSobolevReading_toSectionChartSobolevSpace`
  on smooth sections.

## References

* M. E. Taylor, _Partial Differential Equations I_, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles on compact manifolds).
* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, (3.31)
  and §8.
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap BesselPotentialSpace ENNReal

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι : Type*} [Fintype ι]

/-! ### Readings of sections and of their frame coefficients -/

section Reading

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
  (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hψ : e.symm '' tsupport ψ ⊆ t.baseSet)
  {ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ : tsupport ρ ⊆ t.baseSet)
  (hρψ : ∀ y ∈ tsupport ψ, ρ (e.symm y) = 1)

include hρψ in
/-- *A frame coefficient is bounded by the section.* The reading $`\psi \cdot (g \circ e^{-1})` of
the cut-off frame coefficient $`g = \rho \mathcal{l}(t u)` of a section {lean}`u`, for a cutoff
{lean}`ρ` equal to $`1` on $`e^{-1}(\operatorname{supp}(\psi))`, is bounded in $`H^{s,p}` by
$`\|\mathcal{l}\|` times the reading $`\psi \cdot t(u \circ e^{-1})` of {lean}`u`. -/
theorem norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ℓ : V →L[ℂ] ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s p
        (e.cutoffPushforwardSchwartz he ψ (t.cutoffFrameCoeff ρ hρ ℓ u))‖ ≤
      ‖ℓ‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM s p
        (e.sectionCutoffPushforwardSchwartz he t ψ hψ u)‖ := by
  rw [← postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ,
    SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM]
  exact (BesselPotentialSpace.postcomp _ s p ℓ).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le ℓ) _

include hρψ in
/-- *A section is bounded by its frame coefficients.* For a basis $`(c_j)` of {lean}`V` with
coordinate functionals $`c_j^*`, the reading $`\psi \cdot t(u \circ e^{-1})` of a section {lean}`u`
is bounded in $`H^{s,p}` by the readings of its cut-off frame coefficients $`\rho(c_j)\cdot(t(u))`,
for a cutoff {lean}`ρ` equal to $`1` on $`e^{-1}(\operatorname{supp}(\psi))`. -/
theorem norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum (s : ℝ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : Type*} [Fintype κ] (c : Module.Basis κ ℂ V)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s p (e.sectionCutoffPushforwardSchwartz he t ψ hψ u)‖ ≤
      ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          (e.cutoffPushforwardSchwartz he ψ
            (t.cutoffFrameCoeff ρ hρ (c.coord j).toContinuousLinearMap u))‖ := by
  rw [← BesselPotentialSpace.sum_postcomp_toSpanSingleton_coord c
    (SchwartzMap.toBesselPotentialSpaceCLM s p _)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [← SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM,
    postcompCLM_sectionCutoffPushforwardSchwartz he t ψ hψ hρ hρψ]
  exact (BesselPotentialSpace.postcomp _ s p _).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le _) _

end Reading

/-! ### The Sobolev estimates for frame coefficients -/

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- *The Sobolev estimate between two charts.* Let {lean}`P` be a classical pseudodifferential
operator of order {lean}`m` between bundles, {lean}`φ` a cutoff in a chart {lean}`e`, {lean}`t'` a
trivialization of {lean}`F` with a cutoff {lean}`χ` and {lean}`ℓ` a functional on {lean}`W`, and
{lean}`ψ` a cutoff in a chart {lean}`e'`, with $`\Psi` the smooth function $`\psi \circ e'` on
{lean}`M`, extended by $`0`. Let {lean}`t` be a trivialization of {lean}`E`, {lean}`ρ` a smooth
function supported in its base set and equal to $`1` on $`e'^{-1}(\operatorname{supp}(\psi))`, and
$`(b_k)` a basis of {lean}`V`. For every real {lean}`s` there is a constant $`C` such that for every
smooth section $`u` of {lean}`E`,

$`\|\varphi \cdot (\chi \ell(t'(P(\Psi u))) \circ e^{-1})\|_{H^{s - m}} \le C \sum_k \|\psi \cdot (\rho b_k^*(t(u)) \circ e'^{-1})\|_{H^s}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e'.symm y) = 1) (b : Module.Basis ι ℂ V) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff χ hχ ℓ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u))))‖ ≤
        C * ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (e'.cutoffPushforwardSchwartz he' ψ
          (t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s 2)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs ENNReal.one_lt_two ENNReal.ofNat_ne_top s)
    _ (fun a ha ↦ (SchwartzMap.hasSobolevExtension_iff_exists_norm_le.1
      (Symbol.hasSobolevExtension_quantizeUniformCLM a ha.isUniform s)).imp fun _ h ↦ h.2)
    he he' φ t' χ hχ ℓ ψ t ρ hρ hρψ b

/-- *The Sobolev estimate in one chart.* Let {lean}`P` be a classical pseudodifferential operator of
order {lean}`m` between bundles, and let $`\psi_i` be finitely many cutoffs in charts $`e'_i` whose
readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up to $`1`, with
trivializations $`t_i` of {lean}`E` and smooth functions $`\rho_i` supported in their base sets and
equal to $`1` on $`{e'_i}^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a basis of {lean}`V`.
For a cutoff {lean}`φ` in a chart {lean}`e`, a trivialization {lean}`t'` of {lean}`F` with a cutoff
{lean}`χ`, a functional {lean}`ℓ` on {lean}`W` and every real {lean}`s`, there is a constant $`C`
such that every smooth section $`u` of {lean}`E` satisfies

$`\|\varphi \cdot (\chi \ell(t'(P(u))) \circ e^{-1})\|_{H^{s - m}} \le C \sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1})\|_{H^s}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) {κ : Type*} [Fintype κ]
    {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V)
    (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s 2)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs ENNReal.one_lt_two ENNReal.ofNat_ne_top s)
    _ (fun a ha ↦ (SchwartzMap.hasSobolevExtension_iff_exists_norm_le.1
      (Symbol.hasSobolevExtension_quantizeUniformCLM a ha.isUniform s)).imp fun _ h ↦ h.2)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-- *Sobolev estimate for classical pseudodifferential operators between bundles.* Let {lean}`P` be
a classical pseudodifferential operator of order {lean}`m` between bundles, and let $`\psi_i` be
finitely many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`,
extended by $`0`, add up to $`1`, which forces {lean}`M` to be compact, with trivializations $`t_i`
of {lean}`E` and smooth functions $`\rho_i` supported in their base sets and equal to $`1` on
$`{e'_i}^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a basis of {lean}`V`. For
$`1 < p < \infty`, in the norm
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1})\|_{H^{s,p}}`, {lean}`P`
loses {lean}`m` orders: for finitely many cutoffs $`\varphi_j` in charts $`e_j`, trivializations
$`t'_j` of {lean}`F` with cutoffs $`\chi_j`, finitely many functionals $`\mathcal{l}_l` on {lean}`W`
and every real {lean}`s`, there is a constant $`C` such that every smooth section $`u` of {lean}`E`
satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j \ell_l(t'_j(P(u))) \circ e_j^{-1})\|_{H^{s - m,p}} \le`
$`C \sum_i \sum_k \|\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ {e'_i}^{-1})\|_{H^{s,p}}`.
-/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {ν : Type*} [Fintype ν]
    {e : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)) (t' : ν → Trivialization W (π W F))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) {μ : Type*} [Fintype μ] (ℓ : μ → W →L[ℂ] ℂ)
    {κ : Type*} [Fintype κ] {e' : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1)
    (t : κ → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e' i).symm y) = 1) (b : Module.Basis ι ℂ V)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ⊤) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) p
          ((e j).cutoffPushforwardSchwartz (he j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesselPotentialSpaceCLM s p
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesselPotentialSpaceCLM_injective s p)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesselPotentialSpace.exists_norm_toBesselPotentialSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ
        hθc hθs hp hp_top s)
    _ (fun _ ha ↦ let ⟨C, hC⟩ :=
      ha.isUniform.exists_norm_toBesselPotentialSpaceCLM_quantizeUniformCLM_le s hp hp_top
      ⟨C, hC⟩)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-! ### The Sobolev estimates for readings with values in the model fibres -/

section FiberReading

variable [FiniteDimensional ℂ W]

/-- *The Sobolev estimate between two charts.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator of order {lean}`m` between bundles, {lean}`φ` a cutoff in a chart
{lean}`e` with $`e^{-1}(\operatorname{supp}(\varphi))` in the base set of a trivialization
{lean}`t'` of {lean}`F`, and {lean}`ψ` a cutoff in a chart {lean}`e'` with
$`e'^{-1}(\operatorname{supp}(\psi))` in the base set of a trivialization {lean}`t` of {lean}`E`;
let $`\Psi` be the smooth function $`\psi \circ e'` on {lean}`M`, extended by $`0`. For every real
{lean}`s` there is a constant $`C` such that for every smooth section $`u` of {lean}`E`, the reading
$`\varphi \cdot t'(P(\Psi u) \circ e^{-1})` of $`P(\Psi u)` satisfies

$`\|\varphi \cdot t'(P(\Psi u) \circ e^{-1})\|_{H^{s - m}} \le C \|\psi \cdot t(u \circ e'^{-1})\|_{H^s}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    {e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)) (hψ : e'.symm '' tsupport ψ ⊆ t.baseSet) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.sectionCutoffPushforwardSchwartz he t' φ
          hφ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u)))‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (e'.sectionCutoffPushforwardSchwartz he' t ψ hψ u)‖ := by
  obtain ⟨ρ', hρ', hρ'φ⟩ := e.exists_tsupport_subset_eq_one he φ
    (t'.open_baseSet.mem_nhdsSet.2 hφ)
  obtain ⟨ρ, hρ, hρψ⟩ := e'.exists_tsupport_subset_eq_one he' ψ
    (t.open_baseSet.mem_nhdsSet.2 hψ)
  set b := Module.finBasis ℂ V
  set c := Module.finBasis ℂ W
  set Ψ := ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1)
  -- The scalar estimate for each matrix entry `Aⱼₖ : f ↦ ρ' cⱼ*(t' (P (f ρ t⁻¹ bₖ)))`; the
  -- constants are replaced by `max (C j k) 0` below.
  choose C hC using fun j k ↦
    exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_apply_mulLeft_le
      ((mem_sectionClassicalPseudodifferentialOperators_iff.1 hP).2 t ρ hρ (b k) t' ρ' hρ'
        (c.coord j).toContinuousLinearMap) he he' φ ψ ENNReal.one_lt_two ENNReal.ofNat_ne_top s
  simp only [LinearMap.mulLeft_apply] at hC
  refine ⟨∑ j, ∑ k, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ * max (C j k) 0 *
    ‖(b.coord k).toContinuousLinearMap‖, fun u ↦ ?_⟩
  -- `ρ = 1` on the support `e'⁻¹(supp ψ)` of `Ψ`.
  have hρΨ (x : M) (hx : x ∈ tsupport (e'.cutoffPullback he' ψ 1)) : ρ x = 1 := by
    rw [tsupport_cutoffPullback_one] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hρψ y hy
  set R := SchwartzMap.toBesselPotentialSpaceCLM s 2
    (e'.sectionCutoffPushforwardSchwartz he' t ψ hψ u)
  -- The coefficient `ρ' cⱼ*(t' (P (Ψ u)))` is `∑ₖ Aⱼₖ (Ψ gₖ)` with `gₖ = ρ bₖ*(t u)`, and the
  -- reading of `gₖ` is bounded by that of `u`.
  have hj (j) : ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
      (t'.cutoffFrameCoeff ρ' hρ' (c.coord j).toContinuousLinearMap (P (Ψ • u))))‖ ≤
      ∑ k, max (C j k) 0 * (‖(b.coord k).toContinuousLinearMap‖ * ‖R‖) := by
    rw [cutoffFrameCoeff_map_smul_eq_sum_sectionEntry t ρ hρ t' ρ' hρ' _ P hρΨ b, map_sum, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ (hC j k _).trans ?_)
    gcongr
    · exact le_max_left _ _
    · exact norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le he' t ψ
        hψ hρ hρψ s _ u
  -- Expand the reading of `P (Ψ u)` in the basis `(cⱼ)` of `W`.
  refine (norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum he t' φ hφ hρ'
    hρ'φ (s - m) c _).trans ?_
  calc ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
        ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2 (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff ρ' hρ' (c.coord j).toContinuousLinearMap (P (Ψ • u))))‖
      ≤ ∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (c j)‖ *
          ∑ k, max (C j k) 0 * (‖(b.coord k).toContinuousLinearMap‖ * ‖R‖) := by
        gcongr with j
        exact hj j
    _ = _ := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]

/-- *The Sobolev estimate in one chart.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator of order {lean}`m` between bundles, and let $`\psi_i` be finitely many
cutoffs in charts $`e'_i`, with $`{e'_i}^{-1}(\operatorname{supp}(\psi_i))` in the base set of a
trivialization $`t_i` of {lean}`E`, whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`,
extended by $`0`, add up to $`1`. For a cutoff {lean}`φ` in a chart {lean}`e` with
$`e^{-1}(\operatorname{supp}(\varphi))` in the base set of a trivialization {lean}`t'` of {lean}`F`,
and every real {lean}`s`, there is a constant $`C` such that every smooth section $`u` of {lean}`E`
satisfies

$`\|\varphi \cdot t'(P(u) \circ e^{-1})\|_{H^{s - m}} \le C \sum_i \|\psi_i \cdot t_i(u \circ {e'_i}^{-1})\|_{H^s}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : Trivialization W (π W F)) [MemTrivializationAtlas t']
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (hφ : e.symm '' tsupport φ ⊆ t'.baseSet)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ i, (e' i).symm '' tsupport (ψ i) ⊆ (t i).baseSet)
    (hψ1 : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          (e.sectionCutoffPushforwardSchwartz he t' φ hφ (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖ := by
  choose C hC using fun i ↦
    exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_smul_le hP he
      t' φ hφ (he' i) (t i) (ψ i) (hψ i) s
  refine ⟨∑ i, max (C i) 0, fun u ↦ ?_⟩
  -- `u = ∑ᵢ Ψᵢ u`.
  conv_lhs => rw [ContMDiffSection.eq_sum_ofReal_smul (σ := u) Finset.univ _ (subset_univ _)
    fun x _ ↦ hψ1 x, map_sum, map_sum, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ hC i u).trans ?_)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  gcongr
  · exact le_max_left _ _
  · exact Finset.single_le_sum (f := fun i ↦ ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
      ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)

/-- *Sobolev estimate for classical pseudodifferential operators between vector bundles.* Let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order {lean}`m` between
bundles, and let $`\psi_i` be finitely many cutoffs in charts $`e'_i`, with
$`{e'_i}^{-1}(\operatorname{supp}(\psi_i))` in the base set of a trivialization $`t_i` of {lean}`E`,
whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by $`0`, add up to $`1`, which
forces {lean}`M` to be compact. In the norm
$`\sum_i \|\psi_i \cdot t_i(u \circ {e'_i}^{-1})\|_{H^s}` of the sections of {lean}`E`, {lean}`P`
loses {lean}`m` orders: for finitely many cutoffs $`\varphi_j` in charts $`e_j`, with
$`e_j^{-1}(\operatorname{supp}(\varphi_j))` in the base set of a trivialization $`t'_j` of
{lean}`F`, and every real {lean}`s` there is a constant $`C` such that every smooth section $`u` of
{lean}`E` satisfies

$`\sum_j \|\varphi_j \cdot t'_j(P(u) \circ e_j^{-1})\|_{H^{s - m}} \le C \sum_i \|\psi_i \cdot t_i(u \circ {e'_i}^{-1})\|_{H^s}`.
-/
theorem exists_sum_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t' : κ → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
    (φ : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ))
    (hφ : ∀ j, (e j).symm '' tsupport (φ j) ⊆ (t' j).baseSet)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
    (ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ))
    (hψ : ∀ i, (e' i).symm '' tsupport (ψ i) ⊆ (t i).baseSet)
    (hψ1 : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (ψ i) 1 x = 1) (s : ℝ) :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ‖SchwartzMap.toBesselPotentialSpaceCLM (s - m) 2
          ((e j).sectionCutoffPushforwardSchwartz (he j) (t' j) (φ j) (hφ j) (P u))‖ ≤
        C * ∑ i, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          ((e' i).sectionCutoffPushforwardSchwartz (he' i) (t i) (ψ i) (hψ i) u)‖ := by
  choose C hC using fun j ↦
    exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_apply_le_sum hP (he j)
      (t' j) (φ j) (hφ j) he' t ψ hψ hψ1 s
  exact ⟨∑ j, C j, fun u ↦
    (Finset.sum_le_sum fun j _ ↦ hC j u).trans_eq (Finset.sum_mul _ _ _).symm⟩

end FiberReading

/-! ### Extension to the Sobolev spaces of sections over a compact manifold -/

section Extension

variable [FiniteDimensional ℂ W] {κ ν μ : Type*} [Fintype κ] [Fintype ν] [Fintype μ]
  {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : κ → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis ι ℂ V}
  {e' : ν → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ ℂ W} {s q : ℝ}

/-- *The Sobolev estimate in the Hilbert norms of chart readings.* Let {lean}`P` be a classical
pseudodifferential operator of order {lean}`m` between bundles, and let $`\psi_i` be cutoffs in
charts $`e_i` whose readings on {lean}`M` add up to $`1`, with trivializations $`t_i` of {lean}`E`
and functions $`\rho_i` supported in their base sets and equal to $`1` on
$`e_i^{-1}(\operatorname{supp}(\psi_i))`. For any finitely many cutoffs $`\varphi_j` in charts
$`e'_j`, trivializations $`t'_j` of {lean}`F` with cutoffs $`\chi_j`, a basis $`(b'_l)` of {lean}`W`
and real orders $`q \le s - m`, there is a constant $`C` such that every smooth section $`u` of
{lean}`E` satisfies

$`\|(\varphi_j \cdot (\chi_j {b'_l}^*(t'_j(P(u))) \circ {e'_j}^{-1}))_{jl}\|_{\bigoplus H^q} \le C \|(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^s}`.
-/
theorem exists_norm_sectionChartReading_apply_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' q (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
      he' φ t' χ hχ (fun l ↦ (b'.coord l).toContinuousLinearMap) he ψ hψ t ρ hρ hρψ b
      ENNReal.one_lt_two ENNReal.ofNat_ne_top s
  refine PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun u ↦ sectionChartReading he' φ t' χ hχ b' q (P u)) (C := C) fun u ↦ ?_
  simp only [sectionChartReading_apply, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ ?_).trans (hC u)
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hq]
  exact BesselPotentialSpace.norm_inclusion_apply_le hq _

/-- *Pseudodifferential operators between bundles act on Sobolev spaces.* On a compact manifold,
with the Sobolev spaces $`H^s(M; E)` of chart and frame data whose cutoffs add up to $`1`
({name}`TauCeti.sectionChartSobolevSpace`), a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` extends to a continuous linear map
$`H^s(M; E) \to H^q(M; F)` for every $`q \le s - m`, {name}`TauCeti.sectionChartSobolevExtension`:
the extension agrees with {lean}`P` on smooth sections. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q (P u) :=
  LinearMap.rangeClosureExtension_toRangeClosure
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq) u

/-- *Operators gaining more than their order are compact.* On a compact manifold, the extension of a
classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` to
$`H^s(M; E) \to H^q(M; F)` is a compact operator when $`q < s - m`: it factors through the compact
inclusion $`H^{s - m}(M; F) \subseteq H^q(M; F)`. In particular operators of negative order are
compact from $`H^s(M; E)` to $`H^s(M; F)`. -/
theorem isCompactOperator_sectionChartSobolevExtension_of_mem
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q < s - m) :
    IsCompactOperator (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q) := by
  rw [sectionChartSobolevExtension, ← LinearMap.rangeClosureMap_comp_rangeClosureExtension
    (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' hq.le)
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ le_rfl)]
  exact (isCompactOperator_sectionChartSobolevInclusion he' φ t' χ hχ b' hq).comp_clm _

/-- *Extensions of pseudodifferential operators between bundles compose.* If
$`P : \Gamma(E) \to \Gamma(F)` and $`Q : \Gamma(F) \to \Gamma(G)` are classical pseudodifferential
operators of orders {lean}`m` and {lean}`m'`, with $`q \le s - m` and $`r \le q - m'`, then the
extension of $`Q \circ P` to $`H^s(M; E) \to H^r(M; G)` is the extension of {lean}`P` to
$`H^s(M; E) \to H^q(M; F)` followed by that of {lean}`Q` to $`H^q(M; F) \to H^r(M; G)`. -/
theorem sectionChartSobolevExtension_comp_of_mem {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [FiniteDimensional ℂ X] {G : M → Type*} [TopologicalSpace (TotalSpace X G)]
    [∀ x, AddCommGroup (G x)] [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)]
    [∀ x, TopologicalSpace (G x)] [FiberBundle X G] [VectorBundle ℝ X G] [VectorBundle ℂ X G]
    [ContMDiffVectorBundle ∞ X G 𝓘(ℝ, CoordinateSpace n)] {ν'' μ'' : Type*} [Fintype ν'']
    [Fintype μ''] {e'' : ν'' → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he'' : ∀ l, e'' l ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ϑ : ∀ l, 𝓓(⟨(e'' l).target, (e'' l).open_target⟩, ℝ)} {t'' : ν'' → Trivialization X (π X G)}
    [∀ l, MemTrivializationAtlas (t'' l)] {σ : ν'' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hσ : ∀ l, tsupport (σ l) ⊆ (t'' l).baseSet} {b'' : Module.Basis μ'' ℂ X}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); X, G⟯}
    {m' r : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hr : r ≤ q - m') :
    sectionChartSobolevExtension he' φ t' χ hχ b' he'' ϑ t'' σ hσ b'' Q q r ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he'' ϑ t'' σ hσ b'' (Q ∘ₗ P) s r :=
  LinearMap.rangeClosureExtension_comp (exists_norm_sectionChartReading_apply_le hQ hφ hχφ hr)
    (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)

/-- *Extensions of $`Q \circ P - 1`.* If $`P : \Gamma(E) \to \Gamma(F)` and
$`Q : \Gamma(F) \to \Gamma(E)` are classical pseudodifferential operators of orders {lean}`m` and
{lean}`m'`, with $`q \le s - m` and $`s \le q - m'`, then the extension of $`Q \circ P - 1` to
$`H^s(M; E) \to H^s(M; E)` is the extension of {lean}`P` to $`H^s(M; E) \to H^q(M; F)` followed by
that of {lean}`Q` to $`H^q(M; F) \to H^s(M; E)`, minus the identity. -/
theorem sectionChartSobolevExtension_comp_sub_id_of_mem
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    {m' : ℝ} (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (hs : s ≤ q - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b (Q ∘ₗ P - LinearMap.id) s s =
      sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b Q q s ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q - 1 :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he') (φ := φ)
        (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hP hψ hρψ hq,
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (he' := he) (φ := ψ)
        (t' := t) (hχ := hρ) (b' := b) (t := t') (hρ := hχ) (b := b') hQ hφ hχφ hs]

/-- *Extensions commute with the inclusions.* For a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, orders $`s \le s'`, $`q \le q'` with
$`q \le s - m` and $`q' \le s' - m`, the inclusions $`H^{s'}(M; E) \subseteq H^s(M; E)` and
$`H^{q'}(M; F) \subseteq H^q(M; F)` intertwine the extensions of {lean}`P` to
$`H^{s'}(M; E) \to H^{q'}(M; F)` and to $`H^s(M; E) \to H^q(M; F)`. -/
theorem sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem {s' q' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hs : s ≤ s') (hq : q ≤ q')
    (hqs : q ≤ s - m) (hqs' : q' ≤ s' - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
        sectionChartSobolevInclusion he ψ t ρ hρ b hs =
      sectionChartSobolevInclusion he' φ t' χ hχ b' hq ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s' q' := by
  rw [LinearMap.rangeClosureExtension_comp_rangeClosureMap
      (piMap_inclusion_sectionChartReading he ψ t ρ hρ b hs)
      (exists_norm_sectionChartReading_apply_le hP hψ hρψ hqs),
    LinearMap.rangeClosureMap_comp_rangeClosureExtension
      (piMap_inclusion_sectionChartReading he' φ t' χ hχ b' hq)
      (exists_norm_sectionChartReading_apply_le hP hψ hρψ hqs')]

/-- *Identities $`P x = z y` hold in the target order $`s - m`.* For a classical pseudodifferential
operator $`P : \Gamma(E) \to \Gamma(F)` of order $`m \ge 0`, $`x \in H^s(M; E)`, $`y \in H^s(M; F)`
and $`q + m \le s`, an identity $`P x = z y` of the extension of {lean}`P` to
$`H^s(M; E) \to H^q(M; F)` already holds for the extension to $`H^s(M; E) \to H^{s - m}(M; F)`. -/
theorem sectionChartSobolevExtension_sub_eq_smul_of_eq_smul
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hm : 0 ≤ m) (hqs : q + m ≤ s)
    {z : ℂ} {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    {y : sectionChartSobolevSpace he' φ t' χ hχ b' s}
    (hx : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (by linarith) y) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s (s - m) x =
      z • sectionChartSobolevInclusion he' φ t' χ hχ b' (sub_le_self s hm) y := by
  have hq : q ≤ s - m := by linarith
  refine sectionChartSobolevInclusion_injective he' φ t' χ hχ b' hq ?_
  have h := DFunLike.congr_fun
    (sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem (he' := he') (φ := φ)
      (t' := t') (hχ := hχ) (b' := b') hP hψ hρψ le_rfl hq hq le_rfl) x
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sectionChartSobolevInclusion_self, one_apply_eq_self, hx] at h
  rw [← h, map_smul, sectionChartSobolevInclusion_sectionChartSobolevInclusion_apply]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *The extension of the identity.* The extension of the identity of $`\Gamma(E)` to
$`H^s(M; E) \to H^s(M; E)` is the identity. -/
theorem sectionChartSobolevExtension_id_self :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b LinearMap.id s s = 1 :=
  LinearMap.rangeClosureExtension_id_self

/-- *The extension of the identity is the inclusion.* For $`q \le s`, the extension of the identity
of $`\Gamma(E)` to $`H^s(M; E) \to H^q(M; E)` is the inclusion $`H^s(M; E) \subseteq H^q(M; E)`. -/
theorem sectionChartSobolevExtension_id_eq_sectionChartSobolevInclusion
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hqs : q ≤ s) :
    sectionChartSobolevExtension he ψ t ρ hρ b he ψ t ρ hρ b LinearMap.id s q =
      sectionChartSobolevInclusion he ψ t ρ hρ b hqs := by
  have h := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    (t := t) (hρ := hρ) (b := b) (he' := he) (φ := ψ) (t' := t) (hχ := hρ) (b' := b) (s := q)
    (s' := s) (q := q) (q' := q)
    id_mem_sectionClassicalPseudodifferentialOperators hψ hρψ hqs le_rfl (by simp) (by simpa)
  rw [sectionChartSobolevExtension_id_self, sectionChartSobolevInclusion_self,
    ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp, ContinuousLinearMap.id_comp] at h
  exact h.symm

/-- *Extensions of sums.* The extension to $`H^s(M; E) \to H^q(M; F)` of the sum of classical
pseudodifferential operators $`P, R : \Gamma(E) \to \Gamma(F)` of orders {lean}`m` and {lean}`m'`,
with $`q \le s - m` and $`q \le s - m'`, is the sum of their extensions. -/
theorem sectionChartSobolevExtension_add_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q +
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q :=
  LinearMap.rangeClosureExtension_add (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)
    (exists_norm_sectionChartReading_apply_le hR hψ hρψ hq')

/-- *Extensions of differences.* The extension to $`H^s(M; E) \to H^q(M; F)` of the difference of
classical pseudodifferential operators $`P, R : \Gamma(E) \to \Gamma(F)` of orders {lean}`m` and
{lean}`m'`, with $`q \le s - m` and $`q \le s - m'`, is the difference of their extensions. -/
theorem sectionChartSobolevExtension_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P - R) s q =
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q -
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q :=
  LinearMap.rangeClosureExtension_sub (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)
    (exists_norm_sectionChartReading_apply_le hR hψ hρψ hq')

/-- *The extension of a sum agrees with it on smooth sections.* For classical pseudodifferential
operators $`P, R : \Gamma(E) \to \Gamma(F)` of orders {lean}`m` and {lean}`m'`, with $`q \le s - m`
and $`q \le s - m'`, the extension of $`P + R` to $`H^s(M; E) \to H^q(M; F)` agrees with $`P + R` on
smooth sections, although $`P + R` need not have order {lean}`m` or {lean}`m'`. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_add_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P + R) s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q ((P + R) u) := by
  rw [sectionChartSobolevExtension_add_of_mem hP hR hψ hρψ hq hq',
    _root_.add_apply, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hP hψ hρψ hq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hR hψ hρψ hq',
    LinearMap.add_apply, map_add]

/-- *The extension of a difference agrees with it on smooth sections.* For classical
pseudodifferential operators $`P, R : \Gamma(E) \to \Gamma(F)` of orders {lean}`m` and {lean}`m'`,
with $`q \le s - m` and $`q \le s - m'`, the extension of $`P - R` to $`H^s(M; E) \to H^q(M; F)`
agrees with $`P - R` on smooth sections, although $`P - R` need not have order {lean}`m` or
{lean}`m'`. -/
theorem sectionChartSobolevExtension_toSectionChartSobolevSpace_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m')
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hq' : q ≤ s - m') (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (P - R) s q
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he' φ t' χ hχ b' q ((P - R) u) := by
  rw [sectionChartSobolevExtension_sub_of_mem hP hR hψ hρψ hq hq',
    _root_.sub_apply, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
      hP hψ hρψ hq, sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hR hψ hρψ hq',
    LinearMap.sub_apply, map_sub]

/-- *Extensions with the same principal part differ by a compact operator.* If classical
pseudodifferential operators $`P, R : \Gamma(E) \to \Gamma(F)` of order {lean}`m` differ by an
operator of order $`m' < m`, then their extensions $`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`,
differ by a compact operator: the difference is the extension of $`P - R`, which factors through the
compact inclusion $`H^{s - m'} \subseteq H^q`. -/
theorem isCompactOperator_sectionChartSobolevExtension_sub_of_mem
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hPR : P - R ∈ sectionClassicalPseudodifferentialOperators m') (hm : m' < m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    IsCompactOperator ⇑(sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q -
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' R s q) := by
  rw [← sectionChartSobolevExtension_sub_of_mem hP hR hψ hρψ hq hq]
  exact isCompactOperator_sectionChartSobolevExtension_of_mem hPR hψ hρψ (by linarith)

/-- *Extensions of scalar multiples.* The extension to $`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`,
of a complex multiple {lean}`a • P` of a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` is {lean}`a` times the extension of {lean}`P`. -/
theorem sectionChartSobolevExtension_smul_of_mem (a : ℂ)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (a • P) s q =
      a • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q :=
  LinearMap.rangeClosureExtension_smul a (exists_norm_sectionChartReading_apply_le hP hψ hρψ hq)

/-- *Extensions of finite sums.* The extension to $`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`, of a
finite sum of classical pseudodifferential operators $`\Gamma(E) \to \Gamma(F)` of order {lean}`m`
is the sum of their extensions. -/
theorem sectionChartSobolevExtension_sum_of_mem {α : Type*} (S : Finset α)
    {A : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k ∈ S, A k ∈ sectionClassicalPseudodifferentialOperators m)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k ∈ S, A k) s q =
      ∑ k ∈ S, sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A k) s q :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    rw [sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun k hk ↦
      sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem (hA k hk) hψ hρψ hq u

/-- *Extensions of continuous families.* For classical pseudodifferential operators
$`A_1, \ldots, A_N : \Gamma(E) \to \Gamma(F)` of order {lean}`m` and continuous complex functions
$`f_1, \ldots, f_N` on a topological space {lean}`Y`, the extension of $`\sum_k f_k(y) A_k` to
$`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`, depends continuously on $`y` in operator norm. -/
theorem continuous_sectionChartSobolevExtension_sum_smul {Y N : Type*} [TopologicalSpace Y]
    [Fintype N]
    {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) {f : N → Y → ℂ}
    (hf : ∀ k, Continuous (f k)) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m) :
    Continuous fun y ↦
      sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s q := by
  -- The extension of `∑ₖ fₖ(y) Aₖ` is `∑ₖ fₖ(y) • (extension of Aₖ)`.
  have hext (y : Y) : sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      (∑ k, f k y • A k) s q =
        ∑ k, f k y • sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (A k) s q := by
    rw [sectionChartSobolevExtension_sum_of_mem _
      (fun k _ ↦ Submodule.smul_mem _ _ (hA k)) hψ hρψ hq]
    exact Finset.sum_congr rfl fun k _ ↦ sectionChartSobolevExtension_smul_of_mem _ (hA k) hψ hρψ hq
  simp_rw [hext]
  fun_prop

/-- *Inverses along continuous families.* For classical pseudodifferential operators
$`A_1, \ldots, A_N : \Gamma(E) \to \Gamma(F)` of order {lean}`m` and continuous complex functions
$`f_1, \ldots, f_N` on a topological space {lean}`Y`, suppose that the extension of
$`\sum_k f_k(y) A_k` to $`H^s(M; E) \to H^q(M; F)`, $`q \le s - m`, is bijective for every $`y`.
Then its inverse $`H^q(M; F) \to H^s(M; E)` depends continuously on $`y` in operator norm. -/
theorem continuous_inverse_sectionChartSobolevExtension_sum_smul {Y N : Type*}
    [TopologicalSpace Y] [Fintype N]
    {A : N → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hA : ∀ k, A k ∈ sectionClassicalPseudodifferentialOperators m) {f : N → Y → ℂ}
    (hf : ∀ k, Continuous (f k)) (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hq : q ≤ s - m)
    (hbij : ∀ y, Function.Bijective
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s q)) :
    Continuous fun y ↦
      (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (∑ k, f k y • A k) s
        q).inverse :=
  (continuous_sectionChartSobolevExtension_sum_smul hA hf hψ hρψ hq).clm_inverse
    fun y ↦ ContinuousLinearMap.isInvertible_iff_bijective.2 (hbij y)

section FrameCoefficients

variable {α β : Type*} [Fintype α] [Fintype β]
  {c : α → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc : ∀ i, c i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₀ : ∀ i, 𝓓(⟨(c i).target, (c i).open_target⟩, ℝ)}
  {c' : β → OpenPartialHomeomorph M (CoordinateSpace n)}
  {hc' : ∀ j, c' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ j, 𝓓(⟨(c' j).target, (c' j).open_target⟩, ℝ)}

/-! ### Frame coefficients and frame sections on Sobolev spaces -/

/-- *Frame coefficients are bounded on Sobolev spaces.* With the Sobolev norms of chart and frame
data $`e_i`, $`\psi_i`, $`t_i`, $`\rho_i`, $`(b_k)` for {lean}`E` whose chart cutoffs add up to $`1`
and whose frame cutoffs equal $`1` over the chart cutoffs, a cut-off frame coefficient
$`u \mapsto \rho_0 \mathcal{l}(t_0 u)` of the sections of {lean}`E` is bounded from $`H^s(M; E)` to
the scalar $`H^s(M)` of any cutoffs $`\varphi_{0j}` in charts $`c_j`: there is a constant $`C` such
that every smooth section $`u` of {lean}`E` satisfies

$`\|(\varphi_{0j} \cdot (\rho_0 \ell(t_0(u)) \circ c_j^{-1}))_j\|_{\bigoplus H^s} \le C \|(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^s}`.
-/
theorem exists_norm_chartReading_cutoffFrameCoeff_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (t₀ : Trivialization V (π V E))
    [MemTrivializationAtlas t₀] (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ) (s : ℝ) :
    ∃ C, ∀ u, ‖chartReading hc φ₀ s (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨C, hC⟩ :=
    exists_sum_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
      id_mem_sectionClassicalPseudodifferentialOperators hc φ₀ (fun _ ↦ t₀) (fun _ ↦ ρ₀)
      (fun _ ↦ hρ₀) (fun _ : Unit ↦ ℓ) he ψ hψ t ρ hρ hρψ b ENNReal.one_lt_two
      ENNReal.ofNat_ne_top s
  refine PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun u ↦ chartReading hc φ₀ s (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)) (C := C) fun u ↦ ?_
  have h := hC u
  simp only [LinearMap.id_apply, Finset.univ_unique, Finset.sum_singleton] at h
  simp only [chartReading_apply, sectionChartReading_apply, Fintype.sum_prod_type]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans h
  rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (sub_zero s).ge]
  exact BesselPotentialSpace.norm_inclusion_apply_le _ _

/-- *A reading in one chart and one frame is bounded on Sobolev spaces.* With the Sobolev norms of
chart and frame data $`e_i`, $`\psi_i`, $`t_i`, $`\rho_i`, $`(b_k)` for {lean}`E` whose chart
cutoffs add up to $`1` and whose frame cutoffs equal $`1` over the chart cutoffs, the reading
$`\varphi \cdot t_0(u \circ e_0^{-1})` of the sections $`u` of {lean}`E` in a chart {lean}`e₀` and a
trivialization {lean}`t₀` is bounded from $`H^s(M; E)` to $`H^s`: there is a constant $`C` such that
every smooth section $`u` of {lean}`E` satisfies

$`\|\varphi \cdot t_0(u \circ e_0^{-1})\|_{H^s} \le C \|(\psi_i \cdot (\rho_i b_k^*(t_i(u)) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^s}`.
-/
theorem exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (φ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (hφ' : e₀.symm '' tsupport φ' ⊆ t₀.baseSet) (s : ℝ) :
    ∃ C, ∀ u, ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
        (e₀.sectionCutoffPushforwardSchwartz he₀ t₀ φ' hφ' u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖ := by
  obtain ⟨ρ', hρ', hρ'φ⟩ := e₀.exists_tsupport_subset_eq_one he₀ φ'
    (t₀.open_baseSet.mem_nhdsSet.2 hφ')
  set b₀ := Module.finBasis ℂ V
  choose C hC using fun j ↦ exists_norm_chartReading_cutoffFrameCoeff_le (t := t) (hρ := hρ)
    (b := b) (hc := fun _ : Unit ↦ he₀) (φ₀ := fun _ ↦ φ') hψ hρψ t₀ ρ' hρ'
    (b₀.coord j).toContinuousLinearMap s
  refine ⟨∑ j, ‖ContinuousLinearMap.toSpanSingleton ℂ (b₀ j)‖ * |C j|, fun u ↦
    (norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le_sum he₀ t₀ φ' hφ' hρ' hρ'φ
      s b₀ u).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h := (PiLp.norm_apply_le (chartReading (fun _ : Unit ↦ he₀) (fun _ ↦ φ') s
    (t₀.cutoffFrameCoeff ρ' hρ' (b₀.coord j).toContinuousLinearMap u)) ()).trans
      ((hC j u).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)))
  rwa [chartReading_apply] at h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- *A section read from one chart and one frame is bounded on Sobolev spaces.* With the Sobolev
norms of chart and frame data $`e_i`, $`\psi_i`, $`t_i`, $`\rho_i`, $`(b_k)` for {lean}`E`, let
{lean}`θ'` be a cutoff in a chart {lean}`e₀` whose source lies in the base set of a trivialization
{lean}`t₀`. There is a constant $`C` such that for every Schwartz function $`w`, the section
$`t_0^{-1} ((\theta' w) \circ e_0)` of {lean}`E`, extended by $`0`, satisfies

$`\|(\psi_i \cdot (\rho_i b_k^*(t_i(t_0^{-1}(\theta'(w) \circ e_0))) \circ e_i^{-1}))_{ik}\|_{\bigoplus H^s} \le C \|w\|_{H^s}`.
-/
theorem exists_norm_sectionChartReading_chartCutoffSection_le
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : Trivialization V (π V E)} [MemTrivializationAtlas t₀] (hE : e₀.source ⊆ t₀.baseSet)
    (θ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (s : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ w : 𝓢(CoordinateSpace n, V),
      ‖sectionChartReading he ψ t ρ hρ b s (t₀.chartCutoffSection he₀ hE θ' w)‖ ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 w‖ := by
  obtain ⟨ρ', hρ', hρ'θ⟩ := e₀.exists_tsupport_subset_eq_one he₀ θ'
    (t₀.open_baseSet.mem_nhdsSet.2 ((e₀.symm_image_tsupport_subset_source θ').trans hE))
  set b₀ := Module.finBasis ℂ V
  -- `t₀⁻¹ ((θ' w) ∘ e₀)` is the sum of the frame sections `ρ' t₀⁻¹ b₀ₗ` times `(θ' b₀ₗ*(w)) ∘ e₀`.
  choose C hC using fun l ↦ exists_norm_sectionChartReading_complexCutoffPullback_smul_le he ψ
    t ρ hρ b he₀ θ' (t₀.cutoffFrameSection ρ' hρ' (b₀ l)) s
  refine ⟨∑ l, |C l| * ‖(b₀.coord l).toContinuousLinearMap‖, by positivity, fun w ↦ ?_⟩
  rw [t₀.chartCutoffSection_eq_sum he₀ hE θ' w ρ' hρ' hρ'θ b₀, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ (hC l _).trans ?_)
  -- Each frame coefficient `b₀ₗ*(w)` is bounded by `‖b₀ₗ*‖ ‖w‖`.
  rw [SchwartzMap.toBesselPotentialSpaceCLM_postcompCLM, mul_assoc]
  exact mul_le_mul (le_abs_self _) ((BesselPotentialSpace.postcomp _ _ _ _).le_of_opNorm_le
    (BesselPotentialSpace.norm_postcomp_le _) _) (norm_nonneg _) (abs_nonneg _)

open _root_.MeasureTheory FourierTransform in
/-- *A chart estimate on the Fourier side gives the estimate on the manifold.* Let {lean}`e₀` be a
chart whose source lies in the base set of a trivialization {lean}`t₀'` of {lean}`F`, and {lean}`Ξ`,
{lean}`Ξ'` cutoffs in it, with $`e_0^{-1}(\operatorname{supp}(\Xi'))` in the base set of a
trivialization {lean}`t₀` of {lean}`E`. Read sections of {lean}`E` and of {lean}`F` with chart and
frame data $`e_i`, $`\psi_i`, $`t_i`, $`\rho_i`, $`(b_k)` and $`e'_j`, $`\varphi_j`, $`t'_j`,
$`\chi_j`, $`(b'_l)`, those of {lean}`E` with chart cutoffs adding up to $`1` and frame cutoffs
equal to $`1` over them. There is $`K \ge 0` such that, whenever a smooth section $`D` of {lean}`F`
vanishes wherever {lean}`Ξ`, read on {lean}`M`, is not $`1`, and its reading through {lean}`Ξ` is
bounded on the Fourier side by that of a smooth section $`\sigma` of {lean}`E` through {lean}`Ξ'`,

$`\|\langle\xi\rangle^q \mathcal{F} (\Xi \cdot t_0'(D \circ e_0^{-1}))\|_{L^2} \le A \|\langle\xi\rangle^r \mathcal{F} (\Xi' \cdot t_0(\sigma \circ e_0^{-1}))\|_{L^2}`,

then $`\|D\|_{H^q(M; F)} \le K A \|\sigma\|_{H^r(M; E)}`. -/
theorem exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    {e₀ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : Trivialization V (π V E)} [MemTrivializationAtlas t₀]
    {t₀' : Trivialization W (π W F)} [MemTrivializationAtlas t₀'] (hF : e₀.source ⊆ t₀'.baseSet)
    (Ξ Ξ' : 𝓓(⟨e₀.target, e₀.open_target⟩, ℝ)) (hΞ' : e₀.symm '' tsupport Ξ' ⊆ t₀.baseSet)
    (r q : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ (A : ℝ) (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯), 0 ≤ A →
      (∀ x, D x ≠ 0 → e₀.cutoffPullback he₀ Ξ 1 x = 1) →
      eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) •
          𝓕 (⇑(e₀.sectionCutoffPushforwardSchwartz he₀ t₀' Ξ
            ((e₀.symm_image_tsupport_subset_source Ξ).trans hF) D)) ξ) 2 volume ≤
        ENNReal.ofReal A * eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) •
          𝓕 (⇑(e₀.sectionCutoffPushforwardSchwartz he₀ t₀ Ξ' hΞ' σ)) ξ) 2 volume →
      ‖sectionChartReading he' φ t' χ hχ b' q D‖ ≤
        K * A * ‖sectionChartReading he ψ t ρ hρ b r σ‖ := by
  -- The section `D` is read back from the chart, the `H^s` norms are compared with their Fourier
  -- side, and the reading of `σ` in the chart is bounded by its norm on `M`.
  obtain ⟨C₁, hC₁, hout⟩ := exists_norm_sectionChartReading_chartCutoffSection_le
    (he := he') (ψ := φ) (t := t') (ρ := χ) (hρ := hχ) (b := b') he₀ hF Ξ q
  obtain ⟨C₂, hC₂, hB⟩ :=
    SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier
      (CoordinateSpace n) W q
  obtain ⟨C₄, hC₄, hFou⟩ :=
    SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM
      (CoordinateSpace n) V r
  obtain ⟨C₅, hin⟩ := exists_norm_toBesselPotentialSpaceCLM_sectionCutoffPushforwardSchwartz_le
    (t := t) (hρ := hρ) (b := b) hψ hρψ he₀ t₀ Ξ' hΞ' r
  refine ⟨C₁ * C₂ * C₄ * max C₅ 0, by positivity, fun A σ D hA hD hest ↦ ?_⟩
  let w := e₀.sectionCutoffPushforwardSchwartz he₀ t₀' Ξ
    ((e₀.symm_image_tsupport_subset_source Ξ).trans hF) D
  let w' := e₀.sectionCutoffPushforwardSchwartz he₀ t₀ Ξ' hΞ' σ
  have hW : (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (q / 2) : ℝ) : ℂ) • 𝓕 w ξ) 2 volume).toReal ≤
      A * (eLpNorm (fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (r / 2) : ℝ) : ℂ) • 𝓕 w' ξ) 2 volume).toReal := by
    simp only [SchwartzMap.fourier_coe] at hest ⊢
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) hest).trans_eq ?_
    · simpa only [SchwartzMap.fourier_coe] using
        (SchwartzMap.memLp_one_add_norm_sq_rpow_smul_fourier r w' 2 two_ne_zero).eLpNorm_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  have h₅ : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w'‖ ≤
      max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖ :=
    (hin σ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h₁ : ‖sectionChartReading he' φ t' χ hχ b' q D‖ ≤
      C₁ * ‖SchwartzMap.toBesselPotentialSpaceCLM q 2 w‖ := by
    rw [eq_chartCutoffSection_sectionCutoffPushforwardSchwartz he₀ t₀' hF Ξ D hD]
    exact hout w
  calc ‖sectionChartReading he' φ t' χ hχ b' q D‖
      ≤ C₁ * (C₂ * (A * (C₄ * (max C₅ 0 * ‖sectionChartReading he ψ t ρ hρ b r σ‖)))) :=
        h₁.trans (mul_le_mul_of_nonneg_left ((hB w).trans (mul_le_mul_of_nonneg_left
          (hW.trans (mul_le_mul_of_nonneg_left ((hFou w').trans
            (mul_le_mul_of_nonneg_left h₅ hC₄)) hA)) hC₂)) hC₁)
    _ = _ := by ring

/-- *Multiplying functions by a smooth section is bounded on Sobolev spaces.* With the scalar
Sobolev norms of cutoffs $`\varphi_{1j}` in charts $`c'_j` adding up to $`1`, multiplication
$`g \mapsto g \sigma` by a smooth section {lean}`σ` of {lean}`F` is bounded from $`H^q(M)` to the
$`H^q(M; F)` of any chart and frame data $`e'_i`, $`\varphi_i`, $`t'_i`, $`\chi_i`, $`(b'_l)` for
{lean}`F`: the readings $`\varphi_i \cdot (\chi_i {b'_l}^*(t'_i(g \sigma)) \circ {e'_i}^{-1})` are
those of $`g` multiplied by the smooth frame coefficients $`\chi_i(b'_l)\cdot(t'_i(\sigma))`, an
operator of order $`0`. -/
theorem exists_norm_sectionChartReading_smul_le
    (hφ₁ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ₁ j) 1 x = 1)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (q : ℝ) :
    ∃ C, ∀ g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯,
      ‖sectionChartReading he' φ t' χ hχ b' q (g • σ)‖ ≤ C * ‖chartReading hc' φ₁ q g‖ := by
  choose C hC using fun il : ν × μ ↦ exists_norm_chartReading_apply_le
    (mulLeft_comp_mem_classicalPseudodifferentialOperators
      id_mem_classicalPseudodifferentialOperators
      ((t' il.1).cutoffFrameCoeff (χ il.1) (hχ il.1) (b'.coord il.2).toContinuousLinearMap σ))
    (hc' := fun _ : Unit ↦ he' il.1) (φ := fun _ ↦ φ il.1) hφ₁ (sub_zero q).ge
  refine ⟨∑ il, C il, fun g ↦ (PiLp.norm_le_sum_norm _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun il _ ↦ le_trans (le_of_eq ?_) ((PiLp.norm_apply_le _ ()).trans
    (hC il g))
  simp [mul_comm]

/-- *Matrix entries inherit Sobolev estimates.* Let the chart and frame data
$`(e'_j, \varphi_j, t'_j, \chi_j, b')` defining the Sobolev norms of {lean}`F` form a partition: the
chart cutoffs $`\varphi_j` read on {lean}`M` add up to $`1`, and the frame cutoffs $`\chi_j` equal
$`1` over them. If an operator $`P : \Gamma(E) \to \Gamma(F)` satisfies
$`\|P(u)\|_{H^s(M; F)} \le C \|u\|_{H^r(M; E)}` in the chart readings for every smooth section $`u`,
where the Sobolev norms of {lean}`E` are those of any finite chart and frame data, then every matrix
entry $`A f = \chi_0 \ell(t'_0(P(f \psi_0 t_0^{-1}(v))))` ({name}`sectionEntry`) of {lean}`P` in
cut-off frames satisfies $`\|A f\|_{H^s(M)} \le C' \|f\|_{H^r(M)}` on the scalar Sobolev spaces of
the charts $`e'_j`. -/
theorem exists_norm_chartReading_sectionEntry_apply_le
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) {r s : ℝ}
    (hP : ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' s (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b r u‖)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ψ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hψ₀ : tsupport ψ₀ ⊆ t₀.baseSet) (v : V)
    (t'₀ : Trivialization W (π W F)) [MemTrivializationAtlas t'₀]
    (χ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ₀ : tsupport χ₀ ⊆ t'₀.baseSet)
    (ℓ : W →L[ℂ] ℂ) :
    ∃ C, ∀ f, ‖chartReading he' φ s (sectionEntry t₀ ψ₀ hψ₀ v t'₀ χ₀ hχ₀ ℓ P f)‖ ≤
      C * ‖chartReading he' φ r f‖ := by
  set σ := t₀.cutoffFrameSection ψ₀ hψ₀ v
  obtain ⟨C₁, hC₁⟩ :=
    exists_norm_chartReading_cutoffFrameCoeff_le (t := t') (b := b') (hc := he') (φ₀ := φ) hφ hχφ
      t'₀ χ₀ hχ₀ ℓ s
  obtain ⟨C₂, hC₂⟩ := hP
  obtain ⟨C₃, hC₃⟩ : ∃ C, ∀ g, ‖sectionChartReading he ψ t ρ hρ b r (g • σ)‖ ≤
      C * ‖chartReading he' φ r g‖ :=
    exists_norm_sectionChartReading_smul_le hφ σ r
  refine ⟨|C₁| * |C₂| * |C₃|, fun f ↦ ?_⟩
  rw [sectionEntry_apply_eq_cutoffFrameCoeff]
  calc ‖chartReading he' φ s (t'₀.cutoffFrameCoeff χ₀ hχ₀ ℓ (P (f • σ)))‖
      ≤ |C₁| * ‖sectionChartReading he' φ t' χ hχ b' s (P (f • σ))‖ :=
        (hC₁ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * ‖sectionChartReading he ψ t ρ hρ b r (f • σ)‖) := by
        gcongr
        exact (hC₂ _).trans (by gcongr; exact le_abs_self _)
    _ ≤ |C₁| * (|C₂| * (|C₃| * ‖chartReading he' φ r f‖)) := by
        gcongr
        exact (hC₃ f).trans (by gcongr; exact le_abs_self _)
    _ = |C₁| * |C₂| * |C₃| * ‖chartReading he' φ r f‖ := by ring

variable (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hφ₀ : ∀ x, ∑ i, (c i).cutoffPullback (hc i) (φ₀ i) 1 x = 1)
  (hφ₁ : ∀ x, ∑ j, (c' j).cutoffPullback (hc' j) (φ₁ j) 1 x = 1)

include hψ hρψ hφ₀ hφ₁ in
/-- *Extensions of scalar operators tensored with cut-off frames.* Let {lean}`A` be a classical
pseudodifferential operator of order {lean}`m` on the complex-valued smooth functions on {lean}`M`,
let $`\rho_0 \mathcal{l}(t_0 u)` be a cut-off frame coefficient of the sections $`u` of {lean}`E`
and {lean}`σ` a smooth section of {lean}`F`. For $`q \le s - m`, the extension
$`H^s(M; E) \to H^q(M; F)` of $`u \mapsto A (\rho_0 \mathcal{l}(t_0 u)) \sigma` is the extension of
the frame coefficient to $`H^s(M; E) \to H^s(M)`, followed by the extension of {lean}`A` to
$`H^s(M) \to H^q(M)` and the extension of $`g \mapsto g \sigma` to $`H^q(M) \to H^q(M; F)`, for the
scalar Sobolev spaces of any chart partitions. -/
theorem sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {A : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : A ∈ classicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
        ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A ∘ₗ
          t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) s q =
      (chartReading hc' φ₁ q).rangeClosureExtension (sectionChartReading he' φ t' χ hχ b' q)
          ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ) ∘L
        chartSobolevExtension hc φ₀ hc' φ₁ A s q ∘L
          (sectionChartReading he ψ t ρ hρ b s).rangeClosureExtension (chartReading hc φ₀ s)
            (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) := by
  refine LinearMap.rangeClosureExtension_eq (R := sectionChartReading he ψ t ρ hρ b s)
    (R' := sectionChartReading he' φ t' χ hχ b' q) _ fun u ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.rangeClosureExtension_toRangeClosure
      (exists_norm_chartReading_cutoffFrameCoeff_le hψ hρψ t₀ ρ₀ hρ₀ ℓ s),
    chartSobolevExtension_toChartSobolevSpace_of_mem hA hφ₀ hq,
    LinearMap.rangeClosureExtension_toRangeClosure
      (exists_norm_sectionChartReading_smul_le hφ₁ σ q)]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.toSpanSingleton_apply]

include hψ hρψ hφ₀ hφ₁ in
/-- *Continuity of scalar operators tensored with cut-off frames.* If $`y \mapsto A y` is a family
of classical pseudodifferential operators of order {lean}`m` on the complex-valued smooth functions
whose extensions $`H^s(M) \to H^q(M)`, $`q \le s - m`, for some chart partitions depend continuously
on $`y` in the operator norm, then so do the extensions $`H^s(M; E) \to H^q(M; F)` of the operators
$`u \mapsto A y (\rho_0 \mathcal{l}(t_0 u)) \sigma` between the sections of {lean}`E` and {lean}`F`.
-/
theorem continuous_sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff
    {X : Type*} [TopologicalSpace X]
    {A : X → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hA : ∀ y, A y ∈ classicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (hcont : Continuous fun y ↦ chartSobolevExtension hc φ₀ hc' φ₁ (A y) s q)
    (t₀ : Trivialization V (π V E)) [MemTrivializationAtlas t₀]
    (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)
    (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
    Continuous fun y ↦ sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b'
      ((LinearMap.toSpanSingleton _ _ σ).restrictScalars ℂ ∘ₗ A y ∘ₗ
        t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ) s q :=
  ((continuous_const.clm_comp hcont).clm_comp continuous_const).congr fun y ↦
    (sectionChartSobolevExtension_toSpanSingleton_comp_comp_cutoffFrameCoeff hψ hρψ hφ₀ hφ₁
      (hA y) hq t₀ ρ₀ hρ₀ ℓ σ).symm

end FrameCoefficients

variable (he ψ t ρ hρ b)

/-- *Independence of the charts, frames and cutoffs.* The Sobolev spaces $`H^s(M; E)` of two
families of chart and frame data for {lean}`E`, whose chart cutoffs add up to $`1` and whose frame
cutoffs equal $`1` over the chart cutoffs, are isomorphic Banach spaces, through the isomorphism
that is the identity on smooth sections ({name}`LinearMap.rangeClosureCongr_toRangeClosure`). The
estimates both ways are the Sobolev estimate for the identity, a pseudodifferential operator of
order $`0`. -/
abbrev sectionChartSobolevSpaceCongr {ν' μ' : Type*} [Fintype ν'] [Fintype μ']
    {e' : ν' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ν' → Trivialization V (π V E))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ν' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis μ' ℂ V)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' s :=
  (sectionChartReading he ψ t ρ hρ b s).rangeClosureCongr (sectionChartReading he' φ t' χ hχ b' s)
    (by
      simpa using exists_norm_sectionChartReading_apply_le (he' := he') (φ := φ) (b' := b')
        id_mem_sectionClassicalPseudodifferentialOperators hψ hρψ (sub_zero s).ge)
    (by
      simpa using exists_norm_sectionChartReading_apply_le (he' := he) (φ := ψ) (b' := b)
        id_mem_sectionClassicalPseudodifferentialOperators hφ hχφ (sub_zero s).ge)

variable {he ψ t ρ hρ b} in
/-- *The extension of an operator does not depend on the chart and frame data.* Let
$`P : \Gamma(E) \to \Gamma(F)` satisfy an a priori estimate $`\|P u\|_{H^q} \le C \|u\|_{H^s}` in
the chart readings of the data $`(e_i, \psi_i, t_i, \rho_i, b)` for {lean}`E` and
$`(e'_j, \varphi_j, t'_j, \chi_j, b')` for {lean}`F`. Its extension between the Sobolev spaces of
two other such data is its extension between those of the first ones, transported along the
isomorphisms {name}`TauCeti.sectionChartSobolevSpaceCongr`. -/
theorem sectionChartSobolevExtension_eq_sectionChartSobolevSpaceCongr_comp
    {κ₂ ι₂ ν₂ μ₂ : Type*} [Fintype κ₂] [Fintype ι₂] [Fintype ν₂] [Fintype μ₂]
    {e₂ : κ₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)} {t₂ : κ₂ → Trivialization V (π V E)}
    [∀ i, MemTrivializationAtlas (t₂ i)] {ρ₂ : κ₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet} {b₂ : Module.Basis ι₂ ℂ V}
    {e₂' : ν₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
    {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
    {t₂' : ν₂ → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t₂' j)]
    {χ₂ : ν₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
    {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet} {b₂' : Module.Basis μ₂ ℂ W}
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
    (hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1)
    (hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1)
    (hP : ∃ C, ∀ u, ‖sectionChartReading he' φ t' χ hχ b' q (P u)‖ ≤
      C * ‖sectionChartReading he ψ t ρ hρ b s u‖) :
    sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' P s q =
      (sectionChartSobolevSpaceCongr he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ hχφ hφ₂ hχφ₂ q :
          _ →L[ℂ] _) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q ∘L
          ((sectionChartSobolevSpaceCongr he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₂ hρψ₂
            s).symm : _ →L[ℂ] _) :=
  LinearMap.rangeClosureExtension_eq _ fun u ↦ by
    simp [LinearMap.rangeClosureExtension_toRangeClosure hP]

/-! ### Reading in a chart and a frame -/

section ChartReading

variable {c : OpenPartialHomeomorph M (CoordinateSpace n)}
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (θ : 𝓓(⟨c.target, c.open_target⟩, ℝ)) (t₀ : Trivialization V (π V E))
  [MemTrivializationAtlas t₀] (ρ₀ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₀ : tsupport ρ₀ ⊆ t₀.baseSet) (ℓ : V →L[ℂ] ℂ)

/-- *Reading an element of $`H^s(M; E)` in a chart and a frame.* The continuous linear map
$`H^s(M; E) \to H^s(\mathbb{R}^n)` extending the reading
$`u \mapsto \theta \cdot (\rho_0 \mathcal{l}(t_0 u) \circ c^{-1})` of smooth sections, the cut-off
frame coefficient $`\rho_0 \mathcal{l}(t_0 u)` ({name}`Bundle.Trivialization.cutoffFrameCoeff`) read
in a chart {lean}`c` through a cutoff {lean}`θ`. It extends the reading when the data defining
$`H^s(M; E)` form a chart partition
({forward}`TauCeti.sectionChartSobolevReading_toSectionChartSobolevSpace`). -/
def sectionChartSobolevReading (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] H^{s}(CoordinateSpace n) :=
  ((SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap ∘ₗ c.cutoffPushforwardSchwartz hc θ ∘ₗ
    t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ).extendOfNorm (toSectionChartSobolevSpace he ψ t ρ hρ b s)

/-- When the cutoffs $`\psi_i` read on {lean}`M` add up to $`1` and each $`\rho_i` equals $`1` on
$`e_i^{-1}(\operatorname{supp}(\psi_i))`, the reading of $`H^s(M; E)` in the chart {lean}`c` and the
frame {lean}`t₀` sends a smooth section {lean}`u` to its reading
$`\theta \cdot (\rho_0 \mathcal{l}(t_0 u) \circ c^{-1})`. -/
@[simp]
theorem sectionChartSobolevReading_toSectionChartSobolevSpace
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
    sectionChartSobolevReading he ψ t ρ hρ b hc θ t₀ ρ₀ hρ₀ ℓ s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2
        (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ u)) := by
  -- The Sobolev estimate for the identity, an operator of order `0`, bounds the reading.
  obtain ⟨C, hC⟩ :=
    exists_norm_toBesselPotentialSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
      id_mem_sectionClassicalPseudodifferentialOperators hc θ t₀ ρ₀ hρ₀ ℓ he ψ hψ t ρ hρ hρψ b s
  -- `H^{s - 0}` is `H^s` up to the inclusion, which does not increase norms.
  obtain ⟨C', hC'⟩ := PiLp.exists_norm_le_mul_norm_of_sum_norm_le
    (f := fun v ↦ WithLp.toLp 2 fun _ : Unit ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2
      (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ v)))
    (g := sectionChartReading he ψ t ρ hρ b s) fun v ↦ by
      rw [← BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM (sub_zero s).ge]
      simpa [sectionChartReading_apply, Fintype.sum_prod_type] using
        (BesselPotentialSpace.norm_inclusion_apply_le (sub_zero s).ge _).trans (hC v)
  have hle (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2
          (c.cutoffPushforwardSchwartz hc θ (t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ v))‖ ≤
        C' * ‖toSectionChartSobolevSpace he ψ t ρ hρ b s v‖ := by
    rw [LinearMap.norm_toRangeClosure]
    exact (PiLp.norm_apply_le _ ()).trans (hC' v)
  exact LinearMap.extendOfNorm_eq (e := toSectionChartSobolevSpace he ψ t ρ hρ b s)
    (f := (SchwartzMap.toBesselPotentialSpaceCLM s 2).toLinearMap ∘ₗ
      c.cutoffPushforwardSchwartz hc θ ∘ₗ t₀.cutoffFrameCoeff ρ₀ hρ₀ ℓ)
    (LinearMap.denseRange_toRangeClosure _) ⟨_, hle⟩ u

end ChartReading

end Extension

end TauCeti
