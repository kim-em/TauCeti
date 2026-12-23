/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Besov
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Microlocality
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.LocalizedChangeOfVariables
import scripts.DocRoles

set_option doc.verso true

/-!
# Hölder–Zygmund and Besov estimates for pseudodifferential operators between vector bundles

Let $`M` be a manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector bundles
over $`M` with model fibres $`V` (finite-dimensional) and $`W`, and let
$`P : \Gamma(E) \to \Gamma(F)` be a classical pseudodifferential operator of order $`m`
({name}`TauCeti.sectionClassicalPseudodifferentialOperators`). A smooth section $`u` of $`E` is read
in a chart $`e'` of the maximal atlas, a trivialization $`t` of $`E` and a cutoff $`\psi` in the
chart target through its frame coefficients $`\psi \cdot (\rho(b_k)\cdot(t(u)) \circ e'^{-1})`, for
a basis $`(b_k)` of $`V` ({name}`Bundle.Trivialization.cutoffFrameCoeff`), as for the Sobolev
estimates of {module}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev`. Following
Triebel, a Besov norm of $`u` on a compact manifold is
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i\, b_k^*(t_i(u)) \circ e_i'^{-1})\|_{B^s_{p,q}}` for finitely
many charts $`e'_i`, trivializations $`t_i` and cutoffs $`\psi_i` whose readings
$`\psi_i \circ e'_i` on $`M` add up to $`1`, the Euclidean norms being those of the Littlewood–Paley
partition of a fixed bump function $`\beta` ({name}`TauCeti.BesovSpace`). For $`p = q = \infty`
these are the Hölder–Zygmund norms $`\mathcal{C}^s = B^s_{\infty,\infty}`.

This file proves that $`P` loses $`m` orders on the scale $`B^s_{p,\infty}`: for every real $`s` and
$`1 \le p \le \infty` there is a constant $`C` such that

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j\, \ell_l(t'_j(P(u))) \circ e_j^{-1})\|_{B^{s - m}_{p,\infty}}`
$`\le C \sum_i \sum_k \|\psi_i \cdot (\rho_i\, b_k^*(t_i(u)) \circ e_i'^{-1})\|_{B^s_{p,\infty}}`

for every smooth section $`u` of $`E`, where $`(e_j, t'_j, \chi_j, \varphi_j)` is any finite family
of charts, trivializations of $`F`, smooth functions $`\chi_j` supported in their base sets and
cutoffs, and $`\mathcal{l}_l` any finite family of functionals on $`W`
({forward}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`).
Its left side is a Besov norm of $`P(u)` when the $`\varphi_j \circ e_j` add up to $`1`, each
$`\chi_j` equals $`1` on $`e_j^{-1}(\operatorname{supp}(\varphi_j))` and the $`\mathcal{l}_l` are
the coordinate functionals of a basis of $`W` (so $`W` is finite-dimensional). For such data and
$`p = \infty` this is the Zygmund estimate
$`\|P(u)\|_{\mathcal{C}^{s - m}(F)} \le C \|u\|_{\mathcal{C}^s(E)}` on a compact manifold, for every
real $`s` and $`m`; operators of order $`0` need not be bounded on $`L^{\infty}`. For other data it
bounds the readings $`\varphi_j \cdot (\chi_j\, \ell_l(t'_j(P(u))) \circ e_j^{-1})` of $`P(u)`,
without being a norm of $`P(u)` (for an empty family of $`\mathcal{l}_l` it is $`0`). It is the
bundle form of the scalar estimate
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.Besov")}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_apply_le_sum`.

The estimates are instances of the patching theorems of
{module}`TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartPatching` for the source
norm $`B^s_{p,\infty}` and the target norm $`B^{s - m}_{p,\infty}`. Their hypotheses hold because
the inclusion of Schwartz functions in $`B^s_{p,\infty}` is injective
({name}`SchwartzMap.toBesovSpaceCLM_injective`), localized changes of variables are bounded on
$`B^s_{p,\infty}` ({name}`TauCeti.BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp`), and
$`\operatorname{Op}(a)` is bounded $`B^s_{p,\infty} \to B^{s - m}_{p,\infty}` for every symbol $`a`
of order $`m` with compact spatial support
({name}`TauCeti.Symbol.HasCompactSpatialSupport.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le`).

*Distributional sections.* On distributions the order shift holds on the whole Besov scale
$`B^s_{p,q}`, $`1 \le p, q \le \infty`, through the transpose $`T \mapsto T \circ P`
({name}`TauCeti.BundleTest.sectionPseudodifferentialDualCLM`), which acts on the real functionals
$`T` on the bundle tests of $`F`, for instance on distributional sections of a bundle. The Besov
spaces of such functionals are those of square chart partitions
({name}`TauCeti.SquareChartPartition.besovSpace`), which only exist on compact manifolds and do not
depend on the partition. If $`T` is $`B^s_{p,q}` with respect to a square chart partition $`A` of
$`F`, then $`T \circ P` is $`B^{s - m}_{p,q}` with respect to any square chart partition $`B` of
$`E` ({forward}`TauCeti.SquareChartPartition.MemBesov.sectionPseudodifferentialDualCLM`), since both
are local Besov regularity at every point and the transpose shifts it point by point
({name}`TauCeti.BundleTest.IsLocallyMemBesovAt.sectionPseudodifferentialDualCLM`). The transpose is
then a bounded operator $`B^s_{p,q}(A) \to B^{s - m}_{p,q}(B)`
({forward}`TauCeti.SquareChartPartition.besovSectionPseudodifferentialDualCLM`) by the closed graph
theorem, since the represented functional, tested on each bundle test, depends continuously on an
element of either Besov space. For $`p = q = \infty` this is the bounded operator
$`\mathcal{C}^s \to \mathcal{C}^{s - m}` between the Hölder–Zygmund spaces of distributional
sections, for every real $`s` and $`m`.

*Little Besov spaces.* The transpose also preserves the little Besov spaces $`b^s_{p,\infty}`, the
closures of the Schwartz functions in $`B^s_{p,\infty}`, read on the localizations of a square chart
partition ({name}`TauCeti.SquareChartPartition.littleBesovSpace`). If $`T` is $`b^s_{p,\infty}` with
respect to $`A`, then $`T \circ P` is $`b^{s - m}_{p,\infty}` with respect to $`B`
({forward}`TauCeti.SquareChartPartition.MemLittleBesov.sectionPseudodifferentialDualCLM`), again
point by point
({name}`TauCeti.BundleTest.IsLocallyMemLittleBesovAt.sectionPseudodifferentialDualCLM`). So the
bounded transpose $`B^s_{p,\infty}(A) \to B^{s - m}_{p,\infty}(B)` restricts to a bounded operator
between the closed subspaces $`b^s_{p,\infty}(A) \to b^{s - m}_{p,\infty}(B)`
({forward}`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialDualCLM`). For
$`p = \infty` this is the bounded operator $`c^s \to c^{s - m}` between the little Hölder–Zygmund
spaces of distributional sections.

## Main results

* {forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le`:
  the estimate between two charts.
* {forward}`TauCeti.exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`:
  one frame coefficient of $`P(u)`, read in one chart, is bounded in $`B^{s - m}_{p,\infty}` by the
  $`B^s_{p,\infty}` norm of $`u` for a partition.
* {forward}`TauCeti.exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum`:
  the Besov estimate $`\|P(u)\|_{B^{s - m}_{p,\infty}} \le C \|u\|_{B^s_{p,\infty}}` in these norms,
  in particular the Hölder–Zygmund estimate for $`p = \infty`. Its left side is such a Besov norm of
  $`P(u)` when the $`\varphi_j \circ e_j` add up to $`1`, each $`\chi_j` equals $`1` on
  $`e_j^{-1}(\operatorname{supp}(\varphi_j))` and the $`\mathcal{l}_l` are the coordinate
  functionals of a basis of $`W`. For other data it bounds the readings
  $`\varphi_j \cdot (\chi_j\, \ell_l(t'_j(P(u))) \circ e_j^{-1})` of $`P(u)`, without being a norm
  of $`P(u)`.
* {forward}`TauCeti.SquareChartPartition.MemBesov.sectionPseudodifferentialDualCLM`: the transpose
  maps the functionals that are $`B^s_{p,q}` with respect to one square chart partition to
  functionals that are $`B^{s - m}_{p,q}` with respect to another.
* {forward}`TauCeti.SquareChartPartition.besovSectionPseudodifferentialDualCLM`: the transpose as a
  bounded operator between the Besov spaces of two square chart partitions.
* {forward}`TauCeti.SquareChartPartition.MemLittleBesov.sectionPseudodifferentialDualCLM`: the
  transpose maps the functionals that are $`b^s_{p,\infty}` with respect to one square chart
  partition to functionals that are $`b^{s - m}_{p,\infty}` with respect to another.
* {forward}`TauCeti.SquareChartPartition.littleBesovSectionPseudodifferentialDualCLM`: the transpose
  as a bounded operator between the little Besov spaces of two square chart partitions.

## References

* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I,
  (3.32)–(3.34) (pseudodifferential operators on the Zygmund spaces) and §8.
* H. Triebel, _Theory of Function Spaces II_, Birkhäuser, 1992, §7.2 (Besov spaces on manifolds,
  defined through charts and a partition of unity).
* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985,
  §18.1 (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap ENNReal CompactConvergenceCLM

namespace TauCeti

open OpenPartialHomeomorph

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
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

/-- *The Besov estimate between two charts for operators between bundles.* Let {lean}`P` be a
classical pseudodifferential operator of order {lean}`m` between bundles, {lean}`φ` a cutoff in a
chart {lean}`e`, {lean}`t'` a trivialization of {lean}`F` with a cutoff {lean}`χ` and {lean}`ℓ` a
functional on {lean}`W`, and {lean}`ψ` a cutoff in a chart {lean}`e'`, with $`\Psi` the smooth
function $`\psi \circ e'` on {lean}`M`, extended by $`0`. Let {lean}`t` be a trivialization of
{lean}`E`, {lean}`ρ` a smooth function supported in its base set and equal to $`1` on
$`e'^{-1}(\operatorname{supp}(\psi))`, and $`(b_k)` a basis of {lean}`V`. For every real {lean}`s`
and $`1 \le p \le \infty` there is a constant $`C` such that for every smooth section $`u` of
{lean}`E`,

$`\|\varphi \cdot (\chi\, \ell(t'(P(\Psi(u)))) \circ e^{-1})\|_{B^{s - m}_{p,\infty}} \le C \sum_k \|\psi \cdot (\rho\, b_k^*(t(u)) \circ e'^{-1})\|_{B^s_{p,\infty}}`.
-/
theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {e e' : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (φ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (t' : Trivialization W (π W F))
    [MemTrivializationAtlas t'] (χ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hχ : tsupport χ ⊆ t'.baseSet) (ℓ : W →L[ℂ] ℂ) (ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : tsupport ρ ⊆ t.baseSet)
    (hρψ : ∀ y ∈ tsupport ψ, ρ (e'.symm y) = 1) (b : Module.Basis ι ℂ V)
    (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ β (s - m) p ∞ (e.cutoffPushforwardSchwartz he φ
          (t'.cutoffFrameCoeff χ hχ ℓ (P (ContMDiffMap.ofReal (e'.cutoffPullback he' ψ 1) • u))))‖ ≤
        C * ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞ (e'.cutoffPushforwardSchwartz he' ψ
          (t.cutoffFrameCoeff ρ hρ (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_smul_le hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le β s).imp
      fun _ hA w ↦ hA.2 w)
    he he' φ t' χ hχ ℓ ψ t ρ hρ hρψ b

/-- *The Besov estimate in one chart for operators between bundles.* Let {lean}`P` be a classical
pseudodifferential operator of order {lean}`m` between bundles, and let $`\psi_i` be finitely many
cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on {lean}`M`, extended by
$`0`, add up to $`1`, with trivializations $`t_i` of {lean}`E` and smooth functions $`\rho_i`
supported in their base sets and equal to $`1` on $`e_i'^{-1}(\operatorname{supp}(\psi_i))`. Let
$`(b_k)` be a basis of {lean}`V`. For a cutoff {lean}`φ` in a chart {lean}`e`, a trivialization
{lean}`t'` of {lean}`F` with a cutoff {lean}`χ`, a functional {lean}`ℓ` on {lean}`W`, every real
{lean}`s` and $`1 \le p \le \infty`, there is a constant $`C` such that every smooth section $`u` of
{lean}`E` satisfies

$`\|\varphi \cdot (\chi\, \ell(t'(P(u))) \circ e^{-1})\|_{B^{s - m}_{p,\infty}}`
$`\le C \sum_i \sum_k \|\psi_i \cdot (\rho_i\, b_k^*(t_i(u)) \circ e_i'^{-1})\|_{B^s_{p,\infty}}`.
-/
theorem exists_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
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
    (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ‖SchwartzMap.toBesovSpaceCLM ℂ β (s - m) p ∞
          (e.cutoffPushforwardSchwartz he φ (t'.cutoffFrameCoeff χ hχ ℓ (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le β s).imp
      fun _ hA w ↦ hA.2 w)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-- *Besov and Hölder–Zygmund estimates for classical pseudodifferential operators between bundles.*
Let {lean}`P` be a classical pseudodifferential operator of order {lean}`m` between bundles, and let
$`\psi_i` be finitely many cutoffs in charts $`e'_i` whose readings $`\Psi_i = \psi_i \circ e'_i` on
{lean}`M`, extended by $`0`, add up to $`1`, which forces {lean}`M` to be compact, with
trivializations $`t_i` of {lean}`E` and smooth functions $`\rho_i` supported in their base sets and
equal to $`1` on $`e_i'^{-1}(\operatorname{supp}(\psi_i))`. Let $`(b_k)` be a basis of {lean}`V`. In
the norm
$`\sum_i \sum_k \|\psi_i \cdot (\rho_i\, b_k^*(t_i(u)) \circ e_i'^{-1})\|_{B^s_{p,\infty}}`,
{lean}`P` loses {lean}`m` orders: for finitely many cutoffs $`\varphi_j` in charts $`e_j`,
trivializations $`t'_j` of {lean}`F` with cutoffs $`\chi_j`, finitely many functionals
$`\mathcal{l}_l` on {lean}`W`, every real {lean}`s` and $`1 \le p \le \infty`, there is a constant
$`C` such that every smooth section $`u` of {lean}`E` satisfies

$`\sum_j \sum_l \|\varphi_j \cdot (\chi_j\, \ell_l(t'_j(P(u))) \circ e_j^{-1})\|_{B^{s - m}_{p,\infty}}`
$`\le C \sum_i \sum_k \|\psi_i \cdot (\rho_i\, b_k^*(t_i(u)) \circ e_i'^{-1})\|_{B^s_{p,\infty}}`.

For $`p = \infty` the right side is the Hölder–Zygmund norm $`\mathcal{C}^s = B^s_{\infty,\infty}`
of $`u`. The left side is the $`B^{s - m}_{p,\infty}` norm of $`P(u)` (the $`\mathcal{C}^{s - m}`
norm for $`p = \infty`) when the $`\varphi_j \circ e_j` add up to $`1`, each $`\chi_j` equals $`1`
on $`e_j^{-1}(\operatorname{supp}(\varphi_j))` and the $`\mathcal{l}_l` are the coordinate
functionals of a basis of {lean}`W`; for other data it only bounds these readings of $`P(u)`. -/
theorem exists_sum_norm_toBesovSpaceCLM_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum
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
    (β : ContDiffBump (0 : CoordinateSpace n)) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ C, ∀ u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯,
      ∑ j, ∑ l, ‖SchwartzMap.toBesovSpaceCLM ℂ β (s - m) p ∞
          ((e j).cutoffPushforwardSchwartz (he j) (φ j)
            ((t' j).cutoffFrameCoeff (χ j) (hχ j) (ℓ l) (P u)))‖ ≤
        C * ∑ i, ∑ k, ‖SchwartzMap.toBesovSpaceCLM ℂ β s p ∞
          ((e' i).cutoffPushforwardSchwartz (he' i) (ψ i)
            ((t i).cutoffFrameCoeff (ρ i) (hρ i) (b.coord k).toContinuousLinearMap u))‖ :=
  exists_sum_norm_cutoffPushforwardSchwartz_cutoffFrameCoeff_le_sum hP
    (SchwartzMap.toBesovSpaceCLM_injective ℂ β s p ∞)
    (fun hκ hκ' _ hθ hθc hθs ↦
      BesovSpace.exists_norm_toBesovSpaceCLM_le_of_eq_smul_comp hκ hκ' hθ hθc hθs β s p ∞)
    _ (fun _ ha ↦ (ha.exists_norm_toBesovSpaceCLM_quantizeUniformCLM_le β s).imp
      fun _ hA w ↦ hA.2 w)
    he φ t' χ hχ ℓ he' ψ hψ t ρ hρ hρψ b

/-! ### The transpose on the Besov spaces of distributional sections -/

section BesovSpace

variable [∀ x, IsScalarTower ℝ ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [FiniteDimensional ℂ W]
  [SigmaCompactSpace M] {κ : Type*} [Fintype κ]
  (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  (φ : ContDiffBump (0 : CoordinateSpace n)) {s : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- *Besov mapping of pseudodifferential operators between bundles.* Let {lean}`A` and {lean}`B` be
square chart partitions of {lean}`F` and {lean}`E`, which exist on every compact manifold. If a
functional {lean}`T` on the bundle tests of {lean}`F` is $`B^s_{p,q}` with respect to {lean}`A`,
then its transpose $`T \circ P` by a classical pseudodifferential operator
$`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m` is $`B^{s - m}_{p,q}` with respect to {lean}`B`,
for all $`1 \le p, q \le \infty`. For $`p = q = \infty` this is the order shift
$`\mathcal{C}^s \to \mathcal{C}^{s - m}` on the Hölder–Zygmund spaces. -/
theorem SquareChartPartition.MemBesov.sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} (hT : A.MemBesov φ s p q T) :
    B.MemBesov φ (s - m) p q (BundleTest.sectionPseudodifferentialDualCLM P hP T) :=
  (B.memBesov_iff_forall_isLocallyMemBesovAt φ).2 fun x ↦
    ((A.memBesov_iff_forall_isLocallyMemBesovAt φ).1 hT x).sectionPseudodifferentialDualCLM hP

variable (s p q)

/-- The transpose by {lean}`P` of an element of the Besov space $`B^s_{p,q}` of {lean}`A`, as an
element of the Besov space $`B^{s - m}_{p,q}` of {lean}`B`, as a linear map. -/
private def besovSectionPseudodifferentialDualLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.besovSpace φ s p q →ₗ[ℝ] B.besovSpace φ (s - m) p q :=
  (B.besovSpaceEquiv φ (s - m) p q).symm.toLinearMap ∘ₗ LinearMap.codRestrict _
    ((BundleTest.sectionPseudodifferentialDualCLM P hP).toLinearMap ∘ₗ
      A.besovToDistribution φ s p q) fun u ↦ (B.mem_memBesovSubmodule φ (s - m) p q).2
    ((A.memBesov_besovToDistribution φ u).sectionPseudodifferentialDualCLM A B φ hP)

private theorem besovToDistribution_besovSectionPseudodifferentialDualLinearMap
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ (s - m) p q
        (besovSectionPseudodifferentialDualLinearMap A B φ s p q hP u) =
      BundleTest.sectionPseudodifferentialDualCLM P hP (A.besovToDistribution φ s p q u) := by
  simp [besovSectionPseudodifferentialDualLinearMap]

/-- *The transpose of a pseudodifferential operator between Besov spaces of distributional
sections.* For square chart partitions {lean}`A` of {lean}`F` and {lean}`B` of {lean}`E` and a
classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, the
transpose $`T \mapsto T \circ P` is a bounded operator from the Besov space $`B^s_{p,q}` of
{lean}`A` to the Besov space $`B^{s - m}_{p,q}` of {lean}`B`, for every real {lean}`s` and
$`1 \le p, q \le \infty`
({forward}`TauCeti.SquareChartPartition.besovToDistribution_besovSectionPseudodifferentialDualCLM`).
For $`p = q = \infty` this is the bounded operator $`\mathcal{C}^s \to \mathcal{C}^{s - m}` between
the Hölder–Zygmund spaces of distributional sections. -/
def SquareChartPartition.besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.besovSpace φ s p q →L[ℝ] B.besovSpace φ (s - m) p q :=
  -- The represented functional, tested on each bundle test, depends continuously on an element of
  -- either Besov space, so the graph is closed.
  ⟨besovSectionPseudodifferentialDualLinearMap A B φ s p q hP,
    (besovSectionPseudodifferentialDualLinearMap A B φ s p q hP).continuous_of_injective_comp_eq
      (continuous_pi fun Φ ↦ A.continuous_besovToDistribution_apply φ s p q
        (BundleTest.sectionPseudodifferentialCLM P hP Φ))
      (continuous_pi (B.continuous_besovToDistribution_apply φ (s - m) p q))
      (DFunLike.coe_injective.comp (B.besovToDistribution_injective φ)) fun u ↦ by
        ext Φ
        simp [besovToDistribution_besovSectionPseudodifferentialDualLinearMap]⟩

variable {s p q}

/-- The element of $`B^{s - m}_{p,q}` of {lean}`B` obtained from {lean}`u` represents the transpose
by {lean}`P` of the functional represented by {lean}`u`. -/
@[simp]
theorem SquareChartPartition.besovToDistribution_besovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ (s - m) p q (A.besovSectionPseudodifferentialDualCLM B φ s p q hP u) =
      BundleTest.sectionPseudodifferentialDualCLM P hP (A.besovToDistribution φ s p q u) :=
  besovToDistribution_besovSectionPseudodifferentialDualLinearMap A B φ s p q hP u

/-- The transpose sends the tuple of localizations of {lean}`T` with respect to {lean}`A` to the
tuple of localizations of $`T \circ P` with respect to {lean}`B`. -/
@[simp]
theorem SquareChartPartition.besovSectionPseudodifferentialDualCLM_ofMemBesov
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} (hT : A.MemBesov φ s p q T) :
    A.besovSectionPseudodifferentialDualCLM B φ s p q hP (A.ofMemBesov φ hT) =
      B.ofMemBesov φ (hT.sectionPseudodifferentialDualCLM A B φ hP) :=
  B.besovToDistribution_injective φ (by simp)

/-! ### The transpose on the little Besov spaces of distributional sections -/

/-- *Little Besov mapping of pseudodifferential operators between bundles.* Let {lean}`A` and
{lean}`B` be square chart partitions of {lean}`F` and {lean}`E`. If a functional {lean}`T` on the
bundle tests of {lean}`F` is $`b^s_{p,\infty}` with respect to {lean}`A`, then its transpose
$`T \circ P` by a classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order
{lean}`m` is $`b^{s - m}_{p,\infty}` with respect to {lean}`B`, for all $`1 \le p \le \infty`. For
$`p = \infty` this is the order shift $`c^s \to c^{s - m}` on the little Hölder–Zygmund spaces. -/
theorem SquareChartPartition.MemLittleBesov.sectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    B.MemLittleBesov φ (s - m) p (BundleTest.sectionPseudodifferentialDualCLM P hP T) :=
  (B.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).2 fun x ↦
    ((A.memLittleBesov_iff_forall_isLocallyMemLittleBesovAt φ).1 hT
      x).sectionPseudodifferentialDualCLM hP

variable (s p) in
/-- *The transpose of a pseudodifferential operator between little Besov spaces of distributional
sections.* For square chart partitions {lean}`A` of {lean}`F` and {lean}`B` of {lean}`E` and a
classical pseudodifferential operator $`P : \Gamma(E) \to \Gamma(F)` of order {lean}`m`, the bounded
transpose $`B^s_{p,\infty}(A) \to B^{s - m}_{p,\infty}(B)`
({name}`TauCeti.SquareChartPartition.besovSectionPseudodifferentialDualCLM`) maps the little Besov
space $`b^s_{p,\infty}` of {lean}`A` into the little Besov space $`b^{s - m}_{p,\infty}` of
{lean}`B`, for every real {lean}`s` and $`1 \le p \le \infty`; this is its restriction. For
$`p = \infty` it is the bounded operator $`c^s \to c^{s - m}` between the little Hölder–Zygmund
spaces of distributional sections. -/
def SquareChartPartition.littleBesovSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    A.littleBesovSpace φ s p →L[ℝ] B.littleBesovSpace φ (s - m) p :=
  ((A.besovSectionPseudodifferentialDualCLM B φ s p ∞ hP).comp
      (A.littleBesovSpace φ s p).subtypeL).codRestrict _ fun u ↦
    (B.mem_littleBesovSpace_iff_memLittleBesov φ).2 <| by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        besovToDistribution_besovSectionPseudodifferentialDualCLM]
      exact ((A.mem_littleBesovSpace_iff_memLittleBesov φ).1
        u.property).sectionPseudodifferentialDualCLM A B φ hP

/-- On the little Besov space, the transpose by {lean}`P` is the transpose by {lean}`P` on the Besov
space $`B^s_{p,\infty}`. -/
@[simp]
theorem SquareChartPartition.coe_littleBesovSectionPseudodifferentialDualCLM_apply
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (u : A.littleBesovSpace φ s p) :
    (A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP u : B.besovSpace φ (s - m) p ∞) =
      A.besovSectionPseudodifferentialDualCLM B φ s p ∞ hP u :=
  (rfl)

/-- The transpose sends the element of the little Besov space of {lean}`A` representing {lean}`T` to
the element of the little Besov space of {lean}`B` representing $`T \circ P`. -/
@[simp]
theorem SquareChartPartition.littleBesovSectionPseudodifferentialDualCLM_ofMemLittleBesov
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) W F →L_c[ℝ] ℝ} (hT : A.MemLittleBesov φ s p T) :
    A.littleBesovSectionPseudodifferentialDualCLM B φ s p hP (A.ofMemLittleBesov φ hT) =
      B.ofMemLittleBesov φ (hT.sectionPseudodifferentialDualCLM A B φ hP) :=
  Subtype.ext <| by
    rw [coe_littleBesovSectionPseudodifferentialDualCLM_apply, coe_ofMemLittleBesov,
      coe_ofMemLittleBesov, besovSectionPseudodifferentialDualCLM_ofMemBesov]

end BesovSpace

end TauCeti
