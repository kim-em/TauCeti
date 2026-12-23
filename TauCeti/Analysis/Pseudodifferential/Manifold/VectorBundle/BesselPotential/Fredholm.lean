/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.CompactPerturbation
public import TauCeti.Analysis.Fredholm.Regularity
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.BesselPotential.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.LowerExponent
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density.Lp
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Rellich.Lp
import scripts.DocRoles

set_option doc.verso true

/-!
# Elliptic operators between bundles are Fredholm on the $`H^{s,p}` scale

Let $`M` be a compact manifold modelled on $`\mathbb{R}^n`, let $`E`, $`F` be smooth complex vector
bundles over $`M` with finite-dimensional model fibres, and let $`P : \Gamma(E) \to \Gamma(F)` be an
elliptic classical pseudodifferential operator of order $`m`
({name}`TauCeti.IsSectionClassicalElliptic`). Read the Bessel-potential spaces $`H^{s,p}` of
functionals on bundle tests through square chart partitions $`A` of $`F` and $`B` of $`E`
({name}`TauCeti.SquareChartPartition.besselPotentialSpace`), for $`1 < p < \infty`. The transpose
$`T \mapsto T \circ P` of $`P` is a bounded operator $`H^{s,p}(A) \to H^{s - m,p}(B)`
({name}`TauCeti.SquareChartPartition.besselPotentialSectionPseudodifferentialDualCLM`). This file
proves that it is a *Fredholm operator* for every real $`s`
({forward}`TauCeti.IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialDualCLM`),
whose kernel and range do not depend on $`s` nor on $`p`, and whose index does not depend on $`s`,
$`p` or the partitions. This is the $`L^p` form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Fredholm")}`TauCeti.IsSectionClassicalElliptic.isFredholm_sectionChartSobolevExtension`,
which treats $`p = 2`.

*Compactness.* The transpose of an operator $`R` of negative order $`r` maps $`H^{s,p}` into
$`H^{s - r,p}`, and the inclusion $`H^{s - r,p} \subseteq H^{s,p}` is compact by the Rellich theorem
({name}`TauCeti.SquareChartPartition.isCompactOperator_besselPotentialInclusion`). So an operator on
$`H^{s,p}` acting on the represented functionals as the transpose of $`R` is compact
({forward}`TauCeti.SquareChartPartition.isCompactOperator_of_besselPotentialToDistribution_eq`).

*Fredholm property.* An elliptic $`P` has a parametrix: $`Q : \Gamma(F) \to \Gamma(E)` of order
$`-m` with $`P \circ Q - 1` and $`Q \circ P - 1` of every negative order
({name (full := TauCeti.IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators)}`IsSectionClassicalElliptic.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators`).
Every functional is $`T = (T \circ P) \circ Q - T \circ (P \circ Q - 1)`
({name}`TauCeti.BundleTest.eq_sectionPseudodifferentialDualCLM_comp_sub`), so the transpose of $`Q`
inverts that of $`P` on both sides up to the transposes of the remainders, which are compact.
Atkinson's criterion ({name}`ContinuousLinearMap.IsFredholm.of_isCompactOperator_comp_sub_one`)
applies. The same identity, with a remainder of order $`-N` for $`N \ge s - r`, gives the elliptic
estimate $`\|u\|_{H^{s,p}} \le C (\|u \circ P\|_{H^{s - m,p}} + \|u\|_{H^{r,p}})`
({forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_add)}`exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_add`).

*Independence of the order.* For $`s \le u`, elliptic regularity on the $`H^{s,p}` scale
({name}`TauCeti.SquareChartPartition.memBesselPotential_sectionPseudodifferentialDualCLM_iff`) says
that an element of $`H^{s,p}(A)` whose transpose lies in $`H^{u - m,p}(B)` lies in $`H^{u,p}(A)`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_besselPotentialInclusion_eq`). The inclusions
$`H^{u,p} \subseteq H^{s,p}` are injective, have dense range
({name}`TauCeti.SquareChartPartition.denseRange_besselPotentialInclusion`) and intertwine the two
transposes, so the abstract comparison {name}`ContinuousLinearMap.IsFredholm.index_eq_of_regularity`
applies: the kernels correspond, so do the ranges, and the indices agree.

*Independence of the exponent.* For $`1 < q \le p < \infty` the same argument applies to the
inclusions $`H^{s,p} \subseteq H^{s,q}`
({name}`TauCeti.SquareChartPartition.besselPotentialExponentInclusion`), which are injective with
dense range ({name}`TauCeti.SquareChartPartition.denseRange_besselPotentialExponentInclusion`):
elliptic regularity at the exponent $`p` says that an element of $`H^{s,q}(A)` whose transpose lies
in $`H^{s - m,p}(B)` lies in $`H^{s,p}(A)`
({forward}`TauCeti.IsSectionClassicalElliptic.exists_besselPotentialExponentInclusion_eq`).

*Independence of the partitions.* The spaces $`H^{s,p}` of two partitions are isomorphic through
{name}`TauCeti.SquareChartPartition.besselPotentialSpaceCongr`, which intertwines the two
transposes, so the index of the transpose of any classical pseudodifferential operator does not
depend on the partitions.

## Main results

* {forward}`TauCeti.IsSectionClassicalElliptic.isFredholm_besselPotentialSectionPseudodifferentialDualCLM`:
  the transpose of an elliptic operator is Fredholm from $`H^{s,p}(A)` to $`H^{s - m,p}(B)`.
* {forward (full := TauCeti.IsSectionClassicalElliptic.exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_add)}`exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_add`:
  the elliptic estimate with a lower-order term.
* {forward}`TauCeti.IsSectionClassicalElliptic.map_ker_besselPotentialSectionPseudodifferentialDualCLM`,
  {forward}`TauCeti.IsSectionClassicalElliptic.comap_range_besselPotentialSectionPseudodifferentialDualCLM`:
  the kernel and the range do not depend on the order.
* {forward (full := TauCeti.IsSectionClassicalElliptic.map_ker_besselPotentialSectionPseudodifferentialDualCLM_of_exponent)}`IsSectionClassicalElliptic.map_ker_besselPotentialSectionPseudodifferentialDualCLM_of_exponent`,
  {forward (full := TauCeti.IsSectionClassicalElliptic.comap_range_besselPotentialSectionPseudodifferentialDualCLM_of_exponent)}`comap_range_besselPotentialSectionPseudodifferentialDualCLM_of_exponent`:
  the kernel and the range do not depend on the exponent.
* {forward}`TauCeti.IsSectionClassicalElliptic.index_besselPotentialSectionPseudodifferentialDualCLM_eq`:
  the index does not depend on the order nor on the exponent.
* {forward}`TauCeti.SquareChartPartition.index_besselPotentialSectionPseudodifferentialDualCLM_congr`:
  the index does not depend on the partitions.

## References

* M. E. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture II,
  (3.1)–(3.8) (the $`H^{s,p}` estimates for elliptic operators from the parametrix).
* M. F. Atiyah and I. M. Singer, _The index of elliptic operators: I_, Ann. of Math. 87 (1968),
  484–530, §6, pp. 517–519 (the Fredholm property from a two-sided parametrix, and the
  independence of the index from the Sobolev order).
-/

public section

noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold Distributions ENNReal CompactConvergenceCLM

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

open BundleTest

namespace SquareChartPartition

variable (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)

section Mapping

variable [SigmaCompactSpace M]

/-- *Transposes of operators of negative order are compact.* Let $`1 < p < \infty` and let
$`R : \Gamma(F) \to \Gamma(F)` be a classical pseudodifferential operator of negative order. A
bounded operator on $`H^{s,p}(A)` which acts on the represented functionals as the transpose
$`T \mapsto T \circ R` is compact. -/
theorem isCompactOperator_of_besselPotentialToDistribution_eq
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {r : ℝ}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators r) (hr : r < 0) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) {s : ℝ}
    {X : A.besselPotentialSpace s p →L[ℝ] A.besselPotentialSpace s p}
    (hX : ∀ u, A.besselPotentialToDistribution s p (X u) =
      sectionPseudodifferentialDualCLM R hR (A.besselPotentialToDistribution s p u)) :
    IsCompactOperator X := by
  have h : s < s - r := by linarith
  -- `X` is the transpose `H^{s,p} → H^{s - r,p}` followed by the compact inclusion into `H^{s,p}`.
  convert (A.isCompactOperator_besselPotentialInclusion hp hp_top h).comp_clm
    (A.besselPotentialSectionPseudodifferentialDualCLM A s p hR hp hp_top) using 1
  ext1 u
  exact A.besselPotentialToDistribution_injective (by simp [hX])

end Mapping

end SquareChartPartition

namespace IsSectionClassicalElliptic

open SquareChartPartition

variable [CompactSpace M] (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)

/-- *Elliptic operators between bundles are Fredholm on the $`H^{s,p}` scale.* On a compact
manifold, let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of
order {lean}`m`, let {lean}`A` and {lean}`B` be square chart partitions of {lean}`F` and {lean}`E`,
and let $`1 < p < \infty`. For every real {lean}`s`, the transpose $`T \mapsto T \circ P` is a
Fredholm operator from $`H^{s,p}(A)` to $`H^{s - m,p}(B)`. -/
theorem isFredholm_besselPotentialSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).IsFredholm := by
  -- A parametrix `Q` of order `-m`, inverting `P` modulo operators of order `-1`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have h1 : -((1 : ℕ) : ℝ) < 0 := by norm_num
  have hs : s ≤ s - m - -m := by linarith
  -- The transpose of `Q`, read back in `H^{s,p}(A)`, inverts that of `P` up to the transposes of
  -- `P ∘ Q - 1` and `Q ∘ P - 1`.
  refine .of_isCompactOperator_comp_sub_one (S := A.besselPotentialInclusion hs ∘L
    B.besselPotentialSectionPseudodifferentialDualCLM A (s - m) p hQ hp hp_top) ?_ ?_
  · -- On `H^{s,p}(A)`: `(T ∘ P) ∘ Q - T = T ∘ (P ∘ Q - 1)`.
    refine A.isCompactOperator_of_besselPotentialToDistribution_eq (hN 1).1 h1 hp hp_top fun u ↦ ?_
    simpa using
      A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM_comp_sub B hP
        hQ (hN 1).1 hp hp_top hs u
  · -- On `H^{s - m,p}(B)`: `(T ∘ Q) ∘ P - T = T ∘ (Q ∘ P - 1)`.
    refine B.isCompactOperator_of_besselPotentialToDistribution_eq (hN 1).2 h1 hp hp_top fun u ↦ ?_
    simpa using
      B.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM_comp_sub A hQ
        hP (hN 1).2 hp hp_top (by linarith) u

/-- *The elliptic estimate on the $`H^{s,p}` scale.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, let {lean}`A` and {lean}`B` be square chart partitions of {lean}`F` and {lean}`E`, let
$`1 < p < \infty` and $`r \le s`. There is a constant $`C` with
$`\|u\|_{H^{s,p}} \le C (\|u \circ P\|_{H^{s - m,p}} + \|u\|_{H^{r,p}})` for every
$`u \in H^{s,p}(A)`. -/
theorem exists_norm_le_mul_norm_besselPotentialSectionPseudodifferentialDualCLM_add
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {r s : ℝ} (hrs : r ≤ s) :
    ∃ C, ∀ u : A.besselPotentialSpace s p,
      ‖u‖ ≤ C * (‖A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u‖ +
        ‖A.besselPotentialInclusion hrs u‖) := by
  -- A parametrix `Q` of order `-m` with `R = P ∘ Q - 1` of order `-N`, where `s ≤ r + N`.
  obtain ⟨Q, hQ, hN⟩ := hPe.exists_comp_sub_id_mem_sectionClassicalPseudodifferentialOperators hP
  have hR := (hN ⌈s - r⌉₊).1
  have hNs : s ≤ r - -(⌈s - r⌉₊ : ℝ) := by linarith [Nat.le_ceil (s - r)]
  have hs : s ≤ s - m - -m := by linarith
  set S := A.besselPotentialInclusion hs ∘L
    B.besselPotentialSectionPseudodifferentialDualCLM A (s - m) p hQ hp hp_top
  set K := A.besselPotentialInclusion hNs ∘L
    A.besselPotentialSectionPseudodifferentialDualCLM A r p hR hp hp_top
  -- `u = (u ∘ P) ∘ Q - u ∘ R`, where `u ∘ R` only depends on the image of `u` in `H^{r,p}(A)`.
  have hu (u : A.besselPotentialSpace s p) :
      u = S (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top u) -
        K (A.besselPotentialInclusion hrs u) := by
    rw [eq_sub_iff_add_eq, eq_comm, ← sub_eq_iff_eq_add']
    refine A.besselPotentialToDistribution_injective ?_
    simpa [S, K] using
      A.besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM_comp_sub B hP
        hQ hR hp hp_top hs u
  refine ⟨max ‖S‖ ‖K‖, fun u ↦ ?_⟩
  conv_lhs => rw [hu u]
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add]
  gcongr
  · exact (S.le_opNorm _).trans (by gcongr; exact le_max_left _ _)
  · exact (K.le_opNorm _).trans (by gcongr; exact le_max_right _ _)

/-- *Elliptic regularity on the $`H^{s,p}` scale.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, let $`1 < p < \infty` and $`s \le u`. If the transpose of $`x \in H^{s,p}(A)` lies in
$`H^{u - m,p}(B) \subseteq H^{s - m,p}(B)`, then {lean}`x` lies in
$`H^{u,p}(A) \subseteq H^{s,p}(A)`. -/
theorem exists_besselPotentialInclusion_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u)
    {x : A.besselPotentialSpace s p} {y : B.besselPotentialSpace (u - m) p}
    (hxy : A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top x =
      B.besselPotentialInclusion (sub_le_sub_right hsu m) y) :
    ∃ x', A.besselPotentialInclusion hsu x' = x := by
  have hy := congrArg (B.besselPotentialToDistribution (s - m) p) hxy
  simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM,
    besselPotentialToDistribution_besselPotentialInclusion] at hy
  have hx : A.MemBesselPotential u p (A.besselPotentialToDistribution s p x) :=
    (memBesselPotential_sectionPseudodifferentialDualCLM_iff A B hP hPe hp hp_top).1
      (hy ▸ B.memBesselPotential_besselPotentialToDistribution y)
  exact ⟨A.ofMemBesselPotential hx, A.besselPotentialToDistribution_injective (by simp)⟩

/-- *The kernel of an elliptic operator does not depend on the order.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, let $`1 < p < \infty` and $`s \le u`. The inclusion $`H^{u,p}(A) \subseteq H^{s,p}(A)`
maps the kernel of the transpose $`H^{u,p}(A) \to H^{u - m,p}(B)` onto the kernel of the transpose
$`H^{s,p}(A) \to H^{s - m,p}(B)`. -/
theorem map_ker_besselPotentialSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.ker (A.besselPotentialSectionPseudodifferentialDualCLM B u p hP hp hp_top
        ).toLinearMap).map (A.besselPotentialInclusion (p := p) hsu).toLinearMap =
      LinearMap.ker
        (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (B.besselPotentialInclusion_injective _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq A B hP hPe hp hp_top hsu h

/-- *Solvability does not depend on the order.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m`, let $`1 < p < \infty` and $`s \le u`. An element $`y` of $`H^{u - m,p}(B)` is the
transpose of some $`x \in H^{u,p}(A)` exactly when it is the transpose of some $`x \in H^{s,p}(A)`.
-/
theorem comap_range_besselPotentialSectionPseudodifferentialDualCLM
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (LinearMap.range (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top
        ).toLinearMap).comap (B.besselPotentialInclusion (p := p) (sub_le_sub_right hsu m)
        ).toLinearMap =
      LinearMap.range
        (A.besselPotentialSectionPseudodifferentialDualCLM B u p hP hp hp_top).toLinearMap :=
  LinearMap.comap_range_eq_range_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (B.besselPotentialInclusion_injective _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq A B hP hPe hp hp_top hsu h

/-- The index does not depend on the order, for a fixed exponent. -/
private theorem index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {s u : ℝ} (hsu : s ≤ u) :
    (A.besselPotentialSectionPseudodifferentialDualCLM B u p hP hp hp_top).index =
      (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).index :=
  (isFredholm_besselPotentialSectionPseudodifferentialDualCLM A B hP hPe hp hp_top s
    ).index_eq_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialInclusion B hP hp hp_top hsu)
    (A.besselPotentialInclusion_injective hsu) (B.besselPotentialInclusion_injective _)
    (B.denseRange_besselPotentialInclusion (u - m) hp hp_top _)
    fun _ _ h ↦ exists_besselPotentialInclusion_eq A B hP hPe hp hp_top hsu h

/-- *Elliptic regularity across exponents.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` and let $`1 < q \le p < \infty`. If the transpose of $`x \in H^{s,q}(A)` lies in
$`H^{s - m,p}(B) \subseteq H^{s - m,q}(B)`, then {lean}`x` lies in
$`H^{s,p}(A) \subseteq H^{s,q}(A)`. -/
theorem exists_besselPotentialExponentInclusion_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) {s : ℝ}
    {x : A.besselPotentialSpace s q} {y : B.besselPotentialSpace (s - m) p}
    (hxy : A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp) x =
      B.besselPotentialExponentInclusion (s - m) hq hp_top hqp y) :
    ∃ x', A.besselPotentialExponentInclusion s hq hp_top hqp x' = x := by
  have hy := congrArg (B.besselPotentialToDistribution (s - m) q) hxy
  simp only [besselPotentialToDistribution_besselPotentialSectionPseudodifferentialDualCLM,
    besselPotentialToDistribution_besselPotentialExponentInclusion] at hy
  have hx : A.MemBesselPotential s p (A.besselPotentialToDistribution s q x) :=
    (memBesselPotential_sectionPseudodifferentialDualCLM_iff A B hP hPe (hq.trans_le hqp)
      hp_top).1 (hy ▸ B.memBesselPotential_besselPotentialToDistribution y)
  exact ⟨A.ofMemBesselPotential hx, A.besselPotentialToDistribution_injective (by simp)⟩

/-- *The kernel of an elliptic operator does not depend on the exponent.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` and let $`1 < q \le p < \infty`. The inclusion $`H^{s,p}(A) \subseteq H^{s,q}(A)` maps the
kernel of the transpose $`H^{s,p}(A) \to H^{s - m,p}(B)` onto the kernel of the transpose
$`H^{s,q}(A) \to H^{s - m,q}(B)`. -/
theorem map_ker_besselPotentialSectionPseudodifferentialDualCLM_of_exponent
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (LinearMap.ker (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP (hq.trans_le hqp)
        hp_top).toLinearMap).map (A.besselPotentialExponentInclusion s hq hp_top hqp).toLinearMap =
      LinearMap.ker (A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).toLinearMap :=
  LinearMap.map_ker_eq_ker_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    fun _ _ h ↦ exists_besselPotentialExponentInclusion_eq A B hP hPe hq hp_top hqp h

/-- *Solvability does not depend on the exponent.* On a compact manifold, let
$`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential operator of order
{lean}`m` and let $`1 < q \le p < \infty`. An element $`y` of $`H^{s - m,p}(B)` is the transpose of
some $`x \in H^{s,p}(A)` exactly when it is the transpose of some $`x \in H^{s,q}(A)`. -/
theorem comap_range_besselPotentialSectionPseudodifferentialDualCLM_of_exponent
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (LinearMap.range (A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).toLinearMap).comap
        (B.besselPotentialExponentInclusion (s - m) hq hp_top hqp).toLinearMap =
      LinearMap.range (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP
        (hq.trans_le hqp) hp_top).toLinearMap :=
  LinearMap.comap_range_eq_range_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    fun _ _ h ↦ exists_besselPotentialExponentInclusion_eq A B hP hPe hq hp_top hqp h

/-- The index does not depend on the exponent, for a fixed order. -/
private theorem index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_exponent_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hq : 1 < q) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hqp : q ≤ p) (s : ℝ) :
    (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP (hq.trans_le hqp) hp_top).index =
      (A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq
        (ne_top_of_le_ne_top hp_top hqp)).index :=
  (isFredholm_besselPotentialSectionPseudodifferentialDualCLM A B hP hPe hq
    (ne_top_of_le_ne_top hp_top hqp) s).index_eq_of_regularity
    (A.besselPotentialSectionPseudodifferentialDualCLM_besselPotentialExponentInclusion B hP hq
      hp_top hqp)
    (A.besselPotentialExponentInclusion_injective hq hp_top hqp)
    (B.besselPotentialExponentInclusion_injective hq hp_top hqp)
    (B.denseRange_besselPotentialExponentInclusion hq hp_top hqp)
    fun _ _ h ↦ exists_besselPotentialExponentInclusion_eq A B hP hPe hq hp_top hqp h

/-- *The index of an elliptic operator does not depend on the order nor on the exponent.* On a
compact manifold, let $`P : \Gamma(E) \to \Gamma(F)` be an elliptic classical pseudodifferential
operator of order {lean}`m`. For all real {lean}`s`, {lean}`u` and all $`1 < p, q < \infty`, the
transposes $`H^{s,p}(A) \to H^{s - m,p}(B)` and $`H^{u,q}(A) \to H^{u - m,q}(B)` have the same
index. -/
theorem index_besselPotentialSectionPseudodifferentialDualCLM_eq
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) (hq : 1 < q) (hq_top : q ≠ (∞ : ℝ≥0∞)) (s u : ℝ) :
    (A.besselPotentialSectionPseudodifferentialDualCLM B u q hP hq hq_top).index =
      (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).index := by
  -- Change the order at the exponent `q`, then the exponent at the order `s`.
  have hs : ∀ {s u : ℝ},
      (A.besselPotentialSectionPseudodifferentialDualCLM B u q hP hq hq_top).index =
        (A.besselPotentialSectionPseudodifferentialDualCLM B s q hP hq hq_top).index := by
    intro s u
    rcases le_total s u with hsu | hus
    · exact index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_le A B hP hPe hq hq_top hsu
    · exact (index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_le A B hP hPe hq hq_top
        hus).symm
  rw [hs (s := s)]
  rcases le_total q p with hqp | hpq
  · exact (index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_exponent_le A B hP hPe hq
      hp_top hqp s).symm
  · exact index_besselPotentialSectionPseudodifferentialDualCLM_eq_of_exponent_le A B hP hPe hp
      hq_top hpq s

end IsSectionClassicalElliptic

namespace SquareChartPartition

variable [SigmaCompactSpace M] (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) W F)
  (B : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) V E)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  (A' : SquareChartPartition ι' 𝓘(ℝ, CoordinateSpace n) W F)
  (B' : SquareChartPartition κ' 𝓘(ℝ, CoordinateSpace n) V E)

/-- *The index does not depend on the partitions.* Let $`P : \Gamma(E) \to \Gamma(F)` be a classical
pseudodifferential operator of order {lean}`m` and $`1 < p < \infty`. The transposes
$`H^{s,p}(A) \to H^{s - m,p}(B)` and $`H^{s,p}(A') \to H^{s - m,p}(B')` of {lean}`P` for two pairs
of square chart partitions of {lean}`F` and {lean}`E` have the same index. -/
theorem index_besselPotentialSectionPseudodifferentialDualCLM_congr
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) (s : ℝ) :
    (A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hP hp hp_top).index =
      (A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top).index := by
  have h : A'.besselPotentialSectionPseudodifferentialDualCLM B' s p hP hp hp_top =
      ((B.besselPotentialSpaceCongr B' (s - m) hp hp_top : _ →L[ℝ] _) ∘L
        A.besselPotentialSectionPseudodifferentialDualCLM B s p hP hp hp_top) ∘L
          ((A.besselPotentialSpaceCongr A' s hp hp_top).symm : _ →L[ℝ] _) := by
    ext1 u
    exact B'.besselPotentialToDistribution_injective (by simp)
  rw [h, ContinuousLinearMap.index_comp_equiv, ContinuousLinearMap.index_equiv_comp]

end SquareChartPartition

end TauCeti
