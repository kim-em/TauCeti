/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.Kernel
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Manifold.Algebra.ComplexSmoothFunctions
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import scripts.DocRoles

set_option doc.verso true

/-!
# Classical pseudodifferential operators from the charts of one atlas

Let $`M` be a manifold modelled on $`\mathbb{R}^n`. The class
{name}`TauCeti.classicalPseudodifferentialOperators` $`m` asks every chart compression of an
operator $`P`, in every chart of the maximal smooth atlas, to be the quantization of a classical
symbol of order $`m`. Charts of the maximal atlas may have a source made of two distant coordinate
balls, so this condition also controls $`P` between distant points. This file shows that one
covering atlas suffices once that off-diagonal part is controlled separately, as in Hörmander (III,
Definition 18.1.20) and Melrose (*Introduction to Microlocal Analysis*, §5.3, Proposition 5.1). Let
$`A` be a set of charts of the maximal atlas whose sources cover $`M`. A properly supported operator
$`P` is a classical pseudodifferential operator of order $`m` exactly when

* *(off the diagonal)* for compactly supported smooth $`f`, $`g` with disjoint supports, the
  operator $`u \mapsto f \cdot P(g u)` has order $`-\infty`
  ({name}`TauCeti.smoothingPseudodifferentialOperators`); and
* *(in the charts of $`A`)* for every chart $`e \in A` and all cutoffs $`\varphi`, $`\psi` with
  compact supports in its target, the chart compression
  $`u \mapsto \varphi \cdot (P ((\psi u) \circ e)) \circ e^{-1}` is the quantization of a classical
  symbol of order $`m`

({forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`). When the charts of $`A`
have small sources, such as coordinate balls, the second condition says nothing about $`P` between
distant points; that part of $`P` is what the first condition controls.

The converse direction is pseudolocality
({name}`TauCeti.mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators`) and the
definition. For the direct one, near a compact set $`K` write $`\sum_i \rho_i = 1` for a finite
smooth partition of unity with each $`\rho_i` supported in the source of a chart $`e_i \in A`
({name}`IsCompact.exists_sum_cutoffPullback_eq_one_of_mem_source`), and choose cutoffs $`\chi_i` in
$`e_i` equal to $`1` near the support of $`\rho_i`. Then

$`(\sum_i \rho_i) P = \sum_i \rho_i P \chi_i + \sum_i \rho_i P (1 - \chi_i)`.

Each $`\rho_i P \chi_i` is a chart quantization in $`e_i`
({name}`OpenPartialHomeomorph.chartQuantization_eq_mulLeft_comp_comp_mulLeft`), hence of order $`m`
({name}`OpenPartialHomeomorph.chartQuantization_mem_classicalPseudodifferentialOperators`), and each
$`\rho_i P (1 - \chi_i)` has order $`-\infty` by the off-diagonal condition. Since membership in the
class is local
({name}`TauCeti.mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem`), $`P` has
order $`m`. The off-diagonal condition is only asked of compactly supported $`f` and $`g`: since
$`P` is properly supported, $`f P g = f P (\theta g)` for a compactly supported $`\theta` equal to
$`1` where $`f P` looks at its input
({name}`TauCeti.IsProperlySupported.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq`).

The atlas may be the atlas of the charted space $`M` itself
({forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`). The
off-diagonal condition holds in particular when each $`f P g` is an integral operator with a smooth
compactly supported kernel, for a measure with smooth densities in charts
({forward}`TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`).
Conversely, for a measure that has nonvanishing smooth chart densities and is finite on compact
sets, every operator of order $`-\infty`, localized by compactly supported smooth functions, is such
an integral operator
({name}`TauCeti.exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport`), and the
off-diagonal pieces $`f P g` of a classical pseudodifferential operator have order $`-\infty`. This
gives Melrose's description of the class by a properly supported kernel that is smooth off the
diagonal and by chart quantizations
({forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`).

## Main results

* {forward}`TauCeti.mem_classicalPseudodifferentialOperators_of_atlas`: a properly supported
  operator whose off-diagonal pieces have order $`-\infty` and whose chart compressions in the
  charts of a covering atlas are quantizations of classical symbols of order $`m` is a classical
  pseudodifferential operator of order $`m`.
* {forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas`: the corresponding
  characterization of the class.
* {forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas`: the same with
  the atlas of $`M`.
* {forward}`TauCeti.mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral`: a
  sufficient criterion with smooth kernels off the diagonal.
* {forward}`TauCeti.mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`: the
  characterization of the class by a properly supported kernel that is smooth off the diagonal and
  by the chart compressions in the charts of a covering atlas.

## References

* L. Hörmander, _The Analysis of Linear Partial Differential Operators III_, Springer, 1985, §18.1,
  Definition 18.1.20.
* R. Melrose, _Introduction to Microlocal Analysis_, §5.3, Proposition 5.1.
* M. Taylor, _Pseudodifferential Operators: Four Lectures at MSRI_ (2008), Lecture I, §8.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Distributions SchwartzMap Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {P : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ]
    C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯}

/-- For a properly supported operator {lean}`P`, if $`f P g` has order $`-\infty` whenever {lean}`f`
and {lean}`g` are compactly supported with disjoint supports, then it has order $`-\infty` as soon
as {lean}`f` is compactly supported and the supports are disjoint: $`f P g = f P (\theta g)` for a
compactly supported $`\theta` equal to $`1` where $`f P` looks at its input. -/
private theorem mulLeft_comp_comp_mulLeft_mem_smoothing_of_hasCompactSupport
    (hP : IsProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators)
    {f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hfg : Disjoint (tsupport f) (tsupport g)) :
    LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators := by
  -- `f P θ = f P` for a compactly supported `θ`, so `f P g = f P (θ g)`.
  obtain ⟨θ, hθc, hθ⟩ := hP.exists_hasCompactSupport_mulLeft_comp_comp_mulLeft_eq hf
  convert hoff f (θ * g) hf (by rw [ContMDiffMap.coe_mul]; exact hθc.mul_right)
    (hfg.mono_right (by rw [ContMDiffMap.coe_mul]; exact tsupport_mul_subset_right)) using 1
  ext u x
  have h := congrArg (fun T ↦ T (g * u) x) hθ
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at h ⊢
  rw [← h, mul_assoc]

/-- *Classical pseudodifferential operators from one atlas.* Let {lean}`A` be a set of charts of the
maximal atlas whose sources cover {lean}`M`, and {lean}`P` a properly supported operator such that

* for compactly supported smooth $`f`, $`g` with disjoint supports, $`u \mapsto f \cdot P(g u)` has
  order $`-\infty`;
* for every chart $`e \in A` and all cutoffs $`\varphi`, $`\psi` in its target, the chart
  compression of {lean}`P` by $`\varphi` and $`\psi` is the quantization of a classical symbol of
  order {lean}`m`.

Then {lean}`P` is a classical pseudodifferential operator of order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_of_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) (hP : IsProperlySupported P)
    (hoff : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
        LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈ smoothingPseudodifferentialOperators)
    (hchart : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
        ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u x =
            e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_of_forall_mulLeft_comp_mem hP fun K hK ↦ ?_
  -- Finitely many cutoffs `rᵢ` in the targets of charts `eᵢ ∈ A` whose pullbacks `ρᵢ` add up to
  -- `1` on `K`.
  choose c hcA hc using hAM
  obtain ⟨N, p, r, -, hr⟩ := hK.exists_sum_cutoffPullback_eq_one_of_mem_source c
    (fun x ↦ hA (hcA x)) (fun x _ ↦ hc x) (U := fun _ ↦ univ) fun _ _ ↦ univ_mem
  set e := fun i ↦ c (p i)
  have he (i : Fin N) : e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := hA (hcA _)
  -- Cutoffs `χᵢ` equal to `1` near the supports of the `rᵢ`, and `χ'ᵢ` near those of the `χᵢ`.
  choose χ hχ _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (r i).hasCompactSupport.isCompact (r i).tsupport_subset
  choose χ' hχ' _ using fun i ↦ TestFunction.exists_eventually_eq_one (n := ⊤)
    (Ω := ⟨(e i).target, (e i).open_target⟩) (χ i).hasCompactSupport.isCompact (χ i).tsupport_subset
  refine ⟨∑ i, (e i).complexCutoffPullback (he i) (r i) 1, fun x hx ↦ ?_, ?_⟩
  · simp [OpenPartialHomeomorph.complexCutoffPullback_one_apply, ← Complex.ofReal_sum, e,
      hr x hx]
  -- `(∑ᵢ ρᵢ) P = ∑ᵢ (ρᵢ P χᵢ + ρᵢ P (1 - χᵢ))`.
  have hsum : LinearMap.mulLeft ℂ (∑ i, (e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P =
      ∑ i, (LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (χ i) 1) +
        LinearMap.mulLeft ℂ ((e i).complexCutoffPullback (he i) (r i) 1) ∘ₗ P ∘ₗ
          LinearMap.mulLeft ℂ (1 - (e i).complexCutoffPullback (he i) (χ i) 1)) := by
    ext u x
    simp [Finset.sum_mul, sub_mul, mul_sub]
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ ↦ add_mem ?_ ?_
  · -- `ρᵢ P χᵢ` is a chart quantization in `eᵢ ∈ A`.
    obtain ⟨a, ha⟩ := hchart (e i) (hcA _) (r i) (χ i)
    rw [← (e i).chartQuantization_eq_mulLeft_comp_comp_mulLeft (he i) ha
      (fun y hy ↦ (hχ i).self_of_nhdsSet y hy) (fun y hy ↦ (hχ' i).self_of_nhdsSet y hy)]
    exact (e i).chartQuantization_mem_classicalPseudodifferentialOperators (he i) _ _ a
  · -- `ρᵢ P (1 - χᵢ)` has order `-∞`, since `χᵢ = 1` near the support of `ρᵢ`.
    refine smoothingPseudodifferentialOperators_le_classicalPseudodifferentialOperators m
      (mulLeft_comp_comp_mulLeft_mem_smoothing_of_hasCompactSupport hP hoff ?_
        ((e i).disjoint_tsupport_complexCutoffPullback_one_sub (he i) (hχ i)))
    exact ((e i).isCompact_symm_image_tsupport (r i)).of_isClosed_subset (isClosed_tsupport _)
      ((e i).tsupport_complexCutoffPullback_subset (he i) _ _)

/-- *The classical pseudodifferential operators, through one atlas.* Let {lean}`A` be a set of
charts of the maximal atlas whose sources cover {lean}`M`. An operator {lean}`P` is a classical
pseudodifferential operator of order {lean}`m` exactly when it is properly supported,
$`u \mapsto f \cdot P(g u)` has order $`-\infty` for compactly supported smooth $`f`, $`g` with
disjoint supports, and every chart compression of {lean}`P` in a chart of {lean}`A` is the
quantization of a classical symbol of order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_atlas
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
            smoothingPseudodifferentialOperators) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  ⟨fun hP ↦ ⟨(mem_classicalPseudodifferentialOperators_iff.1 hP).1,
      fun _ _ _ _ hfg ↦ mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hfg,
      fun e he φ ψ ↦ (mem_classicalPseudodifferentialOperators_iff.1 hP).2 e (hA he) φ ψ⟩,
    fun ⟨hP, hoff, hchart⟩ ↦
      mem_classicalPseudodifferentialOperators_of_atlas hA hAM hP hoff hchart⟩

/-- *The classical pseudodifferential operators, through the atlas of {lean}`M`.* An operator
{lean}`P` is a classical pseudodifferential operator of order {lean}`m` exactly when it is properly
supported, $`u \mapsto f \cdot P(g u)` has order $`-\infty` for compactly supported smooth $`f`,
$`g` with disjoint supports, and every chart compression of {lean}`P` in a chart of the atlas of the
charted space {lean}`M` is the quantization of a classical symbol of order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_chartedSpaceAtlas :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) →
          LinearMap.mulLeft ℂ f ∘ₗ P ∘ₗ LinearMap.mulLeft ℂ g ∈
            smoothingPseudodifferentialOperators) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ atlas (CoordinateSpace n) M)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (IsManifold.subset_maximalAtlas he) φ ψ P
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x :=
  mem_classicalPseudodifferentialOperators_iff_atlas IsManifold.subset_maximalAtlas
    fun x ↦ ⟨chartAt (CoordinateSpace n) x, chart_mem_atlas _ x, mem_chart_source _ x⟩

/-- *Classical pseudodifferential operators from one atlas and smooth kernels off the diagonal.* Let
{lean}`μ` be a measure on {lean}`M` with a smooth density in every chart of the maximal atlas, and
{lean}`A` a set of charts of the maximal atlas whose sources cover {lean}`M`. A properly supported
operator {lean}`P` is a classical pseudodifferential operator of order {lean}`m` if

* for compactly supported smooth $`f`, $`g` with disjoint supports, $`u \mapsto f \cdot P(g u)` is
  the integral operator $`u \mapsto \int K(\cdot, y) u(y) \, d\mu(y)` of a smooth compactly
  supported kernel $`K` on $`M \times M`;
* for every chart $`e \in A` and all cutoffs $`\varphi`, $`\psi` in its target, the chart
  compression of {lean}`P` by $`\varphi` and $`\psi` is the quantization of a classical symbol of
  order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral [MeasurableSpace M]
    {μ : Measure M}
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) (hP : IsProperlySupported P)
    (hker : ∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
      HasCompactSupport g → Disjoint (tsupport f) (tsupport g) → ∃ K : M × M → ℂ,
        ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
          HasCompactSupport K ∧ ∀ u x, f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ)
    (hchart : ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
      (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
        ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u x =
            e.complexChartCompression (hA he) φ ψ P (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x) :
    P ∈ classicalPseudodifferentialOperators m := by
  refine mem_classicalPseudodifferentialOperators_of_atlas hA hAM hP (fun f g hf hg hfg ↦ ?_) hchart
  obtain ⟨K, hK, hKc, hfPg⟩ := hker f g hf hg hfg
  exact mem_smoothingPseudodifferentialOperators_of_forall_apply_eq_integral hμ hK hKc
    fun u x ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, ContMDiffMap.coe_mul, Pi.mul_apply, hfPg]


/-- *The classical pseudodifferential operators, through one atlas and smooth kernels off the
diagonal.* Let {lean}`M` be modelled on $`\mathbb{R}^n`, $`n \ne 0`, let {lean}`μ` be a measure on
{lean}`M`, finite on compact sets, with a smooth nonvanishing density in every chart of the maximal
atlas, and let {lean}`A` be a set of charts of the maximal atlas whose sources cover {lean}`M`. An
operator {lean}`P` is a classical pseudodifferential operator of order {lean}`m` exactly when

* it is properly supported;
* for compactly supported smooth $`f`, $`g` with disjoint supports, $`u \mapsto f \cdot P(g u)` is
  the integral operator $`u \mapsto \int K(\cdot, y) u(y) \, d\mu(y)` of a smooth compactly
  supported kernel $`K` on $`M \times M`;
* for every chart $`e \in A` and all cutoffs $`\varphi`, $`\psi` in its target, the chart
  compression of {lean}`P` by $`\varphi` and $`\psi` is the quantization of a classical symbol of
  order {lean}`m`. -/
theorem mem_classicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral [NeZero n]
    [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
    (hμ : ∀ e : OpenPartialHomeomorph M (CoordinateSpace n),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M →
        ∃ ρ : CoordinateSpace n → ℝ, ContDiffOn ℝ ∞ ρ e.target ∧ (∀ y ∈ e.target, ρ y ≠ 0) ∧
          ∀ f : M → ℂ, Continuous f → HasCompactSupport f → tsupport f ⊆ e.source →
            ∫ x, f x ∂μ = ∫ y in e.target, (ρ y : ℂ) * f (e.symm y))
    {A : Set (OpenPartialHomeomorph M (CoordinateSpace n))}
    (hA : A ⊆ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (hAM : ∀ x : M, ∃ e ∈ A, x ∈ e.source) :
    P ∈ classicalPseudodifferentialOperators m ↔ IsProperlySupported P ∧
      (∀ f g : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯, HasCompactSupport f →
        HasCompactSupport g → Disjoint (tsupport f) (tsupport g) → ∃ K : M × M → ℂ,
          ContMDiff (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, CoordinateSpace n)) 𝓘(ℝ, ℂ) ∞ K ∧
            HasCompactSupport K ∧ ∀ u x, f x * P (g * u) x = ∫ y, K (x, y) * u y ∂μ) ∧
      ∀ (e : OpenPartialHomeomorph M (CoordinateSpace n)) (he : e ∈ A)
        (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)), ∃ a : ClassicalSymbol n ℂ ℂ m,
          ∀ (u : 𝓢(CoordinateSpace n, ℂ)) (x : CoordinateSpace n),
            quantizeSchwartzValue a.toSymbol.coefficient u x =
              e.complexChartCompression (hA he) φ ψ P
                (ContMDiffMap.ofContDiff u (u.smooth ⊤)) x := by
  refine ⟨fun hP ↦ ?_, fun ⟨hP, hker, hchart⟩ ↦
    mem_classicalPseudodifferentialOperators_of_atlas_of_apply_eq_integral
      (fun e he ↦ (hμ e he).imp fun _ h ↦ ⟨h.1, h.2.2⟩) hA hAM hP hker hchart⟩
  obtain ⟨hP', -, hchart⟩ := (mem_classicalPseudodifferentialOperators_iff_atlas hA hAM).1 hP
  refine ⟨hP', fun f g hf hg hfg ↦ ?_, hchart⟩
  -- `f P g` has order `-∞` by pseudolocality, and it is unchanged by compactly supported cutoffs
  -- `χ` and `χ'` equal to `1` on the supports of `f` and `g`.
  obtain ⟨χ, hχc, hχ⟩ :=
    hf.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨χ', hχ'c, hχ'⟩ :=
    hg.isCompact.exists_contMDiffMap_one_nhds_hasCompactSupport 𝓘(ℝ, CoordinateSpace n)
  obtain ⟨K, hK, hKc, hKu⟩ := exists_contMDiff_forall_mul_apply_mul_eq_integral_of_hasCompactSupport
    hμ (mulLeft_comp_comp_mulLeft_mem_smoothingPseudodifferentialOperators hP hfg)
    (f := ContMDiffMap.ofReal χ) (g := ContMDiffMap.ofReal χ')
    (ContMDiffMap.hasCompactSupport_ofReal.2 hχc) (ContMDiffMap.hasCompactSupport_ofReal.2 hχ'c)
  refine ⟨K, hK, hKc, fun u x ↦ ?_⟩
  -- `χ` and `χ'` disappear from `χ f P g χ'`, as they equal `1` on the supports of `f` and `g`.
  have hχf : ContMDiffMap.ofReal χ * f = f := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ.self_of_nhdsSet y (subset_tsupport _ hy)
  have hχ'g : ContMDiffMap.ofReal χ' * g = g := ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one
    fun y hy ↦ hχ'.self_of_nhdsSet y (subset_tsupport _ hy)
  rw [← hKu u x, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply, ← mul_assoc, mul_comm g (ContMDiffMap.ofReal χ'), hχ'g]
  conv_lhs => rw [← hχf]
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, mul_assoc]

end TauCeti
