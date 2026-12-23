/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Symbol.ChartCompression
public import TauCeti.Analysis.Pseudodifferential.Symbol.Parameter.SeeleyParametrix
public import TauCeti.Geometry.Manifold.DifferentialOperator.ChartCompression.Section.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification.Section
import TauCeti.Analysis.Pseudodifferential.HomogeneousSymbol.LowerBound
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.DifferentialOperator
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import scripts.DocRoles

set_option doc.verso true

/-!
# Seeley's resolvent parametrix of an operator of Laplace type on a vector bundle

Let $`P : \Gamma(V) \to \Gamma(V)` be a real differential operator of order at most $`2` on the
smooth sections of a real vector bundle $`V` over a manifold $`M` modelled on $`\mathbb{R}^n`, in
Grothendieck's sense, whose geometric principal symbol is a negative scalar:
$`\sigma(P)(\zeta) = q \cdot id` with $`q < 0` for every nonzero covector $`\zeta`. Operators of
Laplace type, $`\sigma(P)(\zeta) = -(c \|\zeta\|^2) \cdot id` for a Riemannian metric and $`c > 0`
({name}`TauCeti.IsSectionLaplaceType`), such as rough Laplacians $`\nabla^*\nabla` and their shifts
$`1 + \nabla\cdot\nabla`, are the main example. Seeley's construction of the complex powers of $`P`
integrates an approximation of the resolvent $`(P - z)^{-1}` along a contour of spectral parameters,
so it needs a parametrix of $`P - z` whose remainder is bounded uniformly in $`z`, down to $`z = 0`.
This file builds it in one chart, and then on a compact manifold by summing over a finite atlas: the
bundle forms of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`
and
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`
for operators on functions.

Let $`e` be a chart of the maximal atlas, $`t` a trivialization of $`V` over its source and $`b` a
basis of the model fibre. Read $`P` in the chart and the frame along $`b` and the dual basis of
coordinate functionals, compressed by a cutoff $`\theta` in the chart target
({name}`OpenPartialHomeomorph.sectionChartCompressionDifferentialOperators`). This is a matrix of
differential operators on $`\mathbb{R}^n`, whose classical symbol $`p` is
{name}`TauCeti.ClassicalSymbol.ofDifferentialOperatorMatrix`, and on Schwartz functions with values
in $`\mathbb{C}^{\iota}` its quantization is the reading of $`P` on the sections with these frame
coefficients
({name (full := TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression)}`map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression`
in the namespace {name}`TauCeti.ClassicalSymbol`).

*Principal part.* Since the frame functionals are dual to the frame vectors, the principal symbol of
$`p` at a point $`x` of the chart target is the scalar $`-\theta(x)^2 q` times the identity matrix,
where $`\sigma(P)(\xi \circ de) = q \cdot id` at $`e^{-1} x`. So the summands of order $`2` of the
coordinate expression of $`p` are of Laplace type near every compact set on which $`\theta = 1`,
uniformly: they are $`q(x, \xi) \cdot id` with $`q(x, \xi) \ge \mu \|\xi\|^2` for some $`\mu > 0`
({name}`TauCeti.HomogeneousSymbol.exists_isOpen_mul_le_of_pos`).

*The parametrix*
({forward}`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`). Let
$`\varphi`, $`\psi`, $`\theta` be cutoffs in the chart target with $`\psi = 1` near the support of
$`\varphi` and $`\theta = 1` on the support of $`\psi`. In the chart, $`p` is replaced by a matrix
differential operator $`P'` of Laplace type at every position of $`\mathbb{R}^n` with the same
symbol near the support of $`\psi`, its blend with the flat Laplacian
({name}`TauCeti.ParameterSymbol.exists_differentialSymbol_eq_smul_of_laplaceType`), chosen once for
every $`N \ge 1`. Seeley's parametrix $`B_n(z)` of $`P' - z`
({name}`TauCeti.ParameterSymbol.expansionRightParametrix` of
{name}`TauCeti.ParameterSymbol.cutoffExpansion`) then gives, for every Schwartz function $`u` with
values in $`\mathbb{C}^{\iota}` and $`w = \psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)`,

$`\operatorname{Op}(p) w - z w = \varphi \cdot u + \operatorname{Op}(T(z)) u`,

on every open set $`\Lambda` of spectral parameters in a half plane $`\operatorname{Re} z \le r_0`,
for some $`r_0 > 0` depending on $`P` and the chart, with remainder symbols $`T(z)` of order $`-N`
vanishing outside the support of $`\psi`, whose seminorms are bounded uniformly in $`z \in \Lambda`.
Such a $`\Lambda` can be a neighbourhood of the closed negative real axis, so the parametrix is
defined and its remainder symbols are of order $`-N` uniformly in all $`z = -t`, $`t \ge 0`,
$`t = 0` included: the path of Balakrishnan's integral for the negative powers.

*On $`M`*, by
{forward (full := TauCeti.exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add)}`exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add`.
The spectral parameter is complex, so $`P - z` acts on the sections of the complexification
$`\mathbb{C} \otimes V`, through the complexification of $`P`
({name}`ContMDiffSection.complexifyLinearMap`). A section $`u` of $`\mathbb{C} \otimes V` is read in
the chart and the frame as the Schwartz function $`\varphi \cdot t(u \circ e^{-1})` with values in
$`\mathbb{C}^{\iota}` whose components are the frame coefficients of the real and imaginary parts of
$`u` ({name}`OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz`), and a function
$`h : \mathbb{R}^n \to \mathbb{C}^{\iota}` is pulled back through $`\theta` to the section of
$`\mathbb{C} \otimes V` whose real and imaginary parts have the frame coefficients
$`\theta \operatorname{Re} h` and $`\theta \operatorname{Im} h`
({name}`OpenPartialHomeomorph.sectionComplexCutoffPullback`). Since the real and imaginary parts of
$`\operatorname{Op}(p) w` are $`\theta` times the frame coefficients of $`P` applied to the real and
imaginary parts of the pullback of $`w`, and $`P` is local, the chart identity pulls back to $`M`
({name}`TauCeti.complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq`): with $`g` the
pullback through $`\theta` of
$`\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot t(u \circ e^{-1}))`,

$`P(g) - z g = (\varphi \circ e) u + (\text{the pullback through } \theta \text{ of } \operatorname{Op}(T(z)) (\psi \cdot t(u \circ e^{-1})))`,

where $`(\varphi \circ e) u` is the pullback through $`\theta` of the reading of $`u`, by
{name}`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`.

*On a compact manifold*, by
{forward (full := TauCeti.exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq)}`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`.
For finitely many charts $`e_i`, frames $`t_i` and cutoffs $`\varphi_i` whose readings
$`\varphi_i \circ e_i` add up to $`1`, the readings of $`u` pulled back and summed give back $`u`
({name}`TauCeti.sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz`), so the
sum of the local parametrices $`g_i` is a right parametrix of $`P - z`:

$`(P - z) \left(\sum_i g_i\right) = u + \sum_i \left(\text{the pullback through } \theta_i \text{ of } \operatorname{Op}(T_i(z)) (\psi_i \cdot t_i(u \circ e_i^{-1}))\right)`,

with remainder symbols $`T_i(z)` of order $`-N` bounded uniformly in $`z` on a neighbourhood of the
closed negative real axis. The extension of these operators to the Sobolev scale of the bundle is
not treated here.

## Main results

* {forward}`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`:
  Seeley's resolvent parametrix of $`P - z`, read in a chart and a frame, with remainder symbols
  bounded uniformly in $`z` on a neighbourhood of the closed negative real axis, $`z = 0` included.
* The same parametrix pulled back to the sections of $`\mathbb{C} \otimes V` on $`M`, in the
  namespace TauCeti:
  {forward (full := TauCeti.exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add)}`exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add`
* Seeley's resolvent parametrix of $`P - z` on the sections of $`\mathbb{C} \otimes V` over a
  compact manifold, in the namespace TauCeti:
  {forward (full := TauCeti.exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq)}`exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq`

## References

* R. T. Seeley, _Complex powers of an elliptic operator_, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* M. A. Shubin, _Pseudodifferential Operators and Spectral Theory_, second edition, Springer
  (2001), Chapter II, §9 and §11.
-/

public section

noncomputable section

open Bundle Filter Finset Set TopologicalSpace
open scoped ContDiff Manifold Topology Distributions SchwartzMap LineDeriv

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (t : Trivialization F (π F V)) [MemTrivializationAtlas t] (ht : e.source ⊆ t.baseSet)
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ F)
  {P : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ 2}

/-- The matrix of the compressions of `P` by `θ` to the chart `e`, in the frame `t` along the
basis `b` and the dual basis of coordinate functionals. -/
local notation "𝔭" θ => ClassicalSymbol.ofDifferentialOperatorMatrix fun i j ↦
  e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
    (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P

/-! ### The principal part in a chart -/

section Principal

variable (θ : 𝓓(⟨e.target, e.open_target⟩, ℝ))

/-- At a point {lean}`x` of the chart target, if the principal symbol of {lean}`P` at the covector
$`\xi \circ de` is $`q \cdot id`, the principal symbol of its matrix in the chart and the frame is
the scalar $`-\theta(x)^2 q` times the identity: the frame functionals are dual to the frame
vectors. -/
theorem coefficient_principal_sectionChartCompression_eq_smul
    {x : CoordinateSpace n} (hx : x ∈ e.target) {ξ : CoordinateSpace n} (hξ : ξ ≠ 0) {q : ℝ}
    (hq : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) (x := e.symm x)
      BoundarylessManifold.isInteriorPoint P ((innerSL ℝ ξ).comp
        (mfderiv 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) e (e.symm x))) =
      q • LinearMap.id) :
    (𝔭 θ).principal.coefficient (x, ξ) =
      ((-(θ x * θ x * q) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := by
  refine ContinuousLinearMap.ext fun u ↦ funext fun i ↦ ?_
  rw [ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_sectionChartCompression
    he θ θ t ht t ht P _ _ hx hξ u i, hq]
  have hy : e.symm x ∈ t.baseSet := ht (e.map_target hx)
  simp [Trivialization.continuousLinearMapAt_symmL t hy, Module.Basis.coord_apply,
    Finsupp.single_apply, Complex.I_sq, apply_ite (fun r : ℝ ↦ (r : ℂ)), ite_mul]

/-- *The principal part of {lean}`P` in a chart is uniformly of Laplace type near a compact set.*
Write the symbol of the matrix of compressions of {lean}`P` by {lean}`θ` as the differential symbol
of its coordinate expression $`\sum_{|\alpha| \le 2} c_\alpha \partial^\alpha`
({name}`TauCeti.ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol`).
If the principal symbol of {lean}`P` is a negative scalar over the chart source and $`\theta = 1` on
a compact set {lean}`K`, there are an open set $`U \supseteq K` and $`\mu > 0` such that at every
$`x \in U` the symbol of the summands of order $`2` is $`q \cdot id` for a real
$`q \ge \mu \|\xi\|^2`. This is the hypothesis of Seeley's parametrix of an operator of Laplace type
minus a spectral parameter
({name (full := TauCeti.ParameterSymbol.exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType)}`exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType`
in the namespace {name}`TauCeti.ParameterSymbol`). -/
private theorem exists_isOpen_differentialSymbol_eq_smul_sectionChartCompression
    {K : Set (CoordinateSpace n)} (hK : IsCompact K) (hKθ : ∀ x ∈ K, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    ∃ U : Set (CoordinateSpace n), IsOpen U ∧ K ⊆ U ∧ ∃ μ : ℝ, 0 < μ ∧ ∀ x ∈ U, ∀ ξ,
      ∃ q : ℝ, μ * ‖ξ‖ ^ 2 ≤ q ∧
        differentialSymbol {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2}
          ClassicalSymbol.coordinateWord (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
            e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
              (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P) (x, ξ) =
          (q : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := by
  have hKt : K ⊆ e.target := fun x hx ↦
    θ.tsupport_subset (subset_tsupport _ (by simp [hKθ x hx]))
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  -- At a point of the chart target and a nonzero frequency, the principal symbol is `-θ² q • id`
  -- with `q < 0` read from the principal symbol of `P` at the nonzero covector `ξ ∘ de`.
  have hscalar : ∀ x ∈ e.target, ∀ ξ, ξ ≠ 0 → ∃ q : ℝ, q < 0 ∧
      (𝔭 θ).principal.coefficient (x, ξ) =
        ((-(θ x * θ x * q) : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ) := fun x hx ξ hξ ↦ by
    have hcov := (innerSL_comp_mvfderiv_eq_zero_iff he₁ (e.map_target hx)).not.2 hξ
    obtain ⟨q, hq, hσ⟩ := hP _ (e.map_target hx) _ hcov
    exact ⟨q, hq, coefficient_principal_sectionChartCompression_eq_smul he t ht b θ hx hξ hσ⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · -- Without frame vectors every map of `ℂ^ι` is `q • id`.
    exact ⟨univ, isOpen_univ, subset_univ K, 1, one_pos, fun x _ ξ ↦
      ⟨1 * ‖ξ‖ ^ 2, le_rfl, Subsingleton.elim _ _⟩⟩
  -- The real part of the `(i₀, i₀)` entry of the principal symbol is `-θ² q`, positive on `K`.
  obtain ⟨U, hU, hKU, μ, hμ, hμU⟩ := (𝔭 θ).principal.exists_isOpen_mul_le_of_pos
    (Complex.reCLM.comp (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i₀).comp
      (ContinuousLinearMap.apply ℂ (ι → ℂ) (Pi.single i₀ 1))).restrictScalars ℝ)) hK
      fun x hx ξ hξ ↦ by
        obtain ⟨q, hq, hσ⟩ := hscalar x (hKt hx) ξ hξ
        simp [hσ, hKθ x hx, hq]
  refine ⟨U ∩ e.target, hU.inter e.open_target, subset_inter hKU hKt, μ, hμ, fun x hx ξ ↦ ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · -- At `ξ = 0` the summands of order `2` vanish.
    refine ⟨0, by simp, ?_⟩
    have h0 := differentialSymbol_smul_snd
      {α ∈ ClassicalSymbol.coordinateIndices n 2 | ∑ i, α i = 2} ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P)
      (d := 2) (fun α hα ↦ (mem_filter.1 hα).2) x 0 0
    rw [Complex.ofReal_zero, zero_smul ℂ (ContinuousLinearMap.id ℂ (ι → ℂ))]
    simpa using h0
  -- Elsewhere they make up the principal symbol.
  obtain ⟨q, -, hσ⟩ := hscalar x hx.2 ξ hξ
  have hle := hμU x hx.1 ξ hξ
  rw [← ClassicalSymbol.coefficient_principal_ofDifferentialOperatorMatrix_eq_differentialSymbol _
    hξ, hσ]
  refine ⟨_, ?_, rfl⟩
  simpa [hσ] using hle

end Principal

/-! ### Seeley's resolvent parametrix in a chart -/

open ParameterSymbol in
/-- *Seeley's resolvent parametrix of $`P - z` on a vector bundle, in a chart.* Let {lean}`P` be a
real differential operator of order at most $`2` on the smooth sections of {lean}`V` whose geometric
principal symbol is a negative scalar $`q \cdot id`, $`q < 0`, at every nonzero covector over the
source of a chart {lean}`e`, as for an operator of Laplace type. Let {lean}`t` be a trivialization
of {lean}`V` over the chart source, {lean}`b` a basis of the model fibre, and $`p` the matrix-valued
classical symbol of the compressions of {lean}`P` to the chart in the frame along {lean}`b` and its
dual basis, by a cutoff {lean}`θ`. Let {lean}`φ`, {lean}`ψ` be cutoffs in the chart target with
$`\psi = 1` near the support of {lean}`φ` and $`\theta = 1` on the support of {lean}`ψ`. Then there
are $`\mu > 0` and a differential operator
$`P' = \sum_{\alpha \in s'} b'_\alpha(x) \partial^{v'_\alpha}` of order at most $`2` on
$`\mathbb{R}^n` with values in the matrices on $`\mathbb{C}^{\iota}`, of Laplace type at every
position with principal symbol $`q(x, \xi) \cdot id`, $`q(x, \xi) \ge \mu \|\xi\|^2`, whose symbol
near the support of {lean}`ψ` is $`p`, with the following property. On every open set $`\Lambda` of
spectral parameters in a half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1` and
$`4 r_0 \le \mu`, which for $`r_0 > 0` is a neighbourhood of the closed negative real axis, the
leading term of the cut-off expansion of $`P' - z` is elliptic with parameter, and for every
$`N \ge 1` there are symbols $`T(z)` of order $`-N`, vanishing outside the support of {lean}`ψ`,
with seminorms bounded uniformly in $`z \in \Lambda`, such that for every $`z \in \Lambda` and all
Schwartz functions $`u` with values in $`\mathbb{C}^{\iota}`, with
$`w = \psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot u)`,

$`\operatorname{Op}(p) w - z w = \varphi \cdot u + \operatorname{Op}(T(z)) u`,

where $`B_n(z)` is the sum of the first $`N` terms of Seeley's parametrix of $`P' - z`
({name}`TauCeti.ParameterSymbol.expansionRightParametrix` of
{name}`TauCeti.ParameterSymbol.cutoffExpansion`). On {lean}`M`, the real and imaginary parts of
$`\operatorname{Op}(p) w` at $`x` are $`\theta(x)` times the frame coefficients at $`e^{-1} x` of
{lean}`P` applied to the sections whose frame coefficients in the chart are {lean}`θ` times the real
and imaginary parts of $`w`
({name (full := TauCeti.ClassicalSymbol.map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression)}`map_quantizeSchwartzValue_ofDifferentialOperatorMatrix_sectionChartCompression`
in the namespace {name}`TauCeti.ClassicalSymbol`). -/
theorem exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : (Fin n → ℕ) ⊕ Fin n → ℕ) (s' : Finset ((Fin n → ℕ) ⊕ Fin n))
      (v' : ∀ α, Fin (k' α) → CoordinateSpace n)
      (b' : (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
      (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = (𝔭 θ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u f w : 𝓢(CoordinateSpace n, ι → ℂ), (∀ x, f x = φ x • u x) →
            ⇑w = quantizeSchwartzValue (((ofSpatial
              (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                (ψ.contDiff.smul contDiff_const)).comp
                (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                  z).coefficient f →
            ∀ x, quantizeSchwartzValue (𝔭 θ).toSymbol.coefficient w x - z • w x =
              f x + quantizeSchwartzValue (T z).coefficient u x := by
  obtain ⟨U, hU, hψU, μ, hμ, hprin⟩ :=
    exists_isOpen_differentialSymbol_eq_smul_sectionChartCompression he t ht b θ
      ψ.hasCompactSupport.isCompact hθψ hP
  obtain ⟨k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_quantizeSchwartzValue_expansionRightParametrix_eq_add_of_laplaceType
      (ClassicalSymbol.coordinateIndices n 2) ClassicalSymbol.coordinateWord
      (ClassicalSymbol.coordinateCoeffMatrix fun i j ↦
        e.sectionChartCompressionDifferentialOperators he t ht t ht θ θ
          (LinearMap.toContinuousLinearMap (b.coord i)) (b j) 2 P)
      (fun α _ ↦ ClassicalSymbol.contDiff_coordinateCoeffMatrix _ α)
      (fun α hα ↦ (ClassicalSymbol.mem_coordinateIndices (α := α)).1 hα) hU hμ hprin
      φ.contDiff φ.hasCompactSupport ψ.contDiff ψ.hasCompactSupport hψU hφψ
  refine ⟨min μ 1, lt_min hμ one_pos, k', s', v', b', hb', hk', q, hq, hpq, ?_,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  · filter_upwards [heq] with x hx ξ
    rw [hx, ClassicalSymbol.coefficient_toSymbol_ofDifferentialOperatorMatrix_eq_differentialSymbol]
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ := hR hN
  refine ⟨T, hTψ, hTb, fun z hz u f w hf hw x ↦ ?_⟩
  rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialOperatorMatrix_eq_sum,
    hT z hz u f w hf hw x]

/-! ### Pulling functions on a chart back to sections of $`\mathbb{C} \otimes V` -/

section Complexification

open scoped TensorProduct

variable [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)]
  [∀ x, IsComplexificationTopology (V x)]

/-- The smooth sections of the complexification `ℂ ⊗ V`. -/
local notation "Γℂ" => Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯

open ParameterSymbol in
/-- *Seeley's resolvent parametrix of $`P - z` on a vector bundle, in a chart, on {lean}`M`.* Let
{lean}`P` be a real differential operator of order at most $`2` on the smooth sections of {lean}`V`
whose geometric principal symbol is a negative scalar $`q \cdot id`, $`q < 0`, at every nonzero
covector over the source of a chart {lean}`e`, and let {lean}`P` act on the sections of
$`\mathbb{C} \otimes V` by complexification. Let {lean}`t` be a trivialization of {lean}`V` over the
chart source, {lean}`b` a basis of the model fibre, {lean}`φ`, {lean}`ψ`, {lean}`θ` cutoffs in the
chart target with $`\psi = 1` near the support of {lean}`φ` and $`\theta = 1` on the support of
{lean}`ψ`. With the matrix operator $`P'` of Laplace type and the remainder symbols $`T(z)` of
{name}`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`, on every
open set $`\Lambda` of spectral parameters in a half plane $`\operatorname{Re} z \le r_0`,
$`8 r_0 \le 1`, $`4 r_0 \le \mu`, for every $`N \ge 1`, every $`z \in \Lambda` and every smooth
section $`u` of $`\mathbb{C} \otimes V`, with $`g` the pullback through {lean}`θ` of
$`\psi \cdot \operatorname{Op}(B_n(z)) (\varphi \cdot t(u \circ e^{-1}))`,

$`P(g) - z g = (\varphi \circ e) u + (\text{the pullback through } \theta \text{ of } \operatorname{Op}(T(z)) (\psi \cdot t(u \circ e^{-1})))`,

where $`B_n(z)` is the sum of the first $`N` terms of Seeley's parametrix of $`P' - z` and
$`(\varphi \circ e) u` is written as the pullback through {lean}`θ` of the reading
$`\varphi \cdot t(u \circ e^{-1})`, by
{name}`OpenPartialHomeomorph.sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz_apply`.
This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_expansionRightParametrix_sub_smul_eq_add`.
-/
theorem
    exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add
    {φ ψ θ : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hφψ : ∀ᶠ x in 𝓝ˢ (tsupport φ), ψ x = 1)
    (hθψ : ∀ x ∈ tsupport ψ, θ x = 1)
    (hP : ∀ y ∈ e.source, ∀ ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ, ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : (Fin n → ℕ) ⊕ Fin n → ℕ) (s' : Finset ((Fin n → ℕ) ⊕ Fin n))
      (v' : ∀ α, Fin (k' α) → CoordinateSpace n)
      (b' : (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ α ∈ s', ContDiff ℝ ∞ (b' α)) (hk' : ∀ α ∈ s', k' α ≤ 2)
      (q : CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ x ξ, μ * ‖ξ‖ ^ 2 ≤ q (x, ξ)) ∧
      (∀ x ξ, differentialSymbol {α ∈ s' | k' α = 2} v' b' (x, ξ) =
        (q (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ᶠ x in 𝓝ˢ (tsupport ψ), ∀ ξ,
        differentialSymbol s' v' b' (x, ξ) = (𝔭 θ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : (cutoffExpansion (Λ := Λ) s' v' b' hb' hk' 0).IsElliptic, ∀ {N : ℕ}, N ≠ 0 →
          ∃ T : ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N),
          (∀ z ∈ Λ, ∀ x ∉ tsupport ψ, ∀ ξ, (T z).coefficient (x, ξ) = 0) ∧
          (∀ K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T z))) ∧
          ∀ z ∈ Λ, ∀ u : Γℂ,
            ContMDiffSection.complexifyLinearMap P.val (e.sectionComplexCutoffPullback he t ht b θ
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (((ofSpatial
                (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                  (ψ.contDiff.smul contDiff_const)).comp
                  (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                    z).coefficient (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • e.sectionComplexCutoffPullback he t ht b θ
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue (((ofSpatial
                  (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
                    (ψ.contDiff.smul contDiff_const)).comp
                    (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol
                      z).coefficient (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            e.sectionComplexCutoffPullback he t ht b θ
                (ContMDiffMap.ofContDiff (e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u)
                  ((e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u).smooth ⊤)) +
              e.sectionComplexCutoffPullback he t ht b θ (ContMDiffMap.ofContDiff
                (quantizeSchwartzValue (T z).coefficient
                  (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  have hψφ : ∀ x ∈ tsupport φ, ψ x = 1 := fun x hx ↦ hφψ.self_of_nhdsSet x hx
  obtain ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, hR⟩ :=
    exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add he t ht b hφψ hθψ hP
  refine ⟨μ, hμ, k', s', v', b', hb', hk', q, hq, hpq, heq, fun h₁ h₂ Λ hΛ ↦ ?_⟩
  obtain ⟨he', hR⟩ := hR h₁ h₂ Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  obtain ⟨T, hTψ, hTb, hT⟩ := hR hN
  refine ⟨T, hTψ, hTb, fun z hz u ↦ ?_⟩
  -- The output `w = ψ · Op(Bₙ(z)) f` of the local parametrix, as a Schwartz function.
  set f := e.sectionComplexCutoffPushforwardSchwartz he t ht b φ u
  set Q := ((ofSpatial (fun x ↦ ψ x • ContinuousLinearMap.id ℂ (ι → ℂ))
    (ψ.contDiff.smul contDiff_const)).comp
      (expansionRightParametrix (cutoffExpansion s' v' b' hb' hk') he' N)).toSymbol z
  have hQ : Q.HasCompactSpatialSupport :=
    hasCompactSpatialSupport_toSymbol _ z ψ.hasCompactSupport.isCompact
      fun y hy ξ ↦ by simp [hz, image_eq_zero_of_notMem_tsupport hy]
  set w := (hQ.hasCompactSupport_quantizeSchwartzValue f).toSchwartzMap
    (Q.contDiff_quantizeSchwartzValue f)
  have hw : ⇑w = quantizeSchwartzValue Q.coefficient f :=
    funext fun y ↦ HasCompactSupport.toSchwartzMap_toFun _ _ y
  have hwψ : tsupport w ⊆ tsupport ψ :=
    tsupport_subset_of_eq_quantizeSchwartzValue_ofSpatial_comp ψ.contDiff _ z hw
  have hgw : ContMDiffMap.ofContDiff (quantizeSchwartzValue Q.coefficient f)
      (Symbol.contDiff_quantizeSchwartzValue _ _) = ContMDiffMap.ofContDiff w (w.smooth ⊤) := by
    ext y
    simp [hw]
  -- The local identity `Op(p) w - z w = f + Op(T(z)) (ψ · t(u ∘ e⁻¹))` in the chart.
  have hloc := hT z hz (e.sectionComplexCutoffPushforwardSchwartz he t ht b ψ u) f w
    (fun y ↦ funext fun j ↦ by
      simp only [f, OpenPartialHomeomorph.sectionComplexCutoffPushforwardSchwartz_apply,
        Pi.smul_apply, Complex.real_smul]
      by_cases hy : φ y = 0
      · simp [hy]
      · rw [hψφ y (subset_tsupport _ hy)]
        push_cast
        ring) hw
  rw [hgw, ← map_add]
  exact complexifyLinearMap_sectionComplexCutoffPullback_sub_smul_eq he t ht b hθψ hwψ
    fun x ↦ by simp [hloc x, ContMDiffMap.coe_ofContDiff]

open ParameterSymbol in
/-- *Seeley's resolvent parametrix of $`P - z` on a vector bundle over a compact manifold.* Let
{lean}`P` be a real differential operator of order at most $`2` on the smooth sections of {lean}`V`
whose geometric principal symbol is a negative scalar $`q \cdot id`, $`q < 0`, at every nonzero
covector, as for an operator of Laplace type such as $`1 + \nabla\cdot\nabla`, and let {lean}`P` act
on the sections of $`\mathbb{C} \otimes V` by complexification. Let $`\varphi_i` be finitely many
cutoffs in charts $`e_i`, over whose sources {lean}`V` has frames $`t_i`, such that the readings
$`\varphi_i \circ e_i` on {lean}`M` add up to $`1`, which forces {lean}`M` to be compact, let
$`\psi_i`, $`\theta_i` be cutoffs in the same charts with $`\psi_i = 1` near the support of
$`\varphi_i` and $`\theta_i = 1` on the support of $`\psi_i`, and let {lean}`b` be a basis of the
model fibre. Then there are $`\mu > 0` and, in each chart, the matrix operator $`P'_i` of Laplace
type of {name}`TauCeti.exists_sectionChartCompression_expansionRightParametrix_sub_smul_eq_add`,
with principal symbol at least $`\mu \|\xi\|^2`, such that on every open set $`\Lambda` of spectral
parameters in a half plane $`\operatorname{Re} z \le r_0` with $`8 r_0 \le 1` and $`4 r_0 \le \mu`,
for every $`N \ge 1`, the local Seeley parametrices add up to a right parametrix of $`P - z`: with
$`g_i` the pullback through $`\theta_i` of
$`\psi_i \cdot \operatorname{Op}(B_{n,i}(z)) (\varphi_i \cdot t_i(u \circ e_i^{-1}))`, $`B_{n,i}(z)`
the sum of the first $`N` terms of Seeley's parametrix of $`P'_i - z`,

$`(P - z) \left(\sum_i g_i\right) = u + \sum_i \left(\text{the pullback through } \theta_i \text{ of } \operatorname{Op}(T_i(z)) (\psi_i \cdot t_i(u \circ e_i^{-1}))\right)`

for every $`z \in \Lambda` and every smooth section $`u` of $`\mathbb{C} \otimes V`, with remainder
symbols $`T_i(z)` of order $`-N` vanishing outside the support of $`\psi_i`, whose seminorms are
bounded uniformly in $`z \in \Lambda`. For $`r_0 > 0` the set $`\Lambda` can be a neighbourhood of
the closed negative real axis, $`z = 0` included, the path of Balakrishnan's integral for the
negative powers. This is the bundle form of
{name (scope := "TauCeti.Analysis.Pseudodifferential.Manifold.ResolventParametrix.Basic")}`TauCeti.exists_complexifyLinearMap_sum_expansionRightParametrix_sub_smul_eq_add`.
-/
theorem
    exists_complexifyLinearMap_sum_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq
    (hP : ∀ (y : M) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace n) y →L[ℝ] ℝ), ζ ≠ 0 →
      ∃ q : ℝ, q < 0 ∧ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint P ζ = q • LinearMap.id)
    {κ : Type*} [Fintype κ] {e : κ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (t : κ → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
    (ht : ∀ i, (e i).source ⊆ (t i).baseSet)
    {φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
    (hφ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (φ i) 1 x = 1)
    (hφψ : ∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (φ i)), ψ i x = 1)
    (hθψ : ∀ i, ∀ x ∈ tsupport (ψ i), θ i x = 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∃ (k' : κ → (Fin n → ℕ) ⊕ Fin n → ℕ)
      (s' : κ → Finset ((Fin n → ℕ) ⊕ Fin n)) (v' : ∀ i α, Fin (k' i α) → CoordinateSpace n)
      (b' : κ → (Fin n → ℕ) ⊕ Fin n → CoordinateSpace n → (ι → ℂ) →L[ℂ] (ι → ℂ))
      (hb' : ∀ i, ∀ α ∈ s' i, ContDiff ℝ ∞ (b' i α)) (hk' : ∀ i, ∀ α ∈ s' i, k' i α ≤ 2)
      (q : κ → CoordinateSpace n × CoordinateSpace n → ℝ),
      (∀ i x ξ, μ * ‖ξ‖ ^ 2 ≤ q i (x, ξ)) ∧
      (∀ i x ξ, differentialSymbol {α ∈ s' i | k' i α = 2} (v' i) (b' i) (x, ξ) =
        (q i (x, ξ) : ℂ) • ContinuousLinearMap.id ℂ (ι → ℂ)) ∧
      (∀ i, ∀ᶠ x in 𝓝ˢ (tsupport (ψ i)), ∀ ξ, differentialSymbol (s' i) (v' i) (b' i) (x, ξ) =
        (ClassicalSymbol.ofDifferentialOperatorMatrix fun j l ↦
          (e i).sectionChartCompressionDifferentialOperators (he i) (t i) (ht i) (t i) (ht i)
            (θ i) (θ i) (LinearMap.toContinuousLinearMap (b.coord j)) (b l) 2 P
          ).toSymbol.coefficient (x, ξ)) ∧
      ∀ {r₀ : ℝ}, 8 * r₀ ≤ 1 → 4 * r₀ ≤ μ → ∀ Λ : Opens ℂ, (∀ z ∈ Λ, z.re ≤ r₀) →
        ∃ he' : ∀ i, (cutoffExpansion (Λ := Λ) (s' i) (v' i) (b' i) (hb' i) (hk' i) 0).IsElliptic,
          ∀ {N : ℕ}, N ≠ 0 → ∃ T : κ → ℂ → Symbol n (ι → ℂ) (ι → ℂ) (-N),
          (∀ i, ∀ z ∈ Λ, ∀ x ∉ tsupport (ψ i), ∀ ξ, (T i z).coefficient (x, ξ) = 0) ∧
          (∀ i K α β, BddAbove (Set.range fun z : Λ ↦ Symbol.seminorm K α β (T i z))) ∧
          ∀ z ∈ Λ, ∀ u : Γℂ,
            ContMDiffSection.complexifyLinearMap P.val (∑ i, (e i).sectionComplexCutoffPullback
              (he i) (t i) (ht i) b (θ i) (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                (((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
                  ((ψ i).contDiff.smul contDiff_const)).comp
                  (expansionRightParametrix (cutoffExpansion (s' i) (v' i) (b' i) (hb' i) (hk' i))
                    (he' i) N)).toSymbol z).coefficient
                ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _))) -
              z • ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
                (ContMDiffMap.ofContDiff (quantizeSchwartzValue
                  (((ofSpatial (fun x ↦ ψ i x • ContinuousLinearMap.id ℂ (ι → ℂ))
                    ((ψ i).contDiff.smul contDiff_const)).comp
                    (expansionRightParametrix (cutoffExpansion (s' i) (v' i) (b' i) (hb' i)
                      (hk' i)) (he' i) N)).toSymbol z).coefficient
                  ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (φ i) u))
                  (Symbol.contDiff_quantizeSchwartzValue _ _)) =
            u + ∑ i, (e i).sectionComplexCutoffPullback (he i) (t i) (ht i) b (θ i)
              (ContMDiffMap.ofContDiff (quantizeSchwartzValue (T i z).coefficient
                ((e i).sectionComplexCutoffPushforwardSchwartz (he i) (t i) (ht i) b (ψ i) u))
                (Symbol.contDiff_quantizeSchwartzValue _ _)) := by
  choose μ hμ k' s' v' b' hb' hk' q hq hpq heq hR using fun i ↦
    exists_complexifyLinearMap_sectionComplexCutoffPullback_expansionRightParametrix_sub_smul_eq_add
      (he i) (t i) (ht i) b (hφψ i) (hθψ i) (fun y _ ↦ hP y)
  -- A common lower bound `μ₀ = (1 + ∑ᵢ μᵢ⁻¹)⁻¹` of the constants of the charts.
  have hsum : 0 ≤ ∑ i, (μ i)⁻¹ := Finset.sum_nonneg fun i _ ↦ (inv_pos.2 (hμ i)).le
  have hle (i : κ) : (1 + ∑ i, (μ i)⁻¹)⁻¹ ≤ μ i := inv_le_of_inv_le₀ (hμ i) <| by
    linarith [Finset.single_le_sum (f := fun i ↦ (μ i)⁻¹) (fun j _ ↦ (inv_pos.2 (hμ j)).le)
      (Finset.mem_univ i)]
  refine ⟨(1 + ∑ i, (μ i)⁻¹)⁻¹, inv_pos.2 (by linarith), k', s', v', b', hb', hk', q,
    fun i x ξ ↦ (mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _)).trans (hq i x ξ), hpq, heq,
    fun h₁ h₂ Λ hΛ ↦ ?_⟩
  choose he' hR using fun i ↦ hR i h₁ (h₂.trans (hle i)) Λ hΛ
  refine ⟨he', fun {N} hN ↦ ?_⟩
  choose T hTψ hTb hT using fun i ↦ hR i hN
  refine ⟨T, hTψ, hTb, fun z hz u ↦ ?_⟩
  -- Sum the identities of the charts; the readings `φᵢ ∘ eᵢ` add up to `1`.
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  simp_rw [hT _ z hz u]
  rw [Finset.sum_add_distrib,
    sum_sectionComplexCutoffPullback_sectionComplexCutoffPushforwardSchwartz b he t ht hφ
      fun i x hx ↦ hθψ i x (subset_tsupport _ (by
        rw [Function.mem_support, (hφψ i).self_of_nhdsSet x hx]
        exact one_ne_zero))]

end Complexification

end TauCeti
