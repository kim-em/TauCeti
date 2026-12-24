/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ChartChange
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.ClosedCurve
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Glue
import scripts.DocRoles

set_option doc.verso true

/-!
# The normal model structure on a line bundle given by bundle charts

Let $`C` be an embedded pseudoholomorphic curve in an almost complex four-manifold, with complex
normal line $`N_C` and real normal Cauchy–Riemann operator $`D_C`. Over a holomorphic chart $`z` of
$`C` and in a frame of $`N_C` with fibre coordinate $`w`, the operator reads
$`D_C(s) = \partial\operatorname{bar}(s) + \nu s + \mu \operatorname{conj}(s)`, and the linear
normal model of $`C` is $`\mathbb{C} \times \mathbb{C}` with the almost complex structure $`J_N`
$`=` {name}`TauCeti.normalModelStructure` applied to $`\nu` and $`\mu`, whose holomorphic graphs are
the solutions of $`D_C` ({name}`TauCeti.isJHolomorphicAt_graph_normalModelStructure_iff`). Taubes's
limits of Seiberg–Witten solutions concentrating along $`C` are $`J_N`-holomorphic cycles in the
total space of $`N_C`, so $`J_N` is needed there as one almost complex structure on the whole total
space, not only chart by chart. This file assembles it.

The total space is a manifold $`N` modelled on $`\mathbb{C} \times \mathbb{C}`, given with *bundle
charts*: maps $`q i : \mathbb{C} \times \mathbb{C} \to N`, smooth local diffeomorphisms on open sets
$`W(i)`, whose images cover $`N`, and which change as the charts of a complex line bundle do.
Wherever $`q(i, p) = q(j, p')`, near $`p'` the chart $`q(j)` is $`q(i)` composed with a change of
chart

$`T(z', w') = (\varphi(z'), g(z') \cdot w')`,

with $`\varphi` a change of base coordinate, complex differentiable at the base point of $`p'`, and
$`g` a change of frame, and the coefficients $`\nu i`, $`\mu i` of the operator read in the charts
obey the transformation law of the $`(0,1)`-form coefficients of a real Cauchy–Riemann operator,

$`g(\nu_j) - \partial\operatorname{bar}(g) = \operatorname{conj}(\varphi', \nu_i \circ \varphi, g)`,
$`g \mu_j = \operatorname{conj}(\varphi') (\mu_i \circ \varphi) \operatorname{conj}(g)`,

at the base point of $`p'` ({forward}`TauCeti.IsNormalModelAtlas`). By the chart-change criterion
{name}`TauCeti.isJHolomorphicAt_prodMk_mul_normalModelStructure_iff` the change of chart $`T` is
then holomorphic from $`J_N(\nu_j, \mu_j)` to $`J_N(\nu_i, \mu_i)`, so the model structures in the
charts are compatible, and they glue ({name}`TauCeti.SmoothAlmostComplexStructure.glue`) to the
*normal model structure* {forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure` on $`N`:

* every bundle chart is pseudoholomorphic on $`W(i)`, from $`J_N(\nu_i, \mu_i)` to the normal model
  structure ({forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure_apply_mfderiv`,
  {forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_smoothNormalModelStructure`), and this
  characterizes it ({forward}`TauCeti.IsNormalModelAtlas.eq_smoothNormalModelStructure_iff`);
* a differentiable map $`u` into the chart $`q(i)` is a curve for the normal model structure exactly
  when $`u` is a curve for $`J_N(\nu_i, \mu_i)`
  ({forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_comp_iff`). In particular a section
  written in the chart $`q(i)` as $`z \mapsto q(i, (z, s(z)))` has holomorphic graph exactly where
  $`\partial\operatorname{bar}(s) + \nu_i s + \mu_i \operatorname{conj}(s) = 0`
  ({forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_graph_iff`).

The trivial line $`\mathbb{C} \times \mathbb{C}` with the single chart {name}`id` is such an atlas
for any smooth coefficients ({forward}`TauCeti.isNormalModelAtlas_id`), and its normal model
structure is $`J_N(\nu, \mu)` itself
({forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure_id`). For $`\nu = \mu = 0` in every
chart the transformation law says that $`g` is holomorphic: the charts are those of a holomorphic
line bundle. The identification of the normal bundle of an embedded curve with a manifold carrying
such charts, and of $`\nu i`, $`\mu i` with the coefficients of its normal operator, is not treated
here.

## Main definitions

* {forward}`TauCeti.IsNormalModelAtlas`: the bundle charts of a line bundle together with the
  coefficients of a real Cauchy–Riemann operator read in them.
* {forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure`: the normal model structure
  $`J_N` on the total space.

## Main results

* {forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure_apply_mfderiv`,
  {forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_smoothNormalModelStructure`,
  {forward}`TauCeti.IsNormalModelAtlas.eq_smoothNormalModelStructure_iff`: the bundle charts are
  pseudoholomorphic, and this characterizes the normal model structure.
* {forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_comp_iff`: curves through a chart.
* {forward}`TauCeti.IsNormalModelAtlas.isPseudoholomorphicAt_graph_iff`: holomorphic graphs are the
  solutions of the normal operator, read in a chart.
* {forward}`TauCeti.isNormalModelAtlas_id`,
  {forward}`TauCeti.IsNormalModelAtlas.smoothNormalModelStructure_id`: the trivial line.

## References

* C. H. Taubes, _SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves_,
  J. Amer. Math. Soc. 9 (1996), 845–918.
* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition,
  Section 3.1 (the linearized operator in local coordinates and frames).
-/

public noncomputable section

open Complex ComplexConjugate Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {ι N : Type*} [TopologicalSpace N] [ChartedSpace (ℂ × ℂ) N]

/-- *Bundle charts of a line bundle with the coefficients of a real Cauchy–Riemann operator.* The
maps $`q i : \mathbb{C} \times \mathbb{C} \to N` are smooth local diffeomorphisms on open sets
$`W(i)` whose images cover {lean}`N`. Wherever two of them meet, $`q(i, p) = q(j, p')`, near $`p'`
the chart $`q(j)` is $`q(i)` composed with a change of chart
$`(z', w') \mapsto (\varphi(z'), g(z') w')` sending $`p'` to $`p`, with $`\varphi` complex
differentiable and $`g` real differentiable at the base point $`z'` of $`p'`, and the smooth
coefficients {lean}`ν`, {lean}`μ` read in the two charts obey the transformation law of the
coefficients of $`\partial\operatorname{bar}(s) + \nu s + \mu \operatorname{conj}(s)` at $`z'`:

$`g(\nu_j) - \partial\operatorname{bar}(g) = \operatorname{conj}(\varphi', \nu_i \circ \varphi, g)`,
$`g \mu_j = \operatorname{conj}(\varphi') (\mu_i \circ \varphi) \operatorname{conj}(g)`. -/
structure IsNormalModelAtlas (q : ι → ℂ × ℂ → N) (W : ι → Set (ℂ × ℂ)) (ν μ : ι → ℂ → ℂ) :
    Prop where
  /-- The domains of the charts are open. -/
  isOpen : ∀ i, IsOpen (W i)
  /-- Each chart is a smooth local diffeomorphism on its domain. -/
  isLocalDiffeomorphOn : ∀ i, IsLocalDiffeomorphOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (q i) (W i)
  /-- The images of the domains cover {lean}`N`. -/
  exists_mem : ∀ y, ∃ i, ∃ p ∈ W i, q i p = y
  /-- The coefficients read in each chart are smooth. -/
  contDiff_coeff : ∀ i, ContDiff ℝ ∞ (ν i) ∧ ContDiff ℝ ∞ (μ i)
  /-- The charts change by $`(z', w') \mapsto (\varphi(z'), g(z') w')`, and the coefficients by the
  transformation law of the coefficients of a real Cauchy–Riemann operator. -/
  exists_chart_change : ∀ ⦃i j : ι⦄ ⦃p p' : ℂ × ℂ⦄, p ∈ W i → p' ∈ W j → q i p = q j p' →
    ∃ (φ g : ℂ → ℂ) (φ' : ℂ), HasDerivAt φ φ' p'.1 ∧ DifferentiableAt ℝ g p'.1 ∧
      (φ p'.1, g p'.1 * p'.2) = p ∧
      (fun p'' : ℂ × ℂ ↦ q i (φ p''.1, g p''.1 * p''.2)) =ᶠ[𝓝 p'] q j ∧
      g p'.1 * ν j p'.1 - conjWirtingerDeriv g p'.1 1 = conj φ' * ν i (φ p'.1) * g p'.1 ∧
      g p'.1 * μ j p'.1 = conj φ' * μ i (φ p'.1) * conj (g p'.1)

namespace IsNormalModelAtlas

variable {q : ι → ℂ × ℂ → N} {W : ι → Set (ℂ × ℂ)} {ν μ : ι → ℂ → ℂ}
  (h : IsNormalModelAtlas q W ν μ)

/-- The model structure $`J_N(\nu_i, \mu_i)` of the chart {lean}`i`, as a smooth almost complex
structure on $`\mathbb{C} \times \mathbb{C}`. -/
abbrev chartStructure (i : ι) : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  smoothNormalModelStructure (h.contDiff_coeff i).1 (h.contDiff_coeff i).2

/-- The pointwise structures of the chart model are the normal model structures. -/
theorem almostComplexStructureAt_chartStructure (i : ι) :
    (h.chartStructure i).almostComplexStructureAt = normalModelStructure (ν i) (μ i) :=
  funext (almostComplexStructureAt_smoothNormalModelStructure _ _)

/-- The changes of chart are holomorphic between the chart models, so the model structures are
compatible with the identifications made by the charts. -/
theorem mfderiv_apply_chartStructure_eq ⦃i j : ι⦄ ⦃p p' : ℂ × ℂ⦄ (hp : p ∈ W i) (hp' : p' ∈ W j)
    (hpp' : q i p = q j p') (v v' : ℂ × ℂ)
    (hvv' : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q i) p v =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q j) p' v') :
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q i) p (h.chartStructure i p v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q j) p' (h.chartStructure j p' v') := by
  obtain ⟨φ, g, φ', hφ, hg, rfl, hqT, hν, hμ⟩ := h.exists_chart_change hp hp' hpp'
  have hqi := h.isLocalDiffeomorphOn i ⟨_, hp⟩
  -- The change of chart is holomorphic from `J_N(ν_j, μ_j)` to `J_N(ν_i, μ_i)` at `p'`.
  have hT : IsPseudoholomorphicAt (h.chartStructure j) (h.chartStructure i)
      (fun p'' : ℂ × ℂ ↦ (φ p''.1, g p''.1 * p''.2)) p' := by
    rw [isPseudoholomorphicAt_iff_isJHolomorphicAt, h.almostComplexStructureAt_chartStructure,
      h.almostComplexStructureAt_chartStructure]
    refine (isJHolomorphicAt_prodMk_mul_normalModelStructure_iff hφ hg p'.2).2 ?_
    rw [map_mul]
    linear_combination p'.2 * hν + conj p'.2 * hμ
  exact SmoothAlmostComplexStructure.mfderiv_apply_eq_of_eventuallyEq_comp _ _ hqT hT
    (hqi.mdifferentiableAt (by simp)) (hqi.isInvertible_mfderiv (by simp)).injective v v' hvv'

variable [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ N]

/-- *The normal model structure* on the total space {lean}`N`: the almost complex structure glued
from the model structures $`J_N(\nu_i, \mu_i)` of the bundle charts. It is characterized by the
bundle charts being pseudoholomorphic
({forward}`TauCeti.IsNormalModelAtlas.eq_smoothNormalModelStructure_iff`). -/
def smoothNormalModelStructure : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) N :=
  SmoothAlmostComplexStructure.glue (M := fun _ : ι ↦ ℂ × ℂ) W h.isLocalDiffeomorphOn h.exists_mem
    h.chartStructure (fun _ _ _ _ hp hp' hpp' v v' hvv' ↦
      h.mfderiv_apply_chartStructure_eq hp hp' hpp' v v' hvv') h.isOpen

/-- The differentials of the bundle charts are complex linear from $`J_N(\nu_i, \mu_i)` to the
normal model structure. -/
@[simp]
theorem smoothNormalModelStructure_apply_mfderiv {i : ι} {p : ℂ × ℂ} (hp : p ∈ W i) (v : ℂ × ℂ) :
    h.smoothNormalModelStructure (q i p) (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q i) p v) =
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (q i) p (normalModelStructure (ν i) (μ i) p v) := by
  rw [← smoothNormalModelStructure_apply (h.contDiff_coeff i).1 (h.contDiff_coeff i).2]
  exact SmoothAlmostComplexStructure.glue_apply_mfderiv (M := fun _ : ι ↦ ℂ × ℂ) _ _ _ _ _ _ hp v

/-- *The bundle charts are pseudoholomorphic*: on {lean}`W i` the chart {lean}`q i` is
pseudoholomorphic from $`J_N(\nu_i, \mu_i)` to the normal model structure. -/
theorem isPseudoholomorphicAt_smoothNormalModelStructure {i : ι} {p : ℂ × ℂ} (hp : p ∈ W i) :
    IsPseudoholomorphicAt (h.chartStructure i) h.smoothNormalModelStructure (q i) p :=
  SmoothAlmostComplexStructure.isPseudoholomorphicAt_glue (M := fun _ : ι ↦ ℂ × ℂ) _ _ _ _ _ _ hp

/-- The normal model structure is the only almost complex structure on {lean}`N` for which every
bundle chart $`q(i)` is pseudoholomorphic on $`W(i)` from $`J_N(\nu_i, \mu_i)`. -/
theorem eq_smoothNormalModelStructure_iff (K : SmoothAlmostComplexStructure 𝓘(ℝ, ℂ × ℂ) N) :
    K = h.smoothNormalModelStructure ↔
      ∀ (i : ι) (p : ℂ × ℂ), p ∈ W i → IsPseudoholomorphicAt (h.chartStructure i) K (q i) p :=
  SmoothAlmostComplexStructure.eq_glue_iff_isPseudoholomorphicAt (M := fun _ : ι ↦ ℂ × ℂ) _ _ _ _
    _ _ K

variable {E' H' C : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace C] [ChartedSpace H' C] [IsManifold I' ∞ C]

/-- *Curves through a bundle chart.* A map {lean}`u` into $`\mathbb{C} \times \mathbb{C}`,
differentiable at {lean}`c` with {lean}`u c` in {lean}`W i`, followed by the chart {lean}`q i`, is
pseudoholomorphic at {lean}`c` for the normal model structure exactly when {lean}`u` is
pseudoholomorphic at {lean}`c` for $`J_N(\nu_i, \mu_i)`. -/
theorem isPseudoholomorphicAt_comp_iff {j : SmoothAlmostComplexStructure I' C} {u : C → ℂ × ℂ}
    {c : C} {i : ι} (hu : MDifferentiableAt I' 𝓘(ℝ, ℂ × ℂ) u c) (hc : u c ∈ W i) :
    IsPseudoholomorphicAt j h.smoothNormalModelStructure (q i ∘ u) c ↔
      IsPseudoholomorphicAt j (h.chartStructure i) u c := by
  have hqi := h.isLocalDiffeomorphOn i ⟨_, hc⟩
  refine ⟨fun hqu ↦ hqu.of_comp (h.isPseudoholomorphicAt_smoothNormalModelStructure hc)
    (hqi.isInvertible_mfderiv (by simp)).injective hu, fun hu' ↦ ?_⟩
  exact (h.isPseudoholomorphicAt_smoothNormalModelStructure hc).comp hu'

/-- *Holomorphic graphs are the solutions of the normal operator.* Let {lean}`s` be real
differentiable at {lean}`z`, with {lean}`(z, s z)` in {lean}`W i`. The section written in the chart
{lean}`q i` as {lean}`fun y ↦ q i (y, s y)` is pseudoholomorphic at {lean}`z`, for the standard
structure on $`\mathbb{C}` and the normal model structure, exactly when
$`\partial\operatorname{bar}(s) + \nu_i s + \mu_i \operatorname{conj}(s) = 0` at {lean}`z`. -/
theorem isPseudoholomorphicAt_graph_iff {s : ℂ → ℂ} {z : ℂ} {i : ι}
    (hs : DifferentiableAt ℝ s z) (hz : (z, s z) ∈ W i) :
    IsPseudoholomorphicAt (AlmostComplexStructure.ofComplexModule ℂ).constSmooth
        h.smoothNormalModelStructure (fun y ↦ q i (y, s y)) z ↔
      conjWirtingerDeriv s z 1 + ν i z * s z + μ i z * conj (s z) = 0 := by
  have hgraph : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun y ↦ (y, s y)) z :=
    (differentiableAt_id.prodMk hs).mdifferentiableAt
  have hstd : (AlmostComplexStructure.ofComplexModule ℂ).constSmooth.almostComplexStructureAt =
      fun _ ↦ AlmostComplexStructure.ofComplexModule ℂ :=
    funext (AlmostComplexStructure.constSmooth_almostComplexStructureAt _)
  rw [← Function.comp_def, h.isPseudoholomorphicAt_comp_iff hgraph hz,
    isPseudoholomorphicAt_iff_isJHolomorphicAt, hstd, h.almostComplexStructureAt_chartStructure,
    isJHolomorphicAt_graph_normalModelStructure_iff]
  exact and_iff_right hs

end IsNormalModelAtlas

/-! ### The trivial line -/

section Trivial

variable {ν μ : ℂ → ℂ} (hν : ContDiff ℝ ∞ ν) (hμ : ContDiff ℝ ∞ μ)

include hν hμ in
/-- The trivial line $`\mathbb{C} \times \mathbb{C}`, with the single bundle chart {name}`id` and
coefficients {lean}`ν`, {lean}`μ`. -/
theorem isNormalModelAtlas_id :
    IsNormalModelAtlas (fun _ : Unit ↦ (id : ℂ × ℂ → ℂ × ℂ)) (fun _ ↦ Set.univ) (fun _ ↦ ν)
      (fun _ ↦ μ) where
  isOpen _ := isOpen_univ
  isLocalDiffeomorphOn _ :=
    (Diffeomorph.refl 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _
  exists_mem y := ⟨(), y, trivial, rfl⟩
  contDiff_coeff _ := ⟨hν, hμ⟩
  exists_chart_change _ _ p p' _ _ hpp' := by
    refine ⟨id, fun _ ↦ 1, 1, hasDerivAt_id _, differentiableAt_const _, ?_, ?_, ?_, ?_⟩
    · simpa using hpp'.symm
    · exact .of_forall fun p'' ↦ by simp
    · simp
    · simp

/-- On the trivial line the normal model structure is $`J_N(\nu, \mu)`. -/
theorem IsNormalModelAtlas.smoothNormalModelStructure_id :
    (isNormalModelAtlas_id hν hμ).smoothNormalModelStructure =
      TauCeti.smoothNormalModelStructure hν hμ :=
  (((isNormalModelAtlas_id hν hμ).eq_smoothNormalModelStructure_iff _).2 fun _ p _ ↦
    isPseudoholomorphicAt_id _ p).symm

end Trivial

end TauCeti
