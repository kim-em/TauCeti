/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMap
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The domain of a smooth map read in two charts

Let $`f : X \to Y` be a $`C^n` map of manifolds, and let $`c : X \to E` and $`c' : Y \to E'` be open
partial homeomorphisms into the model spaces, such as charts. The coordinate expression
$`c' \circ f \circ c^{-1}` of $`f` is defined on the open set
{forward}`ContMDiffMap.chartPreimage` (applied to $`f`, $`c` and $`c'`) of the points $`z` of the
target of $`c` such that $`f(c^{-1}(z))` lies in the source of $`c'`. When
$`c^{-1}` and $`c'` are $`C^n`, so is the coordinate expression on this set
({forward}`ContMDiffMap.contDiffOn_chartPreimage`). For a second map $`g : Y \to Z` and a chart
$`c''` of $`Z`, the coordinate expression of $`g \circ f` is the composite of those of $`f` and $`g`
where they are defined ({forward}`ContMDiffMap.eqOn_comp_chartPreimage`,
{forward}`ContMDiffMap.mapsTo_chartPreimage_inf_chartPreimage_comp`). Operations on distributions
along $`f`, such as pushforward and pullback, are read in charts through it.
-/

public section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffMap

variable {E H X E' H' Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y] {n : ℕ∞ω}

/-- The open set of the points of the target of {lean}`c` that $`f \circ c^{-1}` maps into the
source of {lean}`c'`: the domain of the coordinate expression $`c' \circ f \circ c^{-1}` of
{lean}`f`. -/
def chartPreimage (f : C^n⟮I, X; J, Y⟯) (c : OpenPartialHomeomorph X E)
    (c' : OpenPartialHomeomorph Y E') : Opens E :=
  ⟨c.target ∩ c.symm ⁻¹' (f ⁻¹' c'.source),
    c.isOpen_inter_preimage_symm (c'.open_source.preimage f.contMDiff.continuous)⟩

variable (f : C^n⟮I, X; J, Y⟯) {c : OpenPartialHomeomorph X E} {c' : OpenPartialHomeomorph Y E'}

@[simp]
theorem mem_chartPreimage {z : E} :
    z ∈ f.chartPreimage c c' ↔ z ∈ c.target ∧ f (c.symm z) ∈ c'.source :=
  Iff.rfl

theorem chartPreimage_le : f.chartPreimage c c' ≤ ⟨c.target, c.open_target⟩ :=
  fun _ hz ↦ hz.1

/-- A point {lean}`x` of the source of {lean}`c` with {lean}`f x` in the source of {lean}`c'` is
read in {lean}`c` as a point of {lean}`f.chartPreimage c c'`. -/
theorem map_mem_chartPreimage {x : X} (hx : x ∈ c.source) (hfx : f x ∈ c'.source) :
    c x ∈ f.chartPreimage c c' :=
  ⟨c.map_source hx, by rwa [mem_preimage, mem_preimage, c.left_inv hx]⟩

/-- The coordinate expression $`c' \circ f \circ c^{-1}` maps {lean}`f.chartPreimage c c'` into the
target of {lean}`c'`. -/
theorem mapsTo_chartPreimage :
    MapsTo (c' ∘ f ∘ c.symm) (f.chartPreimage c c') (⟨c'.target, c'.open_target⟩ : Opens E') :=
  fun _ hz ↦ c'.map_source hz.2

/-- The coordinate expression $`c' \circ f \circ c^{-1}` of {lean}`f` is $`C^n` on
{lean}`f.chartPreimage c c'` when $`c^{-1}` and {lean}`c'` are. -/
theorem contDiffOn_chartPreimage (hcs : ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target)
    (hc' : ContMDiffOn J 𝓘(ℝ, E') n c' c'.source) :
    ContDiffOn ℝ n (c' ∘ f ∘ c.symm) (f.chartPreimage c c') := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hc'.comp (f.contMDiff.comp_contMDiffOn (hcs.mono fun _ hz ↦ hz.1)) fun _ hz ↦ hz.2

section ChangeOfCharts

variable {c₁ : OpenPartialHomeomorph X E} {c₁' : OpenPartialHomeomorph Y E'} {B : Set E}

/-- *Coordinate expressions under changes of charts.* On a set {lean}`B` of points of the source of
the transition $`\sigma = c \circ c_1^{-1}` where $`\kappa_1 = c_1' \circ f \circ c_1^{-1}` is
defined, the coordinate expression $`\kappa = c' \circ f \circ c^{-1}` satisfies
$`\kappa \circ \sigma = \tau \circ \kappa_1` for the transition $`\tau = c' \circ c_1'^{-1}`. -/
theorem eqOn_comp_symm_trans (hB : B ⊆ (c₁.symm.trans c).source)
    (hBW : B ⊆ f.chartPreimage c₁ c₁') :
    EqOn ((c' ∘ f ∘ c.symm) ∘ (c₁.symm.trans c)) ((c₁'.symm.trans c') ∘ (c₁' ∘ f ∘ c₁.symm)) B :=
  fun z hz ↦ by
    simp only [Function.comp_apply, OpenPartialHomeomorph.trans_apply,
      c.left_inv ((OpenPartialHomeomorph.trans_source _ _).subset (hB hz)).2,
      c₁'.left_inv ((f.mem_chartPreimage).1 (hBW hz)).2]

/-- If moreover $`\sigma = c \circ c_1^{-1}` maps {lean}`B` into the domain of
$`\kappa = c' \circ f \circ c^{-1}`, then $`\kappa_1 = c_1' \circ f \circ c_1^{-1}` maps {lean}`B`
into the source of the transition $`\tau = c' \circ c_1'^{-1}`. -/
theorem mapsTo_symm_trans_source (hB : B ⊆ (c₁.symm.trans c).source)
    (hBW : B ⊆ f.chartPreimage c₁ c₁') (hBσ : MapsTo (c₁.symm.trans c) B (f.chartPreimage c c')) :
    MapsTo (c₁' ∘ f ∘ c₁.symm) B (c₁'.symm.trans c').source := fun z hz ↦ by
  have hzc := ((OpenPartialHomeomorph.trans_source _ _).subset (hB hz)).2
  have hfz := ((f.mem_chartPreimage).1 (hBσ hz)).2
  have hfz₁ := ((f.mem_chartPreimage).1 (hBW hz)).2
  rw [OpenPartialHomeomorph.trans_apply, c.left_inv hzc] at hfz
  refine (OpenPartialHomeomorph.trans_source _ _).symm.subset ⟨c₁'.map_source hfz₁, ?_⟩
  simpa [c₁'.left_inv hfz₁] using hfz

end ChangeOfCharts

section Comp

variable {E'' H'' Z : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace Z] [ChartedSpace H'' Z]
  (g : C^n⟮J, Y; K, Z⟯) {c'' : OpenPartialHomeomorph Z E''}

/-- *Coordinate expressions of a composite.* On the domain of $`\kappa_f = c' \circ f \circ c^{-1}`,
the coordinate expression $`c'' \circ (g \circ f) \circ c^{-1}` of $`g \circ f` is the composite of
$`\kappa_f` and the coordinate expression $`\kappa_g = c'' \circ g \circ c'^{-1}` of {lean}`g`. -/
theorem eqOn_comp_chartPreimage :
    EqOn ((c'' ∘ g ∘ c'.symm) ∘ (c' ∘ f ∘ c.symm)) (c'' ∘ g.comp f ∘ c.symm)
      (f.chartPreimage c c') :=
  fun z hz ↦ by simp [c'.left_inv ((f.mem_chartPreimage).1 hz).2]

/-- Where the coordinate expressions of {lean}`f` and of $`g \circ f` are both defined, the
coordinate expression $`c' \circ f \circ c^{-1}` of {lean}`f` takes values in the domain of the
coordinate expression $`c'' \circ g \circ c'^{-1}` of {lean}`g`. -/
theorem mapsTo_chartPreimage_inf_chartPreimage_comp :
    MapsTo (c' ∘ f ∘ c.symm) (f.chartPreimage c c' ⊓ (g.comp f).chartPreimage c c'')
      (g.chartPreimage c' c'') := by
  rintro z ⟨hzf, hzgf⟩
  have hfz := ((f.mem_chartPreimage).1 hzf).2
  refine (g.mem_chartPreimage).2 ⟨c'.map_source hfz, ?_⟩
  simpa [c'.left_inv hfz] using (((g.comp f).mem_chartPreimage).1 hzgf).2

end Comp

end ContMDiffMap
