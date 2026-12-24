/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.HasGroupoid
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import scripts.DocRoles

set_option doc.verso true

/-!
# Maximal atlases under structomorphisms and diffeomorphisms

A $`G`-structomorphism $`e : M \to M'` pulls the charts of the maximal $`G`-atlas of $`M'` back to
charts of the maximal $`G`-atlas of $`M`: for $`\varphi` in the maximal atlas of $`M'`, the chart
$`e \gg \varphi` is in the maximal atlas of $`M` ({forward}`Structomorph.trans_mem_maximalAtlas`).
The same holds for a $`C^n` diffeomorphism and the maximal $`C^m` atlases, $`m \le n`. So the charts
of the two maximal atlases correspond, with the same targets and inverses related by $`e`
({forward}`Structomorph.exists_mem_maximalAtlas_symm_eq_comp`,
{forward}`Diffeomorph.exists_mem_maximalAtlas_comp_symm_eq`,
{forward}`Diffeomorph.exists_mem_maximalAtlas_symm_eq_comp`): anything defined by testing every
chart of a maximal atlas is invariant under structomorphisms and diffeomorphisms.

## Main results

* {forward}`Structomorph.ofMemGroupoid`: a homeomorphism of the model space in $`G` as a
  structomorphism.
* {forward}`Structomorph.symm_toHomeomorph`: the homeomorphism underlying the inverse
  structomorphism.
* {forward}`Structomorph.symm_trans_trans_mem_of_mem_maximalAtlas`: read in a chart of $`M` and a
  chart of the maximal atlas of $`M'`, a structomorphism is in $`G`.
* {forward}`Structomorph.trans_mem_maximalAtlas`: the pullback $`e \gg \varphi` of a chart of the
  maximal atlas.
* {forward}`Homeomorph.writtenInExtChartAt_eq`: read in the preferred extended charts, a
  homeomorphism is $`(\operatorname{chartAt}(x))^{-1} \gg h \gg \operatorname{chartAt}(h(x))` read
  in the model; for a structomorphism this is a member of $`G`.
* {forward}`Structomorph.contMDiff`, {forward}`Structomorph.toDiffeomorph`: a structomorphism of a
  groupoid of $`C^n` maps is a $`C^n` diffeomorphism.
* {forward}`Structomorph.exists_mem_maximalAtlas_symm_eq_comp`,
  {forward}`Diffeomorph.exists_mem_maximalAtlas_comp_symm_eq`,
  {forward}`Diffeomorph.exists_mem_maximalAtlas_symm_eq_comp`: corresponding charts of the two
  maximal atlases.
-/

public section

open Set OpenPartialHomeomorph
open scoped Manifold Topology

namespace Structomorph

variable {H : Type*} [TopologicalSpace H] {G : StructureGroupoid H}
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H M']

/-- A homeomorphism of the model space whose open partial homeomorphism is in {lean}`G` is a
{lean}`G`-structomorphism of the model space, with its single chart. -/
def ofMemGroupoid (h : H ≃ₜ H) (hh : h.toOpenPartialHomeomorph ∈ G) :
    Structomorph G H H where
  toHomeomorph := h
  mem_groupoid c c' hc hc' := by
    rw [chartedSpaceSelf_atlas] at hc hc'
    subst hc hc'
    simpa using hh

/-- The homeomorphism underlying {lean}`Structomorph.ofMemGroupoid h hh` is {lean}`h`. -/
@[simp]
theorem ofMemGroupoid_toHomeomorph (h : H ≃ₜ H) (hh : h.toOpenPartialHomeomorph ∈ G) :
    (ofMemGroupoid h hh).toHomeomorph = h :=
  (rfl)

/-- The homeomorphism underlying the inverse of a structomorphism is the inverse homeomorphism. -/
@[simp]
theorem symm_toHomeomorph (e : Structomorph G M M') : e.symm.toHomeomorph = e.toHomeomorph.symm :=
  rfl

/-- Read in a chart {lean}`c` of the atlas of {lean}`M` and a chart {lean}`φ` of the maximal
{lean}`G`-atlas of {lean}`M'`, a {lean}`G`-structomorphism $`e : M \to M'` is in {lean}`G`: near
each point it is {lean}`e` read in {lean}`c` and a chart $`g` of {lean}`M'`, followed by the
coordinate change $`g^{-1} \gg \varphi`. -/
theorem symm_trans_trans_mem_of_mem_maximalAtlas (e : Structomorph G M M')
    {c : OpenPartialHomeomorph M H} (hc : c ∈ atlas H M) {φ : OpenPartialHomeomorph M' H}
    (hφ : φ ∈ G.maximalAtlas M') :
    c.symm ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ φ ∈ G := by
  refine G.locality fun x hx ↦ ?_
  let f := e.toHomeomorph.toOpenPartialHomeomorph
  let g := chartAt H ((c.symm ≫ₕ f) x)
  let s := (c.symm ≫ₕ f).source ∩ (c.symm ≫ₕ f) ⁻¹' g.source
  have hs : IsOpen s :=
    (c.symm ≫ₕ f).continuousOn_toFun.isOpen_inter_preimage (open_source _) (open_source _)
  have hxs : x ∈ s := by
    refine ⟨?_, mem_chart_source H _⟩
    simp only [f, trans_source, preimage_univ, inter_univ,
      Homeomorph.toOpenPartialHomeomorph_source]
    rw [trans_source] at hx
    exact hx.1
  refine ⟨s, hs, hxs, ?_⟩
  have hA : (c.symm ≫ₕ f ≫ₕ g) ≫ₕ g.symm ≫ₕ φ ∈ G :=
    G.trans (e.mem_groupoid c g hc (chart_mem_atlas H _)) (hφ g (chart_mem_atlas H _)).2
  have heq : (c.symm ≫ₕ f ≫ₕ g) ≫ₕ g.symm ≫ₕ φ ≈ (c.symm ≫ₕ f ≫ₕ φ).restr s := calc
    _ ≈ c.symm ≫ₕ f ≫ₕ (g ≫ₕ g.symm) ≫ₕ φ := by simp only [trans_assoc, _root_.refl]
    _ ≈ c.symm ≫ₕ f ≫ₕ ofSet g.source g.open_source ≫ₕ φ :=
      EqOnSource.trans' (_root_.refl _) (EqOnSource.trans' (_root_.refl _)
        (EqOnSource.trans' (self_trans_symm g) (_root_.refl _)))
    _ ≈ ((c.symm ≫ₕ f) ≫ₕ ofSet g.source g.open_source) ≫ₕ φ := by
      simp only [trans_assoc, _root_.refl]
    _ ≈ (c.symm ≫ₕ f).restr s ≫ₕ φ := by rw [trans_of_set']
    _ ≈ ((c.symm ≫ₕ f) ≫ₕ φ).restr s := by rw [restr_trans]
    _ ≈ (c.symm ≫ₕ f ≫ₕ φ).restr s := by simp only [trans_assoc, _root_.refl]
  exact G.mem_of_eqOnSource hA (Setoid.symm heq)

/-- *Pulling back charts of the maximal atlas.* For a {lean}`G`-structomorphism $`e : M \to M'` and
a chart {lean}`φ` of the maximal {lean}`G`-atlas of {lean}`M'`, the chart $`e \gg \varphi` is in the
maximal {lean}`G`-atlas of {lean}`M`. -/
theorem trans_mem_maximalAtlas (e : Structomorph G M M') {φ : OpenPartialHomeomorph M' H}
    (hφ : φ ∈ G.maximalAtlas M') :
    e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ φ ∈ G.maximalAtlas M := by
  intro c hc
  have h := e.symm_trans_trans_mem_of_mem_maximalAtlas hc hφ
  refine ⟨?_, h⟩
  have h' := G.symm h
  rwa [trans_symm_eq_symm_trans_symm, symm_symm] at h'

/-- *Corresponding charts.* For a {lean}`G`-structomorphism $`e : M \to M'`, every chart {lean}`φ'`
of the maximal {lean}`G`-atlas of {lean}`M` corresponds to a chart $`\varphi` of the maximal
{lean}`G`-atlas of {lean}`M'`, namely $`e^{-1} \gg \varphi'`, with the same target and with
$`\varphi^{-1} = e \circ \varphi'^{-1}`. -/
theorem exists_mem_maximalAtlas_symm_eq_comp (e : Structomorph G M M')
    {φ' : OpenPartialHomeomorph M H} (hφ' : φ' ∈ G.maximalAtlas M) :
    ∃ φ ∈ G.maximalAtlas M', φ.target = φ'.target ∧ φ.symm = e.toHomeomorph ∘ φ'.symm := by
  refine ⟨_, e.symm.trans_mem_maximalAtlas hφ', ?_, ?_⟩
  · rw [trans_target]
    exact inter_univ _
  · simp [coe_trans_symm]

end Structomorph

/-! ### Structomorphisms of a groupoid of $`C^n` maps are $`C^n` diffeomorphisms -/

namespace Structomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : StructureGroupoid H}
  {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace H M] [ChartedSpace H M']
  {n : WithTop ℕ∞}

/-- Read in the extended preferred charts at {lean}`x` and {lean}`h x`, a homeomorphism {lean}`h` is
the open partial homeomorphism
$`(\operatorname{chartAt}(H, x))^{-1} \gg h \gg \operatorname{chartAt}(H, h(x))` of the model read
in the model vector space.
-/
theorem _root_.Homeomorph.writtenInExtChartAt_eq (h : M ≃ₜ M') (x : M) :
    writtenInExtChartAt I I x h =
      I ∘ ((chartAt H x).symm ≫ₕ h.toOpenPartialHomeomorph ≫ₕ chartAt H (h x)) ∘ I.symm := by
  funext y
  simp [writtenInExtChartAt, extChartAt]

/-- A {lean}`G`-structomorphism is $`C^n` when {lean}`G` consists of $`C^n` maps: read in the
preferred charts it is a member of {lean}`G`. -/
theorem contMDiff (hG : G ≤ contDiffGroupoid n I) (e : Structomorph G M M') :
    ContMDiff I I n e.toHomeomorph := by
  intro x
  rw [contMDiffAt_iff, ← writtenInExtChartAt, e.toHomeomorph.writtenInExtChartAt_eq, extChartAt_coe,
    Function.comp_apply]
  refine ⟨e.continuous.continuousAt, ?_⟩
  set c := chartAt H x
  set c' := chartAt H (e.toHomeomorph x)
  set f := c.symm ≫ₕ e.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c'
  obtain ⟨hf, -⟩ := hG (e.mem_groupoid c c' (chart_mem_atlas H x) (chart_mem_atlas H _))
  have hx : c x ∈ f.source := by
    simp [f, c, c', mem_chart_source]
  have hmem : I.symm ⁻¹' f.source ∈ 𝓝 (I (c x)) :=
    (f.open_source.preimage I.continuous_symm).mem_nhds (by rwa [mem_preimage, I.left_inv])
  exact (hf _ ⟨by rwa [mem_preimage, I.left_inv], mem_range_self _⟩).mono_of_mem_nhdsWithin
    (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds hmem) self_mem_nhdsWithin)

/-- A {lean}`G`-structomorphism as a $`C^n` diffeomorphism, when {lean}`G` consists of $`C^n` maps.
-/
def toDiffeomorph (hG : G ≤ contDiffGroupoid n I) (e : Structomorph G M M') :
    M ≃ₘ^n⟮I, I⟯ M' where
  toEquiv := e.toHomeomorph.toEquiv
  contMDiff_toFun := e.contMDiff hG
  contMDiff_invFun := e.symm.contMDiff hG

/-- The diffeomorphism underlying a structomorphism is the structomorphism. -/
@[simp]
theorem coe_toDiffeomorph (hG : G ≤ contDiffGroupoid n I) (e : Structomorph G M M') :
    ⇑(e.toDiffeomorph hG) = e.toHomeomorph :=
  (rfl)

end Structomorph

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {m n : WithTop ℕ∞}

/-- A chart {lean}`φ` of the maximal $`C^m` atlas of {lean}`N` pulls back along a $`C^n`
diffeomorphism $`f : M \to N`, for $`m \le n`, to a chart $`\varphi'` of the maximal $`C^m` atlas of
{lean}`M` with the same target and with $`f \circ \varphi'^{-1} = \varphi^{-1}`, namely
$`f \gg \varphi`. -/
theorem exists_mem_maximalAtlas_comp_symm_eq [IsManifold I m M] (f : M ≃ₘ^n⟮I, I⟯ N)
    (hmn : m ≤ n) {φ : OpenPartialHomeomorph N H} (hφ : φ ∈ IsManifold.maximalAtlas I m N) :
    ∃ φ' ∈ IsManifold.maximalAtlas I m M, φ'.target = φ.target ∧ f ∘ φ'.symm = φ.symm := by
  have hΦ : (f.toPartialDiffeomorph.ofLE hmn).toOpenPartialHomeomorph =
      f.toHomeomorph.toOpenPartialHomeomorph := by
    ext x <;> simp
  have hφ' := (f.toPartialDiffeomorph.ofLE hmn).trans_mem_maximalAtlas hφ
  rw [hΦ] at hφ'
  refine ⟨_, hφ', ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_target]
    exact inter_univ _
  · rw [OpenPartialHomeomorph.coe_trans_symm]
    funext z
    exact f.apply_symm_apply _

/-- A chart {lean}`φ'` of the maximal $`C^m` atlas of {lean}`M` corresponds, for a $`C^n`
diffeomorphism $`f : M \to N` with $`m \le n`, to a chart $`\varphi` of the maximal $`C^m` atlas of
{lean}`N` with the same target and with $`\varphi^{-1} = f \circ \varphi'^{-1}`, namely
$`f^{-1} \gg \varphi'`. -/
theorem exists_mem_maximalAtlas_symm_eq_comp [IsManifold I m N] (f : M ≃ₘ^n⟮I, I⟯ N)
    (hmn : m ≤ n) {φ' : OpenPartialHomeomorph M H} (hφ' : φ' ∈ IsManifold.maximalAtlas I m M) :
    ∃ φ ∈ IsManifold.maximalAtlas I m N, φ.target = φ'.target ∧ φ.symm = f ∘ φ'.symm := by
  obtain ⟨φ, hφ, htarget, hcomp⟩ := f.symm.exists_mem_maximalAtlas_comp_symm_eq hmn hφ'
  refine ⟨φ, hφ, htarget, ?_⟩
  rw [← hcomp]
  funext z
  exact (f.apply_symm_apply _).symm

end Diffeomorph
