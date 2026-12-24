/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import scripts.DocRoles

set_option doc.verso true

/-!
# Charts of a subset cut out by the range of a model with corners

Let $`J` be a model with corners on a space $`E'`, with model space $`H'`, and let $`e` be a chart
of a space $`M` with values in $`E'`. Let $`s` be a subset of $`M` such that, on the source of $`e`,
a point lies in $`s` exactly when $`e` reads it in the range of $`J`. Then $`e` restricts to a chart
{forward}`OpenPartialHomeomorph.rangeChart` of $`s` with values in $`H'`. For the quadrant model
$`\mathcal{R}c(n)`, whose range is $`\{z \mid \forall i,\ 0 \le z(i)\}`, this is how a domain cut
out by finitely many transverse inequalities becomes a manifold with corners. The half-space charts
{name (scope := "TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart")}`OpenPartialHomeomorph.halfSpaceChart`
of regular domains are the special case of the half-space model $`\mathcal{R}\partial (n + 1)`.

The transition maps between such charts are the transition maps of the ambient charts, restricted to
the range of $`J` ({forward}`OpenPartialHomeomorph.contDiffOn_rangeChart_symm_trans`). So if the
ambient charts are $`C^m` maps of $`M` into $`E'` with $`C^m` inverses, a charted space on $`s` all
of whose charts are their range restrictions is a $`C^m` manifold modelled on $`J`
({forward}`TauCeti.isManifold_of_forall_mem_atlas_rangeChart`), and the inclusion $`s \to M` is
$`C^m` ({forward}`TauCeti.contMDiff_subtypeVal_of_forall_mem_atlas_rangeChart`). No compatibility of
the ambient charts with an atlas of $`M` is needed beyond their smoothness.

## Main declarations

* {forward}`OpenPartialHomeomorph.rangeChart`, with its source, target, apply and inverse laws, and
  {forward}`OpenPartialHomeomorph.contDiffOn_rangeChart_symm_trans`.
* {forward}`TauCeti.isManifold_of_forall_mem_atlas_rangeChart`: an atlas of range restrictions of
  charts that are $`C^m` with $`C^m` inverses makes $`s` a $`C^m` manifold modelled on $`J`.
* {forward}`TauCeti.contMDiff_subtypeVal_of_forall_mem_atlas_rangeChart`: for such an atlas the
  inclusion $`s \to M` is $`C^m`.
* {forward}`TauCeti.exists_eventuallyEq_extChartAt_of_forall_mem_atlas_rangeChart`: near a point of
  $`s`, an ambient chart reads $`s` through the extended chart of $`s` there.

## References

* J. M. Lee, _Introduction to Smooth Manifolds_, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 16, manifolds with corners.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

variable {𝕜 E' H' M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H'] [TopologicalSpace M] {J : ModelWithCorners 𝕜 E' H'}
  {e : OpenPartialHomeomorph M E'} {s : Set M}

/-- Points of the target of {lean}`e` in the range of {lean}`J` come from {lean}`s`. -/
private theorem symm_mem_of_range (he : ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range J) {z : H'}
    (hz : J z ∈ e.target) : e.symm (J z) ∈ s :=
  (he _ (e.map_target hz)).2 (by rw [e.right_inv hz]; exact mem_range_self z)

/-- Points of {lean}`s` are read by {lean}`e` in the range of {lean}`J`. -/
private theorem apply_symm_apply_range (he : ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range J) {w : M}
    (hw : w ∈ e.source) (hws : w ∈ s) : J (J.symm (e w)) = e w :=
  J.right_inv ((he w hw).1 hws)

private theorem leftInvOn_symm (J : ModelWithCorners 𝕜 E' H') (t : Set E') :
    LeftInvOn J.symm J (J ⁻¹' t) :=
  fun z _ ↦ J.left_inv z

variable (J e) in
/-- A chart {lean}`e` with values in {lean}`E'` restricts to a chart of a set {lean}`s` with values
in the model space {lean}`H'` of a model with corners {lean}`J` when, on the source of {lean}`e`, a
point lies in {lean}`s` exactly when {lean}`e` reads it in the range of {lean}`J`. The proof
{lean}`hs` that {lean}`s` is nonempty supplies the junk value of the inverse off the target. -/
noncomputable def rangeChart (he : ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range J) (hs : Nonempty s) :
    OpenPartialHomeomorph s H' :=
  e.subtypeCoord s hs J J.symm (symm_mem_of_range he) (apply_symm_apply_range he)
    (leftInvOn_symm J _) J.continuous J.continuous_symm.continuousOn

variable (he : ∀ w ∈ e.source, w ∈ s ↔ e w ∈ range J)

/-- The source of the range chart is the part of {lean}`s` in the source of {lean}`e`. -/
@[simp]
theorem rangeChart_source (hs : Nonempty s) :
    (e.rangeChart J he hs).source = Subtype.val ⁻¹' e.source := by
  unfold rangeChart
  exact subtypeCoord_source ..

/-- The target of the range chart is the part of the model space that {lean}`J` sends into the
target of {lean}`e`. -/
@[simp]
theorem rangeChart_target (hs : Nonempty s) : (e.rangeChart J he hs).target = J ⁻¹' e.target := by
  unfold rangeChart
  exact subtypeCoord_target ..

/-- On its source, the range chart, followed by {lean}`J`, reads a point through {lean}`e`. -/
theorem rangeChart_apply (hs : Nonempty s) {w : s} (hw : (w : M) ∈ e.source) :
    J (e.rangeChart J he hs w) = e w :=
  subtypeCoord_parametrization_apply _ _ _ _ _ _ _ _ _ _ (by simpa [rangeChart_source] using hw)

/-- On its target, the inverse range chart is the inverse of {lean}`e` after {lean}`J`. -/
theorem coe_rangeChart_symm_apply (hs : Nonempty s) {z : H'} (hz : J z ∈ e.target) :
    ((e.rangeChart J he hs).symm z : M) = e.symm (J z) := by
  unfold rangeChart
  exact coe_subtypeCoord_symm_apply _ _ _ _ _ (symm_mem_of_range he)
    (apply_symm_apply_range he) _ _ _ hz

/-- The transition maps between range charts are those of the ambient charts, restricted to the
range of {lean}`J`. In particular they are $`C^m` when the ambient transition maps are. -/
theorem contDiffOn_rangeChart_symm_trans {m : ℕ∞ω} {e₁ e₂ : OpenPartialHomeomorph M E'}
    (he₁ : ∀ w ∈ e₁.source, w ∈ s ↔ e₁ w ∈ range J)
    (he₂ : ∀ w ∈ e₂.source, w ∈ s ↔ e₂ w ∈ range J) (hs₁ hs₂ : Nonempty s)
    (h : ContDiffOn 𝕜 m (e₂ ∘ e₁.symm) (e₁.symm ≫ₕ e₂).source) :
    ContDiffOn 𝕜 m (J ∘ (e₁.rangeChart J he₁ hs₁).symm ≫ₕ e₂.rangeChart J he₂ hs₂ ∘ J.symm)
      (J.symm ⁻¹' ((e₁.rangeChart J he₁ hs₁).symm ≫ₕ e₂.rangeChart J he₂ hs₂).source ∩
        range J) := by
  -- On the range of `J`, the transition map is the ambient one.
  have key : ∀ v ∈ J.symm ⁻¹' ((e₁.rangeChart J he₁ hs₁).symm ≫ₕ
      e₂.rangeChart J he₂ hs₂).source ∩ range J,
      v ∈ (e₁.symm ≫ₕ e₂).source ∧ (J ∘ (e₁.rangeChart J he₁ hs₁).symm ≫ₕ
        e₂.rangeChart J he₂ hs₂ ∘ J.symm) v = (e₂ ∘ e₁.symm) v := by
    rintro v ⟨⟨hv₁, hv₂⟩, hv⟩
    have hv' : J (J.symm v) = v := J.right_inv hv
    simp only [symm_symm] at hv₁ hv₂
    rw [rangeChart_target, mem_preimage, hv'] at hv₁
    have hsymm : ((e₁.rangeChart J he₁ hs₁).symm (J.symm v) : M) = e₁.symm v := by
      rw [coe_rangeChart_symm_apply he₁ hs₁ (by rwa [hv']), hv']
    rw [mem_preimage, rangeChart_source, mem_preimage, hsymm] at hv₂
    refine ⟨⟨hv₁, hv₂⟩, ?_⟩
    simp only [comp_apply, coe_trans]
    rw [rangeChart_apply he₂ hs₂ (by rwa [hsymm]), hsymm]
  exact (h.mono fun v hv ↦ (key v hv).1).congr fun v hv ↦ (key v hv).2

end OpenPartialHomeomorph

namespace TauCeti

open OpenPartialHomeomorph

variable {𝕜 E H E' H' M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M]
  [ChartedSpace H M] {m : ℕ∞ω} {s : Set M} [ChartedSpace H' s]

/-- *Manifolds cut out by the range of a model.* A charted space on a subset {lean}`s` of a $`C^m`
manifold {lean}`M`, modelled on a model with corners {lean}`J` on {lean}`E'`, all of whose charts
are range restrictions {name}`OpenPartialHomeomorph.rangeChart` of charts of {lean}`M` with values
in {lean}`E'` that are $`C^m` with $`C^m` inverses, is a $`C^m` manifold. -/
theorem isManifold_of_forall_mem_atlas_rangeChart
    (h : ∀ e ∈ atlas H' s, ∃ (e' : OpenPartialHomeomorph M E')
      (he' : ∀ w ∈ e'.source, w ∈ s ↔ e' w ∈ range J) (hs : Nonempty s),
      ContMDiffOn I 𝓘(𝕜, E') m e' e'.source ∧ ContMDiffOn 𝓘(𝕜, E') I m e'.symm e'.target ∧
        e = e'.rangeChart J he' hs) :
    IsManifold J m s := by
  refine isManifold_of_contDiffOn _ _ _ fun e₁ e₂ h₁ h₂ ↦ ?_
  obtain ⟨_, he₁, hs₁, -, hsymm₁, rfl⟩ := h e₁ h₁
  obtain ⟨_, he₂, hs₂, hc₂, -, rfl⟩ := h e₂ h₂
  exact contDiffOn_rangeChart_symm_trans he₁ he₂ hs₁ hs₂
    (contDiffOn_comp_symm_of_contMDiffOn hsymm₁ hc₂)

/-- Near a point {lean}`x` of {lean}`s`, the chart $`e` whose range restriction is the preferred
chart at {lean}`x` reads the points of {lean}`s` through the extended preferred chart. -/
theorem exists_eventuallyEq_extChartAt_of_forall_mem_atlas_rangeChart
    (h : ∀ e ∈ atlas H' s, ∃ (e' : OpenPartialHomeomorph M E')
      (he' : ∀ w ∈ e'.source, w ∈ s ↔ e' w ∈ range J) (hs : Nonempty s),
      ContMDiffOn I 𝓘(𝕜, E') m e' e'.source ∧ ContMDiffOn 𝓘(𝕜, E') I m e'.symm e'.target ∧
        e = e'.rangeChart J he' hs) (x : s) :
    ∃ e : OpenPartialHomeomorph M E',
      ContMDiffOn I 𝓘(𝕜, E') m e e.source ∧ ContMDiffOn 𝓘(𝕜, E') I m e.symm e.target ∧
        (x : M) ∈ e.source ∧ (e ∘ Subtype.val : s → E') =ᶠ[nhds x] extChartAt J x := by
  obtain ⟨e, he, hne, hc, hs, hx⟩ := h _ (chart_mem_atlas H' x)
  have hsource (w : s) (hw : w ∈ (chartAt H' x).source) : (w : M) ∈ e.source := by
    rwa [hx, rangeChart_source] at hw
  refine ⟨e, hc, hs, hsource x (mem_chart_source H' x), ?_⟩
  filter_upwards [chart_source_mem_nhds H' x] with w hw
  rw [comp_apply, extChartAt_coe, comp_apply, hx, rangeChart_apply he hne (hsource w hw)]

/-- *The inclusion of a domain cut out by the range of a model is smooth.* Under the hypotheses
of {name}`TauCeti.isManifold_of_forall_mem_atlas_rangeChart`, the inclusion $`s \to M` is $`C^m`. -/
theorem contMDiff_subtypeVal_of_forall_mem_atlas_rangeChart
    (h : ∀ e ∈ atlas H' s, ∃ (e' : OpenPartialHomeomorph M E')
      (he' : ∀ w ∈ e'.source, w ∈ s ↔ e' w ∈ range J) (hs : Nonempty s),
      ContMDiffOn I 𝓘(𝕜, E') m e' e'.source ∧ ContMDiffOn 𝓘(𝕜, E') I m e'.symm e'.target ∧
        e = e'.rangeChart J he' hs) :
    ContMDiff J I m (Subtype.val : s → M) := by
  intro x
  obtain ⟨e, -, hs, hx, heq⟩ := exists_eventuallyEq_extChartAt_of_forall_mem_atlas_rangeChart h x
  -- Near `x`, the inclusion is the inverse of `e` after the extended chart of `s` at `x`.
  have hval : (Subtype.val : s → M) =ᶠ[nhds x] e.symm ∘ extChartAt J x := by
    filter_upwards [heq, continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds hx)] with w hw hw'
    rw [comp_apply, ← hw, comp_apply, e.left_inv hw']
  have hxt : extChartAt J x x ∈ e.target := by
    rw [← heq.eq_of_nhds]
    exact e.map_source hx
  exact ((hs.contMDiffAt (e.open_target.mem_nhds hxt)).comp x
    (contMDiffAt_extChartAt (I := J))).congr_of_eventuallyEq hval

end TauCeti
