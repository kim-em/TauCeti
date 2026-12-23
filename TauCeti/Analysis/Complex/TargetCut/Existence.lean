/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.TargetCut
public import TauCeti.LinearAlgebra.AffineSpace.MarkingStabilizer
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import TauCeti.Analysis.Calculus.FDeriv.CountableLevels
import TauCeti.Analysis.Calculus.Sard.EqualDimension
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Separation.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Existence of stabilizing target cuts

A sphere component $`u : \mathbb{C} \to M` of a pseudoholomorphic curve with a single special point
at $`\infty` is stabilized by the full preimage $`u^{-1}(D)` of a _target cut_ $`D`, a closed set of
the target that $`u` meets transversally at each point of $`u^{-1}(D)`
({name}`TauCeti.IsTransverseCutAt`). That preimage is finite
({name}`TauCeti.finite_preimage_of_isTransverseCutAt`), and as soon as it has two points the
isotropy of $`u` is finite ({name}`TauCeti.card_markedIsotropy_dvd_factorial`). This file proves
that such cuts exist for every component of rank two somewhere, that is, with a point $`z_0` at
which the derivative of $`u` is injective. For a pseudoholomorphic map the derivative is complex
linear, so it is injective wherever it is nonzero: every nonconstant pseudoholomorphic sphere has
rank two somewhere.

Let $`M` be a finite-dimensional Hausdorff $`C^1` manifold, possibly with boundary or corners, and
let $`u : \mathbb{C} \to M` be $`C^1` with injective derivative at $`z_0`. For every point $`y`,
every $`n` and every $`\varepsilon > 0` there is a closed set $`D \subseteq M`, not containing $`y`,
which $`u` meets transversally at every point of $`u^{-1}(D)` and which $`u` meets in at least $`n`
points within $`\varepsilon` of $`z_0`
({forward}`TauCeti.exists_isTransverseCutAt_of_injective_mfderiv`). When $`u` has a limit $`y` at
$`\infty` the full preimage of such a cut is finite, and with $`n = 2` it stabilizes $`u`: its
points together with $`\infty` make the sphere stable, and the isotropy of $`u` is finite
({forward}`TauCeti.exists_isTransverseCutAt_finite_nontrivial_preimage`,
{forward}`TauCeti.finite_markedIsotropy_of_injective_mfderiv`).

The cut lies in one chart $`\varphi = \operatorname{extChartAt}(I, u(z_0))` of $`M` around $`u z_0`.
Choose a real linear map $`\mathcal{l} : E \to \mathbb{C}` which is a left inverse of the derivative
of $`\varphi \circ u` at $`z_0`, so that $`f = \mathcal{l} \circ \varphi \circ u` is a local
diffeomorphism of $`\mathbb{C}` near $`z_0`. For a finite set $`C` of values and a radius $`r` the
cut is the image under $`\varphi^{-1}` of the compact set of points $`v` of the chart with
$`\|v - \varphi (u z_0)\| \le r` and $`\mathcal{l} v \in C`. Three choices make it a transverse cut.

* *Regular values.* By Sard's theorem in equal dimensions
  ({name}`TauCeti.dense_setOf_forall_surjective_fderiv`) the values of $`f` at whose preimages $`f`
  has surjective, hence invertible, derivative are dense. Since $`f` maps neighbourhoods of $`z_0`
  onto neighbourhoods of $`f z_0` ({name}`HasStrictFDerivAt.map_nhds_eq_of_equiv`), there are $`n`
  such values taken by $`f` close to $`z_0`; they are the set $`C`. Near a point of $`u^{-1}(D)` the
  cut is then the zero set of $`\mathcal{l} \circ \varphi - c` for one $`c \in C`, and $`f - c` has
  invertible derivative there.
* *The radius.* The points of $`u^{-1}(D)` must not lie on the boundary sphere
  $`\|v - \varphi (u z_0)\| = r`, where the cut is not cut out by a single equation. The candidates
  for such points are isolated, since $`f` has invertible derivative there, hence countably many
  ({name}`TauCeti.countable_of_forall_injective_fderiv`), so all but countably many radii avoid
  them.
* *The point $`y`.* If $`y \ne u z_0`, the radius is small enough that the inverse of the chart does
  not take the value $`y` on the closed ball around $`\varphi(u(z_0))`. If $`y = u z_0`, the set
  $`C` avoids $`f z_0`, so the only point $`\varphi(u(z_0))` of the chart sent to $`y` is not on the
  cut.

No properness of $`u` and no limit at $`\infty` is needed for the existence of the cut; the limit
only enters the finiteness of the full preimage.

## Main results

* {forward}`TauCeti.exists_isTransverseCutAt_of_injective_mfderiv`: existence of a transverse target
  cut with at least $`n` intersection points near a point of rank two, avoiding a given point.
* {forward}`TauCeti.exists_isTransverseCutAt_finite_nontrivial_preimage`: for a sphere with a limit
  at $`\infty`, a transverse target cut whose full preimage is finite and has at least two points.
* {forward}`TauCeti.finite_markedIsotropy_of_injective_mfderiv`: a $`C^1` sphere of rank two
  somewhere with a limit at $`\infty` has finite isotropy.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 9.2, on the existence of target
  cuts stabilizing every point of the moduli space.
* K. Cieliebak and K. Mohnke, *Symplectic hypersurfaces and transversality in Gromov–Witten
  theory*, J. Symplectic Geom. 5 (2007), 281–356, on stabilizing domains by the intersection
  points with a hypersurface.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped Manifold

namespace TauCeti

/-- The points equal to {lean}`x` or different from {lean}`y` form a neighbourhood of {lean}`x`. -/
private lemma setOf_eq_or_ne_mem_nhds {X : Type*} [TopologicalSpace X] [T1Space X] (x y : X) :
    {z | z = x ∨ z ≠ y} ∈ 𝓝 x := by
  by_cases h : x = y
  · exact univ_mem' fun z ↦ (em (z = y)).imp_left fun hz ↦ hz.trans h.symm
  · exact mem_of_superset (isOpen_ne.mem_nhds h) fun z hz ↦ Or.inr hz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The cut of a chart: the image under the inverse of the chart {lean}`extChartAt I x₀` of the
points $`v` of the model with $`\|v - \varphi x_0\| \le r` and $`\mathcal{l} v \in C`. If the chart
is defined on all these points, then a point lies on the cut exactly when it lies in the chart and
its image satisfies these conditions. -/
private lemma mem_extChartAt_symm_image_iff {x₀ x : M} {ℓ : E →L[ℝ] ℂ} {C : Set ℂ} {r : ℝ}
    (hK : closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C ⊆ (extChartAt I x₀).target) :
    x ∈ (extChartAt I x₀).symm '' (closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C) ↔
      x ∈ (chartAt H x₀).source ∧ dist (extChartAt I x₀ x) (extChartAt I x₀ x₀) ≤ r ∧
        ℓ (extChartAt I x₀ x) ∈ C := by
  rw [PartialEquiv.symm_image_eq_source_inter_preimage _ hK, extChartAt_source]
  simp only [mem_inter_iff, mem_preimage, mem_closedBall]
  refine ⟨fun h ↦ ⟨h.1, h.2.1.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨h.2.1, ?_⟩, h.2.2⟩⟩
  exact extChartAt_target_subset_range x₀
    ((extChartAt I x₀).map_source (by rw [extChartAt_source]; exact h.1))

/-- The points of a closed ball of radius $`r < r_0` in the model range with $`\mathcal{l} v \in C`
lie in every set containing the open ball of radius {lean}`r₀` in the model range. -/
private lemma closedBall_inter_range_inter_preimage_subset {c : E} {r r₀ : ℝ} (hr : r < r₀)
    {T : Set E} (hT : ball c r₀ ∩ range I ⊆ T) (ℓ : E →L[ℝ] ℂ) (C : Set ℂ) :
    closedBall c r ∩ range I ∩ ℓ ⁻¹' C ⊆ T :=
  fun _ hv ↦ hT ⟨closedBall_subset_ball hr hv.1.1, hv.1.2⟩

/-- A point of the cut of a chart whose image lies strictly inside the ball, and at which
$`\mathcal{l} \circ \varphi \circ u` has invertible derivative, is a transverse intersection point
of {lean}`u` with the cut: near it the cut is the zero set of $`\mathcal{l} \circ \varphi - c` for
the value $`c \in C` taken there. -/
private lemma isTransverseCutAt_extChartAt_symm_image {u : ℂ → M} {z : ℂ} {x₀ : M}
    {ℓ : E →L[ℝ] ℂ} {C : Set ℂ} (hC : C.Finite) {r : ℝ}
    (hK : closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C ⊆ (extChartAt I x₀).target)
    (hz : u z ∈ (chartAt H x₀).source)
    (hzr : dist (extChartAt I x₀ (u z)) (extChartAt I x₀ x₀) < r)
    (hzC : ℓ (extChartAt I x₀ (u z)) ∈ C) {L : ℂ ≃L[ℝ] ℂ}
    (hL : HasFDerivAt (fun w ↦ ℓ (extChartAt I x₀ (u w))) (L : ℂ →L[ℝ] ℂ) z) :
    IsTransverseCutAt u
      ((extChartAt I x₀).symm '' (closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C)) z := by
  set c := ℓ (extChartAt I x₀ (u z))
  have hφ : ContinuousAt (extChartAt I x₀) (u z) :=
    continuousAt_extChartAt' (by rwa [extChartAt_source])
  refine IsTransverseCutAt.intro (g := fun x ↦ ℓ (extChartAt I x₀ x) - c) ?_ (hL.sub_const c)
  have hC' : (C \ {c})ᶜ ∈ 𝓝 c :=
    ((hC.subset sdiff_subset).isClosed.isOpen_compl).mem_nhds fun h ↦ h.2 rfl
  filter_upwards [(chartAt H x₀).open_source.mem_nhds hz,
    hφ.eventually (isOpen_ball.mem_nhds (mem_ball.2 hzr)),
    (ℓ.continuous.continuousAt.comp hφ).eventually hC'] with x hxs hxr hxC
  rw [mem_extChartAt_symm_image_iff hK, sub_eq_zero]
  exact ⟨fun h ↦ by_contra fun hne ↦ hxC ⟨h.2.2, hne⟩,
    fun h ↦ ⟨hxs, (mem_ball.1 hxr).le, h ▸ hzC⟩⟩

variable [IsManifold I 1 M]

/-- A map {lean}`u` into {lean}`M` which is differentiable at {lean}`z` and sends {lean}`z` into the
source of a chart $`\varphi` gives a map $`\mathcal{l} \circ \varphi \circ u` differentiable at
{lean}`z`, for every real linear $`\mathcal{l} : E \to \mathbb{C}`. -/
private lemma differentiableAt_comp_extChartAt_comp {u : ℂ → M} {z : ℂ} {x₀ : M}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u z) (hz : u z ∈ (chartAt H x₀).source) (ℓ : E →L[ℝ] ℂ) :
    DifferentiableAt ℝ (fun w ↦ ℓ (extChartAt I x₀ (u w))) z :=
  ℓ.differentiableAt.comp z
    (mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_extChartAt hz).comp z hu))

/-- Near a point {lean}`z₀` at which the derivative of {lean}`u` is injective, a real linear map
$`\mathcal{l}` from the model to $`\mathbb{C}` turns {lean}`u`, read in the chart centred at
{lean}`u z₀`, into a local diffeomorphism of $`\mathbb{C}`: $`\mathcal{l} \circ \varphi \circ u` has
the identity as strict derivative at {lean}`z₀`. -/
private lemma exists_hasStrictFDerivAt_extChartAt_comp [FiniteDimensional ℝ E] {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) {z₀ : ℂ} (hz₀ : Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀)) :
    ∃ ℓ : E →L[ℝ] ℂ, HasStrictFDerivAt (fun w ↦ ℓ (extChartAt I (u z₀) (u w)))
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) z₀ := by
  set A := fderiv ℝ (extChartAt I (u z₀) ∘ u) z₀
  -- The chart centred at `u z₀` has the identity as derivative there.
  have hA (v : ℂ) : A v = mfderiv 𝓘(ℝ, ℂ) I u z₀ v := by
    rw [hu.continuous.continuousAt.fderiv_extChartAt_comp_apply
      (mem_extChartAt_source (I := I) (u z₀)), mfderiv_extChartAt_self]
    -- The identity of the tangent space at `u z₀` applied to `mfderiv u z₀ v`; it is not
    -- rewritten by `ContinuousLinearMap.id_apply`, since its codomain is the tangent space of the
    -- model at `extChartAt I (u z₀) (u z₀)`, identified with `E` only definitionally.
    rfl
  have hinj : Injective A := fun a b hab ↦ hz₀ (by rwa [← hA, ← hA])
  obtain ⟨ℓ, hℓ'⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  have hℓ : ℓ.comp A = .id ℝ ℂ := ContinuousLinearMap.ext hℓ'
  have hcd : ContDiffAt ℝ 1 (extChartAt I (u z₀) ∘ u) z₀ :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (mem_chart_source H (u z₀))).comp z₀ hu.contMDiffAt)
  have hfd : HasFDerivAt (fun w ↦ ℓ (extChartAt I (u z₀) (u w))) (ℓ.comp A) z₀ :=
    ℓ.hasFDerivAt.comp z₀ (hcd.differentiableAt one_ne_zero).hasFDerivAt
  rw [hℓ] at hfd
  exact ⟨ℓ, (ℓ.contDiff.contDiffAt.comp z₀ hcd).hasStrictFDerivAt hfd one_ne_zero⟩

/-- Let {lean}`C` be a finite set of regular values of $`f = \mathcal{l} \circ \varphi \circ u` on
the source of the chart $`\varphi`. Then for all but countably many radii $`r` the cut of the chart
of radius $`r` and values {lean}`C` is met transversally by {lean}`u` at every point of its full
preimage: no point of the preimage lies on the sphere of radius $`r`, because the candidates are
isolated. -/
private lemma exists_mem_Ioo_forall_isTransverseCutAt {u : ℂ → M}
    (hu : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ) I u z) {x₀ : M} {ℓ : E →L[ℝ] ℂ} {C : Finset ℂ}
    (hC : ∀ c ∈ C, ∀ z ∈ u ⁻¹' (chartAt H x₀).source, ℓ (extChartAt I x₀ (u z)) = c →
      Surjective (fderiv ℝ (fun w ↦ ℓ (extChartAt I x₀ (u w))) z))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀K : ball (extChartAt I x₀ x₀) r₀ ∩ range I ⊆ (extChartAt I x₀).target) :
    ∃ r ∈ Ioo (r₀ / 2) r₀, ∀ z ∈ u ⁻¹'
      ((extChartAt I x₀).symm '' (closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C)),
        IsTransverseCutAt u ((extChartAt I x₀).symm ''
          (closedBall (extChartAt I x₀ x₀) r ∩ range I ∩ ℓ ⁻¹' C)) z := by
  set φ := extChartAt I x₀
  set f : ℂ → ℂ := fun w ↦ ℓ (φ (u w))
  have hfd (z : ℂ) (hz : u z ∈ (chartAt H x₀).source) : DifferentiableAt ℝ f z :=
    differentiableAt_comp_extChartAt_comp (hu z) hz ℓ
  have hinv (z : ℂ) (hz : u z ∈ (chartAt H x₀).source) (hzC : f z ∈ (C : Set ℂ)) :
      (fderiv ℝ f z).IsInvertible :=
    ((fderiv ℝ f z).isInvertible_iff_injective_of_finrank_eq rfl).2
      (LinearMap.injective_iff_surjective.2 (hC _ hzC z hz rfl))
  set Z := u ⁻¹' (chartAt H x₀).source ∩ {z | dist (φ (u z)) (φ x₀) ≤ r₀ ∧ f z ∈ (C : Set ℂ)}
  have hZ : Z.Countable := countable_of_forall_injective_fderiv C.countable_toSet
    fun z hz ↦ ⟨(hinv z hz.1 hz.2.2).injective, hz.2.2⟩
  obtain ⟨r, hr, hrZ⟩ : ∃ r ∈ Ioo (r₀ / 2) r₀, ∀ z ∈ Z, dist (φ (u z)) (φ x₀) ≠ r := by
    by_contra! h
    have hcount : (Ioo (r₀ / 2) r₀).Countable :=
      (hZ.image fun z ↦ dist (φ (u z)) (φ x₀)).mono fun r hr ↦ h r hr
    exact (half_lt_self hr₀).not_ge (Cardinal.Real.Ioo_countable_iff.1 hcount)
  have hK := closedBall_inter_range_inter_preimage_subset hr.2 hr₀K ℓ C
  refine ⟨r, hr, fun z hz ↦ ?_⟩
  rw [mem_preimage, mem_extChartAt_symm_image_iff hK] at hz
  obtain ⟨hzs, hzr, hzC⟩ := hz
  obtain ⟨L, hL⟩ := hinv z hzs hzC
  exact isTransverseCutAt_extChartAt_symm_image C.finite_toSet hK hzs
    (lt_of_le_of_ne hzr (hrZ z ⟨hzs, hzr.trans hr.2.le, hzC⟩)) hzC (hL ▸ (hfd z hzs).hasFDerivAt)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- *Existence of transverse target cuts.* Let $`u : \mathbb{C} \to M` be a $`C^1` map into a
finite-dimensional Hausdorff manifold, possibly with boundary or corners, whose derivative at
{lean}`z₀` is injective. For every point {lean}`y`, every {lean}`n` and every $`\varepsilon > 0`
there is a closed set $`D \subseteq M` not containing {lean}`y` such that {lean}`u` meets $`D`
transversally at every point of the full preimage $`u^{-1}(D)` ({name}`TauCeti.IsTransverseCutAt`),
and $`u^{-1}(D)` contains {lean}`n` distinct points within {lean}`ε` of {lean}`z₀`. -/
theorem exists_isTransverseCutAt_of_injective_mfderiv {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) {z₀ : ℂ} (hz₀ : Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀)) {y : M}
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Set M, IsClosed D ∧ y ∉ D ∧ (∀ z ∈ u ⁻¹' D, IsTransverseCutAt u D z) ∧
      ∃ s : Finset ℂ, s.card = n ∧ ∀ z ∈ s, u z ∈ D ∧ dist z z₀ < ε := by
  set x₀ := u z₀
  set φ := extChartAt I x₀
  have hmd (z : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) I u z := hu.mdifferentiableAt one_ne_zero
  have hx₀ : x₀ ∈ (chartAt H x₀).source := mem_chart_source H x₀
  -- `f = ℓ ∘ φ ∘ u` is a local diffeomorphism at `z₀`, and the open ball of radius `r₀` of the
  -- chart lies in the chart and avoids `y` unless `y = x₀`.
  obtain ⟨ℓ, hstrict⟩ := exists_hasStrictFDerivAt_extChartAt_comp hu hz₀
  set f : ℂ → ℂ := fun w ↦ ℓ (φ (u w))
  obtain ⟨r₀, hr₀, hr₀K⟩ :=
    exists_ball_inter_range_subset_extChartAt (I := I) (setOf_eq_or_ne_mem_nhds x₀ y)
  -- `f` maps the points `W` near `z₀` well inside the chart onto a neighbourhood of `f z₀`.
  set W := ball z₀ ε ∩ (u ⁻¹' (chartAt H x₀).source ∩ {z | dist (φ (u z)) (φ x₀) < r₀ / 2})
  have hW : W ∈ 𝓝 z₀ := by
    have hc : ContinuousAt (fun w ↦ φ (u w)) z₀ :=
      (continuousAt_extChartAt' (by rwa [extChartAt_source])).comp hu.continuous.continuousAt
    exact inter_mem (ball_mem_nhds z₀ hε) (inter_mem
      (hu.continuous.continuousAt.preimage_mem_nhds ((chartAt H x₀).open_source.mem_nhds hx₀))
      (hc.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr₀))))
  have hfW : interior (f '' W) ∈ 𝓝 (f z₀) := by
    rw [interior_mem_nhds, ← hstrict.map_nhds_eq_of_equiv]
    exact image_mem_map hW
  -- By Sard's theorem the regular values of `f` are dense, so `n` of them other than `f z₀` are
  -- taken on `W`.
  set R := {c | ∀ z ∈ u ⁻¹' (chartAt H x₀).source, f z = c → Surjective (fderiv ℝ f z)}
  have hR : Dense R := dense_setOf_forall_surjective_fderiv
    (fun z hz ↦ differentiableAt_comp_extChartAt_comp (hmd z) hz ℓ) rfl
  obtain ⟨C, hCR, hCn⟩ :=
    ((hR.infinite_inter_of_mem_nhds hfW).sdiff (finite_singleton (f z₀))).exists_subset_card_eq n
  have hw (c : ℂ) (hc : c ∈ C) : ∃ z ∈ W, f z = c := interior_subset (hCR hc).1.2
  choose! w hwW hwf using hw
  -- A radius `r` at which the cut is transverse.
  obtain ⟨r, hr, htr⟩ := exists_mem_Ioo_forall_isTransverseCutAt hmd (fun c hc ↦ (hCR hc).1.1) hr₀
    fun v hv ↦ (hr₀K hv).1
  have hD := closedBall_inter_range_inter_preimage_subset hr.2 hr₀K ℓ C
  have hK : closedBall (φ x₀) r ∩ range I ∩ ℓ ⁻¹' C ⊆ φ.target := fun v hv ↦ (hD hv).1
  refine ⟨φ.symm '' (closedBall (φ x₀) r ∩ range I ∩ ℓ ⁻¹' C), ?_, ?_, htr, C.image w, ?_,
    fun z hz ↦ ?_⟩
  · -- The cut is the image of a compact set of the model under the inverse chart.
    exact (((isCompact_closedBall _ _).inter_right I.isClosed_range).inter_right
      (C.finite_toSet.isClosed.preimage ℓ.continuous)).isClosed_extChartAt_symm_image x₀ hK
  · -- The only point of the chart sent to `x₀` is `φ x₀`, which is off the cut as `f z₀ ∉ C`.
    rintro ⟨v, hv, hvy⟩
    obtain ⟨hvt, hvx₀ | hvy'⟩ := hD hv
    · exact (hCR hv.2).2 (by rw [← φ.right_inv hvt, hvx₀]; rfl)
    · exact hvy' hvy
  · refine Finset.card_image_of_injOn (fun a ha b hb hab ↦ ?_) |>.trans hCn
    rw [← hwf a ha, ← hwf b hb, hab]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hwz, hws, hwr⟩ := hwW c hc
    exact ⟨(mem_extChartAt_symm_image_iff hK).2 ⟨hws, hwr.le.trans hr.1.le,
      (congrArg (· ∈ (C : Set ℂ)) (hwf c hc)).mpr hc⟩, mem_ball.1 hwz⟩

/-- *Stabilizing target cuts.* Let $`u : \mathbb{C} \to M` be a $`C^1` sphere component into a
finite-dimensional Hausdorff manifold, with a limit {lean}`y` at $`\infty` and a point {lean}`z₀` at
which its derivative is injective. Then there is a closed set $`D \subseteq M` which {lean}`u` meets
transversally at every point of $`u^{-1}(D)`, and whose full preimage $`u^{-1}(D)` is finite and
contains two distinct points. These points together with $`\infty` make the sphere a stable curve,
and the isotropy of {lean}`u` is finite
({forward}`TauCeti.finite_markedIsotropy_of_injective_mfderiv`). -/
theorem exists_isTransverseCutAt_finite_nontrivial_preimage {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) {y : M} (hy : Tendsto u (cocompact ℂ) (𝓝 y)) {z₀ : ℂ}
    (hz₀ : Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀)) :
    ∃ D : Set M, IsClosed D ∧ (∀ z ∈ u ⁻¹' D, IsTransverseCutAt u D z) ∧
      (u ⁻¹' D).Finite ∧ (u ⁻¹' D).Nontrivial := by
  obtain ⟨D, hD, hyD, htr, t, ht, htD⟩ :=
    exists_isTransverseCutAt_of_injective_mfderiv hu hz₀ 2 one_pos
  refine ⟨D, hD, htr, finite_preimage_of_isTransverseCutAt hu.continuous hD
    (hy.eventually (hD.isOpen_compl.mem_nhds hyD)) htr, ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 ht
  exact ⟨a, (htD a (by simp)).1, b, (htD b (by simp)).1, hab⟩

/-- *Finite isotropy of sphere components of rank two.* A $`C^1` map $`u : \mathbb{C} \to M` into a
finite-dimensional Hausdorff manifold, with a limit {lean}`y` at $`\infty` and a point {lean}`z₀` at
which its derivative is injective, is invariant under only finitely many automorphisms of the sphere
fixing $`\infty` and a given set {lean}`P` of further special points. Finiteness follows from the
stabilizing target cut of {name}`TauCeti.exists_isTransverseCutAt_finite_nontrivial_preimage`. -/
theorem finite_markedIsotropy_of_injective_mfderiv {u : ℂ → M}
    (hu : ContMDiff 𝓘(ℝ, ℂ) I 1 u) {y : M} (hy : Tendsto u (cocompact ℂ) (𝓝 y)) {z₀ : ℂ}
    (hz₀ : Injective (mfderiv 𝓘(ℝ, ℂ) I u z₀)) (P : Set ℂ) :
    Finite (markedIsotropy u P) := by
  obtain ⟨D, -, -, hfin, hnt⟩ :=
    exists_isTransverseCutAt_finite_nontrivial_preimage hu hy hz₀
  exact finite_markedIsotropy hfin (hnt.mono subset_union_right)

end TauCeti
