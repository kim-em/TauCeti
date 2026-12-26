/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import scripts.DocRoles

set_option doc.verso true

/-!
# Cutting a set by a sphere

Removing the sphere $`\operatorname{sphere}(x, \rho)` from a set $`s` leaves two pieces: the _near
side_ $`s \cap \operatorname{ball}(x, \rho)`, of the points of $`s` closer to $`x` than $`\rho`, and
the _far side_ $`s \setminus \operatorname{closedBall}(x, \rho)`, of those further away. This file
records that they cover $`s \setminus \operatorname{sphere}(x, \rho)`, that they are disjoint, that
the two sides together with the cut cover all of $`s` (also after applying an arbitrary map), and
that a preconnected subset of $`s` missing the sphere lies entirely in one of them.

Nothing beyond the containments
$`\operatorname{ball}(x, \rho) \subseteq \operatorname{closedBall}(x, \rho)` and
$`\operatorname{sphere}(x, \rho) \subseteq \operatorname{closedBall}(x, \rho)`, and the openness of
a ball against the closedness of a closed ball, is used, so $`s` is an arbitrary set in an arbitrary
pseudo-metric space.

The one quantitative statement is about _shrinking_ the cut. Once the far side at radius $`0`,
$`s \setminus \operatorname{closedBall}(x, 0)`, has two points with distinct images, the far side
keeps both of them for every small enough $`\rho`, so its image stays at least as wide as the
distance between those two images: the far side does not degenerate as the cut shrinks. Distinctness
of the two images is what forces a genuine metric, rather than pseudo-metric, structure on the
target, and that statement alone asks for one. In a metric space
$`s \setminus \operatorname{closedBall}(x, 0) = s \setminus \{x\}`, which is $`s` itself when the
cut point lies off $`s`.

The motivating application is Carathéodory's boundary correspondence, in
{module -checked}`TauCeti.Analysis.Complex.Conformal.Crosscut.Basic` and
{module -checked}`TauCeti.Analysis.Complex.Conformal.CutDiameter`: there $`X = \mathbb{C}` and the
sphere is the _circular crosscut_ of a plane domain at a boundary point, whose near side is the
approach region along which the boundary behaviour of a conformal map is read off. Nothing here is
specific to that use, and Mathlib has no form of the decomposition.

## Main results

* {forward}`TauCeti.sdiff_sphere_eq_inter_ball_union_sdiff_closedBall` — the two sides cover the cut
  set.
* {forward}`TauCeti.disjoint_inter_ball_sdiff_closedBall` — the two sides are disjoint, and
  {forward}`TauCeti.disjoint_inter_ball_inter_sphere`,
  {forward}`TauCeti.disjoint_sdiff_closedBall_inter_sphere` — each of them is disjoint from the cut.
* {forward}`TauCeti.eq_inter_ball_union_sdiff_closedBall_union_inter_sphere` — the two sides and the
  cut cover the whole set, and
  {forward}`TauCeti.image_eq_image_inter_ball_union_image_sdiff_closedBall_union_image_inter_sphere`
  is its image under an arbitrary map.
* {forward}`TauCeti.subset_inter_ball_or_subset_sdiff_closedBall` — a preconnected subset of a set
  missing the sphere lies on one side of it.
* {forward}`TauCeti.exists_pos_forall_le_diam_image_sdiff_closedBall` — once the far side at radius
  $`0` has a nontrivial image, the image of the far side stays at least as wide as a fixed positive
  number for every small enough radius.
-/

public section

namespace TauCeti

open Metric Set

variable {X : Type*} [PseudoMetricSpace X] {x : X} {ρ : ℝ}

/-- *A circular cut splits a set into a near side and a far side.* Removing the sphere
{lean}`sphere x ρ` from a set {lean}`s` leaves the points of {lean}`s` at distance less than
{lean}`ρ` from {lean}`x` together with those at distance more than {lean}`ρ`. -/
theorem sdiff_sphere_eq_inter_ball_union_sdiff_closedBall {s : Set X} :
    s \ sphere x ρ = s ∩ ball x ρ ∪ s \ closedBall x ρ := by
  ext
  simp [← and_or_left, lt_or_lt_iff_ne]

/-- The two sides of a circular cut are disjoint, the near side lying inside
$`\operatorname{closedBall}(x, \rho)` and the far side outside it. -/
theorem disjoint_inter_ball_sdiff_closedBall {s : Set X} :
    Disjoint (s ∩ ball x ρ) (s \ closedBall x ρ) :=
  disjoint_sdiff_right.mono_left (inter_subset_right.trans ball_subset_closedBall)

/-- The near side of a circular cut misses the cut itself, the ball and the sphere being
disjoint. -/
theorem disjoint_inter_ball_inter_sphere {s : Set X} :
    Disjoint (s ∩ ball x ρ) (s ∩ sphere x ρ) :=
  sphere_disjoint_ball.symm.mono inter_subset_right inter_subset_right

/-- The far side of a circular cut misses the cut itself, the sphere lying in the closed ball. -/
theorem disjoint_sdiff_closedBall_inter_sphere {s : Set X} :
    Disjoint (s \ closedBall x ρ) (s ∩ sphere x ρ) :=
  disjoint_sdiff_left.mono_right (inter_subset_right.trans sphere_subset_closedBall)

/-- *A circular cut splits a set into a near side, a far side and the cut.* The three-piece form
of {name}`TauCeti.sdiff_sphere_eq_inter_ball_union_sdiff_closedBall`. -/
theorem eq_inter_ball_union_sdiff_closedBall_union_inter_sphere {s : Set X} :
    s = s ∩ ball x ρ ∪ s \ closedBall x ρ ∪ s ∩ sphere x ρ := by
  rw [← sdiff_sphere_eq_inter_ball_union_sdiff_closedBall, sdiff_union_inter]

/-- *The image of a circular cut is the union of the images of its two sides and the cut.* This is
the image form of {name}`TauCeti.eq_inter_ball_union_sdiff_closedBall_union_inter_sphere`; the
target of {lean}`f` carries no structure. -/
theorem image_eq_image_inter_ball_union_image_sdiff_closedBall_union_image_inter_sphere
    {Y : Type*} (f : X → Y) {s : Set X} :
    f '' s = f '' (s ∩ ball x ρ) ∪ f '' (s \ closedBall x ρ) ∪ f '' (s ∩ sphere x ρ) := by
  rw [← image_union, ← image_union, ← eq_inter_ball_union_sdiff_closedBall_union_inter_sphere]

/-- *A connected subset of a set missing a circular cut lies on one side of it.* This is
the separation statement the decomposition exists for: the open ball and the complement of the
closed ball are disjoint and cover the set minus the cut, so a preconnected subset of it cannot meet
both. No hypothesis on the set is needed. -/
theorem subset_inter_ball_or_subset_sdiff_closedBall {s S : Set X}
    (hS : IsPreconnected S) (hSsub : S ⊆ s \ sphere x ρ) :
    S ⊆ s ∩ ball x ρ ∨ S ⊆ s \ closedBall x ρ := by
  have hcover : S ⊆ ball x ρ ∪ (closedBall x ρ)ᶜ := fun z hz ↦ by
    have hz' : z ∈ s ∩ ball x ρ ∪ s \ closedBall x ρ := by
      rw [← sdiff_sphere_eq_inter_ball_union_sdiff_closedBall]
      exact hSsub hz
    exact hz'.imp (·.2) (·.2)
  have hSs : S ⊆ s := hSsub.trans sdiff_subset
  exact (hS.subset_or_subset isOpen_ball isClosed_closedBall.isOpen_compl
    (disjoint_compl_right.mono_left ball_subset_closedBall) hcover).imp
    (fun h ↦ subset_inter hSs h) fun h z hz ↦ ⟨hSs hz, h hz⟩

/-! ## The far side does not degenerate -/

variable {Y : Type*} [MetricSpace Y] {f : X → Y} {s : Set X}

/-- *The far side of a shrinking circular cut keeps a fixed width.* Suppose the image under
{lean}`f` of the far side at radius $`0`, {lean}`s \ closedBall x 0`, has at least two points, and
the image of {lean}`s` is bounded. Then there are $`d > 0` and $`\rho_0 > 0` such that

> $`d \le \operatorname{diam}(f(s \setminus \operatorname{closedBall}(x, \rho)))` for every
$`\rho \le \rho_0`.

In a metric space {lean}`s \ closedBall x 0 = s \ {x}`, so when $`x \notin s` the first hypothesis
just asks that $`f '' s` have two points. No hypothesis relates {lean}`f` to the metric of
{lean}`X`. -/
theorem exists_pos_forall_le_diam_image_sdiff_closedBall
    (hfs : (f '' (s \ closedBall x 0)).Nontrivial) (hb : Bornology.IsBounded (f '' s)) :
    ∃ d > 0, ∃ ρ₀ > 0, ∀ ρ ≤ ρ₀, d ≤ diam (f '' (s \ closedBall x ρ)) := by
  obtain ⟨_, ⟨z₁, ⟨hz₁, h₁⟩, rfl⟩, _, ⟨z₂, ⟨hz₂, h₂⟩, rfl⟩, hne⟩ := hfs
  rw [mem_closedBall, not_le] at h₁ h₂
  refine ⟨dist (f z₁) (f z₂), dist_pos.mpr hne, min (dist z₁ x) (dist z₂ x) / 2,
    half_pos (lt_min h₁ h₂), fun ρ hρ => ?_⟩
  have hmem {z} (hz : z ∈ s) (hzd : min (dist z₁ x) (dist z₂ x) ≤ dist z x) :
      f z ∈ f '' (s \ closedBall x ρ) :=
    mem_image_of_mem f ⟨hz, by rw [mem_closedBall, not_le]; linarith [lt_min h₁ h₂]⟩
  exact dist_le_diam_of_mem (hb.subset (image_mono sdiff_subset))
    (hmem hz₁ (min_le_left _ _)) (hmem hz₂ (min_le_right _ _))

end TauCeti
