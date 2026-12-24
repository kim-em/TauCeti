/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Riccardo Brasca
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Topology.ContinuousMap.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector
import scripts.DocRoles

set_option doc.verso true

/-!
# The equator of a unit sphere orthogonal to a vector

For a vector $`u` of a real inner product space $`V`, the points of the unit sphere orthogonal to
$`u` form the equator {forward}`TauCeti.sphereEquator` of $`u`. A linear isometry $`e` of a real
inner product space $`W` onto the orthogonal complement $`(\mathbb{R} \cdot u)^\perp` carries the
unit sphere of $`W` bijectively and continuously onto this equator.

## Main declarations

* {forward}`TauCeti.sphereEquator` of $`u`: the points of the unit sphere orthogonal to $`u`, with
  membership characterized by {forward}`TauCeti.mem_sphereEquator`.
* {forward}`LinearIsometryEquiv.sphereToEquator` of $`e`: the unit sphere carried onto the equator
  through a linear isometry $`e` onto $`(\mathbb{R} \cdot u)^\perp`, with
  {forward}`LinearIsometryEquiv.injective_sphereToEquator` and
  {forward}`LinearIsometryEquiv.surjective_sphereToEquator`.
* {forward}`TauCeti.orthogonalSphereToEquator` of $`u`: its case $`e = \operatorname{id}`, the unit
  sphere of $`u\bot` as the equator.
* {forward}`TauCeti.exists_ne_and_ne_neg_sphere`: in dimension at least two, the unit sphere has
  points other than $`\pm p`, for instance the points of the equator orthogonal to $`p`.
* {forward}`TauCeti.nonempty_sphereEquator_inter_sphereEquator`: two great hyperspheres in a unit
  sphere of dimension at least two meet.
-/

public section

noncomputable section

open Metric Module
open scoped RealInnerProductSpace

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]

namespace TauCeti

variable (u : V) in
/-- The equator of the unit sphere orthogonal to {lean}`u`: the unit vectors orthogonal to
{lean}`u`. For a unit vector $`p` orthogonal to {lean}`u` it is the equator through $`p` orthogonal
to {lean}`u`. -/
def sphereEquator : Set (sphere (0 : V) 1) :=
  {q | ⟪(q : V), u⟫ = 0}

variable {u : V}

@[simp]
theorem mem_sphereEquator {q : sphere (0 : V) 1} : q ∈ sphereEquator u ↔ ⟪(q : V), u⟫ = 0 :=
  Iff.rfl

end TauCeti

namespace LinearIsometryEquiv

open TauCeti

variable {u : V}

/-- A linear isometry onto the orthogonal complement of {lean}`u` carries the unit sphere onto the
equator orthogonal to {lean}`u`. -/
def sphereToEquator (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) : C(sphere (0 : W) 1, sphereEquator u) where
  toFun s := ⟨⟨(e s : V), by
      rw [mem_sphere_zero_iff_norm, Submodule.norm_coe, LinearIsometryEquiv.norm_map,
        norm_eq_of_mem_sphere]⟩,
    mem_sphereEquator.2 (Submodule.mem_orthogonal_singleton_iff_inner_left.1 (e s).property)⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_sphereToEquator (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) (s : sphere (0 : W) 1) :
    ((e.sphereToEquator s : sphere (0 : V) 1) : V) = e s :=
  (rfl)

/-- The map {lean}`LinearIsometryEquiv.sphereToEquator e` onto the equator is injective. -/
theorem injective_sphereToEquator (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    Function.Injective e.sphereToEquator := fun _ _ h =>
  Subtype.ext (e.injective (Subtype.ext (congrArg (fun r : sphereEquator u =>
    ((r : sphere (0 : V) 1) : V)) h)))

/-- The map {lean}`LinearIsometryEquiv.sphereToEquator e` onto the equator is surjective. -/
theorem surjective_sphereToEquator (e : W ≃ₗᵢ[ℝ] (ℝ ∙ u)ᗮ) :
    Function.Surjective e.sphereToEquator := fun q =>
  ⟨⟨e.symm ⟨q.val.val, Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (mem_sphereEquator.1 q.property)⟩, by simp [norm_eq_of_mem_sphere]⟩,
    Subtype.ext (Subtype.ext (by simp))⟩

end LinearIsometryEquiv

namespace TauCeti

variable (u : V) in
/-- The unit sphere of the orthogonal complement $`u\bot` is the equator of the unit sphere
orthogonal to {lean}`u`: the map {name}`LinearIsometryEquiv.sphereToEquator` of the identity of
$`u\bot`, sending a unit vector of $`u\bot` to itself. -/
def orthogonalSphereToEquator : C(sphere (0 : (ℝ ∙ u)ᗮ) 1, sphereEquator u) :=
  (LinearIsometryEquiv.refl ℝ _).sphereToEquator

@[simp]
theorem coe_orthogonalSphereToEquator (u : V) (s : sphere (0 : (ℝ ∙ u)ᗮ) 1) :
    ((orthogonalSphereToEquator u s : sphere (0 : V) 1) : V) = ((s : (ℝ ∙ u)ᗮ) : V) :=
  (rfl)

theorem injective_orthogonalSphereToEquator (u : V) :
    Function.Injective (orthogonalSphereToEquator u) :=
  (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).injective_sphereToEquator

theorem surjective_orthogonalSphereToEquator (u : V) :
    Function.Surjective (orthogonalSphereToEquator u) :=
  (LinearIsometryEquiv.refl ℝ (ℝ ∙ u)ᗮ).surjective_sphereToEquator

variable (u : V) in
/-- The unit sphere of the orthogonal complement $`u\bot` is homeomorphic to the equator of the unit
sphere orthogonal to {lean}`u`, through {name}`TauCeti.orthogonalSphereToEquator`; the inverse sends
a point of the equator, a unit vector orthogonal to {lean}`u`, to itself. -/
def orthogonalSphereHomeomorphEquator : sphere (0 : (ℝ ∙ u)ᗮ) 1 ≃ₜ sphereEquator u where
  toFun := orthogonalSphereToEquator u
  invFun q := ⟨⟨q.val.val, Submodule.mem_orthogonal_singleton_iff_inner_left.2
      (mem_sphereEquator.1 q.property)⟩, by simp [norm_eq_of_mem_sphere]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (orthogonalSphereToEquator u).continuous
  continuous_invFun := by fun_prop

@[simp]
theorem orthogonalSphereHomeomorphEquator_apply (u : V) (s : sphere (0 : (ℝ ∙ u)ᗮ) 1) :
    orthogonalSphereHomeomorphEquator u s = orthogonalSphereToEquator u s :=
  (rfl)

@[simp]
theorem coe_orthogonalSphereHomeomorphEquator_symm_apply (u : V) (q : sphereEquator u) :
    ((((orthogonalSphereHomeomorphEquator u).symm q : sphere (0 : (ℝ ∙ u)ᗮ) 1) : (ℝ ∙ u)ᗮ) :
      V) = q :=
  (rfl)

/-- *The unit sphere has points other than $`\pm p`* in dimension at least two, for instance any
unit vector orthogonal to {lean}`p`. -/
theorem exists_ne_and_ne_neg_sphere (hV : 1 < finrank ℝ V) (p : sphere (0 : V) 1) :
    ∃ q : sphere (0 : V) 1, q ≠ p ∧ q ≠ -p := by
  obtain ⟨v, hv, hpv⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank (𝕜 := ℝ)
    {(p : V)} (by simpa using hV)
  replace hpv : ⟪(p : V), v⟫ = 0 := hpv _ (Finset.mem_singleton_self _)
  -- `v = p` would give `⟪p, p⟫ = 0`, so `p = 0`; `v ≠ -p` since `v` is orthogonal to `p ≠ 0`.
  refine ⟨⟨v, by simpa using hv⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine ne_zero_of_mem_unit_sphere p (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    rwa [show v = p from Subtype.ext_iff.1 h] at hpv
  · exact ne_neg_of_inner_eq_zero (ne_zero_of_mem_unit_sphere p) (by rwa [real_inner_comm])
      (Subtype.ext_iff.1 h)

/-- Two great hyperspheres in a unit sphere of dimension at least two meet. The defining
normals may be equal or zero. -/
theorem nonempty_sphereEquator_inter_sphereEquator
    (hdim : 2 < finrank ℝ V) (a b : V) :
    (sphereEquator a ∩ sphereEquator b).Nonempty := by
  classical
  obtain ⟨x, hx, horth⟩ := exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank
    (𝕜 := ℝ) {a, b} (Finset.card_le_two.trans_lt hdim)
  refine ⟨⟨x, by simpa using hx⟩, ?_, ?_⟩
  · simpa only [mem_sphereEquator, real_inner_comm] using horth a (by simp)
  · simpa only [mem_sphereEquator, real_inner_comm] using horth b (by simp)

end TauCeti
