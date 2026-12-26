/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CategoryTheory.Cutoff
public import TauCeti.Topology.CategoryTheory.Functor.EssentialEquivalence

import TauCeti.Topology.IsLocalHomeomorph.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Pushing cutoff functions forward along fully faithful functors

Let $`F` from $`C` to $`D` be a fully faithful functor and $`c` a cutoff function on the objects of
$`C` ({name}`TauCeti.Quiver.IsCutoff`). Summing $`c` over the fibres of the object map gives the
function

$`\varphi(y) = \sum_{x \in F^{-1}(\{y\})} c(x)`

on the objects of $`D`. This file shows that $`\varphi` behaves like a cutoff function of $`D` when
$`F` is an essential equivalence, as for a refinement of an orbifold presentation, or the comparison
of two presentations of the same orbifold.

* *The sums.* For an arrow $`e : F x \cong y`, the sum of $`\varphi` over the targets of the arrows
  out of $`y` is the sum of $`c` over the targets of the arrows out of $`x`
  ({name}`CategoryTheory.Functor.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso`,
  in {module}`TauCeti.CategoryTheory.Category.QuiverTotal`). So when $`F` is essentially surjective
  these sums are all $`1`
  ({forward}`TauCeti.Quiver.IsCutoff.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one`).
* *Continuity.* If the object map of $`F` is a local homeomorphism and $`F` is topologically
  essentially surjective ({name}`CategoryTheory.Functor.IsTopologicallyEssSurj`), then the points of
  the support of $`c` lying over a compact set form a compact set
  ({forward}`TauCeti.Quiver.IsCutoff.isCompact_preimage_obj_inter_tsupport`): over a compact set
  they are the targets of arrows out of a compact set, and the cutoff condition makes those arrows a
  compact set. Hence the fibre sums $`\varphi` of a continuous cutoff function are continuous
  ({forward}`TauCeti.Quiver.IsCutoff.continuous_finsum_mem_preimage_obj`).

These are the two properties of $`\varphi` with which the weighted integral of an orbifold is shown
to be invariant under essential equivalences of its presentations, in
{module -checked}`TauCeti.Geometry.Manifold.Groupoid.WeightedIntegral.Morita`.

## References

* A. Weinstein, _The volume of a differentiable stack_, Lett. Math. Phys. 90 (2009), 353–371
  (cutoff functions and the invariance of the volume under Morita equivalence).
* M. Crainic and J. N. Mestre, _Measures on differentiable stacks_, J. Noncommut. Geom. 13 (2019),
  1235–1294.
-/

public section

open Set Topology CategoryTheory

namespace TauCeti.Quiver.IsCutoff

variable {C D : Type*} [Category C] [Category D] [TopologicalSpace C]
  [TopologicalSpace (Quiver.Total C)] {c : C → ℝ}

/-- *Pushing a cutoff function forward along an essentially surjective fully faithful functor.* Let
the source map of {lean}`C` be a local homeomorphism, {lean}`c` a cutoff function on {lean}`C`, and
{lean}`F : C ⥤ D` an essentially surjective fully faithful functor. Then the fibre sums
{lean}`fun y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x` sum to one over the targets of the arrows out of every
object of {lean}`D`. -/
theorem finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_one (hc : IsCutoff c)
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (F : C ⥤ D) [F.Full]
    [F.Faithful] [F.EssSurj] (y : D) :
    ∑ᶠ a ∈ Quiver.Total.left ⁻¹' {y}, ∑ᶠ z ∈ F.obj ⁻¹' {a.right}, c z = 1 := by
  rw [F.finsum_mem_preimage_left_singleton_finsum_mem_preimage_obj_eq_of_iso c
    (F.objObjPreimageIso y) ((hc.finite_preimage_left_singleton_inter hs _).subset
      (inter_subset_inter_right _ (preimage_mono (subset_tsupport c)))),
    hc.finsum_eq_one]

variable [TopologicalSpace D] [TopologicalSpace (Quiver.Total D)]

/-- Let {lean}`F : C ⥤ D` be full and topologically essentially surjective, with continuous object
map into a Hausdorff space, and let every object of {lean}`C` have a compact neighbourhood. If the
target map of {lean}`C` is continuous, then for every compact set {lean}`K` of objects of {lean}`D`,
the points of the support of a cutoff function on {lean}`C` lying over {lean}`K` form a compact set.
-/
theorem isCompact_preimage_obj_inter_tsupport [T2Space D] [WeaklyLocallyCompactSpace C]
    (hc : IsCutoff c) (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {F : C ⥤ D}
    [F.Full] (hFo : Continuous F.obj) (hF : F.IsTopologicallyEssSurj) {K : Set D}
    (hK : IsCompact K) : IsCompact (F.obj ⁻¹' K ∩ tsupport c) := by
  -- Every such point is the target of an arrow out of a compact set `K'`.
  obtain ⟨K', hK', hKK'⟩ := hF.exists_isCompact_forall_mem_exists_nonempty_hom hK
  refine ((hc.isCompact_preimage_inter hK').image ht).of_isClosed_subset
    ((hK.isClosed.preimage hFo).inter (isClosed_tsupport c)) fun z ⟨hzK, hzc⟩ ↦ ?_
  obtain ⟨x, hx, ⟨u⟩⟩ := hKK' _ hzK
  exact ⟨⟨x, z, F.preimage u⟩, ⟨hx, hzc⟩, rfl⟩

/-- *The fibre sums of a continuous cutoff function are continuous.* Let {lean}`F : C ⥤ D` be full
and topologically essentially surjective, with object map a local homeomorphism of Hausdorff spaces
in which every point has a compact neighbourhood. If the target map of {lean}`C` is continuous, then
for a continuous cutoff function {lean}`c` on {lean}`C` the function
{lean}`fun y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x` is continuous. -/
theorem continuous_finsum_mem_preimage_obj [T2Space C] [T2Space D] [WeaklyLocallyCompactSpace C]
    [WeaklyLocallyCompactSpace D] (hc : IsCutoff c) (hcc : Continuous c)
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) {F : C ⥤ D} [F.Full]
    (hFo : IsLocalHomeomorph F.obj) (hF : F.IsTopologicallyEssSurj) :
    Continuous fun y ↦ ∑ᶠ x ∈ F.obj ⁻¹' {y}, c x :=
  hFo.continuous_finsum_mem_preimage_singleton hcc fun _ hK ↦
    hc.isCompact_preimage_obj_inter_tsupport ht hFo.continuous hF hK

end TauCeti.Quiver.IsCutoff
