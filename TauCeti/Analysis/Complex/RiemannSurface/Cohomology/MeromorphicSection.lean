/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Cohomology.PointTwist
public import TauCeti.Analysis.Complex.RiemannSurface.Meromorphic
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Holomorphic.PointTwist.Meromorphic
import scripts.DocRoles

set_option doc.verso true

/-!
# Nonzero meromorphic sections of holomorphic vector bundles

Let $`V` be a nonzero holomorphic vector bundle of finite rank on a compact Hausdorff Riemann
surface $`X` with finite-dimensional $`H^1`, for instance a line bundle
({name}`TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`), and let
$`p : X`. Along the staircase $`V(p), V(2p), V(3p), \ldots` some twist $`V((n + 1) p)` has a nonzero
global holomorphic section $`t`
({name}`TauCeti.holomorphicSectionCechCohomology.exists_ne_zero_iteratedPointTwist`). Read as a
section of $`V` through {name}`TauCeti.iteratedPointTwistDiv`, it is a nonzero holomorphic section
of $`V` over the complement of $`p`. In the charts at $`p` its coordinate is the coordinate of $`t`
divided by the $`(n + 1)`-th power of the centred chart coordinate
({name}`TauCeti.pointTwistCoord_pow_smul_trivializationAt_iteratedPointTwistDiv`), so it is
meromorphic at $`p`
({name}`TauCeti.RiemannSurface.meromorphicAt_trivializationAt_iteratedPointTwistDiv`). Thus every
such bundle has a nonzero meromorphic section, with its only pole at a prescribed point; for line
bundles this is the step that makes an arbitrary holomorphic line bundle the sheaf of a divisor
(Forster, §29).

## Main results

* {forward}`TauCeti.RiemannSurface.exists_ne_zero_meromorphicAt_trivializationAt`: such a bundle has
  a nonzero holomorphic section over the complement of a point whose coordinate in the chart at the
  point is meromorphic there.

## References

* O. Forster, _Lectures on Riemann Surfaces_, Graduate Texts in Mathematics 81, §§16, 29.
-/

public noncomputable section

open Bundle Filter Opposite TopologicalSpace Topology
open scoped ContDiff Manifold

namespace TauCeti.RiemannSurface

open holomorphicSectionSheaf

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : X → Type} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [CompactSpace X] [T2Space X] [ContMDiffVectorBundle ω F V 𝓘(ℂ)]

/-- *A holomorphic vector bundle has a nonzero meromorphic section.* On a compact Hausdorff Riemann
surface, every nonzero holomorphic vector bundle {lean}`V` of finite rank with finite-dimensional
$`H^1` (for instance a line bundle, by
{name}`TauCeti.RiemannSurface.finiteDimensional_holomorphicSectionCechCohomology_one`) has, for
every point {lean}`p`, a nonzero holomorphic section over the complement of {lean}`p` whose
coordinate in the chart of {lean}`V` at {lean}`p` is meromorphic at {lean}`p`. It is a nonzero
global section of a twist $`V((n + 1) p)`
({name}`TauCeti.holomorphicSectionCechCohomology.exists_ne_zero_iteratedPointTwist`) read as a
section of {lean}`V`. -/
theorem exists_ne_zero_meromorphicAt_trivializationAt [Nontrivial F] [FiniteDimensional ℂ F]
    [FiniteDimensional ℂ (holomorphicSectionCechCohomology 𝓘(ℂ) F V 1)] (p : X) :
    ∃ s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj
        (op (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens X)),
      s ≠ 0 ∧
        MeromorphicAt (fun z ↦ (trivializationAt F V p ⟨z, extendSectionByZero ⇑s z⟩).2) p := by
  have : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
  have : CompleteSpace F := FiniteDimensional.completeSpace ℂ F
  obtain ⟨n, t, ht⟩ : ∃ (n : ℕ) (t : (holomorphicSectionSheaf 𝓘(ℂ) F
      (iteratedPointTwistCore F V p n).Fiber).obj.obj (op ⊤)), t ≠ 0 :=
    ⟨_, holomorphicSectionCechCohomology.exists_ne_zero_iteratedPointTwist F V p le_rfl⟩
  have hτ (z : X) : ContMDiffAt 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ, F)) ω
      (fun y ↦ TotalSpace.mk' F y (extendSectionByZero ⇑t y)) z :=
    (contMDiff_mk_iff_extendSection _).1 (contMDiff t) ⟨z, trivial⟩
  -- the section `t` of `V((n + 1) p)`, read off `p` as a section of `V`
  let s : (holomorphicSectionSheaf 𝓘(ℂ) F V).obj.obj
      (op (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens X)) :=
    ofContMDiff (fun z ↦ iteratedPointTwistDiv F V p n z (extendSectionByZero ⇑t z))
      fun z ↦ (contMDiffAt_mk_subtype_iff _ _ (fun _ ↦ rfl) z).2
        ((contMDiffAt_iteratedPointTwist_section_iff_of_ne z.property).1 (hτ z))
  have hs (z : X) (hz : z ≠ p) :
      s ⟨z, hz⟩ = iteratedPointTwistDiv F V p n z (extendSectionByZero ⇑t z) :=
    ofContMDiff_apply _ _ _
  refine ⟨s, fun h ↦ ht ?_, ?_⟩
  · -- the section of `V((n + 1) p)` vanishes off `p`, hence everywhere
    have : PerfectSpace X := ChartedSpace.perfectSpace (H := ℂ)
    refine eq_of_forall_ne (x := p) fun z hz ↦ ?_
    have hz' : iteratedPointTwistDiv F V p n z (extendSectionByZero ⇑t z) = 0 :=
      (hs z hz).symm.trans
        ((congrArg (fun s ↦ s ⟨(z : X), hz⟩) h).trans (holomorphicSectionSheaf.zero_apply _))
    rw [holomorphicSectionSheaf.zero_apply]
    exact (extendSectionByZero_apply_coe ⇑t z).symm.trans
      ((iteratedPointTwistDiv_bijective (F := F) (E := V) hz n).1 (hz'.trans (map_zero _).symm))
  · refine (meromorphicAt_trivializationAt_iteratedPointTwistDiv (E := V)
      (τ := extendSectionByZero ⇑t) (meromorphicAt_of_eventually_mdifferentiableAt ?_)).congr ?_
    · filter_upwards
        [(trivializationAt F (iteratedPointTwistCore F V p n).Fiber p).open_baseSet.mem_nhds
          (mem_baseSet_trivializationAt F _ p)] with z hz
      exact (((trivializationAt F _ p).contMDiffAt_section_iff hz).1 (hτ z)).mdifferentiableAt
        (by simp)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : z ∈ (⟨{p}ᶜ, isOpen_compl_singleton⟩ : Opens X) := Opens.mem_mk.2 hz
      rw [extendSectionByZero_of_mem _ hz]
      exact congrArg (fun v ↦ (trivializationAt F V p ⟨z, v⟩).2) (hs z hz).symm

end TauCeti.RiemannSurface
