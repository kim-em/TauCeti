/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.Basic
public import TauCeti.AlgebraicTopology.Singular.Twisted.CompactSupport.DirectedUnion
public import TauCeti.CategoryTheory.Limits.Constructions.EventuallyConstant
public import TauCeti.Topology.CWComplex.Classical.CompactSupport
import scripts.DocRoles

set_option doc.verso true

/-!
# Twisted homology of a CW complex from its skeleta

Let $`C` be a relative CW complex in $`X` and $`L` a local coefficient system on $`X`. A compact
subset of $`C` lies in a skeleton ({name}`TauCeti.exists_subset_skeletonLT_of_isCompact`), so
twisted singular homology has compact supports along the skeleta: $`H_k(C; L)` is the colimit of the
twisted homology groups $`H_k(\operatorname{skeletonLT}(C, n); L)`, with $`L` restricted to each
skeleton ({forward}`TauCeti.isColimitMapCoconeTwistedHomologySkeleton`).

Attaching the cells of dimension $`n` leaves twisted homology unchanged in degrees $`k` with
$`k \ne n` and $`k + 1 \ne n`, since the relative groups of the pair of consecutive skeleta vanish
outside degree $`n` ({name}`TauCeti.isZero_twistedHomology_skeletonPair_of_ne`). So the diagram of
the $`H_k(\operatorname{skeletonLT}(C, n); L)` is constant from $`n = k + 2` on, and the inclusion
of the skeleton $`\operatorname{skeletonLT}(C, m)` into the complex induces an isomorphism on $`H_k`
for $`k + 2 \le m` ({forward}`TauCeti.isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT`).
No bound on the dimension of $`C` is needed. For constant coefficients this is
{name (scope := "TauCeti.AlgebraicTopology.Cellular.Comparison")}`TauCeti.isIso_homologyMap_skeletonBasePairToComplex_fst`.

This is the input that identifies homology of an infinite-dimensional CW complex with local
coefficients with the homology of its cellular chain complex with local coefficients, for
instance for the local system of fibre homology of a fibration over a CW complex.

## Main results

* {forward}`TauCeti.isColimitMapCoconeTwistedHomologySkeleton`: $`H_k(C; L)` is the colimit of the
  twisted homology of the skeleta.
* {forward}`TauCeti.isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT_succ`: attaching cells
  of dimension $`n` leaves $`H_k(-; L)` unchanged for $`k \ne n`, $`k + 1 \ne n`.
* {forward}`TauCeti.isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT`: the inclusion of the
  skeleton $`\operatorname{skeletonLT}(C, m)` induces an isomorphism on $`H_k(-; L)` for
  $`k + 2 \le m`.

## References

* A. Hatcher, _Algebraic Topology_, Section 2.2, Lemma 2.34, Section 3.H, and Proposition A.1 of
  the Appendix.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

universe u v w

namespace TauCeti

open LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X}
  (C : Set X) [RelCWComplex C D] (L : LocalCoefficientSystem.{u, w, max w v} R (TopCat.of X))

/-- The cocone of twisted chain complexes of the skeleta $`\operatorname{skeletonLT}(C, n)` of a
relative CW complex, with {lean}`L` restricted to each skeleton, over the twisted chains of the
complex. -/
abbrev skeletonTwistedChainComplexCocone :=
  subsetTwistedChainComplexCocone L (U := fun n : ℕ ↦ (skeletonLT C (n : ℕ∞) : Set X))
    (fun _ _ h ↦ skeletonLT_mono (mod_cast h)) fun n ↦ (skeletonLT C (n : ℕ∞)).subset_complex

/-- *Twisted homology of a CW complex is the colimit over its skeleta.* For a relative CW complex
{lean}`C` and a local coefficient system {lean}`L` on the ambient space, $`H_k(C; L)` is the colimit
of the twisted homology groups $`H_k(\operatorname{skeletonLT}(C, n); L)` under the maps induced by
the inclusions. -/
def isColimitMapCoconeTwistedHomologySkeleton (k : ℕ) :
    IsColimit ((HomologicalComplex.homologyFunctor _ _ k).mapCocone
      (skeletonTwistedChainComplexCocone C L)) :=
  isColimitMapCoconeTwistedHomologySubset L _ _
    (fun _ hK hKC ↦ exists_subset_skeletonLT_of_isCompact hK hKC) k

/-- *Attaching cells of one dimension in twisted homology.* The inclusion
$`\operatorname{skeletonLT}(C, n) \subseteq \operatorname{skeletonLT}(C, n + 1)` induces an
isomorphism on twisted homology in every degree {lean}`k` with $`k \ne n` and $`k + 1 \ne n`. -/
theorem isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT_succ {n k : ℕ} (hk : k ≠ n)
    (hk' : k + 1 ≠ n) :
    IsIso (HomologicalComplex.homologyMap
      (subsetTwistedChainComplexMap L (skeletonLT_subset_skeletonLT_succ C n)) k) := by
  -- The map is a change of coefficients followed by the map of the subspace of the pair of
  -- consecutive skeleta in its long exact sequence. The latter is an isomorphism because the
  -- relative groups in degrees `k` and `k + 1` vanish.
  set L' := (LocalCoefficientSystem.pullback
    (X := TopCat.of ↥(skeletonLT C ((n + 1 : ℕ) : ℕ∞))) (ContinuousMap.subtypeVal _)).obj L
  have : Mono (twistedHomologyMap (skeletonPair C n).map L' k) :=
    ((skeletonPair C n).twistedHomology_exact_subspace L' (k + 1) k).mono_g
      ((isZero_twistedHomology_skeletonPair_of_ne C hk' L').eq_of_src _ _)
  have : Epi (twistedHomologyMap (skeletonPair C n).map L' k) :=
    ((skeletonPair C n).twistedHomology_exact_space L' k).epi_f
      ((isZero_twistedHomology_skeletonPair_of_ne C hk L').eq_of_tgt _ _)
  have hP : IsIso (twistedHomologyMap (skeletonPair C n).map L' k) := isIso_of_mono_of_epi _
  let e := (pullbackCompIso
    (TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_subset_skeletonLT_succ C n))).hom
    (TopCat.ofHom (ContinuousMap.subtypeVal _)).hom).app L
  -- The map of the subspace of the pair of consecutive skeleta is the inclusion.
  have hmap : TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_subset_skeletonLT_succ C n)) =
      (skeletonPair C n).map := rfl
  rw [← hmap] at hP
  -- The two factors meet only up to unfolding the pulled-back coefficient systems, so their
  -- quasi-isomorphism instances are supplied by name.
  rw [subsetTwistedChainComplexMap_def]
  exact (quasiIsoAt_iff_isIso_homologyMap _ k).1 (quasiIsoAt_comp _ _ k
    (hφ := quasiIsoAt_of_isIso (twistedChainComplexCoefficientMap e.hom) k)
    (hφ' := (quasiIsoAt_iff_isIso_homologyMap _ k).2 hP))

/-- *Twisted homology of a relative CW complex from a skeleton.* For $`k + 2 \le m`, the inclusion
of the skeleton {lean}`skeletonLT C m` into the complex induces an isomorphism
$`H_k(\operatorname{skeletonLT}(C, m); L) \cong H_k(C; L)`, with no bound on the dimension of the
complex. -/
theorem isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT {m k : ℕ} (hk : k + 2 ≤ m) :
    IsIso (HomologicalComplex.homologyMap
      (subsetTwistedChainComplexMap L (skeletonLT C (m : ℕ∞)).subset_complex) k) := by
  -- From the skeleton `skeletonLT C m` on, the diagram of homology groups in degree `k` is
  -- constant, so the colimit over the skeleta is attained there.
  have hconst : (subsetTwistedChainComplexDiagram L
      (U := fun n : ℕ ↦ (skeletonLT C (n : ℕ∞) : Set X)) (fun _ _ h ↦ skeletonLT_mono (mod_cast h))
      ⋙ HomologicalComplex.homologyFunctor _ _ k).IsEventuallyConstantFrom m :=
    -- The diagram sends `j ≤ j + 1` to the map induced by the inclusion of consecutive skeleta.
    Functor.isEventuallyConstantFrom_of_isIso_map_succ fun j hj ↦
      isIso_homologyMap_subsetTwistedChainComplexMap_skeletonLT_succ C L (by lia) (by lia)
  exact hconst.isIso_ι_of_isColimit (isColimitMapCoconeTwistedHomologySkeleton C L k)

end TauCeti
