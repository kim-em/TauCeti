/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.Morse.Prod
public import TauCeti.Geometry.Symplectic.Coadjoint.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Heights on the coadjoint orbit of a product of Lie groups

Let $`G` and $`K` be real Lie groups with finite-dimensional boundaryless models, with Lie algebras
$`\mathfrak{g}` and $`\mathfrak{k}`, and fix $`\nu \in \mathfrak{g}^*` and
$`\nu' \in \mathfrak{k}^*`. The coadjoint orbit of the covector $`(\nu, \nu')` of $`G \times K` is
the product of the coadjoint orbits $`O_{\nu}` and $`O_{\nu}'`, through the symplectomorphism
$`\Psi : (G \times K) / (G \times K)_{(\nu, \nu')} \simeq O_{\nu} \times O_{\nu}'`,
$`[(g, k)] \mapsto ([g], [k])` ({name}`Module.Dual.coadjointOrbitProdDiffeomorph`). This file shows
that the Morse theory of heights is additive along this decomposition.

For $`\xi` in the Lie algebra of $`G \times K`, with components $`X = d(pr_G) \xi \in \mathfrak{g}`
and $`X' = d(pr_K) \xi \in \mathfrak{k}`, the height $`f_{\xi} = \langle\mu, \xi\rangle` on the
orbit of $`(\nu, \nu')` is the separated sum

$`f_{\xi} = (f_X \circ pr_1 + f_X' \circ pr_2) \circ \Psi`

of the heights of $`X` on $`O_{\nu}` and of $`X'` on $`O_{\nu}'`
({forward}`Module.Dual.orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp`). Hence:

* a point $`x` is a critical point of $`f_{\xi}` exactly when both components of $`\Psi x` are
  critical points of $`f_X` and $`f_X'`
  ({forward}`Module.Dual.mem_criticalPoints_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff`),
  and a nondegenerate one exactly when both components are nondegenerate
  ({forward (full := Module.Dual.isManifoldNondegenerateCriticalPoint_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff)}`isManifoldNondegenerateCriticalPoint_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff`
  in the namespace {name}`Module.Dual`);
* at a critical point *the Morse indices add*,
  $`\operatorname{index}_x(f_{\xi}) = \operatorname{index}_{(\Psi x)_1}(f_X) + \operatorname{index}_{(\Psi x)_2}(f_X')`
  ({forward}`Module.Dual.manifoldMorseIndex_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply`);
* if $`f_X` and $`f_X'` are Morse functions, so is $`f_{\xi}`
  ({forward}`Module.Dual.isMorse_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply`).

The converse of the last statement fails without critical points on both factors: when $`f_X'` has
no critical point, $`f_{\xi}` has none either, whatever $`f_X` is. On compact orbits every height
has a critical point, and the Morse property of $`f_{\xi}` then forces it on both factors by the
nondegeneracy statement above.

## References

* R. Bott, _An application of the Morse theory to the topology of Lie groups_, Bull. Soc. Math.
  France 84 (1956), 251–281.
* M. Audin and M. Damian, _Morse Theory and Floer Homology_, Springer Universitext, 2014,
  Chapter 1 (Morse functions on products).
-/

public section

noncomputable section

open Function Module Manifold TauCeti TauCeti.Lie
open scoped Manifold ContDiff

namespace Module.Dual

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F HK : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace HK] {J : ModelWithCorners ℝ F HK} [J.Boundaryless]
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [Group K] [LieGroup J ∞ K]

variable (ν : Module.Dual ℝ (GroupLieAlgebra I G)) (ν' : Module.Dual ℝ (GroupLieAlgebra J K))
  (ξ : GroupLieAlgebra (I.prod J) (G × K))

/-! ### The height of a product is a separated sum -/

/-- *The height on a product orbit, pointwise.* At a point {lean}`x` of the coadjoint orbit of
$`(\nu, \nu')`, the height of $`\xi \in \operatorname{Lie}(G \times K)` is the sum of the heights of
its components $`d(pr_G) \xi` and $`d(pr_K) \xi` at the two components of the corresponding point of
$`O_{\nu} \times O_{\nu}'`. -/
theorem orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (x : (G × K) ⧸ (coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
      (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))) :
    (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) x ξ =
      (coadjointRepresentation ℝ I G).orbitMap ν (coadjointOrbitProdDiffeomorph ν ν' x).1
          ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ) +
        (coadjointRepresentation ℝ J K).orbitMap ν' (coadjointOrbitProdDiffeomorph ν ν' x).2
          ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual, groupLieAlgebraDualProdDualEquivDual_apply]

/-- *The height on a product orbit is a separated sum.* Read through the product diffeomorphism
$`\Psi : (G \times K) / (G \times K)_{(\nu, \nu')} \simeq O_{\nu} \times O_{\nu}'`, the height
$`f_{\xi}` of $`\xi \in \operatorname{Lie}(G \times K)` is $`f_X \circ pr_1 + f_X' \circ pr_2` for
the heights of $`X = d(pr_G) \xi` on $`O_{\nu}` and $`X' = d(pr_K) \xi` on $`O_{\nu}'`. -/
theorem orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp :
    (fun x ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) x ξ) =
      ((fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
          ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)) ∘ Prod.fst +
        (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
          ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)) ∘ Prod.snd) ∘
        coadjointOrbitProdDiffeomorph ν ν' :=
  funext (orbitMap_groupLieAlgebraDualProdDualEquivDual_apply ν ν' ξ)

/-! ### Critical points, nondegeneracy and Morse indices -/

variable {ν ν' ξ}
  {x : (G × K) ⧸ (coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
    (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))}

/-- *Critical points of a height on a product orbit.* A point {lean}`x` of the coadjoint orbit of
$`(\nu, \nu')` is a critical point of the height of {lean}`ξ` exactly when the components of the
corresponding point of $`O_{\nu} \times O_{\nu}'` are critical points of the heights of
$`d(pr_G) \xi` and $`d(pr_K) \xi`. -/
theorem mem_criticalPoints_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff :
    x ∈ criticalPoints
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) ↔
      (coadjointOrbitProdDiffeomorph ν ν' x).1 ∈ criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)) ∧
        (coadjointOrbitProdDiffeomorph ν ν' x).2 ∈ criticalPoints
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp,
    ((coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x).mem_criticalPoints_comp_iff
      (by simp), mem_criticalPoints, mem_criticalPoints, mem_criticalPoints]
  exact mvfderiv_comp_fst_add_comp_snd_eq_zero_iff
    ((ν.contMDiff_orbitMap_coadjointRepresentation_apply _).mdifferentiableAt (by simp))
    ((ν'.contMDiff_orbitMap_coadjointRepresentation_apply _).mdifferentiableAt (by simp))

/-- *Nondegenerate critical points of a height on a product orbit.* A point {lean}`x` of the
coadjoint orbit of $`(\nu, \nu')` is a nondegenerate critical point of the height of {lean}`ξ`
exactly when the components of the corresponding point of $`O_{\nu} \times O_{\nu}'` are
nondegenerate critical points of the heights of $`d(pr_G) \xi` and $`d(pr_K) \xi`. -/
theorem
    isManifoldNondegenerateCriticalPoint_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_iff :
    IsManifoldNondegenerateCriticalPoint
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) x ↔
      IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).1 ∧
        IsManifoldNondegenerateCriticalPoint
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).2 := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp,
    ((coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x
      ).isManifoldNondegenerateCriticalPoint_comp_iff (by simp)]
  exact isManifoldNondegenerateCriticalPoint_comp_fst_add_comp_snd_iff

/-- *The Morse indices of heights add over products.* At a critical point {lean}`x` of the height of
{lean}`ξ` on the coadjoint orbit of $`(\nu, \nu')`, its Morse index is the sum of the Morse indices
of the heights of $`d(pr_G) \xi` on $`O_{\nu}` and of $`d(pr_K) \xi` on $`O_{\nu}'` at the
components of the corresponding point of $`O_{\nu} \times O_{\nu}'`. -/
theorem manifoldMorseIndex_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (hx : x ∈ criticalPoints
      𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
        ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
      (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ)) :
    manifoldMorseIndex
        𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
          ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
            (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
        (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) x =
      manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
          (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
            ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).1 +
        manifoldMorseIndex
          𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
          (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
            ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))
          (coadjointOrbitProdDiffeomorph ν ν' x).2 := by
  have hf := ν.contMDiff_orbitMap_coadjointRepresentation_apply
    ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)
  have hg := ν'.contMDiff_orbitMap_coadjointRepresentation_apply
    ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ)
  have hloc := (coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph x
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp] at hx ⊢
  -- Pull the index back along the product diffeomorphism, then split the separated sum.
  rw [hloc.manifoldMorseIndex_comp (by simp)
      (((hf.comp contMDiff_fst).add (hg.comp contMDiff_snd)).contMDiffAt.of_le (by simp))
      ((hloc.mem_criticalPoints_comp_iff (by simp)).1 hx)]
  exact manifoldMorseIndex_comp_fst_add_comp_snd
    ((hf.contMDiffAt.of_le (by simp)).contDiffAt_comp_extChartAt_symm)
    ((hg.contMDiffAt.of_le (by simp)).contDiffAt_comp_extChartAt_symm)

/-- *Products of Morse heights are Morse.* If the heights of $`d(pr_G) \xi` on $`O_{\nu}` and of
$`d(pr_K) \xi` on $`O_{\nu}'` are Morse functions, then the height of {lean}`ξ` on the coadjoint
orbit of $`(\nu, \nu')` is a Morse function. -/
theorem isMorse_orbitMap_groupLieAlgebraDualProdDualEquivDual_apply
    (hX : IsMorse 𝓘(ℝ, Subgroup.QuotientModelSpace I ((coadjointRepresentation ℝ I G).stabilizer ν))
      (fun y ↦ (coadjointRepresentation ℝ I G).orbitMap ν y
        ((MonoidHom.fst G K).groupLieAlgebraMap (I.prod J) I ξ)))
    (hX' : IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace J ((coadjointRepresentation ℝ J K).stabilizer ν'))
      (fun z ↦ (coadjointRepresentation ℝ J K).orbitMap ν' z
        ((MonoidHom.snd G K).groupLieAlgebraMap (I.prod J) J ξ))) :
    IsMorse
      𝓘(ℝ, Subgroup.QuotientModelSpace (I.prod J)
        ((coadjointRepresentation ℝ (I.prod J) (G × K)).stabilizer
          (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν'))))
      (fun y ↦ (coadjointRepresentation ℝ (I.prod J) (G × K)).orbitMap
        (groupLieAlgebraDualProdDualEquivDual ℝ I G J K (ν, ν')) y ξ) := by
  rw [orbitMap_groupLieAlgebraDualProdDualEquivDual_apply_eq_comp]
  exact (hX.comp_fst_add_comp_snd hX').comp_isLocalDiffeomorph
    (coadjointOrbitProdDiffeomorph ν ν').isLocalDiffeomorph

end Module.Dual
