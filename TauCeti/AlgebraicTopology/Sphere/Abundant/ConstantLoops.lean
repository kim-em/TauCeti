/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Sphere.Abundant.Basic
public import TauCeti.Topology.MappingSpace.Sphere.Moore.Basic
public import TauCeti.Topology.PathSpace.Moore.Truncate
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Abundance classes killed by the constant loops

Let $`Q` be a manifold of dimension $`n`, abundant with 2-spheres at $`b`
({name}`TauCeti.IsAbundantWithTwoSpheres`): some class
$`\alpha \in H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` lives over the fundamental class of $`Q`
for evaluation $`ev : \operatorname{Map}(S^2, Q) \to Q` at the north pole, and either $`k > n`, or
$`k = n` and its localization at the fibre over $`b` is not that of a class of constant spheres.
Barraud, Damian, Humilière and Oancea prove in their Theorem 6.12 that the $`\pi_1`-sensitive
Hofer–Zehnder capacity of $`D\cdot Q` is then finite, through their criterion Proposition 6.7: a
class $`\alpha'` of $`H_*(Q; i_Q^* F) = H_*(P_{Q\to Q} \mathcal{L}_0Q)` with $`j_! \alpha' \ne 0`
and $`i_{Q^*} \alpha' = 0`, where $`i_{Q^*}` is induced by the inclusion
$`P_{Q\to Q} \mathcal{L}_0Q \hookrightarrow P_{Q\to\mathcal{L}_0Q} \mathcal{L}_0Q` of the Moore
paths in the contractible loops between constant loops into those starting at a constant loop.

This file constructs that class from a witness $`\alpha` of abundance, as in the source's proof: the
class $`\alpha' = \alpha - c_* ev_* \alpha`, where $`c : Q \to \operatorname{Map}(S^2, Q)` is the
section of constant spheres.

* $`ev_* \alpha' = 0`, since $`ev \circ c = id`
  ({name}`TauCeti.homologyMap_sub_homologyMap_section`), and therefore $`(ev_z)_* \alpha' = 0` for
  evaluation at every point $`z` of $`S^2`, which is homotopic to evaluation at the north pole.
* The localization of $`\alpha'` at the fibre over $`b` differs from that of $`\alpha` by the
  localization of a class of constant spheres
  ({name}`TauCeti.fiberLocalization_sub_homologyMap_section`). In degree $`k = n` the second
  condition of abundance implies that this does not make it vanish, and the condition is preserved
  since the correction is itself the localization of a class of constant spheres; in degree $`k > n`
  the local homology of $`Q` at $`b` vanishes, so the localization is unchanged. So $`\alpha'` still
  witnesses abundance
  ({forward}`TauCeti.IsAbundantWithTwoSpheres.exists_homologyMap_mappingSpaceEval_eq_zero`).

Transported to the Moore model $`P_{Q\to Q} \mathcal{L}_0Q \simeq \operatorname{Map}(S^2, Q)`
({name}`TauCeti.sphere2FiberHomotopyEquivMoorePaths`), with the paths reversed so that the fibration
$`P_{Q\to Q} \mathcal{L}_0Q \to Q` is evaluation at the end of the path, as in the source,
$`\alpha'` lives over the fundamental class and has zero image in the homology of
$`P_{Q\to\mathcal{L}_0Q} \mathcal{L}_0Q`
({forward}`TauCeti.IsAbundantWithTwoSpheres.exists_livesOverFundamentalClass_homologyMap_eq_zero`).
Truncating paths deforms $`P_{Q\to\mathcal{L}_0Q} \mathcal{L}_0Q` onto the constant paths
({name}`TauCeti.MoorePath.truncateFromHomotopy`), so the image of $`\alpha'` there is read off from
the image of $`\alpha'` under evaluation at the start of the path, which is evaluation at the south
pole. These are the two hypotheses of the source's Proposition 6.7 for the local system
$`F = C_*(P_{Q\to\star} \mathcal{L}_0Q)`, read on the total spaces of the fibrations to which its
fibration theorem identifies $`H_*(Q; i_Q^* F)` and $`H_*(\mathcal{L}_0Q; F)`.

## Main results

* {forward}`TauCeti.IsAbundantWithTwoSpheres.exists_homologyMap_mappingSpaceEval_eq_zero`: abundance
  is witnessed by a class with vanishing image under evaluation at every point of $`S^2`.
* {forward}`TauCeti.IsAbundantWithTwoSpheres.exists_livesOverFundamentalClass_homologyMap_eq_zero`:
  a class of $`P_{Q\to Q} \mathcal{L}_0Q` living over the fundamental class and vanishing in
  $`P_{Q\to\mathcal{L}_0Q} \mathcal{L}_0Q`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Definition 6.11, Proposition 6.7 and the
  proof of Theorem 6.12.
-/

public section

noncomputable section

open CategoryTheory Module Set

namespace TauCeti

variable {Q : Type} [TopologicalSpace Q]

/-- *Abundance is witnessed by a class killed by evaluation.* Let {lean}`Q` be a $`T_1` space with a
chart at {lean}`b` to a real normed space of dimension {lean}`n`, abundant with 2-spheres at
{lean}`b` in dimension {lean}`n`. Then abundance is witnessed by a class
$`\alpha \in H_k(\operatorname{Map}(S^2, Q); \mathbb{Z})` whose image under evaluation at every
point of $`S^2` vanishes: $`\alpha` lives over the fundamental class at {lean}`b`, and either
$`n < k`, or $`k = n` and its localization at the fibre over {lean}`b` is not that of a class of
constant spheres. The class is $`\alpha_0 - c_* ev_* \alpha_0` for any witness $`\alpha_0`, with
$`c` the constant spheres (Barraud–Damian–Humilière–Oancea, proof of Theorem 6.12). -/
theorem IsAbundantWithTwoSpheres.exists_homologyMap_mappingSpaceEval_eq_zero [T1Space Q]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph Q E) {n : ℕ} {b : Q} (hb : b ∈ φ.source) (hn : finrank ℝ E = n)
    (h : IsAbundantWithTwoSpheres Q n b) :
    ∃ (k : ℕ) (α : ((TopCat.toSSet.obj (TopCat.of C(Sphere2, Q))).homology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)),
      LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ)) (mappingSpaceEval Sphere2.north) b
          α ∧
        (n < k ∨ k = n ∧ (fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ))
          (mappingSpaceEval Sphere2.north) b k).hom α ∉
            LinearMap.range (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
              ContinuousMap.const'
                (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b) k).hom) ∧
        ∀ z : Sphere2, (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (mappingSpaceEval z)))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom α = 0 := by
  obtain ⟨k, α, hα, hk⟩ := (isAbundantWithTwoSpheres_iff Q n b).1 h
  have hs : (mappingSpaceEval Sphere2.north).comp ContinuousMap.const' = ContinuousMap.id Q :=
    mappingSpaceEval_comp_const' _
  have hloc := fiberLocalization_sub_homologyMap_section (ModuleCat.of ℤ (ULift.{0} ℤ))
    (mappingSpaceEval Sphere2.north) ContinuousMap.const' hs b α
  -- The correction term is the localization of a class of constant spheres.
  set r := (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.const'
      (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b) k).hom
    ((fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) id b k).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (mappingSpaceEval Sphere2.north)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom α)) with hr
  have hrange : r ∈ LinearMap.range (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
      ContinuousMap.const' (const'_preimage_mappingSpaceEval_preimage_subset Sphere2.north b)
        k).hom := ⟨_, hr.symm⟩
  refine ⟨k, α - (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom ContinuousMap.const'))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom
      ((SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (mappingSpaceEval Sphere2.north)))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom α), ?_, ?_, fun z ↦ ?_⟩
  · rw [livesOverFundamentalClass_iff, hloc]
    rcases hk with hk | ⟨rfl, hk⟩
    · -- Above the dimension the local homology of `Q` at `b` vanishes.
      have h0 : fiberLocalization (ModuleCat.of ℤ (ULift.{0} ℤ)) (id : Q → Q) b k = 0 :=
        (isZero_singularHomology_complSingleton_of_ne _ φ hb hn hk.ne').eq_of_tgt _ _
      simpa [hr, h0] using (livesOverFundamentalClass_iff _ _ b α).1 hα
    · intro h0
      rw [← sub_eq_zero.1 h0] at hrange
      exact hk hrange
  · rcases hk with hk | ⟨rfl, hk⟩
    · exact Or.inl hk
    · refine Or.inr ⟨rfl, fun hmem ↦ hk ?_⟩
      rw [hloc] at hmem
      simpa using add_mem hmem hrange
  · -- Evaluation at `z` is homotopic to evaluation at the north pole, since `S²` is path
    -- connected.
    have : PathConnectedSpace Sphere2 :=
      isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_sphere
        (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
    rw [ContinuousMap.Homotopic.homologyMap_eq ⟨(PathConnectedSpace.somePath z
      Sphere2.north).evalHomotopy (mappingSpaceEval_apply (X := Q) z)
      (mappingSpaceEval_apply Sphere2.north)⟩]
    exact homologyMap_sub_homologyMap_section _ _ ContinuousMap.const' hs α

/-- *The class of the proof of Theorem 6.12.* Let {lean}`Q` be a $`T_1` space with a chart at
{lean}`b` to a real normed space of dimension {lean}`n`, abundant with 2-spheres at {lean}`b` in
dimension {lean}`n`. Then some class $`\beta \in H_k(P_{Q\to Q} \mathcal{L}_0Q; \mathbb{Z})` lives
over the fundamental class at {lean}`b` for evaluation at the end of the path, and has zero image in
$`H_k(P_{Q\to\mathcal{L}_0Q} \mathcal{L}_0Q; \mathbb{Z})`. These are the hypotheses
$`j_! \beta \ne 0` and $`i_{Q^*} \beta = 0` of Proposition 6.7 of Barraud–Damian–Humilière–Oancea,
for the local system $`C_*(P_{Q\to\star} \mathcal{L}_0Q)`, on the total spaces of the corresponding
fibrations. -/
theorem IsAbundantWithTwoSpheres.exists_livesOverFundamentalClass_homologyMap_eq_zero
    [T1Space Q] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : OpenPartialHomeomorph Q E) {n : ℕ} {b : Q} (hb : b ∈ φ.source) (hn : finrank ℝ E = n)
    (h : IsAbundantWithTwoSpheres Q n b) :
    ∃ (k : ℕ) (β : ((TopCat.toSSet.obj (TopCat.of (ConstContractibleMoorePaths Q))).homology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) k : ModuleCat.{0} ℤ)),
      LivesOverFundamentalClass (ModuleCat.of ℤ (ULift.{0} ℤ))
          (ContinuousMap.snd.comp (constContractibleMooreEndpoints Q)) b β ∧
        (SSet.homologyMap
          (TopCat.toSSet.map (TopCat.ofHom (constContractibleMoorePathsInclusion Q)))
            (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom β = 0 := by
  obtain ⟨k, α, hα, -, hev⟩ := h.exists_homologyMap_mappingSpaceEval_eq_zero φ hb hn
  let e := sphere2FiberHomotopyEquivMoorePaths Q
  let ρ : C(ConstContractibleMoorePaths Q, ConstContractibleMoorePaths Q) :=
    MoorePath.pathsBetweenSymm _ _
  refine ⟨k, (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ρ.comp e.invFun)))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) k).hom α, ?_, ?_⟩
  · -- Going back to `Map(S², Q)` along `e.toFun ∘ ρ`, which lies over `Q`, recovers `α`.
    refine LivesOverFundamentalClass.of_homologyMap _ (e.toFun.comp ρ)
      (p' := mappingSpaceEval Sphere2.north) (funext fun γ ↦ ?_) ?_
    · have h := congrArg Prod.fst (DFunLike.congr_fun e.comp_toFun (ρ γ))
      simpa [ρ] using h
    · rw [← ContinuousMap.homologyMap_comp_apply, ContinuousMap.comp_assoc,
        ← ContinuousMap.comp_assoc ρ, MoorePath.pathsBetweenSymm_comp_pathsBetweenSymm,
        ContinuousMap.id_comp, ContinuousMap.Homotopic.homologyMap_eq ⟨e.right_inv.some.toHomotopy⟩]
      simpa using hα
  · -- The inclusion is homotopic to the constant paths at the sources, and the source of the
    -- reversed path of a sphere is its value at the south pole.
    let A := range (constContractibleLoop (Q := Q))
    let g : C(Q, ↥(A ∩ univ)) :=
      ⟨fun q ↦ ⟨constContractibleLoop q, mem_range_self q, mem_univ _⟩, by fun_prop⟩
    have hfac : ((MoorePath.sourceFrom A).comp (constContractibleMoorePathsInclusion Q)).comp
        (ρ.comp e.invFun) = g.comp (mappingSpaceEval Sphere2.south) := by
      ext f : 1
      refine Subtype.ext ?_
      have hend := congrArg Prod.snd (DFunLike.congr_fun e.comp_invFun f)
      simp only [ContinuousMap.comp_apply, constContractibleMooreEndpoints_apply,
        sphere2Poles_apply] at hend
      simp only [ContinuousMap.comp_apply, MoorePath.coe_sourceFrom, mappingSpaceEval_apply,
        ContinuousMap.coe_mk, g, ρ]
      rw [coe_constContractibleMoorePathsInclusion, MoorePath.coe_pathsBetweenSymm,
        MoorePath.source_symm, ← hend, Function.LeftInverse.rightInvOn_range
          (basepointContractibleLoop_constContractibleLoop (Q := Q))
          (MoorePath.mem_pathsBetween.1 (e.invFun f).property).2]
    -- Truncating paths deforms the constant paths at the sources onto the inclusion.
    have H : ((MoorePath.constantBetween A (univ : Set (contractibleLoops Q))).comp
        (g.comp (mappingSpaceEval Sphere2.south))).Homotopic
          ((constContractibleMoorePathsInclusion Q).comp (ρ.comp e.invFun)) := by
      have H := (MoorePath.truncateFromHomotopy A).compContinuousMap
        ((constContractibleMoorePathsInclusion Q).comp (ρ.comp e.invFun))
      rw [ContinuousMap.id_comp, ContinuousMap.comp_assoc,
        ← ContinuousMap.comp_assoc (MoorePath.sourceFrom A), hfac] at H
      exact ⟨H⟩
    rw [← ContinuousMap.homologyMap_comp_apply, ← H.homologyMap_eq,
      ContinuousMap.homologyMap_comp_apply, ContinuousMap.homologyMap_comp_apply, hev, map_zero,
      map_zero]

end TauCeti
