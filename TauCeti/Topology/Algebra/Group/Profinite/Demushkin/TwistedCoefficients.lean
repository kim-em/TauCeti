/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Character.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.SecondCohomology
import scripts.DocRoles

set_option doc.verso true

/-!
# The second cohomology of a Demushkin group with twisted coefficients

Let $`G` be an infinite Demushkin group with canonical character $`\chi` =
{name}`TauCeti.demushkinCharacter` applied to the Demushkin hypothesis hG, and let $`I(\chi)/p^i` =
{forward_lean}`TauCeti.ZModTwist χ i` be the twisted coefficients $`\mathbb{Z}/p^i` on which $`G`
acts through $`\chi`. Then $`H^2(G, I(\chi)/p^i)` is cyclic of order $`p^i`, so that
$`H^2(G, I(\chi)/p^i) \cong \mathbb{Z}/p^i`. This is the finite-level form of the statement that the
dualizing module of $`G` is $`\mathbb{Q}_p/\mathbb{Z}_p` with $`G` acting through its orientation
(Serre's exposé, §9), and it is the target group of the perfect pairings
$`H^j(G, M) \times H^{2-j}(G, \operatorname{Hom}(M, I(\chi)/p^i)) \to H^2(G, I(\chi)/p^i)`.

The proof assembles three facts: the canonical character has the prescription property, so
multiplication by $`p` is injective on $`H^2(G, I(\chi)/p^i) \to H^2(G, I(\chi)/p^{i+1})`;
$`cd_p G = 2` ({name}`TauCeti.IsDemushkin.cohomologicalDimensionAt_eq_two`), so the reductions on
$`H^2` are surjective; and $`H^2(G, I(\chi)/p) = H^2(G, \mathbb{F}_p)` has order $`p`, because the
action of a pro-$`p` group on $`I(\chi)/p` is trivial. The general argument is
{name}`TauCeti.HasPrescriptionProperty.isAddCyclic_H2_zModTwist` and its companions.

## Main results

* {forward}`TauCeti.IsDemushkin.natCard_H2_zModTwist_demushkinCharacter_one`: $`H^2(G, I(\chi)/p)`
  has order $`p`, for every Demushkin group.
* {forward}`TauCeti.IsDemushkin.surjective_explicitCoeff2_reduce_demushkinCharacter`: for an
  infinite Demushkin group, every reduction $`H^2(G, I(\chi)/p^n) \to H^2(G, I(\chi)/p^j)` is
  surjective.
* {forward}`TauCeti.IsDemushkin.natCard_H2_zModTwist_demushkinCharacter`,
  {forward}`TauCeti.IsDemushkin.isAddCyclic_H2_zModTwist_demushkinCharacter`,
  {forward}`TauCeti.IsDemushkin.nonempty_addEquiv_H2_zModTwist_demushkinCharacter_zmod`: for an
  infinite Demushkin group, $`H^2(G, I(\chi)/p^i)` is cyclic of order $`p^i`, isomorphic to
  $`\mathbb{Z}/p^i`.
* {forward}`TauCeti.IsDemushkin.moduleBaer_H2_zModTwist_demushkinCharacter`: for an infinite
  Demushkin group, $`H^2(G, I(\chi)/p^i)` satisfies Baer's criterion over $`\mathbb{Z}/p^i`.
* {forward}`TauCeti.IsDemushkin.exists_explicitCoeff2_mulPow_eq_of_nsmul_eq_zero`: for an infinite
  Demushkin group, the $`p^i`-torsion of $`H^2(G, I(\chi)/p^{i+j})` is the image of
  $`H^2(G, I(\chi)/p^i)` under multiplication by $`p^j`.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2.
-/

public section

namespace TauCeti

open ContCohomology

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the explicit
-- `H²(G, 𝔽_p)` below is the one `TauCeti.natCard_H2_eq_pow_finrank_cohomFp_two` is stated against.
attribute [local instance 2000] Ring.toAddCommGroup

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (hG : IsDemushkin p G)

namespace IsDemushkin

include hG

/-- *$`H^2(G, I(\chi)/p)` has order {lean}`p`* for a Demushkin group {lean}`G` with canonical
character $`\chi`: a pro-{lean}`p` group acts trivially on the bottom level $`I(\chi)/p`, which is
therefore $`\mathbb{F}_p`, and $`H^2(G, \mathbb{F}_p)` is one-dimensional. -/
theorem natCard_H2_zModTwist_demushkinCharacter_one :
    Nat.card (H2 G (ZModTwist (demushkinCharacter hG) 1)) = p := by
  -- The explicit `H²(G, 𝔽_p)` needs an action of `G` on `𝔽_p`; the trivial one is installed.
  let : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  have : Module.Finite (ZMod p) (cohomFp p G 2) :=
    Module.finite_of_finrank_eq_succ hG.finrank_cohomFp_two
  let e : ZModTwist (demushkinCharacter hG) 1 ≃+ ZMod p :=
    (ZModTwist.equiv _ 1).trans (ZMod.ringEquivCongr (pow_one p)).toAddEquiv
  rw [Nat.card_congr (explicitCoeff2Equiv G (ZModTwist (demushkinCharacter hG) 1) e
      continuous_of_discreteTopology continuous_of_discreteTopology fun g m ↦ by
        rw [hG.isProP.smul_zModTwist_one_eq_self, htriv]).toEquiv,
    natCard_H2_eq_pow_finrank_cohomFp_two p G htriv, hG.finrank_cohomFp_two, pow_one]

variable [Infinite G]

/-- *$`H^2` is right exact on the twisted coefficients of an infinite Demushkin group*: every
reduction $`H^2(G, I(\chi)/p^n) \to H^2(G, I(\chi)/p^j)`, $`j \le n`, is surjective, because
$`cd_p G = 2`. -/
theorem surjective_explicitCoeff2_reduce_demushkinCharacter {j n : ℕ} (hj : j ≤ n) :
    Function.Surjective (explicitCoeff2 G (ZModTwist (demushkinCharacter hG) n)
      (ZModTwist.reduce _ hj) continuous_of_discreteTopology) :=
  ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two _
    hG.cohomologicalDimensionAt_eq_two.le hj

/-- *The order of $`H^2(G, I(\chi)/p^i)`* for an infinite Demushkin group {lean}`G` with canonical
character $`\chi`: it is $`p^i`. -/
theorem natCard_H2_zModTwist_demushkinCharacter (i : ℕ) :
    Nat.card (H2 G (ZModTwist (demushkinCharacter hG) i)) = p ^ i :=
  (hasPrescriptionProperty_demushkinCharacter hG).natCard_H2_zModTwist
    (fun _ ↦ hG.surjective_explicitCoeff2_reduce_demushkinCharacter _)
    hG.natCard_H2_zModTwist_demushkinCharacter_one i


/-- *$`H^2(G, I(\chi)/p^i)` is cyclic* for an infinite Demushkin group {lean}`G` with canonical
character $`\chi`. -/
theorem isAddCyclic_H2_zModTwist_demushkinCharacter (i : ℕ) :
    IsAddCyclic (H2 G (ZModTwist (demushkinCharacter hG) i)) :=
  (hasPrescriptionProperty_demushkinCharacter hG).isAddCyclic_H2_zModTwist
    (fun _ ↦ hG.surjective_explicitCoeff2_reduce_demushkinCharacter _)
    hG.natCard_H2_zModTwist_demushkinCharacter_one i


/-- *$`H^2(G, I(\chi)/p^i) \cong \mathbb{Z}/p^i`* for an infinite Demushkin group {lean}`G` with
canonical character $`\chi`: the top cohomology of the twisted coefficients at level {lean}`i` is
cyclic of order $`p^i`. -/
theorem nonempty_addEquiv_H2_zModTwist_demushkinCharacter_zmod (i : ℕ) :
    Nonempty (H2 G (ZModTwist (demushkinCharacter hG) i) ≃+ ZMod (p ^ i)) :=
  (hasPrescriptionProperty_demushkinCharacter hG).nonempty_addEquiv_H2_zModTwist_zmod
    (fun _ ↦ hG.surjective_explicitCoeff2_reduce_demushkinCharacter _)
    hG.natCard_H2_zModTwist_demushkinCharacter_one i


/-- *$`H^2(G, I(\chi)/p^i)` is self-injective over $`\mathbb{Z}/p^i`* for an infinite Demushkin
group {lean}`G` with canonical character $`\chi`: being $`\mathbb{Z}/p^i`, it satisfies Baer's
criterion over $`\mathbb{Z}/p^i`, so that $`\operatorname{Hom}(-, H^2(G, I(\chi)/p^i))` is exact on
the groups killed by $`p^i`. -/
theorem moduleBaer_H2_zModTwist_demushkinCharacter (i : ℕ) :
    Module.Baer (ZMod (p ^ i)) (H2 G (ZModTwist (demushkinCharacter hG) i)) :=
  (hasPrescriptionProperty_demushkinCharacter hG).moduleBaer_H2_zModTwist
    (fun _ ↦ hG.surjective_explicitCoeff2_reduce_demushkinCharacter _)
    hG.natCard_H2_zModTwist_demushkinCharacter_one i

/-- *The $`p^i`-torsion of $`H^2(G, I(\chi)/p^n)` is the image of $`H^2(G, I(\chi)/p^i)`*, for
$`i + j = n` and an infinite Demushkin group {lean}`G` with canonical character $`\chi`:
multiplication by $`p^j` is injective on $`H^2` by the prescription property, its image lies in the
$`p^i`-torsion, and the $`p^i`-torsion of the cyclic group $`H^2(G, I(\chi)/p^n)` has at most $`p^i`
elements. -/
theorem exists_explicitCoeff2_mulPow_eq_of_nsmul_eq_zero {i j n : ℕ} (h : i + j = n)
    {y : H2 G (ZModTwist (demushkinCharacter hG) n)} (hy : p ^ i • y = 0) :
    ∃ x, explicitCoeff2 G (ZModTwist (demushkinCharacter hG) i)
      (ZModTwist.mulPow (demushkinCharacter hG) h) continuous_of_discreteTopology x = y := by
  classical
  have hp : p.Prime := Fact.out
  set F := explicitCoeff2 G (ZModTwist (demushkinCharacter hG) i)
    (ZModTwist.mulPow (demushkinCharacter hG) h) continuous_of_discreteTopology
  have hinj : Function.Injective F :=
    (hasPrescriptionProperty_demushkinCharacter hG).injective_explicitCoeff2_mulPow h
  have : Finite (H2 G (ZModTwist (demushkinCharacter hG) n)) :=
    Nat.finite_of_card_ne_zero ((hG.natCard_H2_zModTwist_demushkinCharacter n).trans_ne
      (pow_ne_zero n hp.ne_zero))
  have := hG.isAddCyclic_H2_zModTwist_demushkinCharacter n
  let := Fintype.ofFinite (H2 G (ZModTwist (demushkinCharacter hG) n))
  -- the image of `F` lies in the `pⁱ`-torsion `T`, which has at most `pⁱ` elements
  set T : Finset (H2 G (ZModTwist (demushkinCharacter hG) n)) := {z | p ^ i • z = 0} with hT
  have hsub : Set.range F ⊆ ↑T := by
    rintro _ ⟨x, rfl⟩
    simp only [hT, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [← map_nsmul, nsmul_H2_eq_zero (ZModTwist.pow_nsmul_eq_zero _ i), map_zero]
  have hcard : (T : Set (H2 G (ZModTwist (demushkinCharacter hG) n))).ncard ≤
      (Set.range F).ncard := by
    rw [Set.ncard_coe_finset, Set.ncard_range_of_injective hinj,
      hG.natCard_H2_zModTwist_demushkinCharacter i]
    exact IsAddCyclic.card_nsmul_eq_zero_le (pow_pos hp.pos i)
  have hy' : y ∈ Set.range F := by
    rw [Set.eq_of_subset_of_ncard_le hsub hcard]
    simpa [hT] using hy
  exact hy'

end IsDemushkin

end TauCeti
