/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Twisted
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Finite
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.EulerCharacteristic.ThreeTerm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Prescription.Duality
import scripts.DocRoles

set_option doc.verso true

/-!
# Open subgroups of Demushkin groups

An open subgroup $`U` of an infinite Demushkin group $`G` is again a Demushkin group, its rank is
$`n(U) = 2 + [G : U] (n(G) - 2)`, and its canonical character is the restriction of the canonical
character of $`G` (Serre's exposé, §9.2). The first two statements are read off Tate's perfect
duality on the finite $`\mathbb{F}_p[G]`-modules of $`G`
({module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Basic`), applied to the
permutation module $`\operatorname{Coind}_U^G \mathbb{F}_p`, whose cohomology is that of $`U` by
Shapiro's lemma.

* $`H^2(U, \mathbb{F}_p)` is one-dimensional: it is
  $`H^2(G, \operatorname{Coind}_U^G \mathbb{F}_p)`, which the duality map $`\alpha_2` identifies
  with the dual of
  $`H^0(G, \operatorname{Hom}(\operatorname{Coind}_U^G \mathbb{F}_p, \mathbb{F}_p))`; the dual of
  the permutation module is again the permutation module, so these invariants are
  $`H^0(U, \mathbb{F}_p) = \mathbb{F}_p`.
* The cup product of $`U` is nondegenerate: a nonzero class of $`H^1(U, \mathbb{F}_p)` is a nonzero
  class of $`H^1(G, \operatorname{Coind}_U^G \mathbb{F}_p)`, which the bijective duality map
  $`\alpha_1` pairs nontrivially with some class of
  $`H^1(G, \operatorname{Hom}(\operatorname{Coind}_U^G \mathbb{F}_p, \mathbb{F}_p))`, and that
  pairing is the corestriction of the cup product of $`U`
  ({name}`TauCeti.ContCohomology.explicitDualityPairing11_explicitCoeff1_toInternalHom`).
* The rank formula is the three-term Euler formula
  $`1 - d(U) + \dim H^2(U, \mathbb{F}_p) = [G : U] (1 - d(G) + \dim H^2(G, \mathbb{F}_p))` of
  {module}`TauCeti.Topology.Algebra.Group.Profinite.ProP.EulerCharacteristic.ThreeTerm`, which
  applies because $`cd_p G \le 2`, itself a consequence of the duality, with both $`H^2` terms equal
  to $`1`.
* The canonical character of $`U` is the restriction $`\chi|_U` of the canonical character $`\chi`
  of $`G`, because $`\chi|_U` has the prescription property on $`U`. That property follows from the
  injectivity of Tate's duality map $`\alpha_2` of $`U` with values in $`H^2(U, I(\chi|_U)/p^{i+1})`
  on the twists $`I(\chi|_U)/p^i`
  ({name}`TauCeti.hasPrescriptionProperty_of_forall_injective_dualityMap2`); and $`\alpha_2` of $`U`
  is injective because $`\alpha_2` of $`G` is injective with values in $`H^2(G, I(\chi)/p^{i+1})`,
  by Tate's duality at level $`p^{i+1}`
  ({module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Twisted`), and injectivity
  descends from $`G` to $`U` through the coinduced module $`\operatorname{Coind}_U^G I(\chi|_U)/p^i`
  by Shapiro's lemma
  ({name}`TauCeti.ContCohomology.dualityMap2_injective_of_injective_discreteCoind`).

The hypothesis that $`G` is infinite is used: $`\mathbb{Z}/2` is a finite Demushkin group whose
trivial subgroup is open and not Demushkin.

## Main results

* {forward}`TauCeti.IsDemushkin.finrank_cohomFp_two_openSubgroup`: $`\dim H^2(U, \mathbb{F}_p) = 1`
  for an open subgroup $`U` of an infinite Demushkin group.
* {forward}`TauCeti.IsDemushkin.openSubgroup`: *an open subgroup of an infinite Demushkin group is
  Demushkin.*
* {forward}`TauCeti.IsDemushkin.demushkinRank_openSubgroup_sub_two`:
  $`n(U) - 2 = [G : U] (n(G) - 2)` in $`\mathbb{Z}`.
* {forward}`TauCeti.IsDemushkin.demushkinRank_openSubgroup`: $`n(U) = 2 + [G : U] (n(G) - 2)` in
  $`\mathbb{N}`.
* {forward}`TauCeti.IsDemushkin.demushkinCharacter_openSubgroup`: *the canonical character of an
  open subgroup is the restriction of the canonical character*; its image is $`\chi(U)`
  ({forward}`TauCeti.IsDemushkin.range_demushkinCharacter_openSubgroup`).

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.2.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.15).
-/

public section

namespace TauCeti

open TauCeti.ContCohomology

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the explicit
-- `H²(G, 𝔽_p)` below is the one `TauCeti.cohomFpAddEquivH2` is stated against.
attribute [local instance 2000] Ring.toAddCommGroup

namespace IsDemushkin

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G]
  (hG : IsDemushkin p G) (U : OpenSubgroup G)

include hG

section Explicit

variable [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
  (htriv : ∀ (g : G) (m : ZMod p), g • m = m)

include htriv

/-- The explicit $`H^2(U, \mathbb{F}_p)` of an open subgroup {lean}`U` of an infinite Demushkin
group has {lean}`p` elements: it is $`H^2(G, \operatorname{Coind}_U^G \mathbb{F}_p)`, dual under
$`\alpha_2` to the invariants of
$`\operatorname{Hom}(\operatorname{Coind}_U^G \mathbb{F}_p, \mathbb{F}_p) \cong \operatorname{Coind}_U^G \mathbb{F}_p`,
which are $`H^0(U, \mathbb{F}_p) = \mathbb{F}_p`. -/
private theorem natCard_H2_openSubgroup : Nat.card (H2 U.toSubgroup (ZMod p)) = p := by
  have hUc : IsClosed (U.toSubgroup : Set G) := U.isClosed
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have htrivU : ∀ (u : U.toSubgroup) (m : ZMod p), u • m = m := fun u m ↦ htriv u m
  have hM : ∀ f : DiscreteCoind G U.toSubgroup (ZMod p), p • f = 0 :=
    DiscreteCoind.nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p)
  -- `|H²(U, 𝔽_p)| = |H²(G, Coind_U^G 𝔽_p)| = |Hom(H⁰(G, M'), H²(G, 𝔽_p))| = |H⁰(G, M')|`, where
  -- `M' = Hom(Coind_U^G 𝔽_p, 𝔽_p)` is killed by `p`
  rw [← Nat.card_congr (explicitShapiro2 G U.toSubgroup (ZMod p) hUc).toEquiv,
    Nat.card_congr (Equiv.ofBijective _ (hG.dualityMap2_bijective _ hM)),
    hG.natCard_addMonoidHom_H2 _ fun v ↦ Subtype.ext (by
      simpa using InternalHom.nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p)
        (v : InternalHom G (DiscreteCoind G U.toSubgroup (ZMod p)) (ZMod p)))]
  -- `H⁰(G, M') ≅ H⁰(G, Coind_U^G Hom(𝔽_p, 𝔽_p)) ≅ H⁰(U, Hom(𝔽_p, 𝔽_p)) = Hom(𝔽_p, 𝔽_p) ≅ 𝔽_p`
  rw [← Nat.card_congr (Equiv.ofBijective _ (explicitCoeff0_bijective G _
      (DiscreteCoind.toInternalHom_bijective U.toSubgroup (ZMod p) (ZMod p) U.isOpen))),
    Nat.card_congr
      (explicitShapiro0 G U.toSubgroup (InternalHom U.toSubgroup (ZMod p) (ZMod p))).toEquiv,
    H0_eq_top_of_smul_eq_self (InternalHom.smul_eq_self_of_smul_eq_self htrivU htrivU),
    AddSubgroup.card_top, Nat.card_congr (InternalHom.zmodEquiv U.toSubgroup).toEquiv,
    Nat.card_zmod]

end Explicit

/-- *$`H^2(U, \mathbb{F}_p)` of an open subgroup {lean}`U` of an infinite Demushkin group is
one-dimensional*: its explicit model has {lean}`p` elements. -/
theorem finrank_cohomFp_two_openSubgroup :
    Module.finrank (ZMod p) (cohomFp p U.toSubgroup 2) = 1 := by
  -- The explicit models need an action of `G` on `𝔽_p`; the trivial one is installed for the
  -- duration of the proof and does not appear in the statement.
  let _ := trivialZModAction p G
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have : Finite (cohomFp p G 2) := hG.finite_cohomFp_two
  have : Finite (cohomFp p U.toSubgroup 2) := hG.isProP.finite_cohomFp_openSubgroup U
  have : Module.Finite (ZMod p) (cohomFp p U.toSubgroup 2) := Module.Finite.of_finite
  have h := hG.natCard_H2_openSubgroup U htriv
  rw [natCard_H2_eq_pow_finrank_cohomFp_two p U.toSubgroup fun u m ↦ htriv u m] at h
  exact Nat.pow_right_injective hp.out.two_le (h.trans (pow_one p).symm)

/-- *An open subgroup of an infinite Demushkin group is Demushkin* (Serre's exposé, §9.2). The
subgroup is pro-{lean}`p` and topologically finitely generated with {lean}`G`; its
$`H^2(U, \mathbb{F}_p)` is one-dimensional by
{name}`TauCeti.IsDemushkin.finrank_cohomFp_two_openSubgroup`; and its cup product is nondegenerate
because a nonzero class of
$`H^1(U, \mathbb{F}_p) \cong H^1(G, \operatorname{Coind}_U^G \mathbb{F}_p)` is paired nontrivially
by Tate's duality map $`\alpha_1` of {lean}`G`, a pairing which is the corestriction of a cup
product of {lean}`U`. -/
theorem openSubgroup : IsDemushkin p U.toSubgroup := by
  -- The explicit models need an action of `G` on `𝔽_p`; the trivial one is installed for the
  -- duration of the proof and does not appear in the statement.
  let _ := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have htrivU : ∀ (u : U.toSubgroup) (m : ZMod p), u • m = m := fun _ _ ↦ rfl
  have hUc : IsClosed (U.toSubgroup : Set G) := U.isClosed
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hM : ∀ f : DiscreteCoind G U.toSubgroup (ZMod p), p • f = 0 :=
    DiscreteCoind.nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p)
  have hsep : ∀ a : cohomFp p U.toSubgroup 1, a ≠ 0 → ∃ b, cupFp p U.toSubgroup a b ≠ 0 := by
    intro a ha
    -- the class of `a` in `H¹(G, Coind_U^G 𝔽_p)`, through Shapiro's lemma
    set x := cohomFpAddEquivH1 p U.toSubgroup htrivU a with hx
    have hx0 : (explicitShapiro1 G U.toSubgroup (ZMod p) hUc).symm x ≠ 0 :=
      (AddEquiv.map_ne_zero_iff _).2 ((AddEquiv.map_ne_zero_iff _).2 ha)
    -- `α₁` is injective on `Coind_U^G 𝔽_p`, so some class `c` of `H¹(G, Hom(Coind_U^G 𝔽_p, 𝔽_p))`
    -- pairs nontrivially with it
    obtain ⟨c, hc⟩ : ∃ c, dualityMap1 G (DiscreteCoind G U.toSubgroup (ZMod p)) (ZMod p)
        ((explicitShapiro1 G U.toSubgroup (ZMod p) hUc).symm x) c ≠ 0 := by
      by_contra! h
      exact hx0 ((hG.dualityMap1_bijective _ hM).1
        ((AddMonoidHom.ext h).trans (map_zero _).symm))
    -- `c` is a class of `H¹(G, Coind_U^G Hom(𝔽_p, 𝔽_p))`, since the dual of the permutation module
    -- is the permutation module
    obtain ⟨F, rfl⟩ := (explicitCoeff1_bijective G _
      (DiscreteCoind.toInternalHom_bijective U.toSubgroup (ZMod p) (ZMod p) U.isOpen)).2 c
    -- `α₁` pairs the class of `a` with `c` to the corestriction of `x ⌣ y`, where `y` is the class
    -- of the Shapiro image of `F`; so `x ⌣ y ≠ 0`
    refine ⟨(cohomFpAddEquivH1 p U.toSubgroup htrivU).symm (H1InternalHomZModEquiv htrivU
      (explicitShapiro1 G U.toSubgroup _ hUc F)), fun h0 ↦ hc ?_⟩
    rw [cupFp_eq_zero_iff p U.toSubgroup htrivU, AddEquiv.apply_symm_apply, ← hx] at h0
    rw [dualityMap1_eq_neg_explicitDualityPairing11,
      explicitDualityPairing11_explicitCoeff1_toInternalHom G U.toSubgroup U.isOpen,
      AddEquiv.apply_symm_apply, neg_eq_zero]
    have key : explicitDualityPairing11 U.toSubgroup (ZMod p) (ZMod p)
        (explicitShapiro1 G U.toSubgroup _ hUc F) x = 0 := by
      rw [← neg_eq_zero, ← dualityMap1_eq_neg_explicitDualityPairing11, dualityMap1_zmod htrivU]
      exact h0
    rw [key, map_zero]
  exact
    { isProP := hG.isProP.subgroup U.toSubgroup
      finite_cohomFp_one := (hG.isProP.subgroup U.toSubgroup).finite_cohomFp_one_iff.2
        (hG.isTopologicallyFinitelyGenerated.of_openSubgroup U)
      finrank_cohomFp_two := hG.finrank_cohomFp_two_openSubgroup U
      cup_separatingLeft := hsep
      cup_separatingRight := fun b hb ↦ by
        obtain ⟨a, ha⟩ := hsep b hb
        exact ⟨a, fun h ↦ ha ((cupFp_eq_zero_comm p U.toSubgroup a b).1 h)⟩ }

/-- *The rank formula for an open subgroup of an infinite Demushkin group*, in $`\mathbb{Z}`:
$`n(U) - 2 = [G : U] (n(G) - 2)`. This is the three-term Euler formula
$`1 - d(U) + \dim H^2(U, \mathbb{F}_p) = [G : U] (1 - d(G) + \dim H^2(G, \mathbb{F}_p))`, which
applies because $`cd_p G \le 2`, with both $`H^2` terms equal to $`1`. -/
theorem demushkinRank_openSubgroup_sub_two :
    (demushkinRank (hG.openSubgroup U) : ℤ) - 2 =
      U.toSubgroup.index * ((demushkinRank hG : ℤ) - 2) := by
  -- The explicit models need an action of `G` on `𝔽_p`; the trivial one is installed for the
  -- duration of the proof and does not appear in the statement.
  let _ := trivialZModAction p G
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have htrivU : ∀ (u : U.toSubgroup) (m : ZMod p), u • m = m := fun _ _ ↦ rfl
  -- `cd_p G ≤ 2`, by Tate's duality criterion
  have hcd : CohomologicalDimensionLE.{u} p G 2 := (cohomologicalDimensionAt_le_iff p G 2).1 <|
    hG.isProP.cohomologicalDimensionAt_le_two_of_forall_dualityMap2_bijective (ZMod p)
      fun M _ _ _ _ _ _ hM ↦ hG.dualityMap2_bijective M hM
  have : Module.Finite (ZMod p) (cohomFp p G 2) :=
    Module.finite_of_finrank_eq_succ hG.finrank_cohomFp_two
  have : Finite (H2 G (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [natCard_H2_eq_pow_finrank_cohomFp_two p G htriv]; exact pow_ne_zero _ hp.out.ne_zero)
  have hE := CohomologicalDimensionLE.one_sub_topologicalGeneratorRankNat_add_finrank_H2 hG.isProP
    hG.isTopologicallyFinitelyGenerated hcd U
  rw [← (cohomFpLinearEquivH2 p G htriv).finrank_eq, hG.finrank_cohomFp_two,
    ← (cohomFpLinearEquivH2 p U.toSubgroup htrivU).finrank_eq,
    hG.finrank_cohomFp_two_openSubgroup U] at hE
  rw [demushkinRank_def, demushkinRank_def]
  push_cast at hE ⊢
  linarith

/-- *The rank formula for an open subgroup of an infinite Demushkin group*, in $`\mathbb{N}`:
$`n(U) = 2 + [G : U] (n(G) - 2)`. The subtraction is not truncated, since an infinite Demushkin
group has rank at least $`2`. -/
theorem demushkinRank_openSubgroup :
    demushkinRank (hG.openSubgroup U) = 2 + U.toSubgroup.index * (demushkinRank hG - 2) := by
  have h2 := hG.two_le_demushkinRank_of_infinite
  have h := hG.demushkinRank_openSubgroup_sub_two U
  zify [h2]
  linarith

/-- *The canonical character of an open subgroup of an infinite Demushkin group is the restriction
of the canonical character* (Serre's exposé, §9.2): the restriction $`\chi|_U` has the prescription
property on {lean}`U`, since Tate's duality map $`\alpha_2` of {lean}`U` with values in
$`H^2(U, I(\chi|_U)/p^{i+1})` is injective on $`I(\chi|_U)/p^i`, as it is for {lean}`G` by Tate's
duality at level $`p^{i+1}`. -/
theorem demushkinCharacter_openSubgroup :
    demushkinCharacter (hG.openSubgroup U) =
      (demushkinCharacter hG).comp (ContinuousMonoidHom.subgroupSubtype U.toSubgroup) := by
  refine ((hasPrescriptionProperty_of_forall_injective_dualityMap2 _
    fun i ↦ ?_).eq_demushkinCharacter (hG.openSubgroup U)).symm
  -- transport the value module `I(χ|_U)/pⁱ⁺¹` to `I(χ)/pⁱ⁺¹` restricted to `U`, then descend the
  -- injectivity of `α₂` of `G` on `Coind_U^G I(χ|_U)/pⁱ` through Shapiro's lemma
  rw [← dualityMap2_injective_iff_of_bijective
    (ZModTwist.subgroupSubtypeHom_bijective U.toSubgroup (demushkinCharacter hG) (i + 1))]
  refine dualityMap2_injective_of_injective_discreteCoind G U.toSubgroup U.isOpen _ _ ?_
  exact (hG.dualityMap2_zModTwist_bijective (i + 1) _ (DiscreteCoind.nsmul_eq_zero fun a ↦ by
    rw [pow_succ, mul_nsmul, ZModTwist.pow_nsmul_eq_zero, nsmul_zero])).1

/-- *The image of the canonical character of an open subgroup {lean}`U` is the image of {lean}`U`
under the canonical character*: $`\operatorname{Im}(\chi|_U) = \chi(U)`. Together with the rank
formula, this is the invariant form of the open-subgroup theorem that the classification reads. -/
theorem range_demushkinCharacter_openSubgroup :
    (demushkinCharacter (hG.openSubgroup U)).toMonoidHom.range =
      U.toSubgroup.map (demushkinCharacter hG).toMonoidHom := by
  rw [hG.demushkinCharacter_openSubgroup U]
  -- Two definitional unfoldings across the `ContinuousMonoidHom` to `MonoidHom` wrapper:
  -- `(χ.comp (subgroupSubtype U)).toMonoidHom` is
  -- `χ.toMonoidHom.comp (subgroupSubtype U).toMonoidHom`, and
  -- `(subgroupSubtype U).toMonoidHom` is `U.subtype`, which `Subgroup.range_subtype` consumes.
  exact (MonoidHom.range_comp _ _).trans (congrArg _ (Subgroup.range_subtype _))

end IsDemushkin

end TauCeti
