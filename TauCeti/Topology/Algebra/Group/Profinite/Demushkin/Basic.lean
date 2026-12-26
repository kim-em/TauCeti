/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialFp.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Free.Empty
public import TauCeti.Topology.Algebra.Group.Profinite.Free.ULift
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Rank
import scripts.DocRoles

set_option doc.verso true

/-!
# Demushkin groups

A *Demushkin group* is a pro-$`p` group $`G` whose cohomology with trivial $`\mathbb{F}_p`
coefficients looks like that of a closed surface: $`H^1(G, \mathbb{F}_p)` is finite-dimensional,
$`H^2(G, \mathbb{F}_p)` is one-dimensional, and the cup product
$`H^1(G, \mathbb{F}_p) \times H^1(G, \mathbb{F}_p) \to H^2(G, \mathbb{F}_p)` is a nondegenerate
pairing (Labute, p. 106). The maximal pro-$`p` quotients of the absolute Galois groups of $`p`-adic
fields containing the $`p`-th roots of unity are the motivating examples.

The definition is the predicate $`\operatorname{IsDemushkin}(p, G)`, stated against the continuous
cohomology $`\operatorname{cohomFp}(p, G, n)` and the cup product $`\operatorname{cupFp}(p, G)` on
it. Its first consequences are proved here: a Demushkin group is topologically finitely generated,
its rank {forward (full := TauCeti.demushkinRank)}`demushkinRank` is the dimension of
$`H^1(G, \mathbb{F}_p)`, and it is a one-relator pro-$`p` group, presented on
{forward (full := TauCeti.demushkinRank)}`demushkinRank` generators by a single relator lying in the
Frattini subgroup of the free pro-$`p` group, and its rank is positive. A free pro-$`p` group is not
Demushkin, since its $`H^2(G, \mathbb{F}_p)` vanishes.

## Main definitions

* {forward}`TauCeti.IsDemushkin`: the Demushkin predicate.
* {forward}`TauCeti.demushkinRank`: the rank of a Demushkin group, its topological generator rank.

## Main results

* {forward}`TauCeti.IsDemushkin.isTopologicallyFinitelyGenerated`: a Demushkin group is
  topologically finitely generated.
* {forward}`TauCeti.IsDemushkin.finrank_cohomFp_one`:
  $`\dim_{\mathbb{F}_p} H^1(G, \mathbb{F}_p) = \operatorname{demushkinRank}`.
* {forward}`TauCeti.IsDemushkin.finite_cohomFp_two`: $`H^2(G, \mathbb{F}_p)` is finite.
* {forward}`TauCeti.IsDemushkin.exists_mem_proPFrattini_continuousMulEquiv_presentedProP`: a
  Demushkin group is a one-relator pro-$`p` group with relator in the Frattini subgroup.
* {forward}`TauCeti.IsDemushkin.exists_mem_proPFrattini_continuousMulEquiv_presentedProP_fin`: the
  same on the generating type $`\operatorname{Fin}(\operatorname{demushkinRank}(hG))`, whatever the
  universe of $`G`.
* {forward}`TauCeti.IsDemushkin.demushkinRank_pos`: a Demushkin group has positive rank.
* {forward}`TauCeti.IsDemushkin.card_pos_presentedProP`: a presentation of a Demushkin group has at
  least one generator.
* {forward}`TauCeti.not_isDemushkin_freeProP`: a free pro-$`p` group is not Demushkin.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132.
* J.-P. Serre, _Galois Cohomology_, I §4.5.
* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, (3.9.9).
-/

public section

namespace TauCeti

open Subgroup TauCeti.ContCohomology

universe u v

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the trivial
-- action installed below is the one the explicit `H²(G, 𝔽_p)` is stated against.
attribute [local instance 2000] Ring.toAddCommGroup

section Predicate

variable (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- *The Demushkin predicate* (Labute, p. 106), for a prime {lean}`p` and a topological group
{lean}`G`: a pro-{lean}`p` group whose $`H^1(G, \mathbb{F}_p)` is finite-dimensional, whose
$`H^2(G, \mathbb{F}_p)` is one-dimensional, and on which the cup product
$`H^1(G, \mathbb{F}_p) \times H^1(G, \mathbb{F}_p) \to H^2(G, \mathbb{F}_p)` is nondegenerate on
both sides. The primality of {lean}`p` is a hypothesis of the predicate. Profiniteness is not: no
field mentions {lean}`CompactSpace G` or {lean}`TotallyDisconnectedSpace G`, so Lean leaves those
section instances out of the structure, and the predicate is also defined for topological groups
that are not profinite. The presentation results below assume both; on profinite groups, its
intended mathematical domain, this is Labute's notion. The pro-{lean}`p` hypothesis is a field, so
that no theorem about Demushkin groups applies to a group that satisfies only the cohomological
clauses. Finite generation is a consequence,
{forward}`IsDemushkin.isTopologicallyFinitelyGenerated`, and is not assumed. -/
structure IsDemushkin : Prop where
  /-- {lean}`G` is a pro-{lean}`p` group. -/
  isProP : IsProP p G
  /-- $`H^1(G, \mathbb{F}_p)` is finite-dimensional. -/
  finite_cohomFp_one : Module.Finite (ZMod p) (cohomFp p G 1)
  /-- $`H^2(G, \mathbb{F}_p)` is one-dimensional. -/
  finrank_cohomFp_two : Module.finrank (ZMod p) (cohomFp p G 2) = 1
  /-- The cup product is left-separating: every nonzero class pairs nontrivially with some
  class on its right. -/
  cup_separatingLeft : ∀ a : cohomFp p G 1, a ≠ 0 → ∃ b : cohomFp p G 1, cupFp p G a b ≠ 0
  /-- The cup product is right-separating: every nonzero class pairs nontrivially with some
  class on its left. -/
  cup_separatingRight : ∀ b : cohomFp p G 1, b ≠ 0 → ∃ a : cohomFp p G 1, cupFp p G a b ≠ 0

end Predicate

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace IsDemushkin

variable (hG : IsDemushkin p G)
include hG

/-- *A Demushkin group is topologically finitely generated*: its $`H^1(G, \mathbb{F}_p)` is
finite-dimensional, and the dimension of $`H^1(G, \mathbb{F}_p)` is the topological generator rank.
-/
theorem isTopologicallyFinitelyGenerated : IsTopologicallyFinitelyGenerated G :=
  hG.isProP.finite_cohomFp_one_iff.1 hG.finite_cohomFp_one

end IsDemushkin

/-- *The rank of a Demushkin group*: its topological generator rank, as a natural number. Every
numerical statement about a Demushkin group is about this accessor. -/
noncomputable def demushkinRank (hG : IsDemushkin p G) : ℕ :=
  topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated

/-- The rank of a Demushkin group is its topological generator rank. -/
theorem demushkinRank_def (hG : IsDemushkin p G) :
    demushkinRank hG = topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated :=
  (rfl)

/-- *The rank of a presented Demushkin group is the number of generators* when the relators lie
in the Frattini subgroup: such a presentation is minimal. -/
theorem demushkinRank_presentedProP {X : Type v} {rels : Set (freeProP p X)}
    (hrels : rels ⊆ proPFrattini p (freeProP p X)) (hG : IsDemushkin p (presentedProP p X rels)) :
    demushkinRank hG = Nat.card X := by
  -- the generators are linearly independent in the finite Frattini quotient, so `X` is finite
  have : Finite X := by
    have := hG.isTopologicallyFinitelyGenerated.finite_quotient_proPFrattini p
    exact Finite.of_injective _
      (presentedProP.linearIndependent_frattiniQuotient_of rels hrels).injective
  rw [demushkinRank_def]
  exact (presentedProP.topologicalGeneratorRankNat_eq_card_iff rels).mpr hrels

/-- The rank of a Demushkin group is an isomorphism invariant. -/
theorem demushkinRank_congr {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H] (hG : IsDemushkin p G) (hH : IsDemushkin p H)
    (e : G ≃ₜ* H) : demushkinRank hG = demushkinRank hH :=
  topologicalGeneratorRankNat_congr e _

namespace IsDemushkin

variable (hG : IsDemushkin p G)
include hG

/-- *The rank of a Demushkin group is the dimension of $`H^1(G, \mathbb{F}_p)`.* -/
theorem finrank_cohomFp_one : Module.finrank (ZMod p) (cohomFp p G 1) = demushkinRank hG :=
  hG.isProP.finrank_cohomFp_one hG.isTopologicallyFinitelyGenerated

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
/-- *$`H^2(G, \mathbb{F}_p)` of a Demushkin group is finite*, being one-dimensional over
$`\mathbb{F}_p`. -/
theorem finite_cohomFp_two : Finite (cohomFp p G 2) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have := Module.finite_of_finrank_eq_succ hG.finrank_cohomFp_two
  Module.finite_of_finite (ZMod p)

/-- *A Demushkin group is a one-relator pro-{lean}`p` group.* On any finite type {lean}`X` with
{lean}`demushkinRank hG` elements, a Demushkin group {lean}`G` is presented by a single relator $`r`
of the free pro-{lean}`p` group on {lean}`X`, and $`r` lies in the Frattini subgroup
$`\Phi(F) = \operatorname{closure}(F^p [F, F])`, so the presentation is minimal: the number of
relators of a minimal presentation is the dimension of $`H^2(G, \mathbb{F}_p)`, which is $`1`. -/
theorem exists_mem_proPFrattini_continuousMulEquiv_presentedProP (X : Type u) [Finite X]
    (hX : Nat.card X = demushkinRank hG) :
    ∃ r ∈ proPFrattini p (freeProP p X), Nonempty (presentedProP p X {r} ≃ₜ* G) := by
  obtain ⟨rels, hrels, ⟨e⟩⟩ := hG.isProP.exists_subset_proPFrattini_continuousMulEquiv_presentedProP
    hG.isTopologicallyFinitelyGenerated X hX
  -- The explicit `H²(G, 𝔽_p)` needs an action of `G` on `𝔽_p`; the trivial one is installed.
  let : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  -- `H²(G, 𝔽_p)` is one-dimensional, so the relation subgroup is normally generated by one element.
  have h2 : Module.finrank (ZMod p) (H2 G (ZMod p)) = 1 := by
    rw [← (cohomFpLinearEquivH2 p G htriv).finrank_eq]
    exact hG.finrank_cohomFp_two
  have hfin : Finite (H2 G (ZMod p)) :=
    (cohomFpLinearEquivH2 p G htriv).toEquiv.finite_iff.1 hG.finite_cohomFp_two
  have hfg := (presentedProP.finite_H2_iff rels hrels e).1 hfin
  obtain ⟨s, hs, hsR⟩ := (presentedProP.finrank_H2_le_iff rels hrels e hfg 1).1 h2.le
  obtain ⟨x, hx⟩ := Finset.card_le_one_iff_subset_singleton.1 hs
  -- The closed normal closure of the relators is that of the single relator `x`.
  have hR : (normalClosure rels).topologicalClosure =
      (normalClosure {(x : freeProP p X)}).topologicalClosure := by
    refine le_antisymm (hsR.symm.trans_le ?_) ?_
    · refine (topologicalClosure_normalClosure_le_iff (isClosed_topologicalClosure _)).2 ?_
      refine ((Set.image_mono (Finset.coe_subset.2 hx)).trans ?_).trans
        (subset_normalClosure.trans (le_topologicalClosure _))
      rw [Finset.coe_singleton, Set.image_singleton]
    · exact (topologicalClosure_normalClosure_le_iff (isClosed_topologicalClosure _)).2
        (Set.singleton_subset_iff.2 x.property)
  exact ⟨x, (topologicalClosure_normalClosure_le_iff isClosed_proPFrattini).2 hrels x.property,
    ⟨(presentedProP.congrOfClosureEq hR).symm.trans e⟩⟩

/-- *A Demushkin group is a one-relator pro-{lean}`p` group on {forward_lean}`Fin n`*,
$`n = \operatorname{demushkinRank}(hG)`: it is presented by a single relator $`r \in \Phi(F)` of the
free pro-{lean}`p` group on {lean}`Fin (demushkinRank hG)`, whatever the universe of {lean}`G`. -/
theorem exists_mem_proPFrattini_continuousMulEquiv_presentedProP_fin :
    ∃ r ∈ proPFrattini p (freeProP p (Fin (demushkinRank hG))),
      Nonempty (presentedProP p (Fin (demushkinRank hG)) {r} ≃ₜ* G) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := hG.exists_mem_proPFrattini_continuousMulEquiv_presentedProP
    (ULift.{u} (Fin (demushkinRank hG))) (by simp)
  set φ : freeProP p (ULift.{u} (Fin (demushkinRank hG))) ≃ₜ* freeProP p (Fin (demushkinRank hG)) :=
    freeProP.uliftEquiv p (Fin (demushkinRank hG))
  refine ⟨φ r, ?_, ⟨(presentedProP.congr φ ?_ ?_).symm.trans e⟩⟩
  · rw [← φ.map_proPFrattini_eq]
    exact Subgroup.mem_map_of_mem _ hr
  · intro s hs
    rw [Set.mem_singleton_iff.1 hs]
    exact presentedProP.mk_relator _ (Set.mem_singleton _)
  · intro s hs
    rw [Set.mem_singleton_iff.1 hs, φ.symm_apply_apply]
    exact presentedProP.mk_relator _ (Set.mem_singleton _)

/-- *A Demushkin group has positive rank*: on an empty generating type the presented group is
trivial, and a trivial group has vanishing $`H^2(G, \mathbb{F}_p)`, which is not one-dimensional. -/
theorem demushkinRank_pos : 0 < demushkinRank hG := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  obtain ⟨r, -, ⟨e⟩⟩ := hG.exists_mem_proPFrattini_continuousMulEquiv_presentedProP
    (ULift.{u} (Fin 0)) (by simp [h0])
  have : Subsingleton (presentedProP p (ULift.{u} (Fin 0)) {r}) :=
    (presentedProP.mk_surjective p {r}).subsingleton
  have : Subsingleton G := e.symm.injective.subsingleton
  -- The explicit `H²(G, 𝔽_p)` needs an action of `G` on `𝔽_p`; the trivial one is installed.
  let : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  have h2 : Module.finrank (ZMod p) (H2 G (ZMod p)) = 0 := Module.finrank_zero_of_subsingleton
  rw [← (cohomFpLinearEquivH2 p G htriv).finrank_eq, hG.finrank_cohomFp_two] at h2
  exact one_ne_zero h2

end IsDemushkin

/-- *A presentation of a Demushkin group has at least one generator*: the rank of the group is
positive and at most the number of generators. -/
theorem IsDemushkin.card_pos_presentedProP {X : Type v} [Finite X] {rels : Set (freeProP p X)}
    (hG : IsDemushkin p (presentedProP p X rels)) : 0 < Nat.card X := by
  have h := hG.demushkinRank_pos
  rw [demushkinRank_def] at h
  exact h.trans_le (presentedProP.topologicalGeneratorRankNat_le_card rels)

/-- *A relator presenting a Demushkin group lies in the Frattini subgroup*: a one-relator
presentation $`\langle X \mid r\rangle` of a Demushkin group on a finite type {lean}`X` is minimal.
In the count $`\#X + \dim H^2(G, \mathbb{F}_p) = d(G) + d(R / R^p[R, F])` of the presentation,
$`H^2(G, \mathbb{F}_p)` is one-dimensional and the single relator normally generates $`R`, so
$`d(G) \ge \#X`, and $`d(G) \le \#X` always. -/
theorem IsDemushkin.mem_proPFrattini_of_presentedProP_singleton {X : Type v} [Finite X]
    {r : freeProP p X} (hG : IsDemushkin p (presentedProP p X {r})) :
    r ∈ proPFrattini p (freeProP p X) := by
  have hfin := presentedProP.isTopologicallyFinitelyGenerated_quotient_pLowerCentralStep_of_finite
    (p := p) (Set.finite_singleton r)
  have h1 := presentedProP.card_add_finrank_cohomFp_two (ContinuousMulEquiv.refl _) hfin
  have h2 := presentedProP.topologicalGeneratorRankNat_quotient_pLowerCentralStep_le_card
    (p := p) (Set.finite_singleton r)
  have h3 := presentedProP.topologicalGeneratorRankNat_le_card (p := p) {r}
  rw [hG.finrank_cohomFp_two] at h1
  rw [Nat.card_unique] at h2
  exact Set.singleton_subset_iff.1
    ((presentedProP.topologicalGeneratorRankNat_eq_card_iff {r}).1 (by omega))

/-- *A free pro-{lean}`p` group is not Demushkin*: its $`H^2(F, \mathbb{F}_p)` vanishes, so it is
not one-dimensional. This covers the trivial group and $`\mathbb{Z}_p`. -/
theorem not_isDemushkin_freeProP (X : Type u) : ¬ IsDemushkin p (freeProP p X) := fun h ↦ by
  -- The explicit `H²(F, 𝔽_p)` needs an action of `F` on `𝔽_p`; the trivial one is installed.
  let : DistribMulAction (freeProP p X) (ZMod p) :=
    DistribMulAction.compHom (ZMod p) (1 : freeProP p X →* (ZMod p)ˣ)
  have htriv : ∀ (g : freeProP p X) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul (freeProP p X) (ZMod p) :=
    ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  have := freeProP.subsingleton_H2_zmod (p := p) (X := X)
  have h2 : Module.finrank (ZMod p) (H2 (freeProP p X) (ZMod p)) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [← (cohomFpLinearEquivH2 p (freeProP p X) htriv).finrank_eq, h.finrank_cohomFp_two] at h2
  exact one_ne_zero h2

end TauCeti
