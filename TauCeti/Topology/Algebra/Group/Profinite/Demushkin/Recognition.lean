/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CharacterExtension
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Cup
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CohomologicalDimension
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.OpenSubgroup
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.EulerCharacteristic.ThreeTerm
import scripts.DocRoles

set_option doc.verso true

/-!
# Recognising Demushkin groups by the cohomology of their open subgroups

A Demushkin group is a pro-$`p` group with finite-dimensional $`H^1(G, \mathbb{F}_p)`,
one-dimensional $`H^2(G, \mathbb{F}_p)` and a nondegenerate cup product $`H^1 \times H^1 \to H^2`.
This file proves that the cup product condition can be replaced by conditions on the open normal
subgroups of index $`p`, for a group of $`p`-cohomological dimension at most $`2`, and assembles the
resulting recognition criteria (NSW (3.9.15), due to Andozhskii and to Dummit–Labute): a
topologically finitely generated one-relator pro-$`p` group $`G` with $`d(G) > 1` is Demushkin if
and only if $`cd_p G = 2` and $`\dim H^2(N, \mathbb{F}_p) = 1` for every open normal subgroup $`N`,
if and only if $`cd_p G = 2` and $`d(N) - 2 = [G : N] (d(G) - 2)` for every open normal subgroup
$`N`; in both criteria $`N` may range over the open normal subgroups of index $`p` only.

The two implications towards {forward_lean (ns := TauCeti.CohomologicalDimensionLE)}`IsDemushkin`,
in the namespace {name}`TauCeti.CohomologicalDimensionLE`, are:

* if $`\dim H^2(U, \mathbb{F}_p) = 1` for every open normal subgroup $`U` of index $`p`, then $`G`
  is Demushkin
  ({forward (full := TauCeti.CohomologicalDimensionLE.isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq)}`isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq`);
* if $`d(U) - 2 = [G : U] (d(G) - 2)` for every open normal subgroup $`U` of index $`p`, where $`d`
  is the topological generator rank, then $`G` is Demushkin
  ({forward (full := TauCeti.CohomologicalDimensionLE.isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq)}`isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq`).

The second statement reduces to the first through the three-term Euler formula
$`1 - d(U) + \dim H^2(U, \mathbb{F}_p) = [G : U] (1 - d(G) + \dim H^2(G, \mathbb{F}_p))`.

The first is a counting argument. Suppose that a nonzero, hence surjective, character
$`\chi : G \to \mathbb{F}_p` cups trivially with every class of $`H^1(G, \mathbb{F}_p)`, and let
$`U = \ker \chi`. In the short exact sequence
$`0 \to \mathbb{F}_p \to E(\chi) \to \mathbb{F}_p \to 0` of the extension module $`E(\chi)` attached
to $`\chi`, the connecting map $`H^1(G, \mathbb{F}_p) \to H^2(G, \mathbb{F}_p)` is the cup product
with $`\chi`, hence zero, and $`H^3(G, \mathbb{F}_p) = 0` because $`cd_p G \le 2`. So
$`H^2(G, E(\chi))` is an extension of $`H^2(G, \mathbb{F}_p)` by $`H^2(G, \mathbb{F}_p)`, of order
$`|H^2(G, \mathbb{F}_p)|^2`. On the other hand $`E(\chi)` is a quotient of the permutation module
$`\operatorname{Coind}_U^G \mathbb{F}_p`, by a kernel killed by $`p`, so $`H^2(G, E(\chi))` is a
quotient of $`H^2(G, \operatorname{Coind}_U^G \mathbb{F}_p) \cong H^2(U, \mathbb{F}_p)` (Shapiro).
Hence $`|H^2(G, \mathbb{F}_p)|^2 \le |H^2(U, \mathbb{F}_p)|`
({forward}`TauCeti.CohomologicalDimensionLE.natCard_H2_sq_le_natCard_H2_ker`), which is impossible
when both groups have order $`p`.

The converse implications, that a Demushkin group satisfies both conditions, rest on Tate's theorem
$`cd_p G = 2` for an infinite Demushkin group and on the open-subgroup theorem of
{module}`TauCeti.Topology.Algebra.Group.Profinite.Demushkin.OpenSubgroup`: an open subgroup $`U` of
an infinite Demushkin group is Demushkin, so $`\dim H^2(U, \mathbb{F}_p) = 1`, with rank
$`n(U) - 2 = [G : U] (n(G) - 2)`. The hypothesis $`d(G) > 1` makes the Demushkin group infinite,
which excludes $`\mathbb{Z}/2`, the finite Demushkin group, whose $`cd_2` is infinite.

## Main results

* {forward}`TauCeti.CohomologicalDimensionLE.natCard_H2_sq_le_natCard_H2_ker`: a surjective
  character that cups trivially with $`H^1(G, \mathbb{F}_p)` has
  $`|H^2(G, \mathbb{F}_p)|^2 \le |H^2(\ker \chi, \mathbb{F}_p)|`, when $`cd_p G \le 2`.
* {forward (full := TauCeti.CohomologicalDimensionLE.exists_cupFp_ne_zero_of_finrank_cohomFp_two_openSubgroup_index_eq)}`exists_cupFp_ne_zero_of_finrank_cohomFp_two_openSubgroup_index_eq`,
  in the same namespace: under $`\dim H^2(G, \mathbb{F}_p) = 1` and $`\dim H^2(U, \mathbb{F}_p) = 1`
  for the subgroups of index $`p`, no nonzero class of $`H^1(G, \mathbb{F}_p)` cups trivially with
  all of $`H^1(G, \mathbb{F}_p)`.
* {forward}`TauCeti.CohomologicalDimensionLE.isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq`:
  the recognition criterion through $`\dim H^2` of the open normal subgroups of index $`p`.
* {forward (full := TauCeti.CohomologicalDimensionLE.isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq)}`isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq`,
  in the same namespace: the recognition criterion through the ranks of the open normal subgroups of
  index $`p`.
* {forward}`TauCeti.isDemushkin_iff_finrank_cohomFp_two_openSubgroup` and
  {forward}`TauCeti.isDemushkin_iff_finrank_cohomFp_two_openSubgroup_index_eq`: *the recognition
  criterion through $`\dim H^2`*, as an equivalence: $`G` is Demushkin if and only if $`cd_p G = 2`
  and $`\dim H^2(U, \mathbb{F}_p) = 1` for every open normal $`U`, respectively for every open
  normal $`U` of index $`p`. The first does not assume $`\dim H^2(G, \mathbb{F}_p) = 1`, which is
  the case $`U = \top`.
* {forward}`TauCeti.isDemushkin_iff_topologicalGeneratorRankNat_openSubgroup` and
  {forward}`TauCeti.isDemushkin_iff_topologicalGeneratorRankNat_openSubgroup_index_eq`: *the
  recognition criterion through the ranks*, as an equivalence: $`G` is Demushkin if and only if
  $`cd_p G = 2` and $`d(U) - 2 = [G : U] (d(G) - 2)` for every open normal $`U`, respectively for
  every open normal $`U` of index $`p`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.15).
* D. S. Dummit, J. P. Labute, _On a new characterization of Demuškin groups_, Invent. Math. 73
  (1983), 413–418.
-/

public section

namespace TauCeti

open ContCohomology

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the trivial
-- actions below are the ones the explicit cohomology is stated against.
attribute [local instance 2000] Ring.toAddCommGroup

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

namespace CohomologicalDimensionLE

section Counting

variable [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
  (htriv : ∀ (g : G) (x : ZMod p), g • x = x) (hcd : CohomologicalDimensionLE.{u} p G 2)
include htriv hcd

/-- *A character cupping trivially with $`H^1` bounds $`H^2` of its kernel from below.* Let
{lean}`G` be a profinite group with $`cd_p G \le 2` and let $`\chi : G \to \mathbb{F}_p` be a
surjective continuous character with $`\chi \smile y = 0` in $`H^2(G, \mathbb{F}_p)` for every
$`y \in H^1(G, \mathbb{F}_p)`. Then $`|H^2(G, \mathbb{F}_p)|^2 \le |H^2(\ker \chi, \mathbb{F}_p)|`,
when the right-hand side is finite. -/
theorem natCard_H2_sq_le_natCard_H2_ker (χ : G →ₜ* Multiplicative (ZMod p))
    (hχ : Function.Surjective χ)
    (hcup : ∀ y : H1 G (ZMod p), explicitCup11 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul
      continuous_mul (smul_mul_smul_of_smul_eq_self htriv)
      ((H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul χ)) y = 0)
    [Finite (H2 (χ : G →* Multiplicative (ZMod p)).ker (ZMod p))] :
    Nat.card (H2 G (ZMod p)) ^ 2 ≤
      Nat.card (H2 (χ : G →* Multiplicative (ZMod p)).ker (ZMod p)) := by
  set N := (χ : G →* Multiplicative (ZMod p)).ker
  have hN : ∀ n ∈ N, χ n = 1 := fun n hn ↦ hn
  have hNker : ∀ g : G, χ g = 1 → g ∈ N := fun g hg ↦ hg
  have hNopen : IsOpen (N : Set G) := (isOpen_discrete {1}).preimage χ.continuous
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hNopen
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  -- `cd_p G ≤ 2` kills the canonical `H³` of every discrete module killed by `p`
  have h3 : ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A], (∀ a : A, p • a = 0) →
      Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G A)) := fun A _ _ _ _ _ hA ↦
    cohomologicalDimensionLE_iff.mp hcd A (fun a ↦ ⟨1, by rw [pow_one, hA]⟩)
      3 (by norm_num)
  have : ContinuousSMul G (ULift.{u} (ZMod p)) :=
    ⟨continuous_snd.congr fun q ↦ ULift.ext (htriv q.1 q.2.down).symm⟩
  -- the trivial modules `𝔽_p` in the universe of `G` have the `H²` of `𝔽_p`
  have hA : Nat.card (H2 G (ULift.{u} (ZMod p))) = Nat.card (H2 G (ZMod p)) :=
    Nat.card_congr (explicitMap2Equiv G (ULift.{u} (ZMod p)) G (ZMod p)
      (ContinuousMulEquiv.refl G) AddEquiv.ulift continuous_of_discreteTopology
      continuous_of_discreteTopology fun _ _ ↦ rfl).toEquiv
  -- the connecting map of `0 → 𝔽_p → E(χ) → 𝔽_p → 0` is `χ ⌣ -`, which vanishes
  set S := CharacterExtension.shortExact χ htriv
  have hδ : ∀ x, S.explicitDelta1 x = 0 := fun x ↦ by
    rw [CharacterExtension.explicitDelta1_shortExact]
    refine (explicitMap2Equiv G (ULift.{u} (ZMod p)) G (ZMod p) (ContinuousMulEquiv.refl G)
      AddEquiv.ulift continuous_of_discreteTopology continuous_of_discreteTopology
      fun _ _ ↦ rfl).injective ?_
    rw [map_zero]
    -- `erw`: the additive structure of `ZMod p` here is `Ring.toAddCommGroup`, preferred locally,
    -- which agrees with the one in `explicitMap2Equiv_apply` only up to unfolding instances
    erw [explicitMap2Equiv_apply]
    rw [explicitMap2_explicitCup11 (μ' := AddMonoidHom.mul) (hμ' := continuous_mul)
      (hequiv' := smul_mul_smul_of_smul_eq_self htriv)
      (φ := (ContinuousMulEquiv.refl G).toContinuousMonoidHom) (fM := AddMonoidHom.id (ZMod p))
      (fN := AddEquiv.ulift.toAddMonoidHom) (fP := AddEquiv.ulift.toAddMonoidHom)
      (hcM := continuous_id) (hcN := continuous_of_discreteTopology)
      (hcP := continuous_of_discreteTopology) (hfM := fun _ _ ↦ rfl) (hfN := fun _ _ ↦ rfl)
      (hfP := fun _ _ ↦ rfl) (hpair := fun _ _ ↦ rfl)]
    convert hcup _ using 2
    rw [H1EquivOfSmulEqSelf_symm_apply]
    -- `erw`: the cup product of `hcup` carries the continuity proof `continuous_mul` of
    -- multiplication, which matches the pairing `AddMonoidHom.mul` only up to unfolding
    erw [explicitMap1_mk]
    congr 2
    ext g
    exact cocyclesMap1_apply ..
  -- `H²(G, E(χ))` has order `|H²(G, 𝔽_p)|²`
  have h3A := h3 (ULift.{u} (ZMod p)) fun a ↦ ULift.ext (by simp)
  have hπ := S.explicitCoeff2_proj_surjective_of_subsingleton
  have hι : Function.Injective
      (explicitCoeff2 G _ S.inclDistribMulActionHom continuous_of_discreteTopology) := by
    rw [← AddMonoidHom.ker_eq_bot_iff, ← S.explicitLongExact_H2A, eq_bot_iff]
    rintro _ ⟨x, rfl⟩
    exact hδ x
  have hE : Nat.card (H2 G (CharacterExtension χ)) = Nat.card (H2 G (ZMod p)) ^ 2 := by
    rw [← AddSubgroup.card_ker_mul_card_of_surjective hπ, ← S.explicitLongExact_H2B,
      ← Nat.card_congr (AddMonoidHom.ofInjective hι).toEquiv, hA, sq]
  -- `E(χ)` is the quotient of `Coind_N^G 𝔽_p` by the kernel `K` of the trace map
  set T := CharacterExtension.coindTrace χ htriv hN
  set K := (T : DiscreteCoind G N (ZMod p) →+ CharacterExtension χ).ker
  have hT : ∀ f, (T : DiscreteCoind G N (ZMod p) →+ CharacterExtension χ) f = T f := fun f ↦
    congrFun (DistribMulActionHom.coe_fn_coe T) f
  have hK : ∀ g : G, ∀ f ∈ K, g • f ∈ K := fun g f hf ↦ by
    rw [AddMonoidHom.mem_ker, hT] at hf ⊢
    rw [map_smul, hf, smul_zero]
  let := K.restrictDistribMulAction hK
  have := K.restrictDistribMulAction_continuousSMul hK
  let S' : DiscreteShortExact G K (DiscreteCoind G N (ZMod p)) (CharacterExtension χ) :=
    { incl := K.subtype
      proj := T
      incl_equivariant := K.restrictDistribMulAction_coe_smul hK
      proj_equivariant := fun g f ↦ by rw [hT, hT, map_smul]
      incl_injective := K.subtype_injective
      proj_surjective := fun x ↦ by
        obtain ⟨f, hf⟩ := CharacterExtension.coindTrace_surjective χ htriv hN hNker hχ x
        exact ⟨f, (hT f).trans hf⟩
      exact := fun f ↦ ⟨fun hf ↦ ⟨⟨f, hf⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.property⟩ }
  -- `Coind_N^G 𝔽_p`, hence `K`, is killed by `p`
  have hp0 : ∀ f : DiscreteCoind G N (ZMod p), p • f = 0 :=
    DiscreteCoind.nsmul_eq_zero (ZModModule.char_nsmul_eq_zero p)
  have h3K := h3 K fun a ↦ Subtype.ext (by rw [AddSubgroup.coe_nsmul, hp0, AddSubgroup.coe_zero])
  have hπ' := S'.explicitCoeff2_proj_surjective_of_subsingleton
  -- Shapiro's lemma identifies `H²(G, Coind_N^G 𝔽_p)` with `H²(N, 𝔽_p)`
  have hSh := explicitShapiro2 G N (ZMod p) (N.isClosed_of_isOpen hNopen)
  have : Finite (H2 G (DiscreteCoind G N (ZMod p))) := Finite.of_equiv _ hSh.symm.toEquiv
  calc Nat.card (H2 G (ZMod p)) ^ 2 = Nat.card (H2 G (CharacterExtension χ)) := hE.symm
    _ ≤ Nat.card (H2 G (DiscreteCoind G N (ZMod p))) := Nat.card_le_card_of_surjective _ hπ'
    _ = Nat.card (H2 N (ZMod p)) := Nat.card_congr hSh.toEquiv

end Counting

section Recognition

variable (hcd : CohomologicalDimensionLE.{u} p G 2)
include hcd

/-- *$`H^2` of the subgroups of index {lean}`p` makes the cup product nondegenerate.* Let {lean}`G`
be a profinite group with $`cd_p G \le 2` and $`\dim H^2(G, \mathbb{F}_p) = 1` such that
$`\dim H^2(U, \mathbb{F}_p) = 1` for every open normal subgroup $`U` of index {lean}`p`. Then every
nonzero $`a \in H^1(G, \mathbb{F}_p)` has $`a \smile b \ne 0` for some
$`b \in H^1(G, \mathbb{F}_p)`. Otherwise the character $`\chi` of {lean}`a` would give
$`|H^2(G, \mathbb{F}_p)|^2 \le |H^2(\ker \chi, \mathbb{F}_p)|`
({name}`natCard_H2_sq_le_natCard_H2_ker`), that is $`p^2 \le p`. -/
theorem exists_cupFp_ne_zero_of_finrank_cohomFp_two_openSubgroup_index_eq
    (h2 : Module.finrank (ZMod p) (cohomFp p G 2) = 1)
    (hU : ∀ U : OpenSubgroup G, (U : Subgroup G).Normal → (U : Subgroup G).index = p →
      Module.finrank (ZMod p) (cohomFp p (U : Subgroup G) 2) = 1)
    {a : cohomFp p G 1} (ha : a ≠ 0) : ∃ b, cupFp p G a b ≠ 0 := by
  -- The explicit models need an action of `G` on `𝔽_p`; the trivial one is installed for the
  -- duration of the proof and does not appear in the statement.
  let _ := trivialZModAction p G
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  by_contra! hcon
  -- the character `χ` of `a`
  set x := cohomFpAddEquivH1 p G htriv a
  set χ := Additive.toMul (H1EquivOfSmulEqSelf htriv x)
  have hx : (H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul χ) = x := by
    rw [ofMul_toMul, AddEquiv.symm_apply_apply]
  have hcup : ∀ y : H1 G (ZMod p), explicitCup11 G (ZMod p) (ZMod p) (ZMod p) AddMonoidHom.mul
      continuous_mul (smul_mul_smul_of_smul_eq_self htriv)
      ((H1EquivOfSmulEqSelf htriv).symm (Additive.ofMul χ)) y = 0 := fun y ↦ by
    have h := (cupFp_eq_zero_iff p G htriv a ((cohomFpAddEquivH1 p G htriv).symm y)).1 (hcon _)
    rw [AddEquiv.apply_symm_apply] at h
    rw [hx]
    exact h
  -- `χ` is nonzero, hence onto, `𝔽_p` having prime order
  have hχ : (χ : G →* Multiplicative (ZMod p)) ≠ 1 := fun h ↦ ha <| by
    have h' : χ = 1 := ContinuousMonoidHom.ext fun g ↦ DFunLike.congr_fun h g
    have hx0 : x = 0 := by rw [← hx, h', ofMul_one, map_zero]
    exact (cohomFpAddEquivH1 p G htriv).map_eq_zero_iff.1 hx0
  have hcardM : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have : Fact (Nat.card (Multiplicative (ZMod p))).Prime := ⟨by rw [hcardM]; exact hp.out⟩
  have hrange : (χ : G →* Multiplicative (ZMod p)).range = ⊤ :=
    ((χ : G →* Multiplicative (ZMod p)).range.eq_bot_or_eq_top_of_prime_card).resolve_left
      fun h ↦ hχ (MonoidHom.range_eq_bot_iff.1 h)
  -- its kernel is an open normal subgroup of index `p`
  set N := (χ : G →* Multiplicative (ZMod p)).ker
  have hNopen : IsOpen (N : Set G) := (isOpen_discrete {1}).preimage χ.continuous
  have hNindex : N.index = p := by
    rw [Subgroup.index_ker, hrange, Subgroup.card_top, hcardM]
  have : CompactSpace N := isCompact_iff_compactSpace.mp (N.isClosed_of_isOpen hNopen).isCompact
  have hN2 := hU ⟨N, hNopen⟩ (MonoidHom.normal_ker _) hNindex
  have : Module.Finite (ZMod p) (cohomFp p N 2) := Module.finite_of_finrank_eq_succ hN2
  have hcardN : Nat.card (H2 N (ZMod p)) = p := by
    rw [natCard_H2_eq_pow_finrank_cohomFp_two p N fun n m ↦ htriv n m, hN2, pow_one]
  have : Finite (H2 N (ZMod p)) :=
    Nat.finite_of_card_ne_zero (by rw [hcardN]; exact hp.out.ne_zero)
  have hle := natCard_H2_sq_le_natCard_H2_ker htriv hcd χ (MonoidHom.range_eq_top.1 hrange)
    hcup
  have : Module.Finite (ZMod p) (cohomFp p G 2) := Module.finite_of_finrank_eq_succ h2
  rw [natCard_H2_eq_pow_finrank_cohomFp_two p G htriv, h2, pow_one, hcardN] at hle
  have := hp.out.two_le
  nlinarith

/-- *Recognition of Demushkin groups by $`H^2` of the subgroups of index {lean}`p`* (NSW (3.9.15),
the implication from (ii) to (i), in the sharpened form over the subgroups of index {lean}`p`). Let
{lean}`G` be a topologically finitely generated pro-{lean}`p` group with $`cd_p G \le 2` and
$`\dim H^2(G, \mathbb{F}_p) = 1`. If $`\dim H^2(U, \mathbb{F}_p) = 1` for every open normal subgroup
$`U` of index {lean}`p`, then {lean}`G` is a Demushkin group. -/
theorem isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (h2 : Module.finrank (ZMod p) (cohomFp p G 2) = 1)
    (hU : ∀ U : OpenSubgroup G, (U : Subgroup G).Normal → (U : Subgroup G).index = p →
      Module.finrank (ZMod p) (cohomFp p (U : Subgroup G) 2) = 1) :
    IsDemushkin p G := by
  have hsep : ∀ a : cohomFp p G 1, a ≠ 0 → ∃ b, cupFp p G a b ≠ 0 := fun _ ha ↦
    hcd.exists_cupFp_ne_zero_of_finrank_cohomFp_two_openSubgroup_index_eq h2 hU ha
  exact
    { isProP := hG
      finite_cohomFp_one := hG.finite_cohomFp_one_iff.2 hfg
      finrank_cohomFp_two := h2
      cup_separatingLeft := hsep
      cup_separatingRight := fun b hb ↦ by
        obtain ⟨a, ha⟩ := hsep b hb
        exact ⟨a, fun h ↦ ha ((cupFp_eq_zero_comm p G a b).1 h)⟩ }

/-- *Recognition of Demushkin groups by the ranks of the subgroups of index {lean}`p`* (NSW
(3.9.15), the implication from (iii) to (i), in the sharpened form over the subgroups of index
{lean}`p`). Let {lean}`G` be a topologically finitely generated pro-{lean}`p` group with
$`cd_p G \le 2` and $`\dim H^2(G, \mathbb{F}_p) = 1`. If $`d(U) - 2 = [G : U] (d(G) - 2)` for every
open normal subgroup $`U` of index {lean}`p`, where $`d` is the topological generator rank, then
{lean}`G` is a Demushkin group. -/
theorem isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq (hG : IsProP p G)
    (hfg : IsTopologicallyFinitelyGenerated G) (h2 : Module.finrank (ZMod p) (cohomFp p G 2) = 1)
    (hU : ∀ U : OpenSubgroup G, (U : Subgroup G).Normal → (U : Subgroup G).index = p →
      (topologicalGeneratorRankNat (U : Subgroup G) (hfg.of_openSubgroup U) : ℤ) - 2 =
        p * ((topologicalGeneratorRankNat G hfg : ℤ) - 2)) :
    IsDemushkin p G := by
  -- By the three-term Euler formula the rank condition says `dim H²(U, 𝔽_p) = 1`.
  refine isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq hcd hG hfg h2 fun U hUn hUi ↦ ?_
  -- The explicit models need an action of `G` on `𝔽_p`; the trivial one is installed for the
  -- duration of the proof and does not appear in the statement.
  let _ := trivialZModAction p G
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have : CompactSpace (U : Subgroup G) := isCompact_iff_compactSpace.mp U.isClosed.isCompact
  have : Module.Finite (ZMod p) (cohomFp p G 2) := Module.finite_of_finrank_eq_succ h2
  have : Finite (H2 G (ZMod p)) := Nat.finite_of_card_ne_zero (by
    rw [natCard_H2_eq_pow_finrank_cohomFp_two p G htriv]; exact pow_ne_zero _ hp.out.ne_zero)
  -- the three-term Euler formula for `U`
  have hE := one_sub_topologicalGeneratorRankNat_add_finrank_H2 hG hfg hcd U
  rw [← (cohomFpLinearEquivH2 p G htriv).finrank_eq, h2, hUi] at hE
  rw [(cohomFpLinearEquivH2 p (U : Subgroup G) fun u m ↦ htriv u m).finrank_eq]
  have hrank := hU U hUn hUi
  have : (Module.finrank (ZMod p) (H2 (U : Subgroup G) (ZMod p)) : ℤ) = 1 := by
    push_cast at hE
    linarith
  exact_mod_cast this

end Recognition

end CohomologicalDimensionLE

section Equivalences

variable (hG : IsProP p G) (hfg : IsTopologicallyFinitelyGenerated G)
  (h2 : Module.finrank (ZMod p) (cohomFp p G 2) = 1) (hn : 1 < topologicalGeneratorRankNat G hfg)
include hG hfg hn

omit h2 in
/-- *Recognition of Demushkin groups by $`H^2` of the open normal subgroups, as an equivalence* (NSW
(3.9.15), (i) ⇔ (ii)). A topologically finitely generated pro-{lean}`p` group {lean}`G` with
$`d(G) > 1` is a Demushkin group if and only if $`cd_p G = 2` and $`\dim H^2(U, \mathbb{F}_p) = 1`
for every open normal subgroup $`U`. The one-relator hypothesis $`\dim H^2(G, \mathbb{F}_p) = 1` of
NSW's statement is the case $`U = \top` of the right-hand side, so it is not assumed here. -/
theorem isDemushkin_iff_finrank_cohomFp_two_openSubgroup :
    IsDemushkin p G ↔ cohomologicalDimensionAt.{u} p G = 2 ∧
      ∀ U : OpenSubgroup G, (U : Subgroup G).Normal →
        Module.finrank (ZMod p) (cohomFp p (U : Subgroup G) 2) = 1 := by
  refine ⟨fun hD ↦ ?_, fun ⟨hcd, hU⟩ ↦ ?_⟩
  -- a Demushkin group of rank `> 1` is infinite, so Tate's theorem and the open-subgroup theorem
  -- apply
  · have : Infinite G := hD.infinite_of_one_lt_topologicalGeneratorRankNat hn
    exact ⟨hD.cohomologicalDimensionAt_eq_two, fun U _ ↦ hD.finrank_cohomFp_two_openSubgroup U⟩
  -- the one-relator hypothesis is the case `U = ⊤`, transported along `G ≃ₜ* ⊤`
  have h2 : Module.finrank (ZMod p) (cohomFp p G 2) = 1 :=
    (finrank_cohomFp_two_congr p Subgroup.topContinuousMulEquiv.symm).trans
      (hU ⊤ Subgroup.normal_top)
  exact CohomologicalDimensionLE.isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq
    ((cohomologicalDimensionAt_le_iff p G 2).1 hcd.le) hG hfg h2 fun U hUn _ ↦ hU U hUn

include h2

/-- *Recognition of Demushkin groups by $`H^2` of the subgroups of index {lean}`p`, as an
equivalence* (NSW (3.9.15), (i) ⇔ (ii), in the sharpened form over the subgroups of index
{lean}`p`). A topologically finitely generated one-relator pro-{lean}`p` group {lean}`G` with
$`d(G) > 1` is a Demushkin group if and only if $`cd_p G = 2` and $`\dim H^2(U, \mathbb{F}_p) = 1`
for every open normal subgroup $`U` of index {lean}`p`. -/
theorem isDemushkin_iff_finrank_cohomFp_two_openSubgroup_index_eq :
    IsDemushkin p G ↔ cohomologicalDimensionAt.{u} p G = 2 ∧
      ∀ U : OpenSubgroup G, (U : Subgroup G).Normal → (U : Subgroup G).index = p →
        Module.finrank (ZMod p) (cohomFp p (U : Subgroup G) 2) = 1 := by
  refine ⟨fun hD ↦ ?_, fun ⟨hcd, hU⟩ ↦
    CohomologicalDimensionLE.isDemushkin_of_finrank_cohomFp_two_openSubgroup_index_eq
      ((cohomologicalDimensionAt_le_iff p G 2).1 hcd.le) hG hfg h2 hU⟩
  obtain ⟨hcd, hU⟩ := (isDemushkin_iff_finrank_cohomFp_two_openSubgroup hG hfg hn).1 hD
  exact ⟨hcd, fun U hUn _ ↦ hU U hUn⟩

/-- *Recognition of Demushkin groups by the ranks of the open normal subgroups, as an equivalence*
(NSW (3.9.15), (i) ⇔ (iii)). A topologically finitely generated one-relator pro-{lean}`p` group
{lean}`G` with $`d(G) > 1` is a Demushkin group if and only if $`cd_p G = 2` and
$`d(U) - 2 = [G : U] (d(G) - 2)` for every open normal subgroup $`U`. -/
theorem isDemushkin_iff_topologicalGeneratorRankNat_openSubgroup :
    IsDemushkin p G ↔ cohomologicalDimensionAt.{u} p G = 2 ∧
      ∀ U : OpenSubgroup G, (U : Subgroup G).Normal →
        (topologicalGeneratorRankNat (U : Subgroup G) (hfg.of_openSubgroup U) : ℤ) - 2 =
          (U : Subgroup G).index * ((topologicalGeneratorRankNat G hfg : ℤ) - 2) := by
  refine ⟨fun hD ↦ ?_, fun ⟨hcd, hU⟩ ↦
    CohomologicalDimensionLE.isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq
      ((cohomologicalDimensionAt_le_iff p G 2).1 hcd.le) hG hfg h2
      fun U hUn hUi ↦ by rw [← hUi]; exact hU U hUn⟩
  -- a Demushkin group of rank `> 1` is infinite, so Tate's theorem and the open-subgroup theorem
  -- apply
  have : Infinite G := hD.infinite_of_one_lt_topologicalGeneratorRankNat hn
  refine ⟨hD.cohomologicalDimensionAt_eq_two, fun U _ ↦ ?_⟩
  have h := hD.demushkinRank_openSubgroup_sub_two U
  rw [demushkinRank_def, demushkinRank_def] at h
  -- the two proofs of topological finite generation agree by proof irrelevance
  exact h

/-- *Recognition of Demushkin groups by the ranks of the subgroups of index {lean}`p`, as an
equivalence* (NSW (3.9.15), (i) ⇔ (iii), in the sharpened form over the subgroups of index
{lean}`p`). A topologically finitely generated one-relator pro-{lean}`p` group {lean}`G` with
$`d(G) > 1` is a Demushkin group if and only if $`cd_p G = 2` and $`d(U) - 2 = p(d(G) - 2)` for
every open normal subgroup $`U` of index {lean}`p`. -/
theorem isDemushkin_iff_topologicalGeneratorRankNat_openSubgroup_index_eq :
    IsDemushkin p G ↔ cohomologicalDimensionAt.{u} p G = 2 ∧
      ∀ U : OpenSubgroup G, (U : Subgroup G).Normal → (U : Subgroup G).index = p →
        (topologicalGeneratorRankNat (U : Subgroup G) (hfg.of_openSubgroup U) : ℤ) - 2 =
          p * ((topologicalGeneratorRankNat G hfg : ℤ) - 2) := by
  refine ⟨fun hD ↦ ?_, fun ⟨hcd, hU⟩ ↦
    CohomologicalDimensionLE.isDemushkin_of_topologicalGeneratorRankNat_openSubgroup_index_eq
      ((cohomologicalDimensionAt_le_iff p G 2).1 hcd.le) hG hfg h2 hU⟩
  obtain ⟨hcd, hU⟩ := (isDemushkin_iff_topologicalGeneratorRankNat_openSubgroup hG hfg h2 hn).1 hD
  exact ⟨hcd, fun U hUn hUi ↦ by rw [← hUi]; exact hU U hUn⟩

end Equivalences

end TauCeti
