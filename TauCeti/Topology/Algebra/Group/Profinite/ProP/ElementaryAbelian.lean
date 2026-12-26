/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Free.Graded
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.CohomFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Rank
public import TauCeti.Topology.Algebra.Monoid
import scripts.DocRoles

set_option doc.verso true

/-!
# Generator rank and relation rank of an elementary abelian pro-$`p` group

Let $`G` be a finite elementary abelian $`p`-group, that is, a topologically finitely generated
profinite group whose pro-$`p` Frattini subgroup $`\Phi(G)` is trivial (such a group is
automatically pro-$`p`); the model is
$`(\mathbb{Z}/p)^X = X \to \operatorname{Multiplicative}(\operatorname{ZMod}(p))` for a finite type
$`X`. Its topological generator rank $`d = d(G)` satisfies $`|G| = p^d`, and its second cohomology
with trivial coefficients $`\mathbb{F}_p` has order $`p^{d (d + 1) / 2}`: the relation rank of $`G`
is $`d(d + 1) / 2`. In the model, $`d((\mathbb{Z}/p)^X) = \#X` and
$`r((\mathbb{Z}/p)^X) = \#X (\#X + 1) / 2`.

The last section drops the finiteness of the index type: the product $`(\mathbb{Z}/p)^{\iota}` of
copies of $`\mathbb{Z}/p` indexed by an arbitrary type $`\iota` has topological generator rank
$`\#\iota`, as a cardinal, so it is topologically finitely generated exactly when $`\iota` is
finite, and $`\prod_{i \in \mathbb{N}} \mathbb{Z}/p` has rank {forward_lean}`ℵ₀`. This is the basic
example of an abelian pro-$`p` group of infinite rank: the pro-$`p` Frattini subgroup of
$`(\mathbb{Z}/p)^{\iota}` is trivial for every $`\iota`, so for infinite $`\iota` the Frattini
quotient is the whole, infinite, group, and no finite set generates a dense subgroup.

The count is read off a minimal presentation. A minimal presentation $`G \cong F / R` by the free
pro-$`p` group $`F` of rank $`d` has $`R = \Phi(F)`
({name}`TauCeti.presentedProP.topologicalClosure_normalClosure_eq_proPFrattini`), which is the first
term $`\lambda_1(F)` of the lower $`p`-series, so
$`R / R^p[R, F] = \lambda_1(F) / \lambda_2(F) = \operatorname{gr}_1(F)` is the degree-one graded
piece, of order $`p^{d + \binom{d}{2}}` ({name}`TauCeti.freeProP.natCard_gradedPiece_one`). Since
$`H^2(G, \mathbb{F}_p)` has $`p^d(R / R^p[R, F])` elements
({name}`TauCeti.presentedProP.natCard_H2`) and $`R / R^p[R, F]` is elementary abelian, its rank is
its $`\mathbb{F}_p`-dimension $`d + \binom{d}{2} = d (d + 1) / 2`.

This is the value against which the normalisation of $`H^2` is checked: an $`H^2` counting
$`\binom{d}{2}` or $`d^2` classes for $`(\mathbb{Z}/p)^d` would be wrong. The counting statements
are about the order of the explicit continuous cohomology
$`\operatorname{H2}(G, \operatorname{ZMod}(p))`, with the action of $`G` on $`\mathbb{F}_p` carried
as an instance as in {module}`TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Rank`; no
triviality hypothesis is needed, since $`G` is pro-$`p` and a pro-$`p` group can only act trivially
on $`\mathbb{F}_p`
({name (scope := "TauCeti.Topology.Algebra.Group.Profinite.ProP.FixedPoints")}`TauCeti.IsProP.smul_zmod_eq_self`).
The count is then read as the $`\mathbb{F}_p`-dimension of the continuous cohomology
$`\operatorname{cohomFp}(p, G, 2)` with trivial coefficients, through
{name}`TauCeti.cohomFpLinearEquivH2`.

## Main results

* {forward}`TauCeti.natCard_H2_of_proPFrattini_eq_bot`: for a topologically finitely generated
  profinite group $`G` with $`\Phi(G) = 1`, $`H^2(G, \mathbb{F}_p)` has $`p^{d(G) (d(G) + 1) / 2}`
  elements; {forward}`TauCeti.finite_H2_of_proPFrattini_eq_bot` records its finiteness, and
  {forward}`TauCeti.finrank_cohomFp_two_of_proPFrattini_eq_bot` reads the count as
  $`\dim H^2(G, \mathbb{F}_p) = d(G) (d(G) + 1) / 2`.
* {forward}`TauCeti.topologicalGeneratorRankNat_pi_multiplicative_zmod`:
  $`d((\mathbb{Z}/p)^X) = \#X` for finite $`X`;
  {forward}`TauCeti.topologicalGeneratorRank_pi_multiplicative_zmod`:
  $`d((\mathbb{Z}/p)^{\iota}) = \#\iota` as cardinals for an arbitrary index type $`\iota`, with the
  consequences {forward}`TauCeti.isTopologicallyFinitelyGenerated_pi_multiplicative_zmod_iff` and
  {forward}`TauCeti.topologicalGeneratorRank_nat_pi_multiplicative_zmod`, the example
  $`d(\prod_{i \in \mathbb{N}} \mathbb{Z}/p) = \aleph_0`.
* {forward}`TauCeti.natCard_H2_pi_multiplicative_zmod`: $`H^2((\mathbb{Z}/p)^X, \mathbb{F}_p)` has
  $`p^{\#X (\#X + 1) / 2}` elements.
* {forward}`TauCeti.proPFrattini_multiplicative_zmod_eq_bot` and
  {forward}`TauCeti.topologicalGeneratorRankNat_multiplicative_zmod`: the cyclic group
  $`\mathbb{Z}/p` itself has trivial pro-$`p` Frattini subgroup and $`d(\mathbb{Z}/p) = 1`.
* {forward}`TauCeti.finrank_cohomFp_one_multiplicative_zmod` and
  {forward}`TauCeti.finrank_cohomFp_two_multiplicative_zmod`: $`H^1(\mathbb{Z}/p, \mathbb{F}_p)` and
  $`H^2(\mathbb{Z}/p, \mathbb{F}_p)` are one-dimensional.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.9.5).
* J.-P. Serre, _Galois Cohomology_, Chapter I, §4.2 and §4.3.
-/

public section

namespace TauCeti

open ContCohomology Subgroup

universe u

-- For prime `p`, `AddCommGroup (ZMod p)` is also derivable from `[IsSimpleAddGroup (ZMod p)]
-- [AddGroup.IsNilpotent (ZMod p)]`; that structure is not reducibly the ring one, so the
-- `DistribMulAction` hypotheses below would not match what the cohomology API expects.
-- Preferring the ring path locally keeps a single additive structure on `ZMod p`, as in
-- `TauCeti.Topology.Algebra.Group.Profinite.ProP.Relation.Rank`.
attribute [local instance 2000] Ring.toAddCommGroup

variable {p : ℕ}

section ElementaryAbelian

variable [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [DistribMulAction G (ZMod p)]
  [ContinuousSMul G (ZMod p)]

/-- *The relation rank of a finite elementary abelian {lean}`p`-group.* Let {lean}`G` be a
topologically finitely generated profinite group with trivial pro-{lean}`p` Frattini subgroup. Then
$`H^2(G, \mathbb{F}_p)` has $`p^{d (d + 1) / 2}` elements for every continuous action of {lean}`G`
on $`\mathbb{F}_p` (which is necessarily trivial), where $`d = d(G)` is the topological generator
rank: the relation rank of {lean}`G` is $`d(d + 1) / 2`. -/
theorem natCard_H2_of_proPFrattini_eq_bot (hfg : IsTopologicallyFinitelyGenerated G)
    (hΦ : proPFrattini p G = ⊥) :
    Nat.card (H2 G (ZMod p)) =
      p ^ (topologicalGeneratorRankNat G hfg * (topologicalGeneratorRankNat G hfg + 1) / 2) := by
  have hp : p.Prime := Fact.out
  set d := topologicalGeneratorRankNat G hfg
  -- A minimal presentation `G ≅ ⟨X ∣ rels⟩` on a type `X` with `d` elements; its relation
  -- subgroup is `R = Φ(F) = λ_1(F)`.
  obtain ⟨rels, hrels, ⟨e⟩⟩ :=
    (isProP_of_proPFrattini_eq_bot hΦ).exists_subset_proPFrattini_continuousMulEquiv_presentedProP
      hfg (ULift.{u} (Fin d)) (by rw [Nat.card_ulift, Nat.card_fin])
  set R := (normalClosure rels).topologicalClosure
  have hR1 : R = pLowerCentralSeries p (freeProP p (ULift.{u} (Fin d))) 1 :=
    (presentedProP.topologicalClosure_normalClosure_eq_proPFrattini hrels e hΦ).trans
      (pLowerCentralSeries_one_eq_proPFrattini hp).symm
  -- The quotient `R ⧸ Rᵖ[R, F]` is `gr_1(F)`, of order `p ^ (d + (d choose 2))`.
  have hcard : Nat.card (R ⧸ (pLowerCentralStep p R).subgroupOf R) = p ^ (d + d.choose 2) := by
    rw [natCard_quotient_pLowerCentralStep_eq_natCard_gradedPiece hR1,
      freeProP.natCard_gradedPiece_one, Nat.card_ulift, Nat.card_fin]
  have hfin : Finite (R ⧸ (pLowerCentralStep p R).subgroupOf R) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ hp.ne_zero)
  have hQfg : IsTopologicallyFinitelyGenerated (R ⧸ (pLowerCentralStep p R).subgroupOf R) :=
    isTopologicallyFinitelyGenerated_of_fg
  -- `H²(G, 𝔽_p)` has `p ^ d(R ⧸ Rᵖ[R, F])` elements, and `d(R ⧸ Rᵖ[R, F]) = d + (d choose 2)`
  -- because that quotient is elementary abelian.
  have hRc : IsClosed (R : Set (freeProP p (ULift.{u} (Fin d)))) := isClosed_topologicalClosure _
  have : CompactSpace R := isCompact_iff_compactSpace.mp hRc.isCompact
  have hrank : topologicalGeneratorRankNat (R ⧸ (pLowerCentralStep p R).subgroupOf R) hQfg =
      d + d.choose 2 :=
    topologicalGeneratorRankNat_eq_of_natCard_eq_pow hQfg
      (proPFrattini_quotient_pLowerCentralStep_eq_bot hp R hRc) hcard
  have harith : d + d.choose 2 = d * (d + 1) / 2 := by
    rw [Nat.choose_two_right, add_comm, ← Nat.triangle_succ, Nat.add_sub_cancel, mul_comm]
  rw [presentedProP.natCard_H2 rels hrels e hQfg, hrank, harith]

/-- $`H^2(G, \mathbb{F}_p)` is finite for a topologically finitely generated profinite group
{lean}`G` with trivial pro-{lean}`p` Frattini subgroup. -/
theorem finite_H2_of_proPFrattini_eq_bot (hfg : IsTopologicallyFinitelyGenerated G)
    (hΦ : proPFrattini p G = ⊥) : Finite (H2 G (ZMod p)) :=
  Nat.finite_of_card_ne_zero <|
    (natCard_H2_of_proPFrattini_eq_bot hfg hΦ) ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero

omit [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)] in
/-- *The relation rank of a finite elementary abelian {lean}`p`-group, as a dimension.* Let
{lean}`G` be a topologically finitely generated profinite group with trivial pro-{lean}`p` Frattini
subgroup and topological generator rank $`d = d(G)`. Then $`H^2(G, \mathbb{F}_p)` with trivial
coefficients is $`d(d + 1) / 2`-dimensional over $`\mathbb{F}_p`. -/
theorem finrank_cohomFp_two_of_proPFrattini_eq_bot (hfg : IsTopologicallyFinitelyGenerated G)
    (hΦ : proPFrattini p G = ⊥) :
    Module.finrank (ZMod p) (cohomFp p G 2) =
      topologicalGeneratorRankNat G hfg * (topologicalGeneratorRankNat G hfg + 1) / 2 := by
  -- The explicit `H²(G, 𝔽_p)` needs an action of `G` on `𝔽_p`; the trivial one is installed for
  -- the duration of the proof and does not appear in the statement.
  let _ : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  have : Finite (H2 G (ZMod p)) := finite_H2_of_proPFrattini_eq_bot hfg hΦ
  have : Module.Finite (ZMod p) (H2 G (ZMod p)) := Module.Finite.of_finite
  rw [(cohomFpLinearEquivH2 p G htriv).finrank_eq]
  have hpow := Module.natCard_eq_pow_finrank (K := ZMod p) (V := H2 G (ZMod p))
  rw [natCard_H2_of_proPFrattini_eq_bot hfg hΦ, Nat.card_zmod] at hpow
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow).symm

end ElementaryAbelian

/-! ### The example $`(\mathbb{Z}/p)^n` -/

section PiZMod

variable (p) (X : Type u) [Finite X]

/-- The group $`(\mathbb{Z}/p)^X`, a product of $`\#X` copies of $`\mathbb{Z}/p`, has $`p^{\#X}`
elements. -/
@[simp]
theorem natCard_pi_multiplicative_zmod :
    Nat.card (X → Multiplicative (ZMod p)) = p ^ Nat.card X := by
  rw [Nat.card_fun, Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod]

variable [Fact p.Prime]

omit [Finite X] in
/-- The pro-{lean}`p` Frattini subgroup of $`(\mathbb{Z}/p)^X` is trivial. -/
@[simp]
theorem proPFrattini_pi_multiplicative_zmod_eq_bot :
    proPFrattini p (X → Multiplicative (ZMod p)) = ⊥ := by
  refine (proPFrattini_eq_bot_iff Fact.out).mpr ⟨⟨⟨mul_comm⟩⟩,
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun f ↦ funext fun x ↦ ?_⟩
  have h := Monoid.pow_exponent_eq_one (f x)
  rw [Monoid.exponent_multiplicative, ZMod.exponent] at h
  rwa [Pi.pow_apply, Pi.one_apply]

/-- *$`d((\mathbb{Z}/p)^X) = \#X`.* The topological generator rank of the finite elementary abelian
group $`(\mathbb{Z}/p)^X` is $`\#X`. -/
@[simp]
theorem topologicalGeneratorRankNat_pi_multiplicative_zmod
    (h : IsTopologicallyFinitelyGenerated (X → Multiplicative (ZMod p))) :
    topologicalGeneratorRankNat (X → Multiplicative (ZMod p)) h = Nat.card X :=
  topologicalGeneratorRankNat_eq_of_natCard_eq_pow h
    (proPFrattini_pi_multiplicative_zmod_eq_bot p X) (natCard_pi_multiplicative_zmod p X)

variable [DistribMulAction (X → Multiplicative (ZMod p)) (ZMod p)]
  [ContinuousSMul (X → Multiplicative (ZMod p)) (ZMod p)]

/-- *$`r((\mathbb{Z}/p)^X) = \#X (\#X + 1) / 2`.* For the finite elementary abelian group
$`(\mathbb{Z}/p)^X`, $`H^2((\mathbb{Z}/p)^X, \mathbb{F}_p)` has $`p^{\#X (\#X + 1) / 2}` elements.
-/
@[simp]
theorem natCard_H2_pi_multiplicative_zmod :
    Nat.card (H2 (X → Multiplicative (ZMod p)) (ZMod p)) =
      p ^ (Nat.card X * (Nat.card X + 1) / 2) := by
  rw [natCard_H2_of_proPFrattini_eq_bot isTopologicallyFinitelyGenerated_of_fg
    (proPFrattini_pi_multiplicative_zmod_eq_bot p X),
    topologicalGeneratorRankNat_pi_multiplicative_zmod]

end PiZMod

/-! ### The example $`\mathbb{Z}/p` -/

section ZMod

variable (p : ℕ) [Fact p.Prime]

/-- The pro-{lean}`p` Frattini subgroup of the cyclic group $`\mathbb{Z}/p` is trivial. -/
@[simp]
theorem proPFrattini_multiplicative_zmod_eq_bot : proPFrattini p (Multiplicative (ZMod p)) = ⊥ :=
  (proPFrattini_eq_bot_iff Fact.out).mpr
    ⟨⟨⟨mul_comm⟩⟩, by rw [Monoid.exponent_multiplicative, ZMod.exponent]⟩

/-- *$`d(\mathbb{Z}/p) = 1`.* The topological generator rank of the cyclic group $`\mathbb{Z}/p` is
$`1`. -/
@[simp]
theorem topologicalGeneratorRankNat_multiplicative_zmod
    (h : IsTopologicallyFinitelyGenerated (Multiplicative (ZMod p))) :
    topologicalGeneratorRankNat (Multiplicative (ZMod p)) h = 1 :=
  topologicalGeneratorRankNat_eq_of_natCard_eq_pow h (proPFrattini_multiplicative_zmod_eq_bot p)
    (by rw [Nat.card_congr Multiplicative.ofAdd.symm, Nat.card_zmod, pow_one])

/-- *$`H^1(\mathbb{Z}/p, \mathbb{F}_p)` is one-dimensional*: the cyclic group $`\mathbb{Z}/p` has
topological generator rank one. -/
@[simp]
theorem finrank_cohomFp_one_multiplicative_zmod :
    Module.finrank (ZMod p) (cohomFp p (Multiplicative (ZMod p)) 1) = 1 := by
  rw [(isProP_of_proPFrattini_eq_bot
    (proPFrattini_multiplicative_zmod_eq_bot p)).finrank_cohomFp_one
    isTopologicallyFinitelyGenerated_of_fg, topologicalGeneratorRankNat_multiplicative_zmod]

/-- *$`H^2(\mathbb{Z}/p, \mathbb{F}_p)` is one-dimensional*: the relation rank of the cyclic group
$`\mathbb{Z}/p` is $`1 \cdot 2 / 2 = 1`. -/
@[simp]
theorem finrank_cohomFp_two_multiplicative_zmod :
    Module.finrank (ZMod p) (cohomFp p (Multiplicative (ZMod p)) 2) = 1 := by
  rw [finrank_cohomFp_two_of_proPFrattini_eq_bot isTopologicallyFinitelyGenerated_of_fg
    (proPFrattini_multiplicative_zmod_eq_bot p), topologicalGeneratorRankNat_multiplicative_zmod]

end ZMod

/-! ### The example $`(\mathbb{Z}/p)^{\iota}` for an arbitrary index type -/

section PiZModCardinal

open scoped Cardinal

variable (p : ℕ) [Fact p.Prime] (ι : Type u)

/-- *The coordinate projections of $`(\mathbb{Z}/p)^{\iota}` are linearly independent characters.*
Read in the continuous $`\mathbb{F}_p`-dual of the product, the projections
$`(\mathbb{Z}/p)^{\iota} \to \mathbb{Z}/p` onto the coordinates are linearly independent over
$`\mathbb{F}_p`. -/
theorem linearIndependent_ofMul_proj_pi_multiplicative_zmod :
    LinearIndependent (ZMod p) fun i : ι ↦ (Additive.ofMul (ContinuousMonoidHom.proj i) :
      continuousZModDual p (ι → Multiplicative (ZMod p))) := by
  classical
  refine linearIndependent_iff'.mpr fun s g hg j hj ↦ ?_
  -- evaluating the vanishing linear combination at the standard basis vector at `j` returns its
  -- `j`-th coefficient
  have h := congrArg
    (continuousZModDual.evalₗ (Pi.mulSingle j (Multiplicative.ofAdd (1 : ZMod p)))) hg
  simp only [map_sum, map_smul, continuousZModDual.evalₗ_apply, toMul_ofMul,
    ContinuousMonoidHom.proj_apply, smul_eq_mul, map_zero] at h
  rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.mulSingle_eq_of_ne hij])
    fun h ↦ (h hj).elim] at h
  simpa using h

/-- *$`d((\mathbb{Z}/p)^{\iota}) = \#\iota`.* The topological generator rank of the product
$`(\mathbb{Z}/p)^{\iota}` of copies of $`\mathbb{Z}/p` indexed by an arbitrary type {lean}`ι` is the
cardinality of {lean}`ι`. For finite {lean}`ι` this is the natural-number statement
{name}`TauCeti.topologicalGeneratorRankNat_pi_multiplicative_zmod`. -/
@[simp]
theorem topologicalGeneratorRank_pi_multiplicative_zmod :
    topologicalGeneratorRank (ι → Multiplicative (ZMod p)) = #ι := by
  classical
  -- Upper bound: the standard basis vectors converge to `1` and generate a dense subgroup.
  -- Lower bound: the coordinate projections are `#ι` linearly independent continuous characters,
  -- and the dimension of the continuous `𝔽_p`-dual bounds the rank from below.
  refine le_antisymm ?_ ?_
  · -- The standard basis vectors `Pi.mulSingle i (ofAdd 1)` form a topological generating set of
    -- cardinality `#ι` converging to `1`.
    have hinj : Function.Injective
        fun i : ι ↦ Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p)) := by
      intro i j h
      by_contra hij
      -- evaluating both sides at `i` gives `ofAdd 1 = 1` in `ℤ/p`
      simpa [Pi.mulSingle_eq_of_ne hij] using congrFun h i
    have hg : Subgroup.zpowers (Multiplicative.ofAdd (1 : ZMod p)) = ⊤ := by
      refine (Subgroup.eq_top_iff' _).mpr fun x ↦ ?_
      obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
      exact Subgroup.mem_zpowers_iff.mpr ⟨k, by rw [← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]⟩
    calc topologicalGeneratorRank (ι → Multiplicative (ZMod p))
        ≤ #(Set.range fun i : ι ↦ Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod p))) :=
          topologicalGeneratorRank_le (tendsto_mulSingle_cofinite _).convergesToOne_range
            (topologicalClosure_closure_range_mulSingle_eq_top
              (by rw [hg]; exact top_unique (Subgroup.le_topologicalClosure _)))
      _ = #ι := Cardinal.mk_range_eq _ hinj
  · calc #ι ≤ Module.rank (ZMod p) (continuousZModDual p (ι → Multiplicative (ZMod p))) :=
          (linearIndependent_ofMul_proj_pi_multiplicative_zmod p ι).cardinal_le_rank
      _ ≤ topologicalGeneratorRank (ι → Multiplicative (ZMod p)) :=
          rank_continuousZModDual_le_topologicalGeneratorRank

/-- The product $`(\mathbb{Z}/p)^{\iota}` is topologically finitely generated exactly when {lean}`ι`
is finite. -/
theorem isTopologicallyFinitelyGenerated_pi_multiplicative_zmod_iff :
    IsTopologicallyFinitelyGenerated (ι → Multiplicative (ZMod p)) ↔ Finite ι := by
  rw [← topologicalGeneratorRank_lt_aleph0_iff, topologicalGeneratorRank_pi_multiplicative_zmod,
    Cardinal.mk_lt_aleph0_iff]

/-- *$`d(\prod_{i \in \mathbb{N}} \mathbb{Z}/p) = \aleph_0`.* The countable product of copies of
$`\mathbb{Z}/p` has countably infinite topological generator rank. -/
theorem topologicalGeneratorRank_nat_pi_multiplicative_zmod :
    topologicalGeneratorRank (ℕ → Multiplicative (ZMod p)) = ℵ₀ := by
  rw [topologicalGeneratorRank_pi_multiplicative_zmod, Cardinal.mk_nat]

end PiZModCardinal

end TauCeti
