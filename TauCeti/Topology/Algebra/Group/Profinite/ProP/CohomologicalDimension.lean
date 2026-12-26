/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.RightExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.SingleDegree
public import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologicalDimension.TrivialFp
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.RightExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Devissage
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist
import TauCeti.RepresentationTheory.Homological.ContCohomology.ConnectingMapComparison
import scripts.DocRoles

set_option doc.verso true

/-!
# The cohomological dimension of a pro-$`p` group is detected on $`\mathbb{F}_p`

Let $`G` be a compact pro-$`p` group. Its $`p`-cohomological dimension $`cd_p G` asks for the
vanishing of $`H^i(G, M)` in every degree $`i > n` and for every discrete $`p`-primary torsion
$`G`-module $`M`. For a pro-$`p` group the single module $`\mathbb{F}_p` with trivial action
suffices:

> $`cd_p G \le n` if and only if $`H^{n+1}(G, \mathbb{F}_p) = 0`.

Two reductions compose. Cohomological dimension is detected in the single degree $`n + 1` on the
finite discrete $`p`-primary modules
({name}`TauCeti.cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ`, by dimension
shifting), and for a pro-$`p` group the vanishing of a fixed degree on those modules is detected on
the trivial modules of order $`p`
({name}`TauCeti.IsProP.forall_subsingleton_continuousCohomology_iff_forall_natCard_eq`, by dévissage
along the trivial filtration). A trivial discrete $`G`-module of order $`p` is $`\mathbb{F}_p` up to
a $`G`-equivariant isomorphism, so its cohomology is $`\operatorname{cohomFp}(p, G, n + 1)`
({name}`TauCeti.subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq`).

This is a reduction and not a definition: $`cd_p G` is the standard invariant, and the equivalence
is the content of dévissage. The pro-$`p` hypothesis is used. For the symmetric group $`S_3` at
$`p = 3`, $`H^1(S_3, \mathbb{F}_3) = \operatorname{Hom}(S_3, \mathbb{F}_3)` vanishes, while
$`cd_3 S_3` is not $`0`: by Shapiro's lemma
$`H^1(S_3, \mathbb{F}_3[S_3/C_3]) = H^1(C_3, \mathbb{F}_3) \ne 0`, and $`\mathbb{F}_3[S_3/C_3]` is a
finite $`3`-primary module.

The equivalence is restated for $`<`, $`=` and $`= \top`: $`n < cd_p G` exactly when
$`H^{n+1}(G, \mathbb{F}_p) \ne 0`, $`cd_p G = n` exactly when $`H^{n+1}(G, \mathbb{F}_p) = 0` and
$`H^n(G, \mathbb{F}_p) \ne 0`, and $`cd_p G = \top` exactly when $`H^n(G, \mathbb{F}_p) \ne 0` for
every $`n`.

The file also records Tate's criterion for a profinite pro-$`p` group: if $`H^n(G, -)` is right
exact on the finite discrete $`G`-modules killed by $`p`, then $`cd_p G \le n`. The vanishing of
$`H^{n+1}` on those modules is
{name}`TauCeti.subsingleton_continuousCohomology_succ_of_forall_coeffMap_proj_surjective`, and
dévissage extends it to all finite $`p`-primary modules. In degree $`2` the right exactness follows
from duality: if Tate's duality map
$`\alpha_2 : H^2(G, M) \to \operatorname{Hom}(H^0(G, \operatorname{Hom}(M, N)), H^2(G, N))` is
bijective for every finite discrete $`M` killed by $`p`, then $`cd_p G \le 2`
({forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_two_of_forall_dualityMap2_bijective`). This is
how the cohomological dimension of a Demushkin group is bounded (Serre, *Structure de certains
pro-$`p`-groupes*, §9.1).

Conversely, $`cd_p G \le 2` makes $`H^2(G, -)` right exact on the twisted coefficients
$`I(\chi)/p^i` of a continuous character $`\chi` from $`G` to $`\mathbb{Z}_p^\times` of a compact
group $`G`: every reduction $`H^2(G, I(\chi)/p^n) \to H^2(G, I(\chi)/p^j)` is surjective, because
the next term $`H^3` of the long exact sequence vanishes
({forward}`TauCeti.ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two`).

## Main results

* {forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_iff_forall_smul_eq_self`,
  {forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_iff_forall_natCard_eq_smul_eq_self`: the
  pro-$`p` reduction of $`cd_p G \le n` to the finite trivial modules killed by $`p`, resp. of order
  $`p`.
* {forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp`: *the pro-$`p`
  reduction of $`cd_p`*, $`cd_p G \le n \leftrightarrow H^{n+1}(G, \mathbb{F}_p) = 0`.
* {forward}`TauCeti.IsProP.lt_cohomologicalDimensionAt_iff_nontrivial_cohomFp`,
  {forward}`TauCeti.IsProP.cohomologicalDimensionAt_eq_iff`,
  {forward}`TauCeti.IsProP.cohomologicalDimensionAt_eq_top_iff`: the $`<`, $`=` and $`= \top` forms.
* {forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_of_forall_coeffMap_proj_surjective`: *Tate's
  criterion*: right exactness of $`H^n(G, -)` on the finite discrete $`G`-modules killed by $`p`
  gives $`cd_p G \le n`.
* {forward}`TauCeti.IsProP.cohomologicalDimensionAt_le_two_of_forall_dualityMap2_bijective`: *Tate's
  duality criterion*: bijectivity of $`\alpha_2` on the finite discrete $`G`-modules killed by $`p`
  gives $`cd_p G \le 2`.
* {forward}`TauCeti.ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two`:
  for a compact group with $`cd_p G \le 2`, every reduction
  $`H^2(G, I(\chi)/p^n) \to H^2(G, I(\chi)/p^j)` of the twisted coefficients is surjective.

## References

* J.-P. Serre, _Galois Cohomology_, Ch. I, §4.1, Prop. 21.
* J.-P. Serre, _Structure de certains pro-$`p`-groupes (d'après Demuškin)_, Séminaire Bourbaki,
  exp. 252 (1963), §9.1.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., (3.3.2).
* H. Koch, _Galois Theory of $`p`-Extensions_, Springer (2002), Definition 5.1.
-/

public section

namespace TauCeti

open ContCohomology

universe u v

variable {p : ℕ} [hp : Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

attribute [local instance] TopRep.distribMulAction continuousSMul_trivialFp

variable [CompactSpace G] (hG : IsProP p G)
include hG

/-- *The pro-{lean}`p` reduction of $`cd_p`, on the trivial modules of order {lean}`p`.* For a
compact pro-{lean}`p` group {lean}`G`, $`cd_p G \le n` exactly when $`H^{n+1}(G, A)` vanishes for
every discrete {lean}`G`-module $`A` of order {lean}`p` with trivial action. -/
theorem IsProP.cohomologicalDimensionAt_le_iff_forall_natCard_eq_smul_eq_self (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔
      ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
        [DistribMulAction G A] [ContinuousSMul G A] [Finite A], Nat.card A = p →
        (∀ (g : G) (a : A), g • a = a) →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G A)) := by
  rw [cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ p G hp.out.ne_zero,
    hG.forall_subsingleton_continuousCohomology_iff_forall_natCard_eq]

/-- *The pro-{lean}`p` reduction of $`cd_p`, on the finite trivial modules killed by {lean}`p`.* For
a compact pro-{lean}`p` group {lean}`G`, $`cd_p G \le n` exactly when $`H^{n+1}(G, A)` vanishes for
every finite discrete {lean}`G`-module $`A` killed by {lean}`p` with trivial action, that is for
every finite elementary abelian {lean}`p`-group with trivial action. -/
theorem IsProP.cohomologicalDimensionAt_le_iff_forall_smul_eq_self (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔
      ∀ (A : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
        [DistribMulAction G A] [ContinuousSMul G A] [Finite A], (∀ a : A, p • a = 0) →
        (∀ (g : G) (a : A), g • a = a) →
        Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G A)) := by
  rw [cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ p G hp.out.ne_zero,
    hG.forall_subsingleton_continuousCohomology_iff]

/-- *The pro-{lean}`p` reduction of $`cd_p` to the single module $`\mathbb{F}_p`.* For a compact
pro-{lean}`p` group {lean}`G`, $`cd_p G \le n` exactly when $`H^{n+1}(G, \mathbb{F}_p)` vanishes. -/
theorem IsProP.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔ Subsingleton (cohomFp p G (n + 1)) := by
  rw [hG.cohomologicalDimensionAt_le_iff_forall_natCard_eq_smul_eq_self]
  refine ⟨fun h ↦ (subsingleton_continuousCohomology_ofDiscreteModule_iff (trivialFp p G) _).1
    (h _ (natCard_trivialFp_V p G) (smul_trivialFp_V p G)), fun h A _ _ _ _ _ _ hA htriv ↦ ?_⟩
  exact (subsingleton_continuousCohomology_iff_subsingleton_cohomFp_of_natCard_eq A hA htriv _).2 h

/-- For a compact pro-{lean}`p` group {lean}`G`, $`cd_p G \le n` exactly when
$`H^m(G, \mathbb{F}_p)` vanishes for every $`m > n`. -/
theorem IsProP.cohomologicalDimensionAt_le_iff_forall_subsingleton_cohomFp (n : ℕ) :
    cohomologicalDimensionAt.{u} p G ≤ n ↔ ∀ m, n < m → Subsingleton (cohomFp p G m) :=
  ⟨fun h _ hm ↦ subsingleton_cohomFp_of_cohomologicalDimensionAt_le h hm,
    fun h ↦ (hG.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp n).2 (h _ n.lt_succ_self)⟩

/-- For a compact pro-{lean}`p` group {lean}`G`, $`n < cd_p G` exactly when
$`H^{n+1}(G, \mathbb{F}_p)` is nontrivial. -/
theorem IsProP.lt_cohomologicalDimensionAt_iff_nontrivial_cohomFp (n : ℕ) :
    (n : ℕ∞) < cohomologicalDimensionAt.{u} p G ↔ Nontrivial (cohomFp p G (n + 1)) := by
  rw [← not_le, hG.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp,
    ← not_nontrivial_iff_subsingleton, not_not]

/-- For a compact pro-{lean}`p` group {lean}`G`, $`n + 1 \le cd_p G` exactly when
$`H^{n+1}(G, \mathbb{F}_p)` is nontrivial. -/
theorem IsProP.le_cohomologicalDimensionAt_iff_nontrivial_cohomFp (n : ℕ) :
    ((n + 1 : ℕ) : ℕ∞) ≤ cohomologicalDimensionAt.{u} p G ↔ Nontrivial (cohomFp p G (n + 1)) := by
  rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top n),
    hG.lt_cohomologicalDimensionAt_iff_nontrivial_cohomFp]

/-- *$`cd_p G = n` on $`\mathbb{F}_p`.* For a compact pro-{lean}`p` group {lean}`G`, $`cd_p G = n`
exactly when $`H^{n+1}(G, \mathbb{F}_p)` vanishes and $`H^n(G, \mathbb{F}_p)` does not. -/
theorem IsProP.cohomologicalDimensionAt_eq_iff (n : ℕ) :
    cohomologicalDimensionAt.{u} p G = n ↔
      Subsingleton (cohomFp p G (n + 1)) ∧ Nontrivial (cohomFp p G n) := by
  rw [le_antisymm_iff, hG.cohomologicalDimensionAt_le_iff_subsingleton_cohomFp]
  cases n with
  | zero => simp [nontrivial_cohomFp_zero]
  | succ m => rw [hG.le_cohomologicalDimensionAt_iff_nontrivial_cohomFp]

/-- *Infinite $`cd_p` on $`\mathbb{F}_p`.* For a compact pro-{lean}`p` group {lean}`G`,
$`cd_p G = \top` exactly when $`H^n(G, \mathbb{F}_p)` is nontrivial in every degree. -/
theorem IsProP.cohomologicalDimensionAt_eq_top_iff :
    cohomologicalDimensionAt.{u} p G = ⊤ ↔ ∀ n, Nontrivial (cohomFp p G n) := by
  rw [ENat.eq_top_iff_forall_gt]
  refine ⟨fun h n ↦ ?_, fun h n ↦ (hG.lt_cohomologicalDimensionAt_iff_nontrivial_cohomFp n).2 (h _)⟩
  cases n with
  | zero => exact nontrivial_cohomFp_zero p G
  | succ m => exact (hG.lt_cohomologicalDimensionAt_iff_nontrivial_cohomFp m).1 (h m)

/-- *Tate's criterion for the cohomological dimension of a pro-{lean}`p` group.* Let {lean}`G` be a
profinite pro-{lean}`p` group. If for every short exact sequence $`0 \to A \to B \to C \to 0` of
finite discrete {lean}`G`-modules killed by {lean}`p` the map $`H^n(G, B) \to H^n(G, C)` is
surjective, then $`cd_p G \le n`: right exactness kills $`H^{n+1}` on those modules, and dévissage
extends the vanishing to every finite discrete {lean}`p`-primary module. -/
theorem IsProP.cohomologicalDimensionAt_le_of_forall_coeffMap_proj_surjective
    [TotallyDisconnectedSpace G] (n : ℕ)
    (h : ∀ (A B C : Type u) [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
      [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
      [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B] [Finite B]
      [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
      [DistribMulAction G C] [ContinuousSMul G C] [Finite C]
      (S : DiscreteShortExact G A B C),
      (∀ a : A, p • a = 0) → (∀ b : B, p • b = 0) → (∀ c : C, p • c = 0) →
      Function.Surjective (ContinuousCohomology.coeffMap
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) n)) :
    cohomologicalDimensionAt.{u} p G ≤ n := by
  rw [cohomologicalDimensionAt_le_iff_forall_finite_subsingleton_succ p G hp.out.ne_zero n]
  intro M _ _ _ _ _ _ hM
  exact hG.subsingleton_continuousCohomology_of_forall_smul_eq_self
    (fun A _ _ _ _ _ _ hA _ ↦
      subsingleton_continuousCohomology_succ_of_forall_coeffMap_proj_surjective h A hA) M hM

/-- *Tate's duality criterion for $`cd_p G \le 2`.* Let {lean}`G` be a profinite pro-{lean}`p` group
and {lean}`N` a discrete {lean}`G`-module. If Tate's duality map in degree two,
$`\alpha_2 \colon H^2(G, M) \to \operatorname{Hom}(H^0(G, \operatorname{InternalHom}(G, M, N)), H^2(G, N))`,
is bijective for every finite discrete {lean}`G`-module $`M` killed by {lean}`p`, then
$`cd_p G \le 2`: duality makes $`H^2(G, -)` right exact on those modules
({name}`TauCeti.ContCohomology.DiscreteShortExact.coeffMap_proj_surjective_of_dualityMap2`), and
right exactness bounds the dimension. For an infinite Demushkin group and $`N = \mathbb{F}_p` the
hypothesis is Tate's perfect duality, and the conclusion is the upper bound in $`cd_p G = 2`. -/
theorem IsProP.cohomologicalDimensionAt_le_two_of_forall_dualityMap2_bijective
    [TotallyDisconnectedSpace G] (N : Type v) [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N]
    (h : ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M] [Finite M], (∀ m : M, p • m = 0) →
      Function.Bijective (dualityMap2 G M N)) :
    cohomologicalDimensionAt.{u} p G ≤ 2 :=
  hG.cohomologicalDimensionAt_le_of_forall_coeffMap_proj_surjective 2
    fun _ B C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ hB hC ↦
      S.coeffMap_proj_surjective_of_dualityMap2 N hB (h B hB).surjective (h C hC).injective

omit hG in
/-- *$`cd_p G \le 2` makes $`H^2(G, -)` right exact on the twisted coefficients*: for a compact
group {lean}`G` with $`cd_p G \le 2`, every reduction
$`H^2(G, I(\chi)/p^n) \to H^2(G, I(\chi)/p^j)`, $`j \le n`, is surjective, because the next term
$`H^3(G, I(\chi)/p^{n-j})` of the long exact sequence vanishes. -/
theorem ZModTwist.surjective_explicitCoeff2_reduce_of_cohomologicalDimensionAt_le_two
    (χ : G →ₜ* ℤ_[p]ˣ) (h : cohomologicalDimensionAt.{u} p G ≤ 2) {j n : ℕ} (hj : j ≤ n) :
    Function.Surjective (explicitCoeff2 G (ZModTwist χ n) (ZModTwist.reduce χ hj)
      continuous_of_discreteTopology) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have : Subsingleton (continuousCohomology 3 (ofDiscreteModule ℤ G (ZModTwist χ i))) :=
    (cohomologicalDimensionAt_le_iff_forall_finite hp.out.ne_zero 2).1 h _
      (ZModTwist.isAddPGroup χ i) 3 (by norm_num)
  have hS :=
    (ZModTwist.shortExact χ (rfl : i + j = i + j)).explicitCoeff2_proj_surjective_of_subsingleton
  rwa [ZModTwist.shortExact_projDistribMulActionHom] at hS

end TauCeti
