/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZMod.Injective
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Duality.ZMod
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Cup
public import TauCeti.RingTheory.SimpleModule.InjectiveProjective
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.CupForm
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.TateDuality
public import TauCeti.Topology.Algebra.GroupAction.InternalHom.DoubleDual
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's duality maps of a Demushkin group

For a finite discrete $`\mathbb{F}_p[G]`-module $`M` of a pro-$`p` group $`G`, Tate's duality maps
$`\alpha_i : H^i(G, M) \to \operatorname{Hom}(H^{2-i}(G, M'), H^2(G, \mathbb{F}_p))`, with
$`M' = \operatorname{Hom}(M, \mathbb{F}_p)`, are the cup products with the evaluation pairing
({name}`TauCeti.ContCohomology.dualityMap0`,
{name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1`,
{name (full := TauCeti.ContCohomology.dualityMap2)}`dualityMap2`). For an infinite Demushkin group
they are isomorphisms for every such $`M`: this is the perfect duality on its finite modules, and
the source of $`cd_p G = 2`. This file proves it, following Tate's argument in Serre's exposé, §9.1.

The base case is the trivial module $`M = \mathbb{F}_p`. Under evaluation at $`1` the dual module
$`\operatorname{Hom}(\mathbb{F}_p, \mathbb{F}_p)` is $`\mathbb{F}_p` again, and the three maps read
as follows. $`\alpha_1` is the cup square
$`H^1(G, \mathbb{F}_p) \to \operatorname{Hom}(H^1(G, \mathbb{F}_p), H^2(G, \mathbb{F}_p))`,
bijective because the cup square of a Demushkin group is a perfect pairing
({name}`TauCeti.IsDemushkin.cupFp_bijective`). $`\alpha_0` sends
$`c \in \mathbb{F}_p = H^0(G, \mathbb{F}_p)` to multiplication by $`c` on $`H^2(G, \mathbb{F}_p)`,
bijective because $`H^2(G, \mathbb{F}_p)` is one-dimensional. $`\alpha_2` sends a class
$`b \in H^2(G, \mathbb{F}_p)` to $`c \mapsto c \cdot b`, which is bijective for every continuous
action ({name}`TauCeti.ContCohomology.dualityMap2_zmod_bijective`), so no statement about it is
specific to Demushkin groups.

The dévissage is the general one for pro-$`p` groups
({name}`TauCeti.IsProP.dualityMap0_surjective_dualityMap1_injective` and
{name}`TauCeti.IsProP.dualityMap1_surjective_dualityMap2_injective`, with $`N = \mathbb{F}_p` and
$`n = p`): every finite $`\mathbb{F}_p[G]`-module of a pro-$`p` group is an iterated extension of
trivial modules of order $`p`, and the four lemmas along a short exact sequence carry surjectivity
of $`\alpha_0`, bijectivity of $`\alpha_1` and injectivity of $`\alpha_2` from the two ends of an
extension to its middle; the Baer hypothesis on $`H^2(G, \mathbb{F}_p)` holds because it is an
$`\mathbb{F}_p`-vector space. Two further arguments, both needing $`G` infinite, complete the
duality. Injectivity of $`\alpha_0` on $`M` is the general
{name}`TauCeti.IsProP.dualityMap0_injective`: it follows from injectivity of $`\alpha_1` on the
kernel of a trace $`\operatorname{Coind}_V^G M \to M` that vanishes on invariants, which exists
because $`H^0` is co-effaceable on an infinite pro-$`p` group. Surjectivity of $`\alpha_2` on $`M`
is then the general count
{name}`TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_addEquiv_zmod`:
$`H^2(G, \mathbb{F}_p)` is $`\mathbb{F}_p`, and injectivity of $`\alpha_2` on $`M` and of
$`\alpha_0` on $`M'` together with the double duality $`M \cong M''` give
$`|H^2(G, M)| = |H^0(G, M')|`.

## Main results

* {forward}`TauCeti.IsDemushkin.dualityMap1_zmod_bijective`,
  {forward}`TauCeti.IsDemushkin.dualityMap0_zmod_bijective`: Tate's duality maps $`\alpha_1` and
  $`\alpha_0` at $`M = \mathbb{F}_p` are bijective.
* {forward}`TauCeti.IsDemushkin.dualityMap0_surjective`,
  {forward}`TauCeti.IsDemushkin.dualityMap1_bijective`,
  {forward}`TauCeti.IsDemushkin.dualityMap2_injective`: the dévissage, on every finite
  $`\mathbb{F}_p[G]`-module $`M`, $`\alpha_0` is surjective, $`\alpha_1` is bijective and
  $`\alpha_2` is injective.
* {forward}`TauCeti.IsDemushkin.dualityMap0_bijective`,
  {forward}`TauCeti.IsDemushkin.dualityMap2_bijective`: for an infinite Demushkin group all three
  duality maps are bijective on every finite $`\mathbb{F}_p[G]`-module, *Tate's perfect duality*.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki
  exp. 252 (1963), §9.1.
-/

public section

namespace TauCeti

open TauCeti.ContCohomology

universe u

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the explicit
-- `H²(G, 𝔽_p)` below is the one `TauCeti.cohomFpAddEquivH2` is stated against.
attribute [local instance 2000] Ring.toAddCommGroup

namespace IsDemushkin

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] (hG : IsDemushkin p G) [DistribMulAction G (ZMod p)]
  [ContinuousSMul G (ZMod p)]

include hG

/-- *Tate's duality map $`\alpha_1` of a Demushkin group is bijective at $`M = \mathbb{F}_p`*: for
any continuous action of {lean}`G` on {lean}`ZMod p` (it is trivial, since {lean}`G` is
pro-{lean}`p`),
$`H^1(G, \mathbb{F}_p) \to \operatorname{Hom}(H^1(G, \operatorname{Hom}(\mathbb{F}_p, \mathbb{F}_p)), H^2(G, \mathbb{F}_p))`
is a bijection. Under evaluation at $`1` it is the cup square, a perfect pairing. -/
theorem dualityMap1_zmod_bijective : Function.Bijective (dualityMap1 G (ZMod p) (ZMod p)) :=
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := hG.isProP.smul_zmod_eq_self
  (dualityMap1_zmod_bijective_iff htriv).2 ((explicitCup11_mul_bijective_iff p G htriv).2
    hG.cupFp_bijective)

/-- *Tate's duality map $`\alpha_0` of a Demushkin group is bijective at $`M = \mathbb{F}_p`*: for
any continuous action of {lean}`G` on {lean}`ZMod p` (it is trivial, since {lean}`G` is
pro-{lean}`p`),
$`H^0(G, \mathbb{F}_p) \to \operatorname{Hom}(H^2(G, \operatorname{Hom}(\mathbb{F}_p, \mathbb{F}_p)), H^2(G, \mathbb{F}_p))`
is a bijection, since $`H^2(G, \mathbb{F}_p)` is one-dimensional. -/
theorem dualityMap0_zmod_bijective : Function.Bijective (dualityMap0 G (ZMod p) (ZMod p)) :=
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := hG.isProP.smul_zmod_eq_self
  dualityMap0_zmod_bijective_of_finrank_eq_one htriv
    ((cohomFpLinearEquivH2 p G htriv).finrank_eq.symm.trans hG.finrank_cohomFp_two)

/-! ### Dévissage: the duality maps on every finite $`\mathbb{F}_p[G]`-module -/

/-- On a trivial {lean}`G`-module of order {lean}`p`, which is $`\mathbb{F}_p` up to a
{lean}`G`-equivariant isomorphism, the three duality maps of a Demushkin group are bijective, here
in the form consumed by the dévissages
{name}`TauCeti.IsProP.dualityMap0_surjective_dualityMap1_injective` and
{name}`TauCeti.IsProP.dualityMap1_surjective_dualityMap2_injective`. -/
private theorem dualityMap_of_natCard_eq (A : Type u) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    (hA : Nat.card A = p) (htrivA : ∀ (g : G) (a : A), g • a = a) :
    Function.Surjective (dualityMap0 G A (ZMod p)) ∧
      Function.Bijective (dualityMap1 G A (ZMod p)) ∧
        Function.Injective (dualityMap2 G A (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := hG.isProP.smul_zmod_eq_self
  obtain ⟨a, ha⟩ := (isAddCyclic_of_prime_card hA).exists_generator
  let e₀ : A ≃+ ZMod p := (zmodAddEquivOfGenerator ha hA).symm
  let e : A →+[G] ZMod p :=
    { e₀.toAddMonoidHom with
      map_smul' := fun g a ↦ by rw [MonoidHom.id_apply, htrivA g a, htriv g] }
  have he : Function.Bijective e := e₀.bijective
  exact ⟨(dualityMap0_bijective_of_bijective he (hG.dualityMap0_zmod_bijective)).2,
    dualityMap1_bijective_of_bijective he (hG.dualityMap1_zmod_bijective),
    (dualityMap2_bijective_of_bijective he (dualityMap2_zmod_bijective (G := G) (n := p))).1⟩

/-- *The dévissage of Tate's duality argument.* On every finite discrete {lean}`G`-module {lean}`M`
killed by {lean}`p`, $`\alpha_0` is surjective, $`\alpha_1` is bijective and $`\alpha_2` is
injective: this holds on the trivial modules of order {lean}`p`, which are $`\mathbb{F}_p`, and
passes through extensions by the four lemmas, the dévissage
{name}`TauCeti.IsProP.dualityMap0_surjective_dualityMap1_bijective_dualityMap2_injective` with
$`n = p` and $`N = \mathbb{F}_p`, whose Baer hypothesis on $`H^2(G, \mathbb{F}_p)` holds because it
is an $`\mathbb{F}_p`-vector space. -/
private theorem dualityMap_devissage (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] [Finite M]
    (hM : ∀ x : M, p • x = 0) :
    Function.Surjective (dualityMap0 G M (ZMod p)) ∧
      Function.Bijective (dualityMap1 G M (ZMod p)) ∧
        Function.Injective (dualityMap2 G M (ZMod p)) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  hG.isProP.dualityMap0_surjective_dualityMap1_bijective_dualityMap2_injective (ZMod p)
    (Module.Baer.zmod_self p) (Module.Baer.of_isSemisimpleRing (ZMod p) (H2 G (ZMod p)))
    (fun A _ _ _ _ _ _ hA htrivA _ ↦ hG.dualityMap_of_natCard_eq A hA htrivA) M
    (fun m ↦ ⟨1, by rw [pow_one, hM]⟩) hM

variable (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : ∀ x : M, p • x = 0)
include hM

/-- *Tate's duality map $`\alpha_0` of a Demushkin group is surjective* on every finite discrete
{lean}`G`-module {lean}`M` killed by {lean}`p`. -/
theorem dualityMap0_surjective : Function.Surjective (dualityMap0 G M (ZMod p)) :=
  (hG.dualityMap_devissage M hM).1

/-- *Tate's duality map $`\alpha_1` of a Demushkin group is bijective* on every finite discrete
{lean}`G`-module {lean}`M` killed by {lean}`p`:
$`H^1(G, M) \times H^1(G, M') \to H^2(G, \mathbb{F}_p)` is a perfect pairing. -/
theorem dualityMap1_bijective : Function.Bijective (dualityMap1 G M (ZMod p)) :=
  (hG.dualityMap_devissage M hM).2.1

/-- *Tate's duality map $`\alpha_2` of a Demushkin group is injective* on every finite discrete
{lean}`G`-module {lean}`M` killed by {lean}`p`. -/
theorem dualityMap2_injective : Function.Injective (dualityMap2 G M (ZMod p)) :=
  (hG.dualityMap_devissage M hM).2.2

end IsDemushkin

/-! ### Perfect duality for infinite Demushkin groups -/

namespace IsDemushkin

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G] (hG : IsDemushkin p G)
  [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]
  (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : ∀ x : M, p • x = 0)

include hG hM

/-- *Tate's duality map $`\alpha_0` of an infinite Demushkin group is injective* on every finite
discrete {lean}`G`-module {lean}`M` killed by {lean}`p`: the general
{name}`TauCeti.IsProP.dualityMap0_injective`, whose trace along a deep enough open subgroup vanishes
on invariants, with $`\alpha_1` injective on its kernel by the dévissage. -/
theorem dualityMap0_injective : Function.Injective (dualityMap0 G M (ZMod p)) :=
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  hG.isProP.dualityMap0_injective (ZMod p) (Module.Baer.zmod_self p)
    (Module.Baer.of_isSemisimpleRing (ZMod p) _)
    (fun A _ _ _ _ _ _ hA htrivA _ ↦
      have hd := hG.dualityMap_of_natCard_eq A hA htrivA
      ⟨hd.1, hd.2.1.1⟩) M
    (fun m ↦ ⟨1, by rw [pow_one, hM]⟩) hM

/-- *Tate's duality map $`\alpha_0` of an infinite Demushkin group is bijective* on every finite
discrete {lean}`G`-module {lean}`M` killed by {lean}`p`:
$`H^0(G, M) \times H^2(G, M') \to H^2(G, \mathbb{F}_p)` is a perfect pairing. -/
theorem dualityMap0_bijective : Function.Bijective (dualityMap0 G M (ZMod p)) :=
  ⟨hG.dualityMap0_injective M hM, hG.dualityMap0_surjective M hM⟩

omit [TotallyDisconnectedSpace G] [Infinite G] hM in
/-- The explicit $`H^2(G, \mathbb{F}_p)` of a Demushkin group has {lean}`p` elements. -/
private theorem natCard_H2_zmod : Nat.card (H2 G (ZMod p)) = p := by
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := hG.isProP.smul_zmod_eq_self
  have : Module.Finite (ZMod p) (cohomFp p G 2) :=
    Module.finite_of_finrank_eq_succ hG.finrank_cohomFp_two
  rw [← Nat.card_congr (cohomFpAddEquivH2 p G htriv).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod p), hG.finrank_cohomFp_two, pow_one, Nat.card_zmod]

omit [TotallyDisconnectedSpace G] [Infinite G] hM in
/-- The explicit $`H^2(G, \mathbb{F}_p)` of a Demushkin group is $`\mathbb{F}_p`, being of order
{lean}`p`. -/
private theorem nonempty_addEquiv_H2_zmod : Nonempty (H2 G (ZMod p) ≃+ ZMod p) :=
  ⟨addEquivOfPrimeCardEq (hG.natCard_H2_zmod) (Nat.card_zmod p)⟩

omit [TotallyDisconnectedSpace G] [Infinite G] hM in
/-- *Homomorphisms into $`H^2(G, \mathbb{F}_p)` of a Demushkin group are as many as their source*:
for an abelian group {lean}`V` killed by {lean}`p`,
$`|\operatorname{Hom}(V, H^2(G, \mathbb{F}_p))| = |V|`, since $`H^2(G, \mathbb{F}_p)` is
one-dimensional over $`\mathbb{F}_p`. -/
theorem natCard_addMonoidHom_H2 (V : Type*) [AddCommGroup V] (hV : ∀ v : V, p • v = 0) :
    Nat.card (V →+ H2 G (ZMod p)) = Nat.card V :=
  (hG.nonempty_addEquiv_H2_zmod).elim fun e ↦ e.natCard_addMonoidHom_zmod hV

/-- *Tate's duality map $`\alpha_2` of an infinite Demushkin group is bijective* on every finite
discrete {lean}`G`-module {lean}`M` killed by {lean}`p`:
$`H^2(G, M) \times H^0(G, M') \to H^2(G, \mathbb{F}_p)` is a perfect pairing, where
$`M' = \operatorname{Hom}(M, \mathbb{F}_p)`. It is injective by the dévissage and bijective by
counting ({name}`TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_addEquiv_zmod`), since
$`\alpha_0` is injective on $`M'` and $`H^2(G, \mathbb{F}_p)` is $`\mathbb{F}_p`. -/
theorem dualityMap2_bijective : Function.Bijective (dualityMap2 G M (ZMod p)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hM' : ∀ φ : InternalHom G M (ZMod p), p • φ = 0 := InternalHom.nsmul_eq_zero_of_domain hM
  obtain ⟨e₂⟩ := hG.nonempty_addEquiv_H2_zmod
  exact dualityMap2_bijective_of_injective_of_addEquiv_zmod (AddEquiv.refl _) e₂ hM
    (hG.dualityMap0_injective _ hM') (hG.dualityMap2_injective M hM)

end IsDemushkin

end TauCeti
