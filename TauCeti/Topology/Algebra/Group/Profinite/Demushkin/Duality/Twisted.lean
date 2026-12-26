/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Duality.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.TwistedCoefficients
import scripts.DocRoles

set_option doc.verso true

/-!
# Tate's duality maps of a Demushkin group with twisted coefficients

Let $`G` be an infinite Demushkin group with canonical character $`\chi`, given by
{name}`TauCeti.demushkinCharacter` applied to $`hG`, and let $`I(\chi)/p^i`, that is
{name}`TauCeti.ZModTwist` of $`\chi` and $`i` be the twisted coefficients $`\mathbb{Z}/p^i` on which
$`G` acts through $`\chi`, so that $`H^2(G, I(\chi)/p^i)` is cyclic of order $`p^i`
({name}`TauCeti.IsDemushkin.isAddCyclic_H2_zModTwist_demushkinCharacter`). For a finite discrete
$`G`-module $`M`, Tate's duality maps with these coefficients are

$`\alpha_j : H^j(G, M) \to \operatorname{Hom}(H^{2-j}(G, \operatorname{Hom}(M, I(\chi)/p^i)), H^2(G, I(\chi)/p^i))`,
$`j = 0, 1, 2`,

the cup products with the evaluation pairing ({name}`TauCeti.ContCohomology.dualityMap0`,
{name (full := TauCeti.ContCohomology.dualityMap1)}`dualityMap1`,
{name (full := TauCeti.ContCohomology.dualityMap2)}`dualityMap2`). This file proves *Tate's duality
at level $`p^i`*: the three maps are bijective on every finite discrete $`G`-module $`M` killed by
$`p^i`, so that the pairings

$`H^j(G, M) \times H^{2-j}(G, \operatorname{Hom}(M, I(\chi)/p^i)) \to H^2(G, I(\chi)/p^i) \cong \mathbb{Z}/p^i`

are perfect pairings of finite abelian groups. The argument has three steps.

* *Modules killed by $`p`.* Multiplication by $`p^{i-1}` is an injective $`G`-map from $`I(\chi)/p`
  to $`I(\chi)/p^i` whose range is the $`p`-torsion of $`I(\chi)/p^i`, and the induced map
  $`H^2(G, I(\chi)/p) \to H^2(G, I(\chi)/p^i)` is injective, by the prescription property of
  $`\chi`, with range the $`p`-torsion of the cyclic group $`H^2(G, I(\chi)/p^i)`, by counting
  ({name}`TauCeti.IsDemushkin.exists_explicitCoeff2_mulPow_eq_of_nsmul_eq_zero`). On a module $`M`
  killed by $`p`, the internal homs $`\operatorname{Hom}(M, I(\chi)/p)` and
  $`\operatorname{Hom}(M, I(\chi)/p^i)` are therefore identified, and every homomorphism from the
  $`p`-torsion group $`H^{2-j}(G, \operatorname{Hom}(M, I(\chi)/p))` to $`H^2(G, I(\chi)/p^i)`
  factors through $`H^2(G, I(\chi)/p)`; so each $`\alpha_j` at level $`p^i` is the one at level $`p`
  read through these identifications
  ({name}`TauCeti.ContCohomology.dualityMap0_bijective_of_injective_of_forall_nsmul_eq_zero` and its
  companions), and $`I(\chi)/p` is $`\mathbb{F}_p` with trivial action, where the duality is
  {name}`TauCeti.IsDemushkin.dualityMap0_bijective`,
  {name (full := TauCeti.IsDemushkin.dualityMap1_bijective)}`dualityMap1_bijective`,
  {name (full := TauCeti.IsDemushkin.dualityMap2_bijective)}`dualityMap2_bijective`.
* *Dévissage.* Tate's dévissage over the order of $`M` for an infinite pro-$`p` group
  ({name}`TauCeti.IsProP.dualityMap0_bijective_dualityMap1_bijective_dualityMap2_injective`), whose
  base case is the first step on the trivial modules of order $`p`, applies because both
  $`I(\chi)/p^i` and $`H^2(G, I(\chi)/p^i) \cong \mathbb{Z}/p^i` satisfy Baer's criterion over
  $`\mathbb{Z}/p^i`. It gives $`\alpha_0` and $`\alpha_1` bijective and $`\alpha_2` injective.
* *Counting.* $`\alpha_2` is then bijective by the general count
  {name}`TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_addEquiv_zmod`, as both
  $`I(\chi)/p^i` and $`H^2(G, I(\chi)/p^i)` are $`\mathbb{Z}/p^i`:
  $`|H^2(G, M)| = |H^0(G, \operatorname{Hom}(M, I(\chi)/p^i))|`, since $`\alpha_0` is bijective on
  the dual module and $`M` is its own double dual with values in $`I(\chi)/p^i`.

## Main results

* {forward}`TauCeti.IsDemushkin.dualityMap0_zModTwist_bijective`,
  {forward}`TauCeti.IsDemushkin.dualityMap1_zModTwist_bijective`,
  {forward}`TauCeti.IsDemushkin.dualityMap2_zModTwist_bijective`: *Tate's duality at level $`p^i`*:
  for an infinite Demushkin group and a finite discrete $`G`-module $`M` killed by $`p^i`, Tate's
  duality maps with coefficients $`I(\chi)/p^i` are bijective.

## References

* J.-P. Serre, _Structure de certains pro-p-groupes (d'après Demuškin)_, Séminaire Bourbaki 8
  (1962/63), exposé 252, §9.
* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, §2.
-/

public section

namespace TauCeti

open TauCeti.ContCohomology

-- Preferring the ring path keeps a single additive structure on `ZMod p`, so that the duality at
-- `𝔽_p` coefficients, stated under the same preference, applies to `ZMod p` here.
attribute [local instance 2000] Ring.toAddCommGroup

universe u

variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] [Infinite G] (hG : IsDemushkin p G)

namespace IsDemushkin

include hG

/-! ### Modules killed by $`p`: reduction to the duality at $`\mathbb{F}_p` -/

section KilledByP

variable {i : ℕ} (hi : 0 < i)
include hi in
omit [Infinite G] in
/-- The {lean}`p`-torsion of $`I(\chi)/p^i` is the image of $`I(\chi)/p` under multiplication by
$`p^{i-1}`, in the form the transport along {name (full := TauCeti.ZModTwist.mulPow)}`mulPow`
consumes. -/
private theorem exists_mulPow_eq (y : ZModTwist (demushkinCharacter hG) i) (hy : p • y = 0) :
    ∃ x, ZModTwist.mulPow (demushkinCharacter hG) (Nat.add_sub_cancel' hi) x = y :=
  ZModTwist.exists_mulPow_eq_of_nsmul_eq_zero _ _ (by rwa [pow_one])

include hi in
/-- The {lean}`p`-torsion of $`H^2(G, I(\chi)/p^i)` is the image of $`H^2(G, I(\chi)/p)` under
multiplication by $`p^{i-1}`, in the form the transport along
{name (full := TauCeti.ZModTwist.mulPow)}`mulPow` consumes. -/
private theorem exists_explicitCoeff2_mulPow_eq (y : H2 G (ZModTwist (demushkinCharacter hG) i))
    (hy : p • y = 0) :
    ∃ x, explicitCoeff2 G (ZModTwist (demushkinCharacter hG) 1)
      (ZModTwist.mulPow (demushkinCharacter hG) (Nat.add_sub_cancel' hi))
      continuous_of_discreteTopology x = y :=
  hG.exists_explicitCoeff2_mulPow_eq_of_nsmul_eq_zero _ (by rwa [pow_one])

variable (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : ∀ x : M, p • x = 0)

include hM

/-- The three duality maps at the bottom level $`I(\chi)/p`, which is $`\mathbb{F}_p` with trivial
action. -/
private theorem dualityMap_zModTwist_one_bijective :
    Function.Bijective (dualityMap0 G M (ZModTwist (demushkinCharacter hG) 1)) ∧
      Function.Bijective (dualityMap1 G M (ZModTwist (demushkinCharacter hG) 1)) ∧
        Function.Bijective (dualityMap2 G M (ZModTwist (demushkinCharacter hG) 1)) := by
  -- The duality at `𝔽_p` coefficients is stated for a trivial action of `G` on `ZMod p`.
  let : DistribMulAction G (ZMod p) := DistribMulAction.compHom (ZMod p) (1 : G →* (ZMod p)ˣ)
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ m ↦ one_smul (ZMod p)ˣ m
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd.congr fun x ↦ (htriv x.1 x.2).symm⟩
  let e₀ : ZMod p ≃+ ZModTwist (demushkinCharacter hG) 1 :=
    (ZMod.ringEquivCongr (pow_one p).symm).toAddEquiv.trans (ZModTwist.equiv _ 1).symm
  let e : ZMod p →+[G] ZModTwist (demushkinCharacter hG) 1 :=
    { e₀.toAddMonoidHom with
      map_smul' := fun g a ↦ by
        rw [MonoidHom.id_apply, htriv, hG.isProP.smul_zModTwist_one_eq_self] }
  have he : Function.Bijective e := e₀.bijective
  have hH := explicitCoeff2_bijective G (ZMod p) (f := e) he
  exact ⟨dualityMap0_bijective_of_injective_of_forall_nsmul_eq_zero e hM he.1 (fun y _ ↦ he.2 y)
      hH.1 (fun y _ ↦ hH.2 y) (hG.dualityMap0_bijective M hM),
    dualityMap1_bijective_of_injective_of_forall_nsmul_eq_zero e hM he.1 (fun y _ ↦ he.2 y)
      hH.1 (fun y _ ↦ hH.2 y) (hG.dualityMap1_bijective M hM),
    dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero e hM he.1 (fun y _ ↦ he.2 y)
      hH.1 (fun y _ ↦ hH.2 y) (hG.dualityMap2_bijective M hM)⟩

include hi

/-- *Tate's duality maps with coefficients $`I(\chi)/p^i` on a module killed by {lean}`p`*,
$`i \ge 1`: the three maps are bijective, since they are the duality maps at level {lean}`p` read
through the identification of $`\operatorname{Hom}(M, I(\chi)/p)` with
$`\operatorname{Hom}(M, I(\chi)/p^i)` and of $`H^2(G, I(\chi)/p)` with the {lean}`p`-torsion of
$`H^2(G, I(\chi)/p^i)`. This is the base case of the dévissage over the order of {lean}`M`. -/
private theorem dualityMap_zModTwist_bijective_of_nsmul_eq_zero :
    Function.Bijective (dualityMap0 G M (ZModTwist (demushkinCharacter hG) i)) ∧
      Function.Bijective (dualityMap1 G M (ZModTwist (demushkinCharacter hG) i)) ∧
        Function.Bijective (dualityMap2 G M (ZModTwist (demushkinCharacter hG) i)) :=
  have hinj := (hasPrescriptionProperty_demushkinCharacter hG).injective_explicitCoeff2_mulPow
    (Nat.add_sub_cancel' hi)
  have h₁ := hG.dualityMap_zModTwist_one_bijective M hM
  ⟨dualityMap0_bijective_of_injective_of_forall_nsmul_eq_zero _ hM
      (ZModTwist.mulPow_injective _ _) (hG.exists_mulPow_eq hi) hinj
      (hG.exists_explicitCoeff2_mulPow_eq hi) h₁.1,
    dualityMap1_bijective_of_injective_of_forall_nsmul_eq_zero _ hM
      (ZModTwist.mulPow_injective _ _) (hG.exists_mulPow_eq hi) hinj
      (hG.exists_explicitCoeff2_mulPow_eq hi) h₁.2.1,
    dualityMap2_bijective_of_injective_of_forall_nsmul_eq_zero _ hM
      (ZModTwist.mulPow_injective _ _) (hG.exists_mulPow_eq hi) hinj
      (hG.exists_explicitCoeff2_mulPow_eq hi) h₁.2.2⟩

end KilledByP

/-! ### Dévissage over the order of $`M` and the duality at level $`p^i` -/

section Devissage

variable (i : ℕ)

/-- On a module of order {lean}`p` killed by $`p^i`, the three duality maps with coefficients
$`I(\chi)/p^i` are bijective, in the weaker form the dévissage consumes. For $`i = 0` no such module
exists. -/
private theorem dualityMap_zModTwist_of_natCard_eq (A : Type u) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [Finite A] (hA : Nat.card A = p) (hAi : ∀ a : A, p ^ i • a = 0) :
    Function.Surjective (dualityMap0 G A (ZModTwist (demushkinCharacter hG) i)) ∧
      Function.Bijective (dualityMap1 G A (ZModTwist (demushkinCharacter hG) i)) ∧
        Function.Injective (dualityMap2 G A (ZModTwist (demushkinCharacter hG) i)) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · -- a module killed by `p ^ 0 = 1` is trivial, so it cannot have order `p`
    have : Subsingleton A := subsingleton_of_forall_eq 0 fun a ↦ by simpa using hAi a
    exact absurd (hA.symm.trans (Nat.card_of_subsingleton (0 : A)))
      (Fact.out : p.Prime).one_lt.ne'
  · have hd := hG.dualityMap_zModTwist_bijective_of_nsmul_eq_zero hi A
      fun a ↦ hA ▸ card_nsmul_eq_zero'
    exact ⟨hd.1.2, hd.2.1, hd.2.2.1⟩

variable (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M] [Finite M] (hM : ∀ x : M, p ^ i • x = 0)

include hM

/-- *The dévissage of Tate's duality maps at level $`p^i`.* On every finite discrete
{lean}`G`-module {lean}`M` killed by $`p^i`, $`\alpha_0` and $`\alpha_1` are bijective and
$`\alpha_2` is injective: the dévissage
{name}`TauCeti.IsProP.dualityMap0_bijective_dualityMap1_bijective_dualityMap2_injective` of an
infinite pro-{lean}`p` group, with $`n = p^i` and $`N = I(\chi)/p^i`, whose Baer hypotheses hold
because $`I(\chi)/p^i` and $`H^2(G, I(\chi)/p^i)` are both $`\mathbb{Z}/p^i`. -/
private theorem dualityMap_zModTwist_devissage :
    Function.Bijective (dualityMap0 G M (ZModTwist (demushkinCharacter hG) i)) ∧
      Function.Bijective (dualityMap1 G M (ZModTwist (demushkinCharacter hG) i)) ∧
        Function.Injective (dualityMap2 G M (ZModTwist (demushkinCharacter hG) i)) :=
  hG.isProP.dualityMap0_bijective_dualityMap1_bijective_dualityMap2_injective _
    (ZModTwist.moduleBaer _ i) (hG.moduleBaer_H2_zModTwist_demushkinCharacter i)
    (fun A _ _ _ _ _ _ hA _ hAi ↦ hG.dualityMap_zModTwist_of_natCard_eq i A hA hAi) M
    (fun m ↦ ⟨i, hM m⟩) hM

/-- *Tate's duality map $`\alpha_0` of an infinite Demushkin group with coefficients $`I(\chi)/p^i`
is bijective* on every finite discrete {lean}`G`-module {lean}`M` killed by $`p^i`:
$`H^0(G, M) \times H^2(G, \operatorname{Hom}(M, I(\chi)/p^i)) \to H^2(G, I(\chi)/p^i)` is a perfect
pairing. Injectivity is the general {name}`TauCeti.IsProP.dualityMap0_injective`, from the
co-effaceability of $`H^0`. -/
theorem dualityMap0_zModTwist_bijective :
    Function.Bijective (dualityMap0 G M (ZModTwist (demushkinCharacter hG) i)) :=
  (hG.dualityMap_zModTwist_devissage i M hM).1

/-- *Tate's duality map $`\alpha_1` of an infinite Demushkin group with coefficients $`I(\chi)/p^i`
is bijective* on every finite discrete {lean}`G`-module {lean}`M` killed by $`p^i`:
$`H^1(G, M) \times H^1(G, \operatorname{Hom}(M, I(\chi)/p^i)) \to H^2(G, I(\chi)/p^i)` is a perfect
pairing. -/
theorem dualityMap1_zModTwist_bijective :
    Function.Bijective (dualityMap1 G M (ZModTwist (demushkinCharacter hG) i)) :=
  (hG.dualityMap_zModTwist_devissage i M hM).2.1

/-- *Tate's duality map $`\alpha_2` of an infinite Demushkin group with coefficients $`I(\chi)/p^i`
is bijective* on every finite discrete {lean}`G`-module {lean}`M` killed by $`p^i`:
$`H^2(G, M) \times H^0(G, \operatorname{Hom}(M, I(\chi)/p^i)) \to H^2(G, I(\chi)/p^i)` is a perfect
pairing. It is injective by the dévissage and bijective by counting
({name}`TauCeti.ContCohomology.dualityMap2_bijective_of_injective_of_addEquiv_zmod`), since
$`\alpha_0` is bijective on $`\operatorname{Hom}(M, I(\chi)/p^i)` and both $`I(\chi)/p^i` and
$`H^2(G, I(\chi)/p^i)` are $`\mathbb{Z}/p^i`. -/
theorem dualityMap2_zModTwist_bijective :
    Function.Bijective (dualityMap2 G M (ZModTwist (demushkinCharacter hG) i)) := by
  have : NeZero (p ^ i) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hM' : ∀ φ : InternalHom G M (ZModTwist (demushkinCharacter hG) i), p ^ i • φ = 0 :=
    InternalHom.nsmul_eq_zero_of_domain hM
  obtain ⟨e₂⟩ := hG.nonempty_addEquiv_H2_zModTwist_demushkinCharacter_zmod i
  exact dualityMap2_bijective_of_injective_of_addEquiv_zmod (ZModTwist.equiv _ i) e₂ hM
    (hG.dualityMap0_zModTwist_bijective i _ hM').1 (hG.dualityMap_zModTwist_devissage i M hM).2.2

end Devissage

end IsDemushkin

end TauCeti
