/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Character
public import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Basic
import TauCeti.Topology.Algebra.Group.Profinite.Demushkin.Rank.Parity
import TauCeti.Topology.Algebra.Group.Profinite.ProP.ElementaryAbelian
public import TauCeti.Topology.Algebra.GroupExtension.ZModFour
import scripts.DocRoles

set_option doc.verso true

/-!
# The cyclic group of order two is a Demushkin group

The cyclic group $`\mathbb{Z}/p` has $`H^1(\mathbb{Z}/p, \mathbb{F}_p)` and
$`H^2(\mathbb{Z}/p, \mathbb{F}_p)` both one-dimensional, the case $`d = 1` of the dimension counts
for a finite elementary abelian $`p`-group ({name}`TauCeti.finrank_cohomFp_one_multiplicative_zmod`
and {name}`TauCeti.finrank_cohomFp_two_multiplicative_zmod` in
{module}`TauCeti.Topology.Algebra.Group.Profinite.ProP.ElementaryAbelian`). Whether it is a
Demushkin group is therefore decided by the cup square of the nonzero class of
$`H^1(\mathbb{Z}/p, \mathbb{F}_p)`. At an odd prime the cup square vanishes, because the cup pairing
is alternating, so $`\mathbb{Z}/p` is not Demushkin; this is the rank-one case of
{name}`TauCeti.IsDemushkin.demushkinRank_ne_one_of_ne_two`. At $`p = 2` the cup square is nonzero,
and *$`\mathbb{Z}/2` is a Demushkin group of rank one*, the first example of the theory (Labute, p.
106).

The cup square is computed on Mathlib's homogeneous cochains. The nonzero class of
$`H^1(\mathbb{Z}/2, \mathbb{F}_2)` ({forward}`TauCeti.cyclicTwoClass`) is the class of the identity
character $`\mathbb{Z}/2 \to \mathbb{F}_2` under the identification
{name}`TauCeti.cohomFpLinearEquivContinuousZModDual` of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` with the
continuous $`\mathbb{F}_2`-dual of $`\mathbb{Z}/2`, represented by the homogeneous cocycle
$`(g_0, g_1) \mapsto g_0^{-1} g_1` of that character ({name}`TauCeti.characterCocycle`); the cup
square of that cocycle is the homogeneous two-cochain
$`(g_0, g_1, g_2) \mapsto (g_0^{-1} g_1) (g_1^{-1} g_2)`, which takes the value $`1` at $`(1, s, 1)`
and $`0` at $`(1, 1, 1)`, where $`s` is the generator. A homogeneous one-cochain $`b` is invariant,
so $`b(s, 1) = b(1, s)`, and its coboundary takes the value $`b(1, 1)` at both $`(1, s, 1)` and
$`(1, 1, 1)`; hence the cup square is not a coboundary.

Since $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` is a line, the cup square is the unique nonzero class, and
so it is the class of the extension $`1 \to \mathbb{Z}/2 \to \mathbb{Z}/4 \to \mathbb{Z}/2 \to 1`
({name}`TauCeti.zmodFourExtensionClass`), which is nonzero because that extension does not split.
This is the classical description of the cup square on $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` as the
Bockstein of the generator, the class of the extension $`\mathbb{Z}/4`.

## Main results

* {forward}`TauCeti.cyclicTwoClass`: the class in $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` of the identity
  character $`\mathbb{Z}/2 \to \mathbb{F}_2`; {forward}`TauCeti.cyclicTwoClass_ne_zero` and
  {forward}`TauCeti.cupFp_cyclicTwoClass_self_ne_zero`: it is nonzero and its cup square is nonzero.
* {forward}`TauCeti.cupFp_cyclicTwoClass_self_eq_zmodFourExtensionClass`: *the cup square of the
  generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` is the class of the extension $`\mathbb{Z}/4`.*
* {forward}`TauCeti.isDemushkin_multiplicative_zmod_two`: *$`\mathbb{Z}/2` is a Demushkin group at
  $`p = 2`*, and {forward}`TauCeti.demushkinRank_multiplicative_zmod_two`: its rank is $`1`.
* {forward}`TauCeti.not_isDemushkin_multiplicative_zmod_of_ne_two`: at an odd prime, $`\mathbb{Z}/p`
  is not Demushkin.

## References

* J. P. Labute, _Classification of Demushkin groups_, Canad. J. Math. 19 (1967), 106–132, p. 106.
* J.-P. Serre, _Galois Cohomology_, Springer (1997), Chapter I, §4.5.
* J. Neukirch, A. Schmidt, K. Wingberg, _Cohomology of Number Fields_, 2nd ed., Springer (2008),
  (3.9.10).
-/

public section

namespace TauCeti

open CategoryTheory TauCeti.ContCohomology _root_.ContinuousCohomology TopRep

-- Preferring the ring path keeps a single additive structure on `ZMod 2`, so that the cochain
-- computations below take place in the additive group the cohomology API expects, as in
-- `TauCeti.Topology.Algebra.Group.Profinite.ProP.ElementaryAbelian`.
attribute [local instance 2000] Ring.toAddCommGroup

/-! ### $`\mathbb{Z}/p` at an odd prime -/

section ZMod

variable (p : ℕ) [Fact p.Prime]

/-- *At an odd prime, $`\mathbb{Z}/p` is not a Demushkin group*: it has rank one, and the rank of a
Demushkin group at an odd prime is even. -/
theorem not_isDemushkin_multiplicative_zmod_of_ne_two (hp : p ≠ 2) :
    ¬ IsDemushkin p (Multiplicative (ZMod p)) := fun h ↦
  h.demushkinRank_ne_one_of_ne_two hp
    (by rw [demushkinRank_def, topologicalGeneratorRankNat_multiplicative_zmod])

end ZMod

/-! ### The cup square of the generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` -/

/-- *The generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)`*: the class of the identity character
$`\mathbb{Z}/2 \to \mathbb{F}_2`, represented by the homogeneous cocycle
$`(g_0, g_1) \mapsto g_0^{-1} g_1` ({name}`TauCeti.characterCocycle`). -/
noncomputable def cyclicTwoClass : cohomFp 2 (Multiplicative (ZMod 2)) 1 :=
  (cohomFpLinearEquivContinuousZModDual 2 (Multiplicative (ZMod 2))).symm
    (Additive.ofMul (ContinuousMonoidHom.id (Multiplicative (ZMod 2))))

/-- *The cup square of the generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` is nonzero.* The cup
square of the homogeneous cocycle $`(g_0, g_1) \mapsto g_0^{-1} g_1` is the two-cochain
$`(g_0, g_1, g_2) \mapsto (g_0^{-1} g_1) (g_1^{-1} g_2)`, which is not the coboundary of any
invariant one-cochain. -/
@[simp]
theorem cupFp_cyclicTwoClass_self_ne_zero :
    cupFp 2 (Multiplicative (ZMod 2)) cyclicTwoClass cyclicTwoClass ≠ 0 := by
  rw [cyclicTwoClass, cohomFpLinearEquivContinuousZModDual_symm_apply, cupFp_π]
  intro hzero
  obtain ⟨b, hb⟩ :=
    ((homogeneousCochains (trivialFp 2 (Multiplicative (ZMod 2)))).homologyπ_eq_zero_iff 2 (m := 1)
      (CochainComplex.prev_nat_succ 1)).1 hzero
  have hs : (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = Multiplicative.ofAdd 1 := by decide
  have hss : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  -- The coboundary of `b` is the cup square of the cocycle, as homogeneous two-cochains.
  have h := congrArg ((homogeneousCochains (trivialFp 2 (Multiplicative (ZMod 2)))).iCycles (1 + 1))
    hb
  rw [HomologicalComplex.iCycles_toCycles_apply, TopPairing.iCycles_cupCocycles,
    iCycles_characterCocycle] at h
  -- Evaluate at `(1, s, 1)` and at `(1, 1, 1)`, where `s` is the generator.
  have h₁ := ContinuousMap.congr_fun (ContinuousMap.congr_fun (ContinuousMap.congr_fun
    (congrArg Subtype.val h) 1) (Multiplicative.ofAdd 1)) 1
  have h₂ := ContinuousMap.congr_fun (ContinuousMap.congr_fun (ContinuousMap.congr_fun
    (congrArg Subtype.val h) 1) 1) 1
  -- The evaluation lemmas are stated on the carriers `C(G, C(G, C(G, X.V)))` of the resolution,
  -- which are the carriers of the homogeneous cochains only after unfolding the coinduction; `rw`
  -- unfolds that much, `simp` does not.
  rw [homogeneousCochains.d_one_apply, TopPairing.cupCochain_one_one_apply] at h₁ h₂
  rw [characterCochain_apply, characterCochain_apply] at h₁
  rw [characterCochain_apply] at h₂
  simp only [fpPairing_bil_apply, LinearEquiv.apply_symm_apply, toMul_ofMul,
    ContinuousMonoidHom.coe_id, id_eq] at h₁ h₂
  -- The one-cochain `b` is invariant, so `b s 1 = b 1 s`.
  have hinv : b.val (Multiplicative.ofAdd 1) 1 = b.val 1 (Multiplicative.ofAdd 1) := by
    have := congrArg (fun F : C(Multiplicative (ZMod 2), C(Multiplicative (ZMod 2),
      (trivialFp 2 (Multiplicative (ZMod 2))).V)) ↦ F 1 (Multiplicative.ofAdd 1))
      (b.property (Multiplicative.ofAdd 1))
    simp only [ContRepresentation.coind₁_apply_apply, trivialFp_ρ_apply_apply, hs, mul_one, hss]
      at this
    exact this
  rw [hinv] at h₁
  -- Read both equations in `𝔽₂` through the universe lift.
  have h₁' := congrArg (trivialFpEquiv 2 (Multiplicative (ZMod 2))) h₁
  have h₂' := congrArg (trivialFpEquiv 2 (Multiplicative (ZMod 2))) h₂
  simp only [map_sub, LinearEquiv.apply_symm_apply] at h₁' h₂'
  generalize trivialFpEquiv 2 (Multiplicative (ZMod 2)) (b.val 1 (Multiplicative.ofAdd 1)) = u
    at h₁'
  generalize trivialFpEquiv 2 (Multiplicative (ZMod 2)) (b.val 1 1) = v at h₁' h₂'
  revert u v
  decide

/-- The generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` is nonzero: its cup square is. -/
@[simp]
theorem cyclicTwoClass_ne_zero : cyclicTwoClass ≠ 0 := fun h ↦
  cupFp_cyclicTwoClass_self_ne_zero (by rw [h]; simp)

/-- *The cup square of the generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` is the class of the
extension $`\mathbb{Z}/4`*: both are nonzero, and $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` is a line over
$`\mathbb{F}_2`, whose only nonzero scalar is $`1`. -/
theorem cupFp_cyclicTwoClass_self_eq_zmodFourExtensionClass :
    cupFp 2 (Multiplicative (ZMod 2)) cyclicTwoClass cyclicTwoClass = zmodFourExtensionClass := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ cupFp_cyclicTwoClass_self_ne_zero).1
    (finrank_cohomFp_two_multiplicative_zmod 2) zmodFourExtensionClass
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact zmodFourExtensionClass_ne_zero (by rw [← hc, zero_smul])
  have hc1 : c = 1 := by
    clear hc
    revert c
    decide
  rw [← hc, hc1, one_smul]

/-! ### $`\mathbb{Z}/2` is Demushkin -/

/-- *The cyclic group $`\mathbb{Z}/2` is a Demushkin group at $`p = 2`*:
$`H^1(\mathbb{Z}/2, \mathbb{F}_2)` and $`H^2(\mathbb{Z}/2, \mathbb{F}_2)` are one-dimensional, and
the cup square of the generator of $`H^1(\mathbb{Z}/2, \mathbb{F}_2)` is nonzero. -/
theorem isDemushkin_multiplicative_zmod_two : IsDemushkin 2 (Multiplicative (ZMod 2)) := by
  have hP : IsProP 2 (Multiplicative (ZMod 2)) :=
    isProP_of_proPFrattini_eq_bot (proPFrattini_multiplicative_zmod_eq_bot 2)
  have hfin : Module.Finite (ZMod 2) (cohomFp 2 (Multiplicative (ZMod 2)) 1) :=
    hP.finite_cohomFp_one_iff.2 isTopologicallyFinitelyGenerated_of_fg
  -- `H¹(ℤ/2, 𝔽₂)` is one-dimensional, so it has exactly one nonzero element.
  have hcard : Nat.card (cohomFp 2 (Multiplicative (ZMod 2)) 1) = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), finrank_cohomFp_one_multiplicative_zmod,
      Nat.card_zmod, pow_one]
  -- The cup square of the nonzero class is nonzero, and every nonzero class is that class.
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (0 : cohomFp 2 (Multiplicative (ZMod 2)) 1)).1 hcard
  have key : ∀ a : cohomFp 2 (Multiplicative (ZMod 2)) 1, a ≠ 0 → a = cyclicTwoClass :=
    fun a ha ↦ (hy a ha).trans (hy cyclicTwoClass cyclicTwoClass_ne_zero).symm
  exact
    { isProP := hP
      finite_cohomFp_one := hfin
      finrank_cohomFp_two := finrank_cohomFp_two_multiplicative_zmod 2
      cup_separatingLeft := fun a ha ↦
        ⟨cyclicTwoClass, by rw [key a ha]; exact cupFp_cyclicTwoClass_self_ne_zero⟩
      cup_separatingRight := fun b hb ↦
        ⟨cyclicTwoClass, by rw [key b hb]; exact cupFp_cyclicTwoClass_self_ne_zero⟩ }

/-- *$`\mathbb{Z}/2` is a Demushkin group of rank one.* -/
@[simp]
theorem demushkinRank_multiplicative_zmod_two :
    demushkinRank isDemushkin_multiplicative_zmod_two = 1 := by
  rw [demushkinRank_def, topologicalGeneratorRankNat_multiplicative_zmod]

end TauCeti
