/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Torus.Lattice
public import TauCeti.Geometry.Symplectic.JHolomorphic.SignCharacter.Cover
import scripts.DocRoles

set_option doc.verso true

/-!
# The sign characters of a torus as classes of $`H^1(C; \mathbb{Z} / 2)`

In Taubes's count of embedded pseudoholomorphic curves, a square-zero torus $`C` carries the
determinant signs $`s \chi` of its normal operator twisted by the four flat real lines of $`C`. A
flat real line is determined by its holonomy, a character $`\pi_1(C) \to \{\pm 1\}`, equivalently a
class of $`H^1(C; \mathbb{Z} / 2)`. The label $`(\sigma, i)` of $`C`, its twist index
{name}`TauCeti.twistIndex`, and the signs prescribed to a finite cover,
{name}`TauCeti.coverTwistSign`, are stated for the _sign characters_
$`\chi : \Lambda \to \mathbb{Z} / 2` of the lattice $`\Lambda` of $`C`. This file identifies these
with the classes of $`H^1(C; \mathbb{Z} / 2)` for a torus $`C = E / \Lambda`, through the
isomorphism $`H^1(E / \Lambda; \mathbb{Z} / 2)` with the additive homomorphisms from $`\Lambda` to
$`\mathbb{Z} / 2` ({name}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv`), and restates the twist
index and the cover signs in terms of these classes.

* *The twist index.* The twist index counts the nonzero classes of $`H^1(C; \mathbb{Z} / 2)` whose
  twisted sign is negative ({forward}`TauCeti.twistIndex_eq_natCard_singularCohomology`). A torus
  has $`2^2 = 4` classes ({name}`AddSubgroup.natCard_orbitRelQuotient_singularCohomology_one`), one
  for each flat real line.
* *Finite covers.* For a sublattice $`\Lambda' \le \Lambda`, the covering
  $`\pi : E / \Lambda' \to E / \Lambda` pulls classes back by restricting their characters from
  $`\Lambda` to $`\Lambda'`
  ({name}`AddSubgroup.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le`). So the
  sign that $`C` prescribes to a class $`b` of the cover is the product of the signs of the classes
  $`a` of $`C` with $`\pi^* a = b`
  ({forward}`TauCeti.coverTwistSign_eq_finprod_singularCohomologyMap`), and it is $`+` when $`b` is
  not a pullback ({forward}`TauCeti.coverTwistSign_eq_one_of_forall_singularCohomologyMap_ne`).

## References

* C. H. Taubes, _Counting pseudo-holomorphic submanifolds in dimension 4_, J. Differential Geom.
  *44* (1996), 818–893.
-/

public section

open CategoryTheory MonoidalCategory

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`, with
-- which `AddSubgroup.orbitRelQuotientFirstCohomologyEquiv` is stated.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti

variable {E : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [SimplyConnectedSpace E] (L : AddSubgroup E) [DiscreteTopology L]

/-- *The twist index over $`H^1(C; \mathbb{Z} / 2)`.* For a torus $`C = E / L`, the twist index of
an assignment of signs to the sign characters of {lean}`L` counts the nonzero classes of
$`H^1(C; \mathbb{Z} / 2)` whose sign character has sign $`-1`. -/
theorem twistIndex_eq_natCard_singularCohomology (s : (L →+ ZMod 2) → SignType) :
    twistIndex s =
      Nat.card {a : (TopCat.of (AddAction.orbitRel.Quotient L E)).singularCohomology
          (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) 1 //
        a ≠ 0 ∧ s (L.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2)) a) = -1} := by
  rw [twistIndex_def]
  exact Nat.card_congr
    ((L.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2))).toEquiv.subtypeEquiv
      fun _ ↦ and_congr_left' (AddEquiv.map_ne_zero_iff _).symm).symm

section Cover

variable {L} {L' : AddSubgroup E} [DiscreteTopology L'] (hL : L' ≤ L)
  (π : C(AddAction.orbitRel.Quotient L' E, AddAction.orbitRel.Quotient L E))
  (hπ : ∀ v, π (_root_.Quotient.mk _ v) = _root_.Quotient.mk (AddAction.orbitRel L E) v)

include hπ in
/-- *The signs of a finite cover in cohomology.* For a sublattice $`L' \le L`, the sign that the
torus $`E / L` prescribes to a class {lean}`b` of $`H^1(E / L'; \mathbb{Z} / 2)` of its cover, read
on {lean}`L'.addSubgroupOf L`, is the product of the signs of the classes $`a` of
$`H^1(E / L; \mathbb{Z} / 2)` that pull back to {lean}`b` along the covering $`E / L' \to E / L`. -/
theorem coverTwistSign_eq_finprod_singularCohomologyMap (s : (L →+ ZMod 2) → SignType)
    (b : (TopCat.of (AddAction.orbitRel.Quotient L' E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) 1) :
    coverTwistSign (L'.addSubgroupOf L) s
        ((L'.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2)) b).comp
          (AddSubgroup.addSubgroupOfEquivOfLe hL).toAddMonoidHom) =
      ∏ᶠ a ∈ {a | TopCat.singularCohomologyMap (TopCat.ofHom π) 1 a = b},
        s (L.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2)) a) := by
  rw [coverTwistSign_addSubgroupOf hL]
  symm
  refine finprod_mem_eq_of_bijOn (L.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2)))
    ?_ fun _ _ ↦ rfl
  refine ⟨fun a ha ↦ ?_, (AddEquiv.injective _).injOn, fun χ hχ ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, ← ha,
      L.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le _ hL π hπ]
  · refine ⟨(L.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2))).symm χ, ?_,
      AddEquiv.apply_symm_apply _ χ⟩
    apply (L'.orbitRelQuotientFirstCohomologyEquiv _).injective
    rw [L.orbitRelQuotientFirstCohomologyEquiv_singularCohomologyMap_of_le _ hL π hπ,
      AddEquiv.apply_symm_apply]
    exact hχ

include hπ in
/-- A class of the cover that is not the pullback of a class of $`E / L` has sign $`+`. -/
theorem coverTwistSign_eq_one_of_forall_singularCohomologyMap_ne (s : (L →+ ZMod 2) → SignType)
    {b : (TopCat.of (AddAction.orbitRel.Quotient L' E)).singularCohomology
      (𝟙_ (ModuleCat.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) 1}
    (hb : ∀ a, TopCat.singularCohomologyMap (TopCat.ofHom π) 1 a ≠ b) :
    coverTwistSign (L'.addSubgroupOf L) s
        ((L'.orbitRelQuotientFirstCohomologyEquiv (ModuleCat.of ℤ (ZMod 2)) b).comp
          (AddSubgroup.addSubgroupOfEquivOfLe hL).toAddMonoidHom) = 1 := by
  rw [coverTwistSign_eq_finprod_singularCohomologyMap hL π hπ,
    Set.eq_empty_of_forall_notMem (s := {a | _ = b}) hb, finprod_mem_empty]

end Cover

end TauCeti
