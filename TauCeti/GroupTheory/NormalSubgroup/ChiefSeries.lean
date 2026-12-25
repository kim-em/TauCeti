/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Index
public import Mathlib.Order.JordanHolder
public import Mathlib.Order.RelSeries
public import TauCeti.Algebra.Category.Grp.FiniteGrp
public import TauCeti.GroupTheory.NormalSubgroup.Lattice
public import TauCeti.GroupTheory.NormalSubgroup.MinimalNormal
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import scripts.DocRoles

set_option doc.verso true

/-!
# Chief series and the Jordan–Hölder theorem for chief factors

Here a *chief series* of a group $`G` is a composition series in the modular lattice
{forward_lean}`TauCeti.NormalSubgroup G` of normal subgroups: a finite chain of normal subgroups of
$`G` in which each term is covered, among normal subgroups of $`G`, by the next. Its first and last
terms are arbitrary; chief series in the usual sense are those with {name}`RelSeries.head` of $`s`
equal to $`\bot` and {name}`RelSeries.last` of $`s` equal to $`\top`. Its *chief factors* are the
successive quotients. For a finite group, {forward}`TauCeti.chiefFactors` of $`s` is the multiset
of their isomorphism classes, as elements of {name}`TauCeti.IsoClass`.

The Jordan–Hölder theorem for chief series says that this multiset does not depend on the chief
series. It is Mathlib's {name}`CompositionSeries.jordan_holder` for the modular lattice of normal
subgroups, combined with the second isomorphism theorem: the elementary isomorphisms of intervals
$`[x, x \sqcup y] \cong [x \sqcap y, y]` in that lattice are realized by the group isomorphisms
$`(x \sqcup y) / x \simeq_{*} y / (x \sqcap y)`. This is Jordan–Hölder for $`G` acting on itself by
conjugation.

## Main definitions

* {forward}`TauCeti.ChiefSeries` of $`G`: chief series of $`G`, as composition series of normal
  subgroups.
* {forward}`TauCeti.NormalSubgroup.factor` of $`M` and $`N`: the isomorphism class of the quotient
  $`N / M` of normal subgroups.
* {forward}`TauCeti.chiefFactors` of $`s`: the multiset of chief factors of a chief series $`s`.

## Main results

* {forward}`TauCeti.exists_chiefSeries`: a group with both chain conditions on normal subgroups, for
  instance a finite group, has a chief series from $`\bot` to $`\top`.
* {forward}`TauCeti.chiefFactors_eq`: *Jordan–Hölder for chief series*: two chief series of a finite
  group with the same first and last terms have the same multiset of chief factors.
* {forward}`TauCeti.ChiefSeries.exists_mulEquiv_pi`: every chief factor of a finite group is
  isomorphic to a power $`S^k` of a simple group $`S`.

## References

* {cite "milne2025gt"}[J. S. Milne, _Group Theory_, version 4.01], Example 6.29(a).
-/

public section

open Subgroup

universe u

namespace TauCeti

variable {G : Type*} [Group G]

variable (G) in
/-- A *chief series* of {lean}`G`: a composition series in the modular lattice of normal subgroups
of {lean}`G`, each term covered by the next among the normal subgroups of {lean}`G`. -/
abbrev ChiefSeries : Type _ :=
  CompositionSeries (NormalSubgroup G)

/-- A group satisfying both chain conditions on normal subgroups, for instance a finite group, has
a chief series from $`\bot` to $`\top`. -/
theorem exists_chiefSeries [WellFoundedLT (NormalSubgroup G)] [WellFoundedGT (NormalSubgroup G)] :
    ∃ s : ChiefSeries G, s.head = ⊥ ∧ s.last = ⊤ := by
  obtain ⟨f, f0, n, hn⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (NormalSubgroup G)
  exact ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.isLt⟩, f0.eq_bot, hn.1.eq_top⟩

namespace NormalSubgroup

variable [Finite G]

/-- The isomorphism class of the quotient $`N / M` of two normal subgroups of a finite group, that
is, of {lean}`N ⧸ (M : Subgroup G).subgroupOf N`. When $`M \le N` this is the factor $`N / M` of the
pair $`M \le N`. -/
noncomputable def factor (M N : NormalSubgroup G) : IsoClass :=
  IsoClass.mk (N ⧸ (M : Subgroup G).subgroupOf N)

theorem factor_def (M N : NormalSubgroup G) :
    factor M N = IsoClass.mk (N ⧸ (M : Subgroup G).subgroupOf N) :=
  (rfl)

/-- The *second isomorphism theorem* for factors of normal subgroups: $`(x \sqcup y) / x` and
$`y / (x \sqcap y)` are isomorphic. -/
theorem factor_sup_left (x y : NormalSubgroup G) : factor x (x ⊔ y) = factor (x ⊓ y) y := by
  rw [sup_comm]
  exact (IsoClass.mk_eq_mk_of_mulEquiv <|
    (QuotientGroup.quotientMulEquivOfEq (by rw [coe_inf, inf_subgroupOf_right])).trans
      (QuotientGroup.quotientInfEquivProdNormalQuotient (y : Subgroup G) x)).symm

/-- Isomorphic intervals of normal subgroups, in the sense of the Jordan–Hölder lattice of normal
subgroups, have the same factor. -/
theorem factor_eq_of_iso {p q : NormalSubgroup G × NormalSubgroup G}
    (h : JordanHolderLattice.Iso p q) : factor p.1 p.2 = factor q.1 q.2 :=
  JordanHolderLattice.Iso.rel (fun p q ↦ factor p.1 p.2 = factor q.1 q.2) rfl Eq.symm Eq.trans
    (fun _ ↦ factor_sup_left _ _) h

end NormalSubgroup

/-- Every chief factor $`s (i + 1) / s i` of a finite group is isomorphic to a power
{forward_lean}`Fin k → S` of a simple group $`S`: it is a minimal normal subgroup of $`G / s i`. -/
theorem ChiefSeries.exists_mulEquiv_pi {G : Type u} [Group G] [Finite G] (s : ChiefSeries G)
    (i : Fin s.length) :
    ∃ (S : Type u) (_ : Group S), IsSimpleGroup S ∧ ∃ k : ℕ,
      Nonempty ((s i.succ : Subgroup G) ⧸ (s i.castSucc : Subgroup G).subgroupOf (s i.succ) ≃*
        (Fin k → S)) := by
  obtain ⟨S, -, hS, k, ⟨e⟩⟩ :=
    (NormalSubgroup.isMinimalNormal_map_mk'_of_covBy (s.step i)).exists_mulEquiv_pi
  exact ⟨S, inferInstance, hS, k,
    ⟨(quotientSubgroupOfMulEquivMap (s i.castSucc : Subgroup G) (s i.succ)).trans e⟩⟩

variable [Finite G]

/-- The *chief factors* of a chief series {lean}`s` of a finite group: the multiset of the
isomorphism classes of its successive quotients $`s (i + 1) / s i`. -/
noncomputable def chiefFactors (s : ChiefSeries G) : Multiset IsoClass :=
  Finset.univ.val.map fun i : Fin s.length ↦ (s i.castSucc).factor (s i.succ)

theorem chiefFactors_def (s : ChiefSeries G) :
    chiefFactors s = Finset.univ.val.map fun i : Fin s.length ↦ (s i.castSucc).factor (s i.succ) :=
  (rfl)

/-- A chief series has as many chief factors as its length. -/
@[simp]
theorem card_chiefFactors (s : ChiefSeries G) : Multiset.card (chiefFactors s) = s.length := by
  simp [chiefFactors_def]

/-- *Jordan–Hölder for chief series.* Two chief series of a finite group with the same first and
last terms, for instance two chief series from $`\bot` to $`\top`, have the same multiset of chief
factors. -/
theorem chiefFactors_eq (s t : ChiefSeries G) (h₁ : s.head = t.head) (h₂ : s.last = t.last) :
    chiefFactors s = chiefFactors t := by
  obtain ⟨e, he⟩ := CompositionSeries.jordan_holder s t h₁ h₂
  rw [chiefFactors_def, chiefFactors_def, ← Finset.univ_map_equiv_to_embedding e, Finset.map_val,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ NormalSubgroup.factor_eq_of_iso (he i)

end TauCeti
