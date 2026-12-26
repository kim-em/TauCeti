/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph
public import TauCeti.ModelTheory.SetTheory.Function
public import TauCeti.SetTheory.Forcing.ChainCondition
public import TauCeti.SetTheory.Forcing.CodedPreorder
import scripts.DocRoles

set_option doc.verso true

/-!
# Chain conditions of a coded preorder, computed in the ground

For a preorder $`P` coded in a transitive set $`M` and a set $`\kappa`, typically a cardinal of
$`M`, the preorder has the _$`\kappa`-chain condition in $`M`_ when $`M` sees no antichain of size
$`\kappa`: no antichain of pairwise incompatible conditions coded by an element $`A \in M` admits an
injection of $`\kappa` into $`A` whose graph belongs to $`M`. When $`M` satisfies ZFC and $`\kappa`
is one of its cardinals, comparability of cardinalities in $`M` makes this the usual statement,
interpreted in $`M`, that every antichain of $`P` has cardinality less than $`\kappa`; the countable
chain condition of $`P` in $`M` is the case of $`M`'s {forward_lean}`ℵ₁`. This file defines the
property ({forward}`TauCeti.Forcing.CodedPreorder.IsChainCondition`), writes it as a formula of set
theory in the codes of $`P` and $`\kappa`, and proves that the formula holds in $`M` exactly when
the property does ({forward}`TauCeti.Forcing.CodedPreorder.realize_chainConditionFormula`).

The chain condition in $`M` quantifies over the antichains and the injections that belong to $`M`,
so it is not the external chain condition of the decoded preorder
{name}`TauCeti.Forcing.CodedPreorder.Cond` of $`P`. One direction survives: if every antichain coded
in $`M` is externally smaller than $`\kappa`, then $`M` contains no injection of $`\kappa` into it,
since such an injection would be an injection
({forward}`TauCeti.Forcing.CodedPreorder.isChainCondition_of_card_lt`). In particular an externally
ccc coded preorder has the $`\kappa`-chain condition in $`M` for every $`\kappa` of external
cardinality at least {forward_lean}`ℵ₁` ({forward}`TauCeti.Forcing.IsCCC.isChainCondition`). This
does not give the countable chain condition in $`M` when $`M` is externally countable, because
$`M`'s {forward_lean}`ℵ₁` is then externally countable: the preservation of cardinals by a ccc
forcing over such a ground uses the chain condition in $`M`.

## Main declarations

* {forward}`TauCeti.Forcing.CodedPreorder.IsChainCondition`: the $`\kappa`-chain condition in the
  ground.
* {forward}`TauCeti.Forcing.CodedPreorder.chainConditionFormula`,
  {forward}`TauCeti.Forcing.CodedPreorder.realize_chainConditionFormula`: the formula expressing it,
  and its correctness in a transitive set.
* {forward}`TauCeti.Forcing.CodedPreorder.mk_decode`: the external cardinality of a coded set of
  conditions.
* {forward}`TauCeti.Forcing.CodedPreorder.isChainCondition_of_card_lt`,
  {forward}`TauCeti.Forcing.CodedPreorder.isChainCondition_of_forall_isAntichain_mk_lt`,
  {forward}`TauCeti.Forcing.IsCCC.isChainCondition`: external smallness of antichains gives the
  chain condition in the ground.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980), Chapter
  VII, §5 (the $`\kappa`-chain condition of a forcing notion in a countable transitive model, and
  the preservation of cardinals).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14.
-/

public section

universe u

namespace TauCeti.Forcing

open Cardinal FirstOrder Language Structure BoundedFormula ZFSet

namespace CodedPreorder

variable {M : ZFSet.{u}} {P : CodedPreorder M}

/-- A set of conditions coded by a subset {lean}`A` of the set of conditions has the external
cardinality of {lean}`A`. -/
theorem mk_decode {A : ZFSet.{u}} (hA : A ⊆ (P.carrier : ZFSet.{u})) :
    #(P.decode A) = lift.{u + 1} (card A) := by
  rw [← cardinalMk_coe_sort]
  exact mk_congr
    { toFun p := ⟨p.val.val, mem_decode.1 p.property⟩
      invFun a := ⟨⟨a.val, hA a.property⟩, mem_decode.2 a.property⟩ }

variable (P) in
/-- A preorder {lean}`P` coded in {lean}`M` has the _{lean}`κ`-chain condition in {lean}`M`_ when
{lean}`M` sees no antichain of {lean}`P` of size {lean}`κ`: for every antichain of pairwise
incompatible conditions coded by a subset $`A \in M` of the conditions, no injection of {lean}`κ`
into $`A` has its graph in {lean}`M`. -/
def IsChainCondition (κ : ZFSet.{u}) : Prop :=
  ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
    IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → ∀ f ∈ M, ¬IsInjFunc κ A f

/-- The {lean}`κ`-chain condition in the ground, restated. The body of
{name}`TauCeti.Forcing.CodedPreorder.IsChainCondition` is not exposed outside this module. -/
theorem isChainCondition_iff {κ : ZFSet.{u}} : P.IsChainCondition κ ↔
    ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → ∀ f ∈ M, ¬IsInjFunc κ A f :=
  Iff.rfl

/-- The {lean}`κ`-chain condition fails in the ground exactly when the ground contains an antichain
together with an injection of {lean}`κ` into it. -/
theorem not_isChainCondition_iff {κ : ZFSet.{u}} : ¬P.IsChainCondition κ ↔
    ∃ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) ∧
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) ∧ ∃ f ∈ M, IsInjFunc κ A f := by
  simp only [isChainCondition_iff, not_forall, not_not, exists_prop]

/-- If every antichain coded in the ground is externally smaller than {lean}`κ`, then the preorder
has the {lean}`κ`-chain condition in the ground: an injection of {lean}`κ` into an antichain,
belonging to the ground or not, is an injection. -/
theorem isChainCondition_of_card_lt {κ : ZFSet.{u}}
    (h : ∀ A ∈ M, A ⊆ (P.carrier : ZFSet.{u}) →
      IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) (P.decode A) → card A < card κ) :
    P.IsChainCondition κ := fun A hAM hA hanti _ _ hf ↦
  (hf.card_le.trans_lt (h A hAM hA hanti)).false

/-- If every antichain of the decoded preorder has external cardinality less than that of {lean}`κ`,
then the preorder has the {lean}`κ`-chain condition in the ground. -/
theorem isChainCondition_of_forall_isAntichain_mk_lt {κ : ZFSet.{u}}
    (h : ∀ S : Set P.Cond, IsAntichain (fun p q ↦ ∃ r, r ≤ p ∧ r ≤ q) S →
      #S < lift.{u + 1} (card κ)) :
    P.IsChainCondition κ :=
  isChainCondition_of_card_lt fun A _ hA hanti ↦ by
    simpa only [mk_decode hA, lift_lt] using h _ hanti

/-! ### The chain condition as a formula -/

/-- The formula saying that the preorder with set of conditions $`C` (variable $`0`) and order $`R`
(variable $`1`) has the $`\kappa`-chain condition, for $`\kappa` the variable $`2`: for every subset
$`A` of $`C` whose conditions form an antichain, no $`f` is the graph of an injection of $`\kappa`
into $`A`. -/
def chainConditionFormula : Language.set.Formula (Fin 3) :=
  ∀' (∀' (mem.boundedFormula₂ &1 &0 ⟹ mem.boundedFormula₂ &1 (var (Sum.inl 0))) ⟹
    BoundedFormula.relabel (k := 0) ![Sum.inl 0, Sum.inl 1, Sum.inr 0] antichainFormula ⟹
    ∀' ∼(BoundedFormula.relabel (k := 0) ![Sum.inl 2, Sum.inr 0, Sum.inr 1]
      set.isInjFuncFormula))

/-- *Realization of the chain condition*: in a transitive set {lean}`M`, the formula saying that
{lean}`P` has the {lean}`κ`-chain condition holds of the codes of {lean}`P` and of {lean}`κ` exactly
when {lean}`P` has the {lean}`κ`-chain condition in {lean}`M`. This interprets the formula in the
fixed ground {lean}`M`; it is not an absoluteness statement between transitive sets, since a larger
ground may contain a new antichain or a new injection of {lean}`κ` into one. -/
theorem realize_chainConditionFormula (hM : M.IsTransitive) (κ : M) :
    chainConditionFormula.Realize ![P.carrier, P.rel, κ] ↔ P.IsChainCondition κ := by
  rw [isChainCondition_iff, chainConditionFormula, Formula.Realize, BoundedFormula.realize_all,
    Matrix.empty_eq (default : Fin 0 → M)]
  simp only [Matrix.Fin.snoc_vecEmpty, Subtype.forall]
  refine forall₂_congr fun A hA ↦ ?_
  -- The relabelled antichain formula is evaluated at the codes of `P` and at `A`.
  have hv : (Sum.elim ![P.carrier, P.rel, κ] ![⟨A, hA⟩] ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0]) =
      ![P.carrier, P.rel, ⟨A, hA⟩] :=
    (FinVec.map_eq _ _).symm
  simp [Formula.boundedFormula_realize_relabel, hv, P.realize_antichainFormula hM,
    hM.realize_isInjFuncFormula, hM.forall_mem_imp_iff_forall_mem hA, ← subset_def]

end CodedPreorder

/-- An externally ccc coded preorder has the {lean}`κ`-chain condition in the ground for every
{lean}`κ` of external cardinality at least {lean}`ℵ₁`. For an externally countable ground this does
not give the countable chain condition in the ground, whose {lean}`ℵ₁` is externally countable. -/
theorem IsCCC.isChainCondition {M : ZFSet.{u}} {P : CodedPreorder M} (h : IsCCC P.Cond)
    {κ : ZFSet.{u}} (hκ : ℵ₁ ≤ card κ) : P.IsChainCondition κ :=
  CodedPreorder.isChainCondition_of_forall_isAntichain_mk_lt fun S hS ↦
    (isCCC_iff.1 h S hS).le_aleph0.trans_lt <| by
      rw [← lift_aleph0.{u + 1, u}, lift_lt]
      exact aleph0_lt_aleph_one.trans_le hκ

end TauCeti.Forcing
