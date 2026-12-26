/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.BName.Truth
public import TauCeti.SetTheory.Forcing.PName.Forces
public import TauCeti.SetTheory.Forcing.RegularCompletion
import scripts.DocRoles

set_option doc.verso true

/-!
# Forcing and Boolean values of poset names in a completion

Let $`e : \operatorname{CompletionMap}(P, B)` be a completion map of a preorder $`P` of forcing
conditions into a complete Boolean algebra $`B`, and write
$`\hat{\sigma} = \operatorname{relabel}(\sigma, e)` for the Boolean-weighted name obtained from a
poset name $`\sigma` by replacing each condition by its image under $`e`. This file describes the
conditions $`p` whose image lies below the Boolean values $`[\![\hat{\sigma} \in \hat{\tau}]\!]` and
$`[\![\hat{\sigma} = \hat{\tau}]\!]` by the clauses with which atomic forcing is defined by
recursion on names (Kunen, Chapter VII, §3), dense below $`p` meaning that every strengthening of
$`p` has a strengthening in the set:

* $`e(p) \le [\![\hat{\sigma} \in \hat{\tau}]\!]` exactly when the conditions $`q` with
  $`q \le \operatorname{cond}(\tau, j)` and $`e(q) \le [\![\hat{\tau}_j = \hat{\sigma}]\!]` for some
  child $`\tau_j = \operatorname{child}(\tau, j)` of $`\tau` are dense below $`p`;
* $`e(p) \le [\![\hat{\sigma} = \hat{\tau}]\!]` exactly when, for each child $`\sigma_i` of
  $`\sigma`, the conditions $`q` such that $`q \le \operatorname{cond}(\sigma, i)` implies
  $`q \le \operatorname{cond}(\tau, j)` and $`e(q) \le [\![\hat{\sigma}_i = \hat{\tau}_j]\!]` for
  some child $`\tau_j` of $`\tau` are dense below $`p`, and symmetrically for each child of $`\tau`.

The second clause is a recursion on the first name, so at most one relation between conditions and
pairs of names satisfies it, and $`e(p) \le [\![\hat{\sigma} = \hat{\tau}]\!]` does. Hence a forcing
relation for equality defined by this recursion is the relation
$`e(p) \le [\![\hat{\sigma} = \hat{\tau}]\!]`, and by the first clause the forcing relation for
membership is $`e(p) \le [\![\hat{\sigma} \in \hat{\tau}]\!]`: this is the atomic case of the
comparison $`p \Vdash \varphi \iff e(p) \le [\![\varphi]\!]` between forcing over poset names and
Boolean values of the relabelled names.

By induction on formulas, the comparison extends to every formula of set theory. For a family $`N`
of poset names, let $`D` be the set of their relabellings. A condition $`p` forces $`\varphi` with
the quantifiers ranging over $`N` exactly when $`e(p)` lies below the Boolean value of $`\varphi`
with the quantifiers ranging over $`D`, the variables being assigned corresponding names. For
implication the inductive step is {name}`TauCeti.Forcing.CompletionMap.apply_le_himp_iff`; for
$`\forall`, every member of $`D` is the relabelling of a member of $`N`.

## Main declarations

* {forward}`TauCeti.Forcing.CompletionMap.le_memVal_relabel_iff`: the membership clause.
* {forward}`TauCeti.Forcing.CompletionMap.le_eqVal_relabel_iff`: the equality clause.
* {forward}`TauCeti.Forcing.CompletionMap.iff_le_eqVal_relabel_of_forall_iff`: a relation satisfying
  the equality clause is the relation $`e(p) \le [\![\hat{\sigma} = \hat{\tau}]\!]`.
* {forward}`TauCeti.Forcing.CompletionMap.forcesEq_iff_le_eqVal_relabel` and
  {forward}`TauCeti.Forcing.CompletionMap.forcesMem_iff_le_memVal_relabel`: the recursively defined
  atomic forcing relations agree with the Boolean values in the completion.
* {forward}`TauCeti.Forcing.CompletionMap.forces_iff_le_truth`: forcing a formula over a family of
  poset names is lying below its Boolean value over the relabelled family.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980),
  Chapter VII, §3 (the definition of the forcing relation by recursion on names and on
  formulas).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14 (forcing and
  Boolean values in the completion).
-/

public section

universe u v w

namespace TauCeti.Forcing.CompletionMap

open PName

variable {P : Type u} {B : Type v} [Preorder P] [CompleteBooleanAlgebra B] (e : CompletionMap P B)
  {p : P} {σ τ : PName.{u, w} P}

/-- *The membership clause.* The image of {lean}`p` lies below
$`[\![\hat{\sigma} \in \hat{\tau}]\!]` if and only if densely many strengthenings $`q` of {lean}`p`
lie below the condition of a child $`\tau_j` of {lean}`τ` with
$`e(q) \le [\![\hat{\tau}_j = \hat{\sigma}]\!]`. -/
theorem le_memVal_relabel_iff :
    e p ≤ BName.memVal (σ.relabel e) (τ.relabel e) ↔ ∀ r ≤ p, ∃ q ≤ r, ∃ j,
      q ≤ τ.cond j ∧ e q ≤ BName.eqVal ((τ.child j).relabel e) (σ.relabel e) := by
  rw [relabel_def e τ, BName.memVal_mk]
  simp only [BName.eqVal_comm (σ.relabel e), e.apply_le_iSup_apply_inf_iff]

/-- *The equality clause.* The image of {lean}`p` lies below $`[\![\hat{\sigma} = \hat{\tau}]\!]` if
and only if, for each child $`\sigma_i` of {lean}`σ`, densely many strengthenings $`q` of {lean}`p`
satisfy: if $`q` lies below the condition of $`\sigma_i`, then it lies below the condition of a
child $`\tau_j` of {lean}`τ` with $`e(q) \le [\![\hat{\sigma}_i = \hat{\tau}_j]\!]`; and
symmetrically for each child of {lean}`τ`. -/
theorem le_eqVal_relabel_iff :
    e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) ↔
      (∀ i, ∀ r ≤ p, ∃ q ≤ r, q ≤ σ.cond i →
        ∃ j, q ≤ τ.cond j ∧ e q ≤ BName.eqVal ((σ.child i).relabel e) ((τ.child j).relabel e)) ∧
      ∀ j, ∀ r ≤ p, ∃ q ≤ r, q ≤ τ.cond j →
        ∃ i, q ≤ σ.cond i ∧ e q ≤ BName.eqVal ((σ.child i).relabel e) ((τ.child j).relabel e) := by
  rw [relabel_def e σ, relabel_def e τ, BName.eqVal_mk_mk]
  simp only [le_inf_iff, le_iInf_iff, e.apply_le_apply_himp_iSup_apply_inf_iff]

/-- *Uniqueness of atomic forcing for equality.* A relation {lean}`R p σ τ` between conditions and
pairs of poset names that satisfies the equality clause of
{name}`TauCeti.Forcing.CompletionMap.le_eqVal_relabel_iff`, with {lean}`R` in place of
$`e(q) \le [\![\cdot = \cdot]\!]`, is the relation $`e(p) \le [\![\hat{\sigma} = \hat{\tau}]\!]`.
That relation satisfies the clause, so the recursion has exactly one solution. -/
theorem iff_le_eqVal_relabel_of_forall_iff {R : P → PName.{u, w} P → PName.{u, w} P → Prop}
    (hR : ∀ p σ τ, R p σ τ ↔
      (∀ i, ∀ r ≤ p, ∃ q ≤ r, q ≤ σ.cond i → ∃ j, q ≤ τ.cond j ∧ R q (σ.child i) (τ.child j)) ∧
        ∀ j, ∀ r ≤ p, ∃ q ≤ r, q ≤ τ.cond j → ∃ i, q ≤ σ.cond i ∧ R q (σ.child i) (τ.child j))
    (p : P) (σ τ : PName.{u, w} P) :
    R p σ τ ↔ e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) := by
  induction σ using wellFounded_isChild.induction generalizing p τ with
  | h σ ih =>
    have ih' (i : σ.Index) (q : P) (τ' : PName.{u, w} P) :=
      ih (σ.child i) (isChild_child σ i) q τ'
    rw [hR, le_eqVal_relabel_iff]
    simp only [ih']

/-- A condition forces equality exactly when its image lies below Boolean equality of the
relabelled names. -/
theorem forcesEq_iff_le_eqVal_relabel :
    σ.ForcesEq τ p ↔ e p ≤ BName.eqVal (σ.relabel e) (τ.relabel e) := by
  refine e.iff_le_eqVal_relabel_of_forall_iff (R := fun p σ τ ↦ σ.ForcesEq τ p) ?_ p σ τ
  intro p σ τ
  have clause (a : P) (A : P → Prop) : (∀ r ≤ p, r ≤ a → ∃ q ≤ r, A q) ↔
      ∀ r ≤ p, ∃ q ≤ r, q ≤ a → A q := by
    constructor
    · intro h r hr
      by_cases ha : r ≤ a
      · obtain ⟨q, hqr, hq⟩ := h r hr ha
        exact ⟨q, hqr, fun _ ↦ hq⟩
      · exact ⟨r, le_rfl, fun h ↦ (ha h).elim⟩
    · intro h r hr ha
      obtain ⟨q, hqr, hq⟩ := h r hr
      exact ⟨q, hqr, hq (hqr.trans ha)⟩
  simp only [← clause, forcesEq_iff (σ := σ) (τ := τ) (p := p)]

/-- A condition forces membership exactly when its image lies below Boolean membership of the
relabelled names. -/
theorem forcesMem_iff_le_memVal_relabel :
    σ.ForcesMem τ p ↔ e p ≤ BName.memVal (σ.relabel e) (τ.relabel e) := by
  rw [forcesMem_iff, e.le_memVal_relabel_iff]
  simp only [e.forcesEq_iff_le_eqVal_relabel, BName.eqVal_comm (σ.relabel e)]

open FirstOrder Language BoundedFormula Set in
/-- *Forcing and Boolean values.* Let {lean}`N` be a family of poset names and $`D` the family of
their relabellings along {lean}`e`, each name $`\tau` of {lean}`N` corresponding to its relabelling
$`r \tau` in $`D`. A condition {lean}`p` forces the formula {lean}`φ`, with its quantifiers ranging
over {lean}`N` and its variables assigned names by {lean}`v` and {lean}`xs`, exactly when
{lean}`e p` lies below the Boolean value of {lean}`φ` with its quantifiers ranging over $`D` and its
variables assigned the corresponding names $`r \circ v` and $`r \circ xs`. -/
theorem forces_iff_le_truth {N : Set (PName.{u, w} P)} {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) (v : α → N) (xs : Fin n → N) :
    Forces N φ v xs p ↔ e p ≤ BName.truth (PName.relabel e '' N) φ
      (imageFactorization (PName.relabel e) N ∘ v)
      (imageFactorization (PName.relabel e) N ∘ xs) := by
  -- The name assigned to a variable by the relabelled assignment is the relabelled name.
  have hsum {m : ℕ} (ys : Fin m → N) (x : α ⊕ Fin m) :
      (Sum.elim (imageFactorization (PName.relabel e) N ∘ v)
        (imageFactorization (PName.relabel e) N ∘ ys) x).val =
        (Sum.elim v ys x).val.relabel e := by
    cases x <;> exact congrFun imageFactorization_eq _
  induction φ generalizing p with
  | falsum =>
    simpa only [not_forces_falsum, false_iff, BName.truth_falsum, le_bot_iff] using e.ne_bot p
  | equal => rw [forces_equal, BName.truth_equal, hsum, hsum, e.forcesEq_iff_le_eqVal_relabel]
  | @rel _ l R _ =>
    obtain rfl : l = 2 := by cases R; rfl
    rw [forces_rel, BName.truth_rel, hsum, hsum, e.forcesMem_iff_le_memVal_relabel]
  | imp _ _ ihφ ihψ => simp only [forces_imp, BName.truth_imp, e.apply_le_himp_iff, ihφ, ihψ]
  | all _ ih =>
    rw [forces_all, BName.truth_all, le_iInf_iff, imageFactorization_surjective.forall]
    simp only [ih, Fin.comp_snoc]

end TauCeti.Forcing.CompletionMap
