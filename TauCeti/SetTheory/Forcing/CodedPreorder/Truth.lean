/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SetTheory.Forcing.CodedPreorder.Forces
public import TauCeti.SetTheory.Forcing.CodedPreorder.Generic
public import TauCeti.SetTheory.Forcing.PName.Extension
import scripts.DocRoles

set_option doc.verso true

/-!
# The truth lemma for filters generic over a ground

Let $`P` be a preorder of forcing conditions coded in a transitive model $`M` of ZF, and $`G` a
filter of conditions generic over $`M`, that is meeting every dense set of conditions coded in $`M`
({name}`TauCeti.Forcing.CodedPreorder.codedDenseSets`). This file proves the *truth lemma* for the
extension of $`M` by $`G`, whose sets are the valuations at $`G` of the ground names
{name}`TauCeti.Forcing.CodedPreorder.groundNames`: for a bounded formula $`\varphi` of set theory
with finitely many free variables, assigned ground names $`\tau`,

$`M[G] \models \varphi(\tau[G]) \leftrightarrow \exists p \in G,\ p \Vdash \varphi(\tau)`,

the quantifiers ranging over the extension on the left and over the ground names in the forcing
relation on the right
({forward}`TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`). Over a countable
ground, every condition lies in a filter generic over the ground, so a condition forces a formula
exactly when the formula holds in the extension by every filter generic over the ground containing
it ({forward}`TauCeti.Forcing.CodedPreorder.forces_iff_forall_realize_toExtension`).

The truth lemma {name}`TauCeti.Forcing.PName.realize_toExtension_iff_exists_forces` holds for every
subname-closed family of names and every filter meeting the _truth tests_ of the formula
({name}`TauCeti.Forcing.PName.truthTests`), which are dense. The ground names are subname-closed, so
it suffices that, over the ground names, the truth tests are coded in the ground
({forward}`TauCeti.Forcing.CodedPreorder.isCoded_of_mem_truthTests`): a filter generic over the
ground then meets them. They are

* the atomic tests, built from atomic forcing between ground names and between the children of
  ground names, which are coded in the ground by the definability of atomic forcing
  ({forward}`TauCeti.Forcing.CodedPreorder.isCoded_memTest`,
  {forward}`TauCeti.Forcing.CodedPreorder.isCoded_eqTest`);
* the sets of conditions deciding a formula, or forcing a universal formula or the negation of one
  of its instances, which are coded in the ground by the definability of forcing formula by
  formula ({name}`TauCeti.Forcing.CodedPreorder.isCoded_setOf_forces`,
  {name}`TauCeti.Forcing.CodedPreorder.isCoded_setOf_exists_forces`).

## Main declarations

* {forward}`TauCeti.Forcing.CodedPreorder.isCoded_memTest`,
  {forward}`TauCeti.Forcing.CodedPreorder.isCoded_eqTest`,
  {forward}`TauCeti.Forcing.CodedPreorder.isCoded_of_mem_atomicTests`: the atomic tests of the
  ground names are coded in the ground.
* {forward}`TauCeti.Forcing.CodedPreorder.isCoded_of_mem_truthTests`: so are the truth tests of a
  formula.
* {forward}`TauCeti.Forcing.CodedPreorder.isGeneric_truthTests`: a filter generic over the ground
  meets them.
* {forward}`TauCeti.Forcing.CodedPreorder.realize_toExtension_iff_exists_forces`: the truth lemma
  for filters generic over the ground.
* {forward}`TauCeti.Forcing.CodedPreorder.forces_iff_forall_realize_toExtension`: over a countable
  ground, forcing is truth in every extension by a filter generic over the ground.

## References

* Kenneth Kunen, _Set Theory: An Introduction to Independence Proofs_, North-Holland (1980),
  Chapter VII, §3 (the forcing theorem for a countable transitive model, derived from the
  definability of forcing in the ground model).
* Thomas Jech, _Set Theory_, third millennium edition, Springer (2003), Chapter 14, the forcing
  theorem (Theorem 14.7).
-/

public section

universe u

namespace TauCeti.Forcing.CodedPreorder

open FirstOrder Language ZFSet BoundedFormula Order

variable {M : ZFSet.{u}} {P : CodedPreorder M} {α : Type*} {n : ℕ}

section Ground

variable (hM : M.IsTransitive) [M ⊨ Theory.zf]
include hM

/-! ### The atomic tests are coded in the ground -/

/-- The conditions lying below the condition of a child of the name coded by an element {lean}`x` of
the ground, and related to that child by {lean}`S`, form a set coded in the ground, as soon as
{lean}`S`, between a condition and the name coded by an element of the ground, is definable over the
ground. -/
private theorem isCoded_setOf_exists_le_cond {x : ZFSet.{u}} (hx : x ∈ M)
    {S : P.Cond → PName.{u + 1, u} P.Cond → Prop}
    (hS : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName (v 1))}) :
    P.IsCoded {p | ∃ i, p ≤ (P.decodeName x).cond i ∧ S p ((P.decodeName x).child i)} := by
  -- The children of the name coded by `x` are given by the pairs `⟨σ, a⟩ ∈ x`.
  have hS' : (Set.univ : Set M).Definable Language.set {w : ((Fin 1 ⊕ Unit) ⊕ Unit) ⊕ Unit → M |
      ∃ hc : (w (Sum.inl (Sum.inl (Sum.inl 0))) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        S ⟨_, hc⟩ (P.decodeName (w (Sum.inl (Sum.inr ()))))} := by
    simpa using hS.preimage_comp ![Sum.inl (Sum.inl (Sum.inl 0)), Sum.inl (Sum.inr ())]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 1 → M | ∃ σ a : M,
      pair (σ : ZFSet.{u}) a ∈ x ∧ pair (v 0 : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName σ)} :=
    Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 1 → M) (X : M) ↦
      ∃ σ a : M, pair (σ : ZFSet.{u}) a ∈ (X : ZFSet.{u}) ∧
        pair (v 0 : ZFSet.{u}) a ∈ (P.rel : ZFSet.{u}) ∧
        ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}), S ⟨v 0, hc⟩ (P.decodeName σ))
      (Set.Definable.ofPred_exists (L := Language.set) <|
        Set.Definable.ofPred_exists (L := Language.set) <|
        (hM.definable_pair_mem _ _ _ _).inter <| (P.definable_pair_mem_rel hM _ _).inter hS')
      (Set.mem_univ ⟨x, hx⟩)
  refine isCoded_of_definable hM ?_
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hc, hi⟩
    obtain ⟨σ, a, hσ, hle, hS⟩ := (exists_index_decodeName_iff
      (φ := fun a τ' ↦ (⟨v 0, hc⟩ : P.Cond) ≤ a ∧ S ⟨v 0, hc⟩ τ')).1 hi
    exact ⟨⟨σ, hM.mem_of_pair_mem_left (hM.mem_trans hσ hx)⟩, ⟨a.val, a.val_mem hM⟩, hσ,
      Cond.le_def.1 hle, hc, hS⟩
  · rintro ⟨σ, a, hσ, hrel, hc, hS⟩
    exact ⟨hc, (exists_index_decodeName_iff
      (φ := fun a τ' ↦ (⟨v 0, hc⟩ : P.Cond) ≤ a ∧ S ⟨v 0, hc⟩ τ')).2
      ⟨σ, ⟨a, (P.mem_carrier_of_pair_mem_rel hrel).2⟩, hσ, Cond.le_def.2 hrel, hS⟩⟩

/-- Forced equality with the name coded by an element {lean}`x` of the ground, as a relation between
a condition and the name coded by an element of the ground, is definable over the ground. -/
private theorem definable_forcesEq_left {x : ZFSet.{u}} (hx : x ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName x).ForcesEq (P.decodeName (v 1)) ⟨v 0, hc⟩} := by
  have h : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inr ()))).ForcesEq (P.decodeName (w (Sum.inl 1))) ⟨_, hc⟩} := by
    simpa using (definable_forcesEq (P := P) hM).preimage_comp ![Sum.inl 0, Sum.inr (), Sum.inl 1]
  exact Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (X : M) ↦
    ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
      (P.decodeName X).ForcesEq (P.decodeName (v 1)) ⟨v 0, hc⟩) h (Set.mem_univ ⟨x, hx⟩)

/-- That no strengthening of a condition forces the name coded by an element of the ground to belong
to the name coded by an element {lean}`y` of the ground, as a relation between the condition and the
first element, is definable over the ground. -/
private theorem definable_forall_le_not_forcesMem {y : ZFSet.{u}} (hy : y ∈ M) :
    (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        ∀ q ≤ (⟨v 0, hc⟩ : P.Cond), ¬(P.decodeName (v 1)).ForcesMem (P.decodeName y) q} := by
  -- Forced membership in the name coded by `y` is definable, with `y` as a parameter.
  have hF : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
      ∃ hc : (w (Sum.inr ()) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (w (Sum.inl 1))).ForcesMem (P.decodeName y) ⟨_, hc⟩} := by
    have h₀ : (Set.univ : Set M).Definable Language.set {w : Fin 2 ⊕ Unit → M |
        ∃ hc : (w (Sum.inl 0) : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
          (P.decodeName (w (Sum.inl 1))).ForcesMem (P.decodeName (w (Sum.inr ()))) ⟨_, hc⟩} := by
      simpa using (definable_forcesMem (P := P) hM).preimage_comp
        ![Sum.inl 0, Sum.inl 1, Sum.inr ()]
    have h := Set.Definable.ofPred_const (L := Language.set) (p := fun (v : Fin 2 → M) (Y : M) ↦
      ∃ hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesMem (P.decodeName Y) ⟨v 0, hc⟩) h₀ (Set.mem_univ ⟨y, hy⟩)
    simpa using h.preimage_comp ![Sum.inr (), Sum.inl 1]
  have h : (Set.univ : Set M).Definable Language.set {v : Fin 2 → M |
      (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}) ∧ ∀ q : M,
        pair (q : ZFSet.{u}) (v 0) ∈ (P.rel : ZFSet.{u}) →
          ¬∃ hc : (q : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u}),
            (P.decodeName (v 1)).ForcesMem (P.decodeName y) ⟨q, hc⟩} :=
    (P.definable_mem_carrier 0).inter <| Set.Definable.ofPred_forall (L := Language.set) <|
      (P.definable_pair_mem_rel hM _ _).ofPred_imp hF.compl
  convert h using 1
  ext v
  simp only [Set.mem_ofPred_eq]
  -- Strengthenings of the condition are the elements `q` of `M` below it in the order.
  have key (hc : (v 0 : ZFSet.{u}) ∈ (P.carrier : ZFSet.{u})) :=
    forall_le_iff_forall_pair_mem_rel hM (p := ⟨v 0, hc⟩)
      (Φ := fun r ↦ ¬(P.decodeName (v 1)).ForcesMem (P.decodeName y) r)
      (Ψ := fun q ↦ ¬∃ hc : q ∈ (P.carrier : ZFSet.{u}),
        (P.decodeName (v 1)).ForcesMem (P.decodeName y) ⟨q, hc⟩)
      fun r ↦ ⟨fun h ⟨_, hr⟩ ↦ h hr, fun h hr ↦ h ⟨r.mem_carrier, hr⟩⟩
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).1 h⟩, fun ⟨hc, h⟩ ↦ ⟨hc, (key hc).2 h⟩⟩

/-- *The membership tests of the ground names are coded in the ground.* Over a transitive model of
ZF, for ground names {lean}`σ` and {lean}`τ`, the conditions deciding through a child of {lean}`τ`
whether {lean}`σ` belongs to {lean}`τ` form a set coded in the ground. -/
theorem isCoded_memTest {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded (PName.memTest σ τ) := by
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  -- The first alternative is forcing of the formula `¬(x₀ ∈ x₁)` at `σ` and `τ`.
  have h₁ : P.IsCoded {p | ∀ q ≤ p, ¬σ.ForcesMem (P.decodeName y) q} := by
    convert isCoded_setOf_forces hM
      (mem.boundedFormula₂ (var (Sum.inl 0)) (var (Sum.inl 1)) :
        Language.set.BoundedFormula (Fin 2) 0).not ![⟨σ, hσ⟩, ⟨_, hτ⟩] Fin.elim0 using 3
    simp
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  convert h₁.union hM (isCoded_setOf_exists_le_cond hM hy
    (S := fun p τ' ↦ (P.decodeName x).ForcesEq τ' p) (definable_forcesEq_left hM hx)) using 1
  ext p
  exact PName.mem_memTest

/-- *The equality tests of the ground names are coded in the ground.* Over a transitive model of ZF,
for ground names {lean}`σ` and {lean}`τ`, the conditions deciding through a child whether {lean}`σ`
equals {lean}`τ` form a set coded in the ground. -/
theorem isCoded_eqTest {σ τ : PName.{u + 1, u} P.Cond} (hσ : σ ∈ P.groundNames)
    (hτ : τ ∈ P.groundNames) : P.IsCoded (PName.eqTest σ τ) := by
  have h₁ := isCoded_setOf_forcesEq hM hσ hτ
  obtain ⟨x, hx, -, rfl⟩ := mem_groundNames_iff.1 hσ
  obtain ⟨y, hy, -, rfl⟩ := mem_groundNames_iff.1 hτ
  convert h₁.union hM <|
    (isCoded_setOf_exists_le_cond hM hx (S := fun p σ' ↦ ∀ q ≤ p, ¬σ'.ForcesMem (P.decodeName y) q)
      (definable_forall_le_not_forcesMem hM hy)).union hM
    (isCoded_setOf_exists_le_cond hM hy (S := fun p τ' ↦ ∀ q ≤ p, ¬τ'.ForcesMem (P.decodeName x) q)
      (definable_forall_le_not_forcesMem hM hx)) using 1
  ext p
  exact PName.mem_eqTest

/-- *The atomic tests of the ground names are coded in the ground.* -/
theorem isCoded_of_mem_atomicTests {D : Set P.Cond} (hD : D ∈ PName.atomicTests P.groundNames) :
    P.IsCoded D := by
  obtain ⟨σ, hσ, τ, hτ, rfl | rfl⟩ := PName.mem_atomicTests.1 hD
  exacts [isCoded_memTest hM hσ hτ, isCoded_eqTest hM hσ hτ]

/-! ### The truth tests are coded in the ground -/

/-- *The truth tests are coded in the ground.* Over a transitive model {lean}`M` of ZF, every truth
test of a bounded formula of set theory with finitely many free variables, assigned ground names,
over the ground names, is coded in {lean}`M`. -/
theorem isCoded_of_mem_truthTests [Finite α] {v : α → P.groundNames}
    {φ : Language.set.BoundedFormula α n} {D : Set P.Cond}
    (hD : D ∈ PName.truthTests P.groundNames v φ) : P.IsCoded D := by
  induction φ with
  | falsum => simp at hD
  | equal => exact isCoded_of_mem_atomicTests hM (by simpa using hD)
  | rel => exact isCoded_of_mem_atomicTests hM (by simpa using hD)
  | imp φ ψ ihφ ihψ =>
    rw [PName.truthTests_imp] at hD
    rcases hD with (hD | hD) | ⟨xs, rfl⟩
    exacts [ihφ hD, ihψ hD,
      (isCoded_setOf_forces hM φ v xs).union hM (isCoded_setOf_forces hM φ.not v xs)]
  | all φ ih =>
    rw [PName.truthTests_all] at hD
    rcases hD with hD | ⟨xs, rfl⟩
    exacts [ih hD,
      (isCoded_setOf_forces hM φ.all v xs).union hM (isCoded_setOf_exists_forces hM φ.not v xs)]

/-- A filter generic over a transitive model {lean}`M` of ZF meets the truth tests, over the ground
names, of every bounded formula of set theory with finitely many free variables, assigned ground
names. -/
theorem isGeneric_truthTests [Finite α] {G : PFilter P.Cond} (hG : G.IsGeneric P.codedDenseSets)
    (v : α → P.groundNames) (φ : Language.set.BoundedFormula α n) :
    G.IsGeneric (PName.truthTests P.groundNames v φ) :=
  hG.subset fun _ hD ↦
    mem_codedDenseSets.2 ⟨isCoded_of_mem_truthTests hM hD, PName.isCoinitial_of_mem_truthTests hD⟩

/-! ### The truth lemma -/

/-- *The truth lemma for filters generic over the ground.* Let {lean}`M` be a transitive model of
ZF, {lean}`P` a preorder coded in {lean}`M`, and {lean}`G` a filter generic over {lean}`M`. For a
bounded formula {lean}`φ` of set theory whose free variables, indexed by a finite type, are assigned
ground names {lean}`v`, and ground names {lean}`xs` assigned to its bound variables, {lean}`φ` holds
in the extension $`M[G]` of the valuations of the ground names at the valuations of {lean}`v` and
{lean}`xs` exactly when some condition of {lean}`G` forces {lean}`φ` at {lean}`v` and {lean}`xs`,
the quantifiers of the forcing relation ranging over the ground names. -/
theorem realize_toExtension_iff_exists_forces [Finite α] {G : PFilter P.Cond}
    (hG : G.IsGeneric P.codedDenseSets) (φ : Language.set.BoundedFormula α n)
    (v : α → P.groundNames) (xs : Fin n → P.groundNames) :
    φ.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
        (PName.toExtension (G : Set P.Cond) ∘ xs) ↔
      ∃ p ∈ G, PName.Forces P.groundNames φ v xs p :=
  PName.realize_toExtension_iff_exists_forces (subnameClosed_groundNames hM)
    (isGeneric_truthTests hM hG v φ) xs

/-- *Forcing is truth in the generic extensions of a countable ground.* Let {lean}`M` be a countable
transitive model of ZF and {lean}`P` a preorder coded in {lean}`M`. A condition {lean}`p` forces a
bounded formula {lean}`φ` of set theory, whose free variables, indexed by a finite type, are
assigned ground names {lean}`v`, at ground names {lean}`xs` assigned to its bound variables, exactly
when {lean}`φ` holds at the valuations of {lean}`v` and {lean}`xs` in the extension $`M[G]` by every
filter $`G` generic over {lean}`M` containing {lean}`p`. -/
theorem forces_iff_forall_realize_toExtension [Finite α] [Countable M]
    {φ : Language.set.BoundedFormula α n} {v : α → P.groundNames} {xs : Fin n → P.groundNames}
    {p : P.Cond} :
    PName.Forces P.groundNames φ v xs p ↔ ∀ G : PFilter P.Cond, p ∈ G →
      G.IsGeneric P.codedDenseSets → φ.Realize (PName.toExtension (G : Set P.Cond) ∘ v)
        (PName.toExtension (G : Set P.Cond) ∘ xs) := by
  refine ⟨fun h G hp hG ↦ (realize_toExtension_iff_exists_forces hM hG φ v xs).2 ⟨p, hp, h⟩,
    fun h ↦ ?_⟩
  by_contra hp
  -- A strengthening `r` of `p` forces the negation, and a filter generic over the ground through
  -- `r` contains a condition forcing the formula, which is compatible with `r`.
  obtain ⟨r, hrp, hr⟩ := PName.exists_le_forces_not_of_not_forces hp
  obtain ⟨G, hrG, hG⟩ := P.exists_mem_isGeneric_codedDenseSets r
  obtain ⟨q, hq, hqφ⟩ :=
    (realize_toExtension_iff_exists_forces hM hG φ v xs).1 (h G (G.mem_of_le hrp hrG) hG)
  obtain ⟨s, -, hsq, hsr⟩ := G.directed q hq r hrG
  exact (hqφ.mono hsq).not_forces_not (hr.mono hsr)

end Ground

end TauCeti.Forcing.CodedPreorder
