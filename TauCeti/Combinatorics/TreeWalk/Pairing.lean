/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.DyckWord
public import TauCeti.Combinatorics.TreeWalk.Basic
public import TauCeti.Combinatorics.TreeWalk.Leading
import Mathlib.Data.Fintype.Fin
import scripts.DocRoles

set_option doc.verso true

/-!
# Step pairings of closed tree walks

In a closed tree walk $`w` of length $`2 \cdot k`, every unordered edge is traversed by exactly two
steps, once as an up step and once in the opposite direction as a down step, and no two equal-edge
step pairs interleave. Grouping the $`2 \cdot k` steps {forward_lean}`Fin (2 * k)` by their
unordered edge $`s(w(a), w(a + 1))` therefore defines a noncrossing pair partition of
{forward_lean}`Fin (2 * k)` and, equivalently, a planar matching of $`2 \cdot k` boundary points.

An arc of this planar matching opens at step $`a` ($`a < \sigma a`) precisely when step $`a` is an
up step of $`w`, so the Dyck word of the planar matching coincides with the Dyck word of $`w` under
{forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`closedTreeWalkEquiv`. Composing with the
Dyck-word characterization of planar matchings yields explicit equivalences between
{forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`ClosedTreeWalk k`,
{forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`PlanarMatching (2 * k)`, and noncrossing
pairings of {forward_lean}`Fin (2 * k)`.

## Main definitions

* {forward}`TauCeti.TreeWalk.ClosedTreeWalk.toNoncrossingPairing`: the noncrossing pair partition of
  {forward_lean}`Fin (2 * k)` into the two-element unordered-edge fibers of a closed tree walk.
* {forward}`TauCeti.TreeWalk.ClosedTreeWalk.toPlanarMatching`: the planar matching sending each step
  of a closed tree walk to the unique other step traversing the same unordered edge.
* {forward}`TauCeti.TreeWalk.ClosedTreeWalk.planarMatchingEquiv`: equivalence between
  {forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`ClosedTreeWalk k` and
  {forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`PlanarMatching (2 * k)`.
* {forward}`TauCeti.TreeWalk.ClosedTreeWalk.noncrossingPairingEquiv`: equivalence between
  {forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`ClosedTreeWalk k` and
  {forward_lean (ns := TauCeti.TreeWalk.ClosedTreeWalk)}`{P : NoncrossingPartition (Finset.univ : Finset (Fin (2 * k))) // P.val.IsPairing}`.

## Main results

* {forward}`TauCeti.TreeWalk.sum_leading_cyclic_word_eq_descFactorial_smul_sum`: each noncrossing
  pairing is the step pairing of $`\operatorname{descFactorial}(\operatorname{card}(\alpha), m + 1)`
  leading cyclic words, so sums over leading words reduce to sums over noncrossing pairings.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, _An Introduction to Random Matrices_, Cambridge
  University Press (2010), §2.1.3, Lemma 2.1.6.
-/

public section

open Finset

namespace TauCeti.TreeWalk.ClosedTreeWalk

variable {k : ℕ}

/-- Partition the $`2 \cdot k` steps of a closed tree walk into the two-element fibers of the
unordered edge map $`a \mapsto s(w a, w (a + 1))`. -/
def toNoncrossingPairing (w : ClosedTreeWalk k) :
    {P : NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.val.IsPairing} :=
  let r : Setoid (Fin (2 * k)) := Setoid.ker fun a : Fin (2 * k) ↦ s(w.val a, w.val ((a : ℕ) + 1))
  letI : DecidableRel r := fun a b ↦ decEq (s(w.val a, w.val ((a : ℕ) + 1)))
    (s(w.val b, w.val ((b : ℕ) + 1)))
  let P : Finpartition (univ : Finset (Fin (2 * k))) := Finpartition.ofSetoid r
  have hnc : P.IsNoncrossing := by
    rw [Finpartition.isNoncrossing_iff_part]
    intro a _ b _ c hc d hd hab hbc hcd
    rw [Finpartition.mem_part_ofSetoid_iff_rel] at hc hd
    exact (w.property.1.sym2_ne_of_lt_of_lt_of_lt_of_sym2_eq (Fin.lt_def.mp hab) (Fin.lt_def.mp hbc)
      (Fin.lt_def.mp hcd) d.isLt hc hd).elim
  have hpair : P.IsPairing := by
    rw [Finpartition.isPairing_iff_part]
    intro a _
    refine Eq.trans ?_ (w.property.1.card_edge a a.isLt)
    rw [← Finset.image_fin_univ, filter_image, card_image_of_injective _ Fin.val_injective]
    refine congrArg card (ext fun b ↦ ?_)
    simp [P, r, Finpartition.mem_part_ofSetoid_iff_rel, eq_comm]
  ⟨⟨P, hnc⟩, hpair⟩

/-- Two steps belong to the same block of {lean}`w.toNoncrossingPairing` precisely when they
traverse the same unordered edge. -/
@[simp]
theorem mem_part_toNoncrossingPairing (w : ClosedTreeWalk k) (a b : Fin (2 * k)) :
    b ∈ w.toNoncrossingPairing.val.val.part a ↔
      s(w.val b, w.val ((b : ℕ) + 1)) = s(w.val a, w.val ((a : ℕ) + 1)) := by
  simp only [toNoncrossingPairing, Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

/-- Each block of {lean}`w.toNoncrossingPairing` is the unordered-edge fiber of its representative.
-/
theorem part_toNoncrossingPairing (w : ClosedTreeWalk k) (a : Fin (2 * k)) :
    w.toNoncrossingPairing.val.val.part a =
      {b : Fin (2 * k) | s(w.val b, w.val ((b : ℕ) + 1)) = s(w.val a, w.val ((a : ℕ) + 1))} := by
  ext b
  simp

/-- The planar matching of {lean}`Fin (2 * k)` sending each step of a closed tree walk to the unique
other step traversing the same unordered edge. -/
def toPlanarMatching (w : ClosedTreeWalk k) : PlanarMatching (2 * k) :=
  PerfectMatching.noncrossingPairingEquiv.symm w.toNoncrossingPairing

/-- {lean}`w.toPlanarMatching` is the planar matching corresponding to
{lean}`w.toNoncrossingPairing` under {name}`PerfectMatching.noncrossingPairingEquiv`. -/
theorem toPlanarMatching_def (w : ClosedTreeWalk k) :
    w.toPlanarMatching = PerfectMatching.noncrossingPairingEquiv.symm w.toNoncrossingPairing :=
  (rfl)

/-- Applying {name}`PerfectMatching.noncrossingPairingEquiv` to {lean}`w.toPlanarMatching` recovers
{lean}`w.toNoncrossingPairing`. -/
@[simp]
theorem perfectMatching_noncrossingPairingEquiv_toPlanarMatching (w : ClosedTreeWalk k) :
    PerfectMatching.noncrossingPairingEquiv w.toPlanarMatching = w.toNoncrossingPairing :=
  PerfectMatching.noncrossingPairingEquiv.apply_symm_apply w.toNoncrossingPairing

/-- The partner of step {lean}`a` in {lean}`w.toPlanarMatching` is characterized as the unique step
$`b \ne a` traversing the same unordered edge. -/
theorem toPlanarMatching_apply_eq_iff (w : ClosedTreeWalk k) (a b : Fin (2 * k)) :
    w.toPlanarMatching.val.val a = b ↔
      b ≠ a ∧ s(w.val b, w.val ((b : ℕ) + 1)) = s(w.val a, w.val ((a : ℕ) + 1)) := by
  rw [toPlanarMatching_def, PerfectMatching.noncrossingPairingEquiv_symm_apply_val,
    Finpartition.IsPairing.toPerfectMatching_apply_eq_iff, mem_part_toNoncrossingPairing, and_comm]

/-- Every step and its partner in {lean}`w.toPlanarMatching` traverse the same unordered edge. -/
theorem sym2_toPlanarMatching_apply (w : ClosedTreeWalk k) (a : Fin (2 * k)) :
    s(w.val (w.toPlanarMatching.val.val a), w.val ((w.toPlanarMatching.val.val a : ℕ) + 1)) =
      s(w.val a, w.val ((a : ℕ) + 1)) :=
  ((w.toPlanarMatching_apply_eq_iff a _).mp rfl).2

/-- The partner step in {lean}`w.toPlanarMatching` starts at the endpoint of step {lean}`a`. -/
@[simp]
theorem val_toPlanarMatching_apply (w : ClosedTreeWalk k) (a : Fin (2 * k)) :
    w.val (w.toPlanarMatching.val.val a) = w.val ((a : ℕ) + 1) := by
  obtain ⟨hne, heq⟩ := (w.toPlanarMatching_apply_eq_iff a _).mp rfl
  exact (w.property.1.eq_and_eq_of_ne_of_sym2_eq (w.toPlanarMatching.val.val a).isLt a.isLt
    (Fin.val_ne_of_ne hne) heq).1

/-- The partner step in {lean}`w.toPlanarMatching` ends at the starting vertex of step {lean}`a`. -/
@[simp]
theorem val_toPlanarMatching_apply_add_one (w : ClosedTreeWalk k) (a : Fin (2 * k)) :
    w.val ((w.toPlanarMatching.val.val a : ℕ) + 1) = w.val a := by
  obtain ⟨hne, heq⟩ := (w.toPlanarMatching_apply_eq_iff a _).mp rfl
  exact (w.property.1.eq_and_eq_of_ne_of_sym2_eq (w.toPlanarMatching.val.val a).isLt a.isLt
    (Fin.val_ne_of_ne hne) heq).2

/-- An arc of {lean}`w.toPlanarMatching` opens at step {lean}`a` precisely when step {lean}`a` is an
up step of {lean}`w`.
-/
theorem lt_toPlanarMatching_apply_iff (w : ClosedTreeWalk k) (a : Fin (2 * k)) :
    a < w.toPlanarMatching.val.val a ↔ w.val ((a : ℕ) + 1) = (a : ℕ) + 1 := by
  set b := w.toPlanarMatching.val.val a
  obtain ⟨hne, heq⟩ := (w.toPlanarMatching_apply_eq_iff a b).mp rfl
  constructor
  · intro hab
    exact (w.property.1.up_and_down_of_lt_of_sym2_eq (Fin.lt_def.mp hab) b.isLt heq.symm).1
  · intro hup
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨_, _, ha1⟩ :=
        w.property.1.up_and_down_of_lt_of_sym2_eq (Fin.lt_def.mp hlt) a.isLt heq
      have hle := w.property.1.le_self b b.isLt.le
      have := Fin.lt_def.mp hlt
      omega
    · exact hgt

/-- The Dyck word of {lean}`w.toPlanarMatching` agrees with the Dyck word of {lean}`w` under
{name}`closedTreeWalkEquiv`. -/
@[simp]
theorem toDyckWord_toPlanarMatching (w : ClosedTreeWalk k) :
    w.toPlanarMatching.toDyckWord = (closedTreeWalkEquiv k w).val := by
  ext1
  rw [PlanarMatching.toList_toDyckWord, closedTreeWalkEquiv_apply_coe]
  refine congrArg List.ofFn (funext fun a ↦ ?_)
  by_cases h : a < w.toPlanarMatching.val.val a
  · have hup : upSteps k w.val a = true :=
      upSteps_eq_true_iff.mpr ⟨a.isLt, (w.lt_toPlanarMatching_apply_iff a).mp h⟩
    simpa [hup] using h
  · have hup : upSteps k w.val a = false :=
      Bool.eq_false_iff.mpr fun ht ↦
        h ((w.lt_toPlanarMatching_apply_iff a).mpr (upSteps_eq_true_iff.mp ht).2)
    simpa [hup] using (not_lt.mp h).lt_of_ne (w.toPlanarMatching.val.apply_ne a)

/-- Under {name}`PlanarMatching.dyckWordEquiv`, {lean}`w.toPlanarMatching` maps to
{lean}`closedTreeWalkEquiv k w`.
-/
@[simp]
theorem dyckWordEquiv_toPlanarMatching (w : ClosedTreeWalk k) :
    PlanarMatching.dyckWordEquiv k w.toPlanarMatching = closedTreeWalkEquiv k w := by
  ext1
  simp

/-- Closed tree walks of length $`2 \cdot k` are in bijection with planar matchings of $`2 \cdot k`
points: forward by matching equal-edge steps, backward by taking the tree walk of the matching's
Dyck word.
-/
def planarMatchingEquiv (k : ℕ) : ClosedTreeWalk k ≃ PlanarMatching (2 * k) where
  toFun := toPlanarMatching
  invFun x := (closedTreeWalkEquiv k).symm ⟨x.toDyckWord, x.semilength_toDyckWord⟩
  left_inv w := by
    dsimp only
    have h : (⟨w.toPlanarMatching.toDyckWord, w.toPlanarMatching.semilength_toDyckWord⟩ :
        {p : DyckWord // p.semilength = k}) = closedTreeWalkEquiv k w :=
      Subtype.ext w.toDyckWord_toPlanarMatching
    rw [h, Equiv.symm_apply_apply]
  right_inv x := PlanarMatching.toDyckWord_injective <| by
    rw [toDyckWord_toPlanarMatching, Equiv.apply_symm_apply]

/-- The forward map of {name}`planarMatchingEquiv` is {name}`toPlanarMatching`. -/
@[simp]
theorem planarMatchingEquiv_apply (k : ℕ) (w : ClosedTreeWalk k) :
    planarMatchingEquiv k w = w.toPlanarMatching :=
  (rfl)

/-- The inverse of {name}`planarMatchingEquiv` reconstructs the closed tree walk from the Dyck word
of the planar matching. -/
theorem planarMatchingEquiv_symm_apply (k : ℕ) (x : PlanarMatching (2 * k)) :
    (planarMatchingEquiv k).symm x =
      (closedTreeWalkEquiv k).symm ⟨x.toDyckWord, x.semilength_toDyckWord⟩ :=
  (rfl)

/-- The planar matching of the closed tree walk reconstructed from {lean}`x` is {lean}`x`. -/
@[simp]
theorem toPlanarMatching_planarMatchingEquiv_symm_apply (k : ℕ) (x : PlanarMatching (2 * k)) :
    ((planarMatchingEquiv k).symm x).toPlanarMatching = x :=
  (planarMatchingEquiv k).apply_symm_apply x

/-- Reconstructing a closed tree walk from {lean}`w.toPlanarMatching` recovers {lean}`w`. -/
@[simp]
theorem planarMatchingEquiv_symm_toPlanarMatching (w : ClosedTreeWalk k) :
    (planarMatchingEquiv k).symm w.toPlanarMatching = w :=
  (planarMatchingEquiv k).symm_apply_apply w

/-- A closed tree walk is determined by its planar step matching. -/
theorem toPlanarMatching_injective : Function.Injective (toPlanarMatching (k := k)) :=
  (planarMatchingEquiv k).injective

/-- Two closed tree walks are equal precisely when their planar step matchings are equal. -/
@[simp]
theorem toPlanarMatching_inj {w₁ w₂ : ClosedTreeWalk k} :
    w₁.toPlanarMatching = w₂.toPlanarMatching ↔ w₁ = w₂ :=
  toPlanarMatching_injective.eq_iff

/-- {lean}`planarMatchingEquiv k` factors through Dyck words as the composition of
{lean}`closedTreeWalkEquiv k` with {lean}`(PlanarMatching.dyckWordEquiv k).symm`. -/
theorem planarMatchingEquiv_eq_trans (k : ℕ) :
    planarMatchingEquiv k =
      (closedTreeWalkEquiv k).trans (PlanarMatching.dyckWordEquiv k).symm :=
  Equiv.ext fun _ ↦ (PlanarMatching.dyckWordEquiv k).injective (by simp)

/-- Closed tree walks of length $`2 \cdot k` are in bijection with noncrossing pair partitions of
{lean}`Fin (2 * k)`, sending each walk to its partition into two-element unordered-edge fibers. -/
def noncrossingPairingEquiv (k : ℕ) :
    ClosedTreeWalk k ≃
      {P : NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.val.IsPairing} :=
  (planarMatchingEquiv k).trans PerfectMatching.noncrossingPairingEquiv

/-- {lean}`noncrossingPairingEquiv k` is the composition of {lean}`planarMatchingEquiv k` with
{name}`PerfectMatching.noncrossingPairingEquiv`. -/
theorem noncrossingPairingEquiv_def (k : ℕ) :
    noncrossingPairingEquiv k =
      (planarMatchingEquiv k).trans PerfectMatching.noncrossingPairingEquiv :=
  (rfl)

/-- The forward map of {name}`noncrossingPairingEquiv` is {name}`toNoncrossingPairing`. -/
@[simp]
theorem noncrossingPairingEquiv_apply (k : ℕ) (w : ClosedTreeWalk k) :
    noncrossingPairingEquiv k w = w.toNoncrossingPairing := by
  simp [noncrossingPairingEquiv_def]

/-- The inverse of {name}`noncrossingPairingEquiv` maps a noncrossing pairing to the closed tree
walk of its planar matching. -/
theorem noncrossingPairingEquiv_symm_apply (k : ℕ)
    (P : {P : NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.val.IsPairing}) :
    (noncrossingPairingEquiv k).symm P =
      (planarMatchingEquiv k).symm (PerfectMatching.noncrossingPairingEquiv.symm P) :=
  (rfl)

/-- The noncrossing pairing of the closed tree walk reconstructed from {lean}`P` is {lean}`P`. -/
@[simp]
theorem toNoncrossingPairing_noncrossingPairingEquiv_symm_apply (k : ℕ)
    (P : {P : NoncrossingPartition (univ : Finset (Fin (2 * k))) // P.val.IsPairing}) :
    ((noncrossingPairingEquiv k).symm P).toNoncrossingPairing = P := by
  rw [← noncrossingPairingEquiv_apply, Equiv.apply_symm_apply]

/-- Reconstructing a closed tree walk from {lean}`w.toNoncrossingPairing` recovers {lean}`w`. -/
@[simp]
theorem noncrossingPairingEquiv_symm_toNoncrossingPairing (w : ClosedTreeWalk k) :
    (noncrossingPairingEquiv k).symm w.toNoncrossingPairing = w := by
  rw [← noncrossingPairingEquiv_apply, Equiv.symm_apply_apply]

/-- A closed tree walk is determined by its noncrossing unordered-edge step pairing. -/
theorem toNoncrossingPairing_injective : Function.Injective (toNoncrossingPairing (k := k)) :=
  fun _ _ h ↦ (noncrossingPairingEquiv k).injective (by simpa using h)

/-- Two closed tree walks are equal precisely when their noncrossing step pairings are equal. -/
@[simp]
theorem toNoncrossingPairing_inj {w₁ w₂ : ClosedTreeWalk k} :
    w₁.toNoncrossingPairing = w₂.toNoncrossingPairing ↔ w₁ = w₂ :=
  toNoncrossingPairing_injective.eq_iff

end TauCeti.TreeWalk.ClosedTreeWalk

namespace TauCeti.TreeWalk

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- The unordered-edge fibers of a closed path of length $`2 \cdot m` are the blocks of the step
pairing of its canonical tree walk. -/
private theorem mem_part_toNoncrossingPairing_canonicalWalk (v : Fin (2 * m + 1) → α)
    (hv : IsTreeWalk m (canonicalWalk v)) (a b : Fin (2 * m)) :
    b ∈ (canonicalTreeWalk ⟨v, hv⟩).toNoncrossingPairing.val.val.part a ↔
      s(v b.castSucc, v b.succ) = s(v a.castSucc, v a.succ) := by
  rw [ClosedTreeWalk.mem_part_toNoncrossingPairing, ← Fin.val_succ, ← Fin.val_succ,
    ← Fin.val_castSucc b, ← Fin.val_castSucc a]
  simp only [Sym2.eq_iff, canonicalTreeWalk_val, canonicalWalk_eq_iff]

/-- *Sums over leading cyclic words by step pairings.* In a leading cyclic word $`w` of length
$`2 \cdot m` ($`m \ne 0`) on a finite vertex type {lean}`α`, the steps traversing each unordered
edge form the blocks of a noncrossing pairing of {lean}`Fin (2 * m)`, and each noncrossing pairing
arises from {forward_lean}`(card α).descFactorial (m + 1)` leading cyclic words. Hence a sum over
the leading cyclic words of a quantity that depends only on this pairing is that many times the sum
over the noncrossing pairings. -/
theorem sum_leading_cyclic_word_eq_descFactorial_smul_sum [Fintype α] [NeZero m]
    {M : Type*} [AddCommMonoid M] (F : (Fin (2 * m) → α) → M)
    (g : {P : NoncrossingPartition (univ : Finset (Fin (2 * m))) // P.val.IsPairing} → M)
    (hFg : ∀ w : Fin (2 * m) → α,
      (∀ t, ∃ s ≠ t, s(w s, w (finRotate (2 * m) s)) = s(w t, w (finRotate (2 * m) t))) →
      #(univ.image w) = m + 1 →
      ∀ P : {P : NoncrossingPartition (univ : Finset (Fin (2 * m))) // P.val.IsPairing},
        (∀ a b, b ∈ P.val.val.part a ↔
          s(w b, w (finRotate (2 * m) b)) = s(w a, w (finRotate (2 * m) a))) →
        F w = g P) :
    ∑ w : Fin (2 * m) → α with
        (∀ t, ∃ s ≠ t, s(w s, w (finRotate (2 * m) s)) = s(w t, w (finRotate (2 * m) t))) ∧
          #(univ.image w) = m + 1,
        F w =
      (Fintype.card α).descFactorial (m + 1) • ∑ P, g P := by
  classical
  -- The step pairing of a closed path whose canonical walk is a tree walk.
  let pairing (v : {v : Fin (2 * m + 1) → α // IsTreeWalk m (canonicalWalk v)}) :
      {P : NoncrossingPartition (univ : Finset (Fin (2 * m))) // P.val.IsPairing} :=
    ClosedTreeWalk.toNoncrossingPairing (canonicalTreeWalk v)
  -- Each pairing arises from the realizations of one canonical tree walk.
  have hcard (P : {P : NoncrossingPartition (univ : Finset (Fin (2 * m))) // P.val.IsPairing}) :
      Fintype.card {v // pairing v = P} = (Fintype.card α).descFactorial (m + 1) := by
    set c := (ClosedTreeWalk.noncrossingPairingEquiv m).symm P
    have hP : P = c.toNoncrossingPairing := by simp [c]
    let e : {v // pairing v = P} ≃ {v // canonicalTreeWalk v = c} :=
      Equiv.subtypeEquivRight fun v ↦ by
        dsimp only [pairing]
        rw [hP, ClosedTreeWalk.toNoncrossingPairing_inj]
    rw [Fintype.card_congr e, ← Nat.card_eq_fintype_card, card_fiber_canonicalTreeWalk,
      Nat.card_eq_fintype_card]
  rw [Finset.sum_subtype _ (p := fun w : Fin (2 * m) → α ↦
      (∀ t, ∃ s ≠ t, s(w s, w (finRotate (2 * m) s)) = s(w t, w (finRotate (2 * m) t))) ∧
        #(univ.image w) = m + 1) (fun w ↦ by simp only [mem_filter, mem_univ, true_and]) F,
    ← leadingCyclicWordEquiv.symm.sum_comp]
  have hF (v : {v : Fin (2 * m + 1) → α // IsTreeWalk m (canonicalWalk v)}) :
      F (leadingCyclicWordEquiv.symm v) = g (pairing v) := by
    have hcyc : cyclicPath (leadingCyclicWordEquiv.symm v).val = v.val := by
      rw [← leadingCyclicWordEquiv_apply_coe, Equiv.apply_symm_apply]
    obtain ⟨h, hv⟩ := (leadingCyclicWordEquiv.symm v).property
    refine hFg _ h hv _ fun a b ↦ ?_
    dsimp only [pairing]
    rw [mem_part_toNoncrossingPairing_canonicalWalk v.val v.property, ← hcyc]
    simp only [cyclicPath_castSucc, cyclicPath_succ]
  rw [Fintype.sum_congr _ _ hF, ← Fintype.sum_fiberwise' pairing g, ← Finset.sum_nsmul]
  refine Fintype.sum_congr _ _ fun P ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, hcard]

end TauCeti.TreeWalk
