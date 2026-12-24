/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Brauer.Diagram
import scripts.DocRoles

set_option doc.verso true

/-!
# The boundary points of a Brauer diagram

Every boundary point of a Brauer diagram lies on exactly one of a through strand, a cap or a
cup. This file sorts the boundary points accordingly -- the bottom and top endpoints of the
through strands, the bottom endpoints of the caps and the top endpoints of the cups -- and
follows an arc from one of its endpoints to the other.

Following a through strand matches the bottom endpoints of the through strands with their top
endpoints ({forward (full := TauCeti.BrauerDiagram.throughEquiv)}`BrauerDiagram.throughEquiv`);
since the capped bottom points and the cupped top points are the points those two sets leave over, a
diagram has as many capped bottom points as cupped top points
({forward (full := TauCeti.BrauerDiagram.card_bottomCap_eq_card_topCup)}`BrauerDiagram.card_bottomCap_eq_card_topCup`),
that is, as many caps as cups. Following a cap instead matches the capped bottom points among
themselves ({forward (full := TauCeti.BrauerDiagram.capMatching)}`BrauerDiagram.capMatching`), so
they are even in number; following a cup likewise matches the cupped top points among themselves
({forward (full := TauCeti.BrauerDiagram.cupMatching)}`BrauerDiagram.cupMatching`).

These are the data that vertical stacking consumes: composing $`D_1` with $`D_2` identifies the
bottom boundary of $`D_1` with the top boundary of $`D_2` and reads the arcs of the composite by
concatenating through strands ({forward (full := TauCeti.BrauerDiagram.throughEquiv)}`throughEquiv`)
along that middle boundary. Counting the closed loops that form there, by alternately following the
caps of $`D_1` ({forward (full := TauCeti.BrauerDiagram.capMatching)}`capMatching`) and the cups of
$`D_2` ({forward (full := TauCeti.BrauerDiagram.cupMatching)}`cupMatching`), is done in
{module -checked}`TauCeti.Combinatorics.Brauer.LoopCount`.

## Main definitions

* {forward}`TauCeti.BrauerDiagram.bottomThrough`,
  {forward (full := TauCeti.BrauerDiagram.topThrough)}`topThrough`,
  {forward (full := TauCeti.BrauerDiagram.bottomCap)}`bottomCap`,
  {forward (full := TauCeti.BrauerDiagram.topCup)}`topCup`: the boundary points carrying an arc of
  each kind.
* {forward}`TauCeti.BrauerDiagram.throughEquiv`: a through strand matches its bottom endpoint with
  its top endpoint.
* {forward}`TauCeti.BrauerDiagram.capMatching`, {forward}`TauCeti.BrauerDiagram.cupMatching`: the
  perfect matchings of the capped bottom points and of the cupped top points.

## Main results

* {forward}`TauCeti.BrauerDiagram.card_bottomCap_eq_card_topCup`: a diagram has as many capped
  bottom points as cupped top points, hence as many caps as cups.
* {forward}`TauCeti.BrauerDiagram.even_card_bottomCap`: a diagram has an even number of capped
  bottom points.
* {forward}`TauCeti.BrauerDiagram.forall_isThrough_iff_bottomCap_eq_empty`,
  {forward}`TauCeti.BrauerDiagram.exists_eq_permToBrauer_iff_bottomCap_eq_empty`: a diagram is a
  permutation diagram exactly when it caps no bottom point.
* {forward}`TauCeti.BrauerDiagram.bottomCap_capCup`, {forward}`TauCeti.BrauerDiagram.topCup_capCup`,
  {forward}`TauCeti.BrauerDiagram.bottomThrough_capCup`,
  {forward}`TauCeti.BrauerDiagram.topThrough_capCup`: the boundary sets of a cap-cup diagram.
* {forward}`TauCeti.capCup_comm`, {forward}`TauCeti.capCup_eq_capCup_iff`: a cap-cup diagram depends
  exactly on the unordered pair it caps.

## References

* {cite "brauer1937"}[R. Brauer, _On algebras which are connected with the semisimple continuous
  groups_], Annals of Mathematics 38 (1937), 857-872.
-/

public section

namespace TauCeti

namespace BrauerDiagram

variable {k : ℕ} (D : BrauerDiagram k)

/-- The bottom endpoints of the through strands of {lean}`D`. -/
def bottomThrough : Finset (Fin k) := Finset.univ.filter fun i => D.IsThrough (Sum.inl i)

/-- The top endpoints of the through strands of {lean}`D`. -/
def topThrough : Finset (Fin k) := Finset.univ.filter fun j => D.IsThrough (Sum.inr j)

/-- The bottom endpoints of the caps of {lean}`D`. -/
def bottomCap : Finset (Fin k) := Finset.univ.filter fun i => D.IsCap (Sum.inl i)

/-- The top endpoints of the cups of {lean}`D`. -/
def topCup : Finset (Fin k) := Finset.univ.filter fun j => D.IsCup (Sum.inr j)

@[simp]
theorem mem_bottomThrough {i : Fin k} : i ∈ D.bottomThrough ↔ D.IsThrough (Sum.inl i) := by
  simp [bottomThrough]

@[simp]
theorem mem_topThrough {j : Fin k} : j ∈ D.topThrough ↔ D.IsThrough (Sum.inr j) := by
  simp [topThrough]

@[simp]
theorem mem_bottomCap {i : Fin k} : i ∈ D.bottomCap ↔ D.IsCap (Sum.inl i) := by simp [bottomCap]

@[simp]
theorem mem_topCup {j : Fin k} : j ∈ D.topCup ↔ D.IsCup (Sum.inr j) := by simp [topCup]

/-- The capped bottom points are the ones that no through strand reaches. -/
theorem bottomCap_eq_compl : D.bottomCap = D.bottomThroughᶜ := by
  ext i
  simp [isCap_inl_iff]

/-- The cupped top points are the ones that no through strand reaches. -/
theorem topCup_eq_compl : D.topCup = D.topThroughᶜ := by
  ext j
  simp [isCup_inr_iff]

/-- *Following an arc through* matches the bottom endpoints of the through strands of {lean}`D` with
their top endpoints. -/
def throughEquiv :
    {i : Fin k // D.IsThrough (Sum.inl i)} ≃ {j : Fin k // D.IsThrough (Sum.inr j)} where
  toFun i := ⟨(D.val (Sum.inl i.val)).getRight (isRight_val_inl i.property),
      by simpa using i.property⟩
  invFun j := ⟨(D.val (Sum.inr j.val)).getLeft (isLeft_val_inr j.property),
      by simpa using j.property⟩
  left_inv i := Subtype.ext <| (Sum.getLeft_eq_iff _).mpr <| by
    rw [Sum.inr_getRight]
    exact D.apply_apply _
  right_inv j := Subtype.ext <| (Sum.getRight_eq_iff _).mpr <| by
    rw [Sum.inl_getLeft]
    exact D.apply_apply _

/-- The top endpoint that {name}`BrauerDiagram.throughEquiv` assigns to a bottom point is the point
that the diagram matches with it. -/
@[simp]
theorem inr_throughEquiv (i : {i : Fin k // D.IsThrough (Sum.inl i)}) :
    Sum.inr (D.throughEquiv i).val = D.val (Sum.inl i.val) := Sum.inr_getRight _ _

/-- The bottom endpoint that {name}`BrauerDiagram.throughEquiv` assigns to a top point is the point
that the diagram matches with it. -/
@[simp]
theorem inl_throughEquiv_symm (j : {j : Fin k // D.IsThrough (Sum.inr j)}) :
    Sum.inl (D.throughEquiv.symm j).val = D.val (Sum.inr j.val) := Sum.inl_getLeft _ _

/-- A diagram has as many bottom endpoints of through strands as top endpoints. -/
theorem card_bottomThrough_eq_card_topThrough : D.bottomThrough.card = D.topThrough.card := by
  rw [bottomThrough, topThrough, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr D.throughEquiv

/-- *A diagram has as many capped bottom points as cupped top points*, hence as many caps as
cups. -/
theorem card_bottomCap_eq_card_topCup : D.bottomCap.card = D.topCup.card := by
  rw [bottomCap_eq_compl, topCup_eq_compl, Finset.card_compl, Finset.card_compl,
    card_bottomThrough_eq_card_topThrough]

/-- *A diagram all of whose arcs go through is one that caps no bottom point*, and conversely. -/
theorem forall_isThrough_iff_bottomCap_eq_empty :
    (∀ x, D.IsThrough x) ↔ D.bottomCap = ∅ := by
  refine ⟨fun h => Finset.eq_empty_of_forall_notMem fun i hi => ?_, fun h x => ?_⟩
  · exact (D.isCap_inl_iff i).mp ((mem_bottomCap _).mp hi) (h _)
  · have htop : D.topCup = ∅ := by
      rw [← Finset.card_eq_zero, ← D.card_bottomCap_eq_card_topCup, h, Finset.card_empty]
    rcases x with i | j
    · exact not_not.mp fun hx => (Finset.eq_empty_iff_forall_notMem.mp h i)
        ((mem_bottomCap _).mpr ((D.isCap_inl_iff i).mpr hx))
    · exact not_not.mp fun hx => (Finset.eq_empty_iff_forall_notMem.mp htop j)
        ((mem_topCup _).mpr ((D.isCup_inr_iff j).mpr hx))

/-- *A diagram is a permutation diagram exactly when it caps no bottom point.* The permutation
is then {name}`TauCeti.BrauerDiagram.throughPerm`. -/
theorem exists_eq_permToBrauer_iff_bottomCap_eq_empty :
    (∃ σ : Equiv.Perm (Fin k), D = permToBrauer σ) ↔ D.bottomCap = ∅ := by
  rw [← forall_isThrough_iff_bottomCap_eq_empty]
  refine ⟨?_, fun h => ⟨throughPerm D h, (permToBrauer_throughPerm h).symm⟩⟩
  rintro ⟨σ, rfl⟩
  exact isThrough_permToBrauer σ

/-- The map sending a capped bottom point to the other end of its cap. -/
private def capFun (i : {i : Fin k // D.IsCap (Sum.inl i)}) : {i : Fin k // D.IsCap (Sum.inl i)} :=
  ⟨(D.val (Sum.inl i.val)).getLeft ((D.isCap_def _).mp i.property).2, by simpa using i.property⟩

private theorem inl_capFun (i : {i : Fin k // D.IsCap (Sum.inl i)}) :
    Sum.inl (D.capFun i).val = D.val (Sum.inl i.val) := Sum.inl_getLeft _ _

private theorem capFun_involutive : Function.Involutive D.capFun := fun i =>
  Subtype.ext <| Sum.inl_injective <| by
    rw [inl_capFun D (D.capFun i), inl_capFun D i, D.apply_apply]

private theorem capFun_ne (i : {i : Fin k // D.IsCap (Sum.inl i)}) : D.capFun i ≠ i := fun h =>
  D.apply_ne (Sum.inl i.val) (by rw [← inl_capFun D i, h])

/-- The perfect matching that a diagram induces on its capped bottom points: the caps pair those
points off among themselves. -/
def capMatching : PerfectMatching {i : Fin k // D.IsCap (Sum.inl i)} :=
  .ofInvolutive (capFun_involutive D) (capFun_ne D)

/-- {name}`BrauerDiagram.capMatching` matches a capped bottom point with the other end of its cap.
-/
@[simp]
theorem inl_capMatching (i : {i : Fin k // D.IsCap (Sum.inl i)}) :
    Sum.inl (D.capMatching.val i).val = D.val (Sum.inl i.val) := by
  simpa [capMatching] using inl_capFun D i

/-- *A diagram has an even number of capped bottom points*: the caps pair those points off
among themselves. -/
theorem even_card_bottomCap : Even D.bottomCap.card := by
  rw [bottomCap, ← Fintype.card_subtype]
  exact even_card_of_nonempty_perfectMatching _ ⟨D.capMatching⟩

/-- The map sending a cupped top point to the other end of its cup. -/
private def cupFun (j : {j : Fin k // D.IsCup (Sum.inr j)}) : {j : Fin k // D.IsCup (Sum.inr j)} :=
  ⟨(D.val (Sum.inr j.val)).getRight ((D.isCup_def _).mp j.property).2, by simpa using j.property⟩

private theorem inr_cupFun (j : {j : Fin k // D.IsCup (Sum.inr j)}) :
    Sum.inr (D.cupFun j).val = D.val (Sum.inr j.val) := Sum.inr_getRight _ _

private theorem cupFun_involutive : Function.Involutive D.cupFun := fun j =>
  Subtype.ext <| Sum.inr_injective <| by
    rw [inr_cupFun D (D.cupFun j), inr_cupFun D j, D.apply_apply]

private theorem cupFun_ne (j : {j : Fin k // D.IsCup (Sum.inr j)}) : D.cupFun j ≠ j := fun h =>
  D.apply_ne (Sum.inr j.val) (by rw [← inr_cupFun D j, h])

/-- The perfect matching that a diagram induces on its cupped top points: the cups pair those
points off among themselves. -/
def cupMatching : PerfectMatching {j : Fin k // D.IsCup (Sum.inr j)} :=
  .ofInvolutive (cupFun_involutive D) (cupFun_ne D)

/-- {name}`BrauerDiagram.cupMatching` matches a cupped top point with the other end of its cup. -/
@[simp]
theorem inr_cupMatching (j : {j : Fin k // D.IsCup (Sum.inr j)}) :
    Sum.inr (D.cupMatching.val j).val = D.val (Sum.inr j.val) := by
  simpa [cupMatching] using inr_cupFun D j

section CapCup

variable {a b : Fin k}

/-- The capped bottom points of {lean}`capCup a b` are {lean}`a` and {lean}`b`. -/
@[simp]
theorem bottomCap_capCup (hab : a ≠ b) : (capCup a b).bottomCap = {a, b} := by
  ext i
  rw [mem_bottomCap, isCap_capCup_inl_iff hab]
  simp

/-- The cupped top points of {lean}`capCup a b` are {lean}`a` and {lean}`b`. -/
@[simp]
theorem topCup_capCup (hab : a ≠ b) : (capCup a b).topCup = {a, b} := by
  ext j
  rw [mem_topCup, isCup_capCup_inr_iff hab]
  simp

/-- The bottom endpoints of the through strands of {lean}`capCup a b` are the points off the pair,
the complement of its cap.

Not a {tactic}`simp` lemma: {tactic}`simp` rewrites the complement of a pair further, so the
right-hand side is not in simp-normal form. -/
theorem bottomThrough_capCup (hab : a ≠ b) : (capCup a b).bottomThrough = {a, b}ᶜ := by
  rw [← compl_compl (capCup a b).bottomThrough, ← bottomCap_eq_compl, bottomCap_capCup hab]

/-- The top endpoints of the through strands of {lean}`capCup a b` are the points off the pair, the
complement of its cup.

Not a {tactic}`simp` lemma, for the reason given for
{name}`TauCeti.BrauerDiagram.bottomThrough_capCup`. -/
theorem topThrough_capCup (hab : a ≠ b) : (capCup a b).topThrough = {a, b}ᶜ := by
  rw [← compl_compl (capCup a b).topThrough, ← topCup_eq_compl, topCup_capCup hab]

end CapCup

end BrauerDiagram

/-! ### A cap-cup diagram depends only on the unordered pair -/

section CapCupPair

variable {k : ℕ} {a b c d : Fin k}

/-- *A cap-cup diagram depends only on the unordered pair it caps.* -/
theorem capCup_comm (a b : Fin k) : capCup b a = capCup a b := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  exact (eq_capCup_iff hab).mpr ⟨capCup_val_inl_right hab.symm, capCup_val_inr_right hab.symm,
    fun _ hia hib => capCup_val_inl_of_ne hib hia⟩

/-- *Two cap-cup diagrams agree exactly when they cap the same unordered pair*, once one of
them is built on a pair of distinct indices. -/
@[simp]
theorem capCup_eq_capCup_iff (hab : a ≠ b) :
    capCup a b = capCup c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases eq_or_ne c d with rfl | hcd
    · rw [capCup_self] at h
      exact absurd h (capCup_ne_permToBrauer hab 1)
    · have hpair : ({a, b} : Finset (Fin k)) = {c, d} := by
        rw [← BrauerDiagram.bottomCap_capCup hab, ← BrauerDiagram.bottomCap_capCup hcd, h]
      rw [← Finset.coe_inj] at hpair
      simp only [Finset.coe_insert, Finset.coe_singleton] at hpair
      exact Set.pair_eq_pair_iff.mp hpair
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact capCup_comm _ _

end CapCupPair

end TauCeti
