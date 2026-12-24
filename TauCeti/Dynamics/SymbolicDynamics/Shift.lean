/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.TypeTags
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import Mathlib.Logic.Equiv.Fin.Rotate

import Mathlib.Data.Nat.Periodic
import TauCeti.Data.Fin.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import scripts.DocRoles

set_option doc.verso true

/-!
# Iterates of the shift

A complement to Mathlib's {name}`SymbolicDynamics.FullShift.mulShift`: iterating the shift by $`g`
$`k` times is the shift by $`g^k` (in additive notation, by $`k \cdot g`). On a group, a set
invariant under the shift by $`g` is invariant under the shift by every power $`g^k`,
$`k \in \mathbb{Z}`; on $`\mathbb{Z} \to A`, a set invariant under the two-sided shift
{forward_lean (ns := SymbolicDynamics.FullShift)}`shift 1` is invariant under every shift
$`\operatorname{shift}(k)`. The Bernoulli action $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of a group on
$`G \to A` (Mathlib's {name}`arrowAction`) is the shift by $`g^{-1}`.

## Main results

* {forward}`SymbolicDynamics.FullShift.mulShift_iterate`,
  {forward}`SymbolicDynamics.FullShift.shift_iterate`:
  $`\operatorname{mulShift}(g)^{[k]} = \operatorname{mulShift}(g^k)` and
  $`\operatorname{shift}(g)^{[k]} = \operatorname{shift}(k \cdot g)`.
* {forward}`SymbolicDynamics.FullShift.preimage_mulShift_zpow_eq_of_preimage_mulShift_eq`,
  {forward}`SymbolicDynamics.FullShift.preimage_shift_zsmul_eq_of_preimage_shift_eq`: a set
  invariant under $`\operatorname{mulShift}(g)` is invariant under every
  $`\operatorname{mulShift}(g^k)` (additively, $`\operatorname{shift}(k \cdot g)`).
* {forward}`SymbolicDynamics.FullShift.iterateMulAct_shift_smul_eq_comp`: under the action of the
  iterates of $`\operatorname{shift}(g)`, $`n \cdot x = x \circ (n \cdot g + \cdot)`.
* {forward}`SymbolicDynamics.FullShift.isPeriodicPt_shift_iff`: on a commutative additive monoid,
  the periodic points of period $`n` of $`\operatorname{shift}(g)` are the configurations periodic
  with period $`n \cdot g`; {forward}`SymbolicDynamics.FullShift.isPeriodicPt_shift_one_iff`
  specialises this to {forward_lean (ns := SymbolicDynamics.FullShift)}`shift 1` on
  $`\mathbb{N} \to A`.
* {forward}`SymbolicDynamics.FullShift.wordEquivPeriodicPt`: for $`m > 0`, the words of length $`m`
  correspond to the periodic points of period $`m` of the one-sided shift
  {forward_lean (ns := SymbolicDynamics.FullShift)}`shift 1` on $`\mathbb{N} \to A`.
* {forward}`SymbolicDynamics.FullShift.comp_iterate_finRotate_eq_iff`,
  {forward}`SymbolicDynamics.FullShift.forall_comp_iterate_finRotate_ne_iff`: rotating a word by
  $`e` positions fixes it exactly when its periodic sequence has period $`e`, and no nontrivial
  rotation fixes a word of length $`m` exactly when its periodic sequence has minimal period $`m`.
* {forward}`SymbolicDynamics.FullShift.wordEquivPeriodicPair`: the words of positive length
  correspond to the pairs of a positive period $`n` and a periodic point of period $`n` of the
  one-sided shift {forward_lean (ns := SymbolicDynamics.FullShift)}`shift 1` on $`\mathbb{N} \to A`.
* {forward}`SymbolicDynamics.FullShift.finite_setOf_periodicPair_fst_lt`: on a finite alphabet, only
  finitely many such pairs have period below a given bound.
* {forward}`SymbolicDynamics.FullShift.mulShift_inv_eq`,
  {forward}`SymbolicDynamics.FullShift.shift_neg_eq`: on a commutative group,
  $`\operatorname{mulShift}(g^{-1}, x) = (h \mapsto x(h / g))` and
  $`\operatorname{shift}(-g, x) = (h \mapsto x(h - g))`.
* {forward}`SymbolicDynamics.FullShift.arrowAction_smul_eq_mulShift`: under {name}`arrowAction`,
  $`g \cdot x = \operatorname{mulShift}(g^{-1}, x)`.
* {forward}`SymbolicDynamics.FullShift.arrowAction_multiplicative_smul_eq_shift`: under
  {name}`arrowAction` of {forward_lean}`Multiplicative Λ` on $`\Lambda \to A`,
  $`g \cdot x = \operatorname{shift}(-\operatorname{toAdd}(g), x)`.
-/

public section

namespace SymbolicDynamics.FullShift

variable {A G : Type*}

section Monoid

variable [Monoid G]

/-- Iterating the shift by {lean}`g` {lean}`k` times is the shift by $`g^k`. -/
@[to_additive (attr := simp) /-- Iterating the shift by {lean}`g` {lean}`k` times is the shift by
$`k \cdot g`. -/]
theorem mulShift_iterate (g : G) (k : ℕ) : (mulShift (A := A) g)^[k] = mulShift (g ^ k) := by
  induction k with
  | zero => funext x; simp
  | succ k ih => rw [Function.iterate_succ', ih, pow_succ]; funext x; simp [mulShift_mul]

end Monoid

/-- Under the action of the iterates of the shift by {lean}`g`, {lean}`n` reindexes coordinates by
$`k \mapsto n \cdot g + k`. -/
theorem iterateMulAct_shift_smul_eq_comp [AddMonoid G] {g : G}
    (n : IterateMulAct (shift (A := A) g)) (x : G → A) :
    n • x = x ∘ (n.val • g + ·) := by
  obtain ⟨n⟩ := n
  ext k
  simp only [IterateMulAct.mk_smul, shift_iterate, shift_apply, Function.comp_apply]

/-- On a commutative additive monoid, {lean}`x` is a periodic point of period {lean}`n` of the shift
by {lean}`g` exactly when it is periodic with period $`n \cdot g`. -/
theorem isPeriodicPt_shift_iff [AddCommMonoid G] {g : G} {n : ℕ} {x : G → A} :
    Function.IsPeriodicPt (shift g) n x ↔ Function.Periodic x (n • g) := by
  rw [Function.IsPeriodicPt, Function.IsFixedPt, shift_iterate, funext_iff]
  simp only [shift_apply, Function.Periodic, add_comm (n • g)]

/-- The periodic points of period {lean}`n` of the one-sided shift {lean}`shift 1` on
$`\mathbb{N} \to A` are the {lean}`n`-periodic sequences. -/
theorem isPeriodicPt_shift_one_iff {n : ℕ} {x : ℕ → A} :
    Function.IsPeriodicPt (shift (1 : ℕ)) n x ↔ Function.Periodic x n := by
  rw [isPeriodicPt_shift_iff, smul_eq_mul, mul_one]

/-- *The words of length {lean}`m` are the periodic points of period {lean}`m`.* For $`m > 0`,
repeating a word $`w` of length {lean}`m` gives the sequence $`i \mapsto w(i \bmod m)`, a periodic
point of period {lean}`m` of the one-sided shift {lean}`shift 1` on $`\mathbb{N} \to A`; the inverse
reads off the first {lean}`m` letters. -/
def wordEquivPeriodicPt (m : ℕ) [NeZero m] :
    (Fin m → A) ≃ {x : ℕ → A // Function.IsPeriodicPt (shift (1 : ℕ)) m x} where
  toFun w := ⟨fun i ↦ w ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩,
    isPeriodicPt_shift_one_iff.2 fun i ↦ by simp only [Nat.add_mod_right]⟩
  invFun x i := x.val i
  left_inv w := funext fun i ↦ by simp only [Nat.mod_eq_of_lt i.isLt]
  right_inv x := Subtype.ext (funext (isPeriodicPt_shift_one_iff.1 x.property).map_mod_nat)

/-- The periodic sequence of a word {lean}`w` of length {lean}`m` reads $`w(i \bmod m)` at
{lean}`i`. -/
@[simp]
theorem wordEquivPeriodicPt_apply_coe (m : ℕ) [NeZero m] (w : Fin m → A) (i : ℕ) :
    (wordEquivPeriodicPt m w : ℕ → A) i = w ⟨i % m, Nat.mod_lt _ (NeZero.pos m)⟩ :=
  (rfl)

/-- The word of a periodic point of period {lean}`m` consists of its first {lean}`m` letters. -/
@[simp]
theorem wordEquivPeriodicPt_symm_apply (m : ℕ) [NeZero m]
    (x : {x : ℕ → A // Function.IsPeriodicPt (shift (1 : ℕ)) m x}) (i : Fin m) :
    (wordEquivPeriodicPt m).symm x i = x.val i :=
  (rfl)

/-- Rotating a word of length {lean}`m` by {lean}`e` positions fixes it exactly when its periodic
sequence is a periodic point of period {lean}`e` of the one-sided shift. -/
theorem comp_iterate_finRotate_eq_iff {m : ℕ} [NeZero m] {w : Fin m → A} {e : ℕ} :
    w ∘ (finRotate m)^[e] = w ↔
      Function.IsPeriodicPt (shift (1 : ℕ)) e (wordEquivPeriodicPt m w).val := by
  rw [isPeriodicPt_shift_one_iff, funext_iff, Fin.forall_iff_forall_mod]
  simp only [Function.Periodic, Function.comp_apply, Fin.iterate_finRotate_apply,
    wordEquivPeriodicPt_apply_coe, Nat.mod_add_mod]

/-- No rotation by $`d` with $`0 < d < m` fixes a word of length {lean}`m` exactly when its periodic
sequence has minimal period {lean}`m` under the one-sided shift. -/
theorem forall_comp_iterate_finRotate_ne_iff {m : ℕ} [NeZero m] {w : Fin m → A} :
    (∀ d, 0 < d → d < m → w ∘ (finRotate m)^[d] ≠ w) ↔
      Function.minimalPeriod (shift (1 : ℕ)) (wordEquivPeriodicPt m w).val = m := by
  have hm := (wordEquivPeriodicPt m w).property
  simp only [ne_eq, comp_iterate_finRotate_eq_iff]
  refine ⟨fun h ↦ ?_, fun h d hd hdm hper ↦ ?_⟩
  swap
  · have := hper.minimalPeriod_le hd
    omega
  refine (hm.minimalPeriod_le (NeZero.pos m)).antisymm (not_lt.1 fun hlt ↦ ?_)
  exact h _ (hm.minimalPeriod_pos (NeZero.pos m)) hlt (Function.isPeriodicPt_minimalPeriod _ _)

/-- *The periodic points of the one-sided shift are the words.* A word $`w` of length $`n + 1` gives
the period $`n + 1` and the sequence $`m \mapsto w(m \bmod (n + 1))` repeating $`w`, a periodic
point of that period of {lean}`shift 1` on $`\mathbb{N} \to A`. This is an equivalence onto the
pairs $`(n, y)` with $`n > 0` and $`y` a periodic point of period $`n`. -/
noncomputable def wordEquivPeriodicPair :
    ((n : ℕ) × (Fin (n + 1) → A)) ≃
      {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2} where
  toFun s := ⟨(s.1 + 1, (wordEquivPeriodicPt (s.1 + 1) s.2).val), s.1.succ_pos,
    (wordEquivPeriodicPt (s.1 + 1) s.2).property⟩
  invFun q := ⟨q.val.1 - 1, fun i ↦ q.val.2 i⟩
  left_inv := fun ⟨n, w⟩ ↦
    have h : n + 1 - 1 + 1 = n + 1 := congrArg (· + 1) (Nat.add_sub_cancel n 1)
    Sigma.ext (Nat.add_sub_cancel n 1) <| (Fin.heq_fun_iff h).2 fun i ↦
      congrArg w (Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_eq h)))
  right_inv := fun ⟨⟨m, y⟩, hm, hy⟩ ↦ by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    exact Subtype.ext (Prod.ext rfl (funext (isPeriodicPt_shift_one_iff.1 hy).map_mod_nat))

/-- The pair that {name}`SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a word $`w` of
length $`n + 1` is $`(n + 1, m \mapsto w(m \bmod (n + 1)))`. -/
@[simp]
theorem coe_wordEquivPeriodicPair_apply (s : (n : ℕ) × (Fin (n + 1) → A)) :
    (wordEquivPeriodicPair s : ℕ × (ℕ → A)) =
      (s.1 + 1, fun m ↦ s.2 ⟨m % (s.1 + 1), Nat.mod_lt _ s.1.succ_pos⟩) :=
  (rfl)

/-- The periodic sequence that {name}`SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a
word {lean}`w` reads {lean}`w i` at each index {lean}`i` of the word. -/
theorem wordEquivPeriodicPair_apply_snd_coe {n : ℕ} (w : Fin (n + 1) → A) (i : Fin (n + 1)) :
    (wordEquivPeriodicPair ⟨n, w⟩ : ℕ × (ℕ → A)).2 i = w i := by
  simp [Nat.mod_eq_of_lt i.isLt]

/-- The word that {name}`SymbolicDynamics.FullShift.wordEquivPeriodicPair` assigns to a pair
$`(n, y)` consists of the first $`n` letters of $`y`. -/
@[simp]
theorem wordEquivPeriodicPair_symm_apply
    (q : {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2}) :
    wordEquivPeriodicPair.symm q = ⟨q.val.1 - 1, fun i ↦ q.val.2 i⟩ :=
  (rfl)

/-- On a finite alphabet, only finitely many pairs $`(n, y)` of a period $`n > 0` and a periodic
point $`y` of period $`n` of the one-sided shift have $`n < M`. -/
theorem finite_setOf_periodicPair_fst_lt [Finite A] (M : ℕ) :
    {q : {q : ℕ × (ℕ → A) // 0 < q.1 ∧ Function.IsPeriodicPt (shift (1 : ℕ)) q.1 q.2} |
      q.val.1 < M}.Finite := by
  have := Fintype.ofFinite A
  refine (((Finset.range M).sigma fun _ ↦ Finset.univ).finite_toSet.image
    wordEquivPeriodicPair).subset fun q hq ↦ ?_
  obtain ⟨s, rfl⟩ := wordEquivPeriodicPair.surjective q
  have hq' : s.fst + 1 < M := by simpa using hq
  exact ⟨s, by simpa using (Nat.lt_succ_self s.fst).trans hq', rfl⟩

section Group

variable [Group G]

/-- A set invariant under the shift by an element {lean}`g` of a group is invariant under the shift
by every power $`g^k`, $`k \in \mathbb{Z}`. -/
@[to_additive /-- A set invariant under the shift by an element {lean}`g` of an additive group is
invariant under the shift by every multiple $`k \cdot g`, $`k \in \mathbb{Z}`. -/]
theorem preimage_mulShift_zpow_eq_of_preimage_mulShift_eq {g : G} {s : Set (G → A)}
    (hs : mulShift g ⁻¹' s = s) (k : ℤ) : mulShift (g ^ k) ⁻¹' s = s := by
  have hstep (k : ℤ) : mulShift (g ^ (k + 1)) = mulShift g ∘ mulShift (A := A) (g ^ k) :=
    funext fun x ↦ by rw [zpow_add_one, mulShift_mul, Function.comp_apply]
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, show mulShift (1 : G) = (id : (G → A) → G → A) from funext mulShift_one,
      Set.preimage_id]
  | succ k ih => rw [hstep, Set.preimage_comp, hs, ih]
  | pred k ih =>
    have h := hstep (-k - 1)
    rw [sub_add_cancel] at h
    rwa [h, Set.preimage_comp, hs] at ih

/-- The Bernoulli action $`(g \cdot x)(h) = x(g^{-1} \cdot h)` of a group on $`G \to A` (Mathlib's
{name}`arrowAction`) is the shift by $`g^{-1}`. -/
theorem arrowAction_smul_eq_mulShift (g : G) (x : G → A) :
    letI := arrowAction (G := G) (A := G) (B := A)
    g • x = mulShift g⁻¹ x :=
  (rfl)

end Group

section CommGroup

variable [CommGroup G]

/-- On a commutative group, the shift by $`g^{-1}` reads {lean}`x` at $`h / g`. -/
@[to_additive /-- On a commutative additive group, the shift by $`-g` reads {lean}`x` at $`h - g`.
-/]
theorem mulShift_inv_eq (g : G) (x : G → A) : mulShift g⁻¹ x = fun h ↦ x (h / g) := by
  funext h
  rw [mulShift_apply, div_eq_mul_inv, mul_comm]

end CommGroup

/-- The Bernoulli action of {lean}`Multiplicative Λ` on $`\Lambda \to A` (Mathlib's
{name}`arrowAction`, with {lean}`Λ` acting on itself by translation) is the shift by
$`-\operatorname{toAdd}(g)`: $`(g \cdot x)(n) = x(-\operatorname{toAdd}(g) + n)`. -/
theorem arrowAction_multiplicative_smul_eq_shift {Λ : Type*} [AddGroup Λ] (g : Multiplicative Λ)
    (x : Λ → A) :
    letI := arrowAction (G := Multiplicative Λ) (A := Λ) (B := A)
    g • x = shift (-Multiplicative.toAdd g) x :=
  (rfl)

end SymbolicDynamics.FullShift
