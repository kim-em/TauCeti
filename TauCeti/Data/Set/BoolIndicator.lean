/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.BoolIndicator
import scripts.DocRoles

set_option doc.verso true

/-!
# Boolean indicators of preimages, and Boolean functions as sets

A Boolean function $`\omega : \alpha \to \mathrm{Bool}` is determined by its set
$`\{a \mid \omega(a) = \mathrm{true}\}`, and every set $`M` arises this way from
$`a \mapsto \operatorname{decide}(a \in M)`. Consequently finitely many sets satisfying a predicate
$`P` give finitely many Boolean functions whose sets satisfy $`P`, and a sum over those sets is a
sum over those functions.

## Main statements

* {forward}`Set.setOf_ne_eq_symmDiff`: two Boolean functions disagree on the symmetric difference of
  their sets.
* {forward}`TauCeti.setOf_eq_true_injective`: $`\omega \mapsto \{a \mid \omega(a) = \mathrm{true}\}`
  is injective.
* {forward}`TauCeti.setOf_decide_mem_eq` and {forward}`TauCeti.filter_decide_mem_eq`: the set,
  respectively finset, of $`a \mapsto \operatorname{decide}(a \in M)` is $`M`.
* {forward}`TauCeti.decide_notMem_lt_decide_notMem_iff`: in the order {lean}`false < true`, the
  Boolean function $`a \mapsto \operatorname{decide}(a \notin s)` is smaller at $`a` than at $`b`
  exactly when $`a \in s` and $`b \notin s`.
* {forward}`TauCeti.equivSetOfEqTrue`: the Boolean functions whose sets satisfy $`P` correspond to
  the sets satisfying $`P`.
* {forward}`TauCeti.finite_setOf_setOf_eq_true`: finitely many sets satisfying $`P` give finitely
  many Boolean functions whose sets satisfy $`P`.
* {forward}`TauCeti.finsum_mem_setOf_eq_sum_setOf_eq_true`: a sum over finitely many sets as a sum
  over their Boolean functions.
-/

public section

namespace Set

variable {X : Type*}

/-- The Boolean indicator of a preimage is the original indicator composed with the map. -/
theorem boolIndicator_preimage {Y : Type*} (f : X → Y) (s : Set Y) :
    (f ⁻¹' s).boolIndicator = s.boolIndicator ∘ f := rfl

open scoped symmDiff in
/-- The set where two Boolean functions disagree is the symmetric difference of the sets where they
are {name}`true`. -/
theorem setOf_ne_eq_symmDiff (a b : X → Bool) :
    {x | a x ≠ b x} = {x | a x = true} ∆ {x | b x = true} := by
  ext x
  simp only [mem_ofPred_eq, mem_symmDiff]
  cases a x <;> cases b x <;> decide

end Set

namespace TauCeti

variable {α : Type*}

/-- A Boolean function $`\omega : \alpha \to \mathrm{Bool}` is determined by its set
$`\{a \mid \omega(a) = \mathrm{true}\}`. -/
theorem setOf_eq_true_injective :
    Function.Injective fun ω : α → Bool => {a | ω a = true} := fun ω ω' h =>
  funext fun a => by simpa using Set.ext_iff.1 h a

/-- The set of the Boolean function $`a \mapsto \operatorname{decide}(a \in M)` is {lean}`M`. -/
theorem setOf_decide_mem_eq (M : Set α) [DecidablePred (· ∈ M)] :
    {a | decide (a ∈ M) = true} = M := by
  ext a
  simp

/-- The finset of the Boolean function {lean}`fun a => decide (a ∈ S)` is {lean}`S`. -/
theorem filter_decide_mem_eq [Fintype α] [DecidableEq α] (S : Finset α) :
    ({a | decide (a ∈ S) = true} : Finset α) = S := by
  ext a
  simp

/-- For the labelling {lean}`fun i => decide (i ∉ s)`, the label of {lean}`a` is smaller than that
of {lean}`b` exactly when $`a \in s` and $`b \notin s`. -/
theorem decide_notMem_lt_decide_notMem_iff {s : Set α} [DecidablePred (· ∈ s)] {a b : α} :
    decide (a ∉ s) < decide (b ∉ s) ↔ a ∈ s ∧ b ∉ s := by
  simp [Bool.lt_iff]

open Classical in
/-- The Boolean functions $`\omega : \alpha \to \mathrm{Bool}` whose sets
$`\{a \mid \omega(a) = \mathrm{true}\}` satisfy {lean}`P` correspond to the sets satisfying
{lean}`P`, via $`\omega \mapsto \{a \mid \omega(a) = \mathrm{true}\}` with inverse
$`M \mapsto (a \mapsto \operatorname{decide}(a \in M))`. -/
noncomputable def equivSetOfEqTrue (P : Set α → Prop) :
    {ω : α → Bool // P {a | ω a = true}} ≃ {M : Set α // P M} where
  toFun ω := ⟨{a | ω.val a = true}, ω.property⟩
  invFun M := ⟨fun a => decide (a ∈ M.val), (setOf_decide_mem_eq M.val).symm ▸ M.property⟩
  left_inv ω := Subtype.ext (funext fun a => by simp)
  right_inv M := Subtype.ext (setOf_decide_mem_eq M.val)

@[simp] theorem coe_equivSetOfEqTrue_apply (P : Set α → Prop)
    (ω : {ω : α → Bool // P {a | ω a = true}}) :
    (equivSetOfEqTrue P ω : Set α) = {a | ω.val a = true} :=
  (rfl)

@[simp] theorem coe_equivSetOfEqTrue_symm_apply (P : Set α → Prop) (M : {M : Set α // P M})
    [DecidablePred (· ∈ M.val)] :
    ((equivSetOfEqTrue P).symm M : α → Bool) = fun a => decide (a ∈ M.val) :=
  setOf_eq_true_injective <| by
    simp only
    rw [setOf_decide_mem_eq, ← coe_equivSetOfEqTrue_apply, Equiv.apply_symm_apply]

/-- If finitely many sets satisfy {lean}`P`, then finitely many Boolean functions
$`\omega : \alpha \to \mathrm{Bool}` have a set $`\{a \mid \omega(a) = \mathrm{true}\}` satisfying
{lean}`P`. -/
theorem finite_setOf_setOf_eq_true {P : Set α → Prop} (h : {M | P M}.Finite) :
    {ω : α → Bool | P {a | ω a = true}}.Finite :=
  h.preimage setOf_eq_true_injective.injOn

/-- A sum over the finitely many sets satisfying {lean}`P`, as a sum over the Boolean functions
whose sets satisfy {lean}`P`. -/
theorem finsum_mem_setOf_eq_sum_setOf_eq_true {β : Type*} [AddCommMonoid β]
    {P : Set α → Prop} (h : {M | P M}.Finite) (g : Set α → β) :
    ∑ᶠ M ∈ {M | P M}, g M =
      ∑ ω ∈ (finite_setOf_setOf_eq_true h).toFinset, g {a | ω a = true} := by
  classical
  rw [← finsum_mem_eq_finite_toFinset_sum]
  refine (finsum_mem_eq_of_bijOn (fun ω : α → Bool => {a | ω a = true})
    ⟨fun ω hω => hω, setOf_eq_true_injective.injOn,
      fun M hM => ⟨fun a => decide (a ∈ M), ?_, setOf_decide_mem_eq M⟩⟩ fun _ _ => rfl).symm
  rw [Set.mem_ofPred_eq, setOf_decide_mem_eq]
  exact hM

end TauCeti
