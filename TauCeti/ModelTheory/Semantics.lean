/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.Semantics
public import TauCeti.ModelTheory.Term.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Realization of first-order terms and closed formulas

{forward}`FirstOrder.Language.Term.realize_congr_varFinsetLeft` says that a term over
$`\alpha \oplus \beta` has the same realization under two valuations of $`\alpha` that agree on the
variables {name (full := FirstOrder.Language.Term.varFinsetLeft)}`Term.varFinsetLeft` it mentions.
It is derived from Mathlib's
{name (full := FirstOrder.Language.Term.realize_restrictVarLeft')}`Term.realize_restrictVarLeft'`,
since Mathlib has no direct congruence lemma of this form. In the same way,
{forward}`FirstOrder.Language.BoundedFormula.realize_congr_freeVarFinset` says that a bounded
formula has the same realization under two valuations that agree on its free variables
{name (full := FirstOrder.Language.BoundedFormula.freeVarFinset)}`BoundedFormula.freeVarFinset`; it
is derived from Mathlib's
{name (full := FirstOrder.Language.BoundedFormula.realize_restrictFreeVar')}`BoundedFormula.realize_restrictFreeVar'`.
In particular, changing a valuation at a variable that is not free does not change the realization
({forward}`FirstOrder.Language.BoundedFormula.realize_update_of_notMem_freeVarFinset`).

{forward}`FirstOrder.Language.Term.realize_liftAt_self` and
{forward}`FirstOrder.Language.Term.realize_liftAt_one_snoc` simplify the realization of a term
lifted past trailing bound variables under {name}`Sum.elim` and {name}`Fin.snoc`.
{forward}`FirstOrder.Language.Term.realize_sumElim_relabel_inl`,
{forward}`FirstOrder.Language.Term.realize_sumElim_var_inl`, and
{forward}`FirstOrder.Language.Term.realize_liftSubst` express the valuation of substituted and
lifted-substitution terms under {name}`Sum.elim`.

{forward}`FirstOrder.Language.Formula.realize_all` characterizes realization of a formula
{forward_lean (ns := FirstOrder.Language)}`∀' φ`, with $`\varphi` in one bound variable, as
realization of $`\varphi` at every value of the bound variable.

{forward}`FirstOrder.Language.Formula.boundedFormula_realize_relabel` characterizes realization of a
formula after its free variables are relabelled, some of them to free variables and the others to
bound variables of a context, as happens when a formula is substituted into a schema. It generalizes
Mathlib's
{name (full := FirstOrder.Language.Formula.realize_relabel_sumInr)}`Formula.realize_relabel_sumInr`,
which sends all free variables to bound ones.

{forward}`FirstOrder.Language.Sentence.realize_relabel` says that a sentence read as a formula with
free variables holds under every assignment exactly when the sentence holds.

{forward}`FirstOrder.Language.Sentence.realize_alls` characterizes satisfaction of the universal
closure of a bounded formula with no free variables as realization at every tuple of bound
variables, and {forward}`FirstOrder.Language.Sentence.realize_exs` characterizes satisfaction of its
existential closure as realization at some tuple.

{forward}`FirstOrder.Language.Sentence.realize_ex_bdEqual_self_iff` says that a sentence
{forward_lean}`∃ x, t = t`, such as {lean}`∃ x, x = x`, holds exactly in the nonempty structures.
-/

public section

namespace FirstOrder

namespace Language

namespace Term

variable {L : Language} {α β M : Type*} [L.Structure M]

/-- A term over $`\alpha \oplus \beta` has the same realization under two valuations of {lean}`α`
that agree on the variables {name}`Term.varFinsetLeft` of {lean}`α` it mentions. -/
theorem realize_congr_varFinsetLeft [DecidableEq α] {t : L.Term (α ⊕ β)} {v v' : α → M}
    (h : Set.EqOn v v' t.varFinsetLeft) (xs : β → M) :
    t.realize (Sum.elim v xs) = t.realize (Sum.elim v' xs) := by
  rw [← realize_restrictVarLeft' subset_rfl (v := v),
    ← realize_restrictVarLeft' subset_rfl (v := v'), ← Set.domRestrict_eq, ← Set.domRestrict_eq,
    Set.domRestrict_eq_domRestrict_iff.2 h]

/-- Lifting a term over {lean}`α ⊕ Fin n` by {lean}`k` at position {lean}`n` restricts the trailing
bound-variable valuation along {lean}`Fin.castAdd k`. -/
@[simp high]
theorem realize_liftAt_self {n k : ℕ} {t : L.Term (α ⊕ Fin n)} {v : α → M}
    {xs : Fin (n + k) → M} :
    (t.liftAt k n).realize (Sum.elim v xs) = t.realize (Sum.elim v (xs ∘ Fin.castAdd k)) := by
  rw [realize_liftAt]
  congr 1
  ext (a | i)
  · rfl
  · simp

/-- Lifting a term over {lean}`α ⊕ Fin n` by $`1` at position {lean}`n` ignores the newly appended
bound variable {lean}`x` in {lean}`(Fin.snoc xs x : Fin (n + 1) → M)`. -/
@[simp high + 1]
theorem realize_liftAt_one_snoc {n : ℕ} {t : L.Term (α ⊕ Fin n)} {v : α → M} {xs : Fin n → M}
    {x : M} :
    (t.liftAt 1 n).realize (Sum.elim v (Fin.snoc xs x)) = t.realize (Sum.elim v xs) := by
  rw [liftAt_one_self, realize_relabel, Sum.elim_comp_map, Function.comp_id,
    Fin.snoc_comp_castSucc]

/-- Realizing a free-variable substitution {lean}`σ` lifted past {lean}`γ` bound positions agrees
with evaluating {lean}`σ` under {lean}`v` on the left summand and keeping {lean}`xs` on the right.
-/
theorem realize_sumElim_relabel_inl {γ : Type*} (σ : α → L.Term β) (v : β → M) (xs : γ → M) :
    (fun x : α ⊕ γ =>
        (Sum.elim (relabel Sum.inl ∘ σ) (var ∘ Sum.inr) x).realize (Sum.elim v xs)) =
      Sum.elim (fun a => (σ a).realize v) xs := by
  funext x
  rcases x with a | i <;> simp

/-- Realizing a bound-variable substitution {lean}`σ` that keeps free variables unchanged gives
{lean}`v` on free variables and the realized terms of {lean}`σ` on bound positions. -/
theorem realize_sumElim_var_inl {γ δ : Type*} (σ : γ → L.Term (α ⊕ δ)) (v : α → M)
    (xs : δ → M) :
    (fun a : α ⊕ γ => (Sum.elim (var ∘ Sum.inl) σ a).realize (Sum.elim v xs)) =
      Sum.elim v fun i => (σ i).realize (Sum.elim v xs) := by
  funext a
  cases a <;> rfl

/-- Realizing a lifted bound substitution {lean}`liftSubst σ` at an extended valuation
{lean}`(Fin.snoc xs y : Fin (k + 1) → M)` appends {lean}`y` to the realized terms of {lean}`σ` at
{lean}`xs`. -/
theorem realize_liftSubst {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k)) (v : α → M)
    (xs : Fin k → M) (y : M) :
    (fun i => (liftSubst σ i).realize (Sum.elim v (Fin.snoc xs y))) =
      Fin.snoc (fun i => (σ i).realize (Sum.elim v xs)) y := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Sum.elim_comp_map]

end Term

namespace BoundedFormula

variable {L : Language} {α M : Type*} [L.Structure M]

/-- A bounded formula has the same realization under two valuations that agree on its free
variables {name}`BoundedFormula.freeVarFinset`. -/
theorem realize_congr_freeVarFinset [DecidableEq α] {n : ℕ} {φ : L.BoundedFormula α n}
    {v v' : α → M} (h : Set.EqOn v v' φ.freeVarFinset) (xs : Fin n → M) :
    φ.Realize v xs ↔ φ.Realize v' xs := by
  rw [← realize_restrictFreeVar' subset_rfl (v := v),
    ← realize_restrictFreeVar' subset_rfl (v := v')]
  rw [show v ∘ Subtype.val = v' ∘ Subtype.val from funext fun x => h x.property]

/-- Changing a valuation at a variable that does not occur free in a bounded formula does not
change its realization. -/
theorem realize_update_of_notMem_freeVarFinset [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} {a : α} (ha : a ∉ φ.freeVarFinset) (v : α → M) (m : M)
    (xs : Fin n → M) : φ.Realize (Function.update v a m) xs ↔ φ.Realize v xs :=
  realize_congr_freeVarFinset (fun x hx => Function.update_of_ne
    (fun hxa : x = a => ha (hxa ▸ hx)) m v) xs

end BoundedFormula

/-- A formula {lean}`∀'φ`, with {lean}`φ` in one bound variable, holds exactly when {lean}`φ` holds
at every value of the bound variable. -/
@[simp]
theorem Formula.realize_all {L : Language} {α M : Type*} [L.Structure M]
    {φ : L.BoundedFormula α 1} {v : α → M} : Formula.Realize φ.all v ↔ ∀ a, φ.Realize v ![a] := by
  rw [Formula.Realize, BoundedFormula.realize_all, Subsingleton.elim default ![] ]
  simp

/-- A formula whose free variables are relabelled by {lean}`g : α → β ⊕ Fin n`, sending some of them
to free variables of {lean}`β` and the others to bound variables of a context of {lean}`n` bound
variables, holds exactly when the formula holds at the valuation {lean}`Sum.elim v xs ∘ g`. This
generalizes Mathlib's {name}`Formula.realize_relabel_sumInr`, which sends every free variable to a
bound one, to relabellings that keep some variables free and place the others arbitrarily. -/
@[simp high]
theorem Formula.boundedFormula_realize_relabel {L : Language} {α β M : Type*} [L.Structure M]
    {n : ℕ} (φ : L.Formula α) (g : α → β ⊕ Fin n) {v : β → M} {xs : Fin n → M} :
    (BoundedFormula.relabel (k := 0) g φ).Realize v xs ↔ φ.Realize (Sum.elim v xs ∘ g) := by
  rw [BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
  exact Formula.boundedFormula_realize_eq_realize _ _ _

/-- A sentence, read as a formula with free variables in {lean}`α`, holds under an assignment
exactly when the sentence holds. -/
theorem Sentence.realize_relabel {L : Language} {α M : Type*} [L.Structure M] (φ : L.Sentence)
    (v : α → M) : (φ.relabel Empty.elim : L.Formula α).Realize v ↔ M ⊨ φ := by
  rw [Formula.realize_relabel, Sentence.Realize, Subsingleton.elim (v ∘ Empty.elim) default]

/-- A universally closed sentence holds iff its body holds at every tuple. -/
@[simp]
theorem Sentence.realize_alls {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    M ⊨ φ.alls ↔ ∀ a : Fin n → M, φ.Realize Empty.elim a := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_alls]

/-- An existentially closed sentence holds iff its body holds at some tuple. -/
@[simp]
theorem Sentence.realize_exs {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula Empty n) :
    M ⊨ φ.exs ↔ ∃ a : Fin n → M, φ.Realize Empty.elim a := by
  rw [Sentence.Realize, Subsingleton.elim (default : Empty → M) Empty.elim,
    BoundedFormula.realize_exs]

/-- For every term {lean}`t` in one bound variable, the sentence $`\exists x, t(x) = t(x)` holds
exactly in the nonempty structures. The case $`t = x` is the sentence {lean}`∃ x, x = x`. -/
@[simp]
theorem Sentence.realize_ex_bdEqual_self_iff {L : Language} {M : Type*} [L.Structure M]
    (t : L.Term (Empty ⊕ Fin 1)) : M ⊨ (∃' (t =' t) : L.Sentence) ↔ Nonempty M := by
  simp [Sentence.Realize, Formula.Realize]

end Language

end FirstOrder
