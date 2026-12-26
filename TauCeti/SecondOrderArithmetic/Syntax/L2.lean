/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.SecondOrderArithmetic.Syntax.Semantics
import TauCeti.ModelTheory.Semantics
import TauCeti.Data.Fin.VecNotation
import scripts.DocRoles

set_option doc.verso true

/-!
# The language $`L_2` of second-order arithmetic

This file defines the first-order language {forward (full := TauCeti.SecondOrderArithmetic.L2)}`L2`
of arithmetic ($`0`, $`1`, $`+`, {tactic}`·`, $`<`), its finite symbol signature, standard numerals
{forward (full := TauCeti.SecondOrderArithmetic.L2.numTerm)}`L2.numTerm` and
{forward (full := TauCeti.SecondOrderArithmetic.L2.numOfNat)}`L2.numOfNat`, bounded number
quantifiers {forward (full := TauCeti.SecondOrderArithmetic.L2.allLtN)}`L2.allLtN` and
{forward (full := TauCeti.SecondOrderArithmetic.L2.exLtN)}`L2.exLtN`, and the compatibility
typeclass {forward (full := TauCeti.SecondOrderArithmetic.L2.CompatibleArith)}`L2.CompatibleArith`
linking {forward_lean (ns := TauCeti.SecondOrderArithmetic.L2.CompatibleArith)}`L2.Structure` to
standard arithmetic operations (paralleling Mathlib's
{name (scope := "Mathlib.ModelTheory.Algebra.Ring.Basic")}`FirstOrder.Ring.CompatibleRing`).

## Main definitions

* {forward}`TauCeti.SecondOrderArithmetic.L2Func`, {forward}`TauCeti.SecondOrderArithmetic.L2Rel`,
  and {forward}`TauCeti.SecondOrderArithmetic.L2`: the signature $`\{0, 1, +, \cdot, <\}` of
  arithmetic.
* {forward}`TauCeti.SecondOrderArithmetic.L2.ltFormula`,
  {forward (full := TauCeti.SecondOrderArithmetic.L2.leFormula)}`L2.leFormula`,
  {forward (full := TauCeti.SecondOrderArithmetic.L2.allLtN)}`L2.allLtN`,
  {forward (full := TauCeti.SecondOrderArithmetic.L2.exLtN)}`L2.exLtN`: order formulas and bounded
  number quantifiers in second-order $`L_2`-formulas.
* {forward}`TauCeti.SecondOrderArithmetic.L2.CompatibleArith` and
  {forward}`TauCeti.SecondOrderArithmetic.L2.instCompatibleArithNat`: compatibility between
  {forward_lean (ns := TauCeti.SecondOrderArithmetic.L2.CompatibleArith)}`L2.Structure` and standard
  algebraic/order typeclasses, with the $`\mathbb{N}`-instance scoped to
  {forward (full := TauCeti.SecondOrderArithmetic.L2)}`L2`.

## References

* S. G. Simpson, _Subsystems of Second Order Arithmetic_, 2nd ed., Perspectives in Logic,
  Cambridge University Press, 2009, §§I.2.1–I.2.2, II.1.1.
-/

public section

universe u' u'' v' v'' w

namespace TauCeti.SecondOrderArithmetic

open FirstOrder.Language

/-- Function symbols of first-order arithmetic ($`0`, $`1`, $`+`, {tactic}`·`). -/
inductive L2Func : ℕ → Type
  | zero : L2Func 0
  | one : L2Func 0
  | add : L2Func 2
  | mul : L2Func 2
  deriving DecidableEq

/-- Relation symbols of first-order arithmetic ($`<`). -/
inductive L2Rel : ℕ → Type
  | lt : L2Rel 2
  deriving DecidableEq

/-- The first-order language $`L_2` of arithmetic ($`0, 1, +, \cdot, <`). -/
@[expose] def L2 : FirstOrder.Language.{0, 0} where
  Functions := L2Func
  Relations := L2Rel

instance : Fintype (Σ n, L2Func n) where
  elems := {⟨0, .zero⟩, ⟨0, .one⟩, ⟨2, .add⟩, ⟨2, .mul⟩}
  complete := by
    rintro ⟨_, f⟩
    cases f <;> simp

instance : Fintype (Σ n, L2Rel n) where
  elems := {⟨2, .lt⟩}
  complete := by
    rintro ⟨_, r⟩
    cases r
    simp

instance : Fintype L2.Symbols :=
  inferInstanceAs (Fintype ((Σ n, L2Func n) ⊕ (Σ n, L2Rel n)))

namespace L2

open TauCeti.SecondOrder
open scoped FirstOrder TauCeti.SecondOrder

/-- {name}`L2` has finitely many symbols, namely 5 ($`0`, $`1`, $`+`, {tactic}`·`, $`<`). -/
theorem card_symbols : Fintype.card L2.Symbols = 5 := by
  -- Expose `(Σ n, L2Func n) ⊕ (Σ n, L2Rel n)` with its sum `Fintype` instance so
  -- `Fintype.card_sum` matches directly.
  change Fintype.card ((Σ n, L2Func n) ⊕ (Σ n, L2Rel n)) = 5
  rw [Fintype.card_sum]
  decide

/-- Constant $`0` as an {name}`L2` function symbol. -/
abbrev zeroFunc : L2.Functions 0 := L2Func.zero

/-- Constant $`1` as an {name}`L2` function symbol. -/
abbrev oneFunc : L2.Functions 0 := L2Func.one

/-- Addition $`+` as an {name}`L2` function symbol. -/
abbrev addFunc : L2.Functions 2 := L2Func.add

/-- Multiplication {tactic}`·` as an {name}`L2` function symbol. -/
abbrev mulFunc : L2.Functions 2 := L2Func.mul

/-- Strict order $`<` as an {name}`L2` relation symbol. -/
abbrev ltRel : L2.Relations 2 := L2Rel.lt

instance {α : Type*} : Zero (L2.Term α) :=
  ⟨Constants.term zeroFunc⟩

instance {α : Type*} : One (L2.Term α) :=
  ⟨Constants.term oneFunc⟩

instance {α : Type*} : Add (L2.Term α) :=
  ⟨addFunc.apply₂⟩

instance {α : Type*} : Mul (L2.Term α) :=
  ⟨mulFunc.apply₂⟩

theorem term_zero_def {α : Type*} : (0 : L2.Term α) = Constants.term zeroFunc :=
  (rfl)

theorem term_one_def {α : Type*} : (1 : L2.Term α) = Constants.term oneFunc :=
  (rfl)

theorem term_add_def {α : Type*} (t₁ t₂ : L2.Term α) : t₁ + t₂ = addFunc.apply₂ t₁ t₂ :=
  (rfl)

theorem term_mul_def {α : Type*} (t₁ t₂ : L2.Term α) : t₁ * t₂ = mulFunc.apply₂ t₁ t₂ :=
  (rfl)

/-- Standard numeral $`n : \mathbb{N}` as an {lean}`L2.Term`. -/
def numTerm {α : Type*} : ℕ → L2.Term α
  | 0 => 0
  | 1 => 1
  | n + 2 => numTerm (n + 1) + 1

@[simp] theorem numTerm_zero {α : Type*} : (numTerm 0 : L2.Term α) = 0 :=
  (rfl)

@[simp] theorem numTerm_one {α : Type*} : (numTerm 1 : L2.Term α) = 1 :=
  (rfl)

@[simp] theorem numTerm_add_two {α : Type*} (n : ℕ) :
    (numTerm (n + 2) : L2.Term α) = numTerm (n + 1) + 1 :=
  (rfl)

/-- Atomic order formula $`t_1 < t_2` in {lean}`SecondOrder.BoundedFormula L2`. -/
def ltFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  .rel ltRel ![t₁, t₂]

/-- Non-strict order formula $`t_1 \le t_2` ($`t_1 < t_2 \lor t_1 = t_2`) in
{lean}`SecondOrder.BoundedFormula L2`. -/
def leFormula {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ltFormula t₁ t₂ ⊔ (t₁ =' t₂ : SecondOrder.BoundedFormula L2 α β n s)

/-- Bounded universal number quantifier $`(\forall x < t)\, \varphi` in {name}`L2`. -/
def allLtN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ)

/-- Bounded existential number quantifier $`(\exists x < t)\, \varphi` in {name}`L2`. -/
def exLtN {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    SecondOrder.BoundedFormula L2 α β n s :=
  ∼(allLtN t (∼φ))

theorem ltFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) = .rel ltRel ![t₁, t₂] :=
  (rfl)

theorem leFormula_def {α : Type u'} {β : Type v'} {n s : ℕ} (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s) =
      ltFormula t₁ t₂ ⊔ (t₁ =' t₂ : SecondOrder.BoundedFormula L2 α β n s) :=
  (rfl)

theorem allLtN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    allLtN t φ = ∀ⁿ (ltFormula (&(Fin.last n)) (t.liftAt 1 n) ⟹ φ) :=
  (rfl)

theorem exLtN_def {α : Type u'} {β : Type v'} {n s : ℕ} (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    exLtN t φ = ∼(allLtN t (∼φ)) :=
  (rfl)

/-- Free number-variable substitution commutes with {name}`ltFormula`. -/
@[simp] theorem subst_ltFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      ltFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.subst_rel]
  exact congrArg _ (Matrix.comp_vec2
    (fun t : L2.Term (α ⊕ Fin n) =>
      t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
    t₁ t₂)

/-- Bound number-variable substitution commutes with {name}`ltFormula`. -/
@[simp] theorem substBoundN_ltFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      ltFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.substBoundN_rel]
  exact congrArg _ (Matrix.comp_vec2
    (fun t : L2.Term (α ⊕ Fin m) => t.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) t₁ t₂)

/-- Free number-variable substitution commutes with {name}`leFormula`. -/
@[simp] theorem subst_leFormula {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).subst σ =
      leFormula (t₁.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (t₂.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr))) := by
  simp [leFormula_def]

/-- Bound number-variable substitution commutes with {name}`leFormula`. -/
@[simp] theorem substBoundN_leFormula {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t₁ t₂ : L2.Term (α ⊕ Fin m)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β m s).substBoundN σ =
      leFormula (t₁.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (t₂.subst (Sum.elim (Term.var ∘ Sum.inl) σ)) := by
  simp [leFormula_def]

/-- Free number-variable substitution commutes with the bounded universal quantifier {name}`allLtN`,
substituting into the bound term and into the body. -/
@[simp] theorem subst_allLtN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).subst σ =
      allLtN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [allLtN_def, Term.subst_liftAt]

/-- Bound number-variable substitution commutes with the bounded universal quantifier
{name}`allLtN`, lifting {lean}`σ` via {name}`Term.liftSubst` into the body and substituting
{lean}`σ` into the bound term. -/
@[simp] theorem substBoundN_allLtN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (allLtN t φ).substBoundN σ =
      allLtN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [allLtN_def, Term.subst_liftAt_one_self_liftSubst]

/-- Free number-variable substitution commutes with the bounded existential quantifier
{name}`exLtN`, substituting into the bound term and into the body. -/
@[simp] theorem subst_exLtN {α : Type u'} {α' : Type u''} {β : Type v'} {n s : ℕ}
    (σ : α → L2.Term α') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).subst σ =
      exLtN (t.subst (Sum.elim (Term.relabel Sum.inl ∘ σ) (Term.var ∘ Sum.inr)))
        (φ.subst σ) := by
  simp [exLtN_def]

/-- Bound number-variable substitution commutes with the bounded existential quantifier
{name}`exLtN`, lifting {lean}`σ` via {name}`Term.liftSubst` into the body and substituting {lean}`σ`
into the bound term. -/
@[simp] theorem substBoundN_exLtN {α : Type u'} {β : Type v'} {m n s : ℕ}
    (σ : Fin m → L2.Term (α ⊕ Fin n)) (t : L2.Term (α ⊕ Fin m))
    (φ : SecondOrder.BoundedFormula L2 α β (m + 1) s) :
    (exLtN t φ).substBoundN σ =
      exLtN (t.subst (Sum.elim (Term.var ∘ Sum.inl) σ))
        (φ.substBoundN (Term.liftSubst σ)) := by
  simp [exLtN_def]

/-- Relabelling free variables commutes with {name}`ltFormula`. -/
@[simp] theorem relabel_ltFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      ltFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp only [ltFormula_def, SecondOrder.BoundedFormula.relabel_rel]
  exact congrArg _ (Matrix.comp_vec2 (fun t : L2.Term (α ⊕ Fin n) => t.relabel (Sum.map f id))
    t₁ t₂)

/-- Relabelling free variables commutes with {name}`leFormula`. -/
@[simp] theorem relabel_leFormula {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).relabel f g =
      leFormula (t₁.relabel (Sum.map f id)) (t₂.relabel (Sum.map f id)) := by
  simp [leFormula_def]

/-- Relabelling free variables commutes with the bounded universal quantifier {name}`allLtN`. -/
@[simp] theorem relabel_allLtN {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).relabel f g = allLtN (t.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp [allLtN_def, Term.liftAt_one_self, Sum.map_comp_map]

/-- Relabelling free variables commutes with the bounded existential quantifier {name}`exLtN`. -/
@[simp] theorem relabel_exLtN {α : Type u'} {α' : Type u''} {β : Type v'} {β' : Type v''}
    {n s : ℕ} (f : α → α') (g : β → β') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).relabel f g = exLtN (t.relabel (Sum.map f id)) (φ.relabel f g) := by
  simp [exLtN_def]

/-- Renaming bound set variables leaves {name}`ltFormula` unchanged. -/
@[simp] theorem renameS_ltFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ = ltFormula t₁ t₂ := by
  simp [ltFormula_def]

/-- Renaming bound set variables leaves {name}`leFormula` unchanged. -/
@[simp] theorem renameS_leFormula {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).renameS τ = leFormula t₁ t₂ := by
  simp [leFormula_def]

/-- Renaming bound set variables commutes with {name}`allLtN`. -/
@[simp] theorem renameS_allLtN {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).renameS τ = allLtN t (φ.renameS τ) := by
  simp [allLtN_def]

/-- Renaming bound set variables commutes with {name}`exLtN`. -/
@[simp] theorem renameS_exLtN {α : Type u'} {β : Type v'} {n s s' : ℕ}
    (τ : Fin s → Fin s') (t : L2.Term (α ⊕ Fin n))
    (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).renameS τ = exLtN t (φ.renameS τ) := by
  simp [exLtN_def]

/-- Zero element $`0` interpreted by an {lean}`L2.Structure`. -/
def zero {N : Type w} [L2.Structure N] : N :=
  Structure.funMap (L := L2) zeroFunc Fin.elim0

/-- Unit element $`1` interpreted by an {lean}`L2.Structure`. -/
def one {N : Type w} [L2.Structure N] : N :=
  Structure.funMap (L := L2) oneFunc Fin.elim0

/-- Addition $`+` interpreted by an {lean}`L2.Structure`. -/
def add {N : Type w} [L2.Structure N] (x y : N) : N :=
  Structure.funMap (L := L2) addFunc ![x, y]

/-- Multiplication {tactic}`·` interpreted by an {lean}`L2.Structure`. -/
def mul {N : Type w} [L2.Structure N] (x y : N) : N :=
  Structure.funMap (L := L2) mulFunc ![x, y]

/-- Strict order $`<` interpreted by an {lean}`L2.Structure`. -/
def lt {N : Type w} [L2.Structure N] (x y : N) : Prop :=
  Structure.RelMap (L := L2) ltRel ![x, y]

/-- Non-strict order $`x \le y` ({lean}`lt x y ∨ x = y`) in an {lean}`L2.Structure`. -/
def le {N : Type w} [L2.Structure N] (x y : N) : Prop :=
  lt x y ∨ x = y

theorem zero_def {N : Type w} [L2.Structure N] :
    (zero : N) = Structure.funMap (L := L2) zeroFunc Fin.elim0 :=
  (rfl)

theorem one_def {N : Type w} [L2.Structure N] :
    (one : N) = Structure.funMap (L := L2) oneFunc Fin.elim0 :=
  (rfl)

theorem add_def {N : Type w} [L2.Structure N] (x y : N) :
    add x y = Structure.funMap (L := L2) addFunc ![x, y] :=
  (rfl)

theorem mul_def {N : Type w} [L2.Structure N] (x y : N) :
    mul x y = Structure.funMap (L := L2) mulFunc ![x, y] :=
  (rfl)

theorem lt_def {N : Type w} [L2.Structure N] (x y : N) :
    lt x y ↔ Structure.RelMap (L := L2) ltRel ![x, y] :=
  (Iff.rfl)

theorem le_def {N : Type w} [L2.Structure N] (x y : N) :
    le x y ↔ lt x y ∨ x = y :=
  (Iff.rfl)

/-- Standard numeral $`n : \mathbb{N}` interpreted by an {lean}`L2.Structure`. -/
def numOfNat {N : Type w} [L2.Structure N] : ℕ → N
  | 0 => zero
  | 1 => one
  | n + 2 => add (numOfNat (n + 1)) one

@[simp] theorem numOfNat_zero {N : Type w} [L2.Structure N] : (numOfNat 0 : N) = zero :=
  (rfl)

@[simp] theorem numOfNat_one {N : Type w} [L2.Structure N] : (numOfNat 1 : N) = one :=
  (rfl)

@[simp] theorem numOfNat_add_two {N : Type w} [L2.Structure N] (n : ℕ) :
    (numOfNat (n + 2) : N) = add (numOfNat (n + 1)) one :=
  (rfl)

/-- A type {lean}`M` is {name}`CompatibleArith` if its {lean}`L2.Structure M` agrees with its
{name}`Zero`, {name}`One`, {name}`Add`, {name}`Mul`, and {name}`LT` instances (paralleling
{name (scope := "Mathlib.ModelTheory.Algebra.Ring.Basic")}`FirstOrder.Ring.CompatibleRing`). -/
class CompatibleArith (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M]
    extends L2.Structure M where
  /-- Constant $`0` in {lean}`L2.Structure M` equals $`0 : M`. -/
  funMap_zero : ∀ x : Fin 0 → M, Structure.funMap (L := L2) zeroFunc x = 0
  /-- Constant $`1` in {lean}`L2.Structure M` equals $`1 : M`. -/
  funMap_one : ∀ x : Fin 0 → M, Structure.funMap (L := L2) oneFunc x = 1
  /-- Addition in {lean}`L2.Structure M` equals $`(+) : M \to M \to M`. -/
  funMap_add : ∀ x : Fin 2 → M, Structure.funMap (L := L2) addFunc x = x 0 + x 1
  /-- Multiplication in {lean}`L2.Structure M` equals $`(\cdot) : M \to M \to M`. -/
  funMap_mul : ∀ x : Fin 2 → M, Structure.funMap (L := L2) mulFunc x = x 0 * x 1
  /-- Strict order in {lean}`L2.Structure M` equals {lean}`((· < ·) : M → M → Prop)`. -/
  relMap_lt : ∀ x : Fin 2 → M, Structure.RelMap (L := L2) ltRel x ↔ x 0 < x 1

/-- Build a {lean}`CompatibleArith M` from existing {name}`Zero`, {name}`One`, {name}`Add`,
{name}`Mul`, {name}`LT` instances. -/
@[instance_reducible]
def compatibleArithOfArith (M : Type w) [Zero M] [One M] [Add M] [Mul M] [LT M] :
    CompatibleArith M where
  funMap
    | .zero, _ => 0
    | .one, _ => 1
    | .add, v => v 0 + v 1
    | .mul, v => v 0 * v 1
  RelMap
    | .lt, v => v 0 < v 1
  funMap_zero _ := rfl
  funMap_one _ := rfl
  funMap_add _ := rfl
  funMap_mul _ := rfl
  relMap_lt _ := Iff.rfl

/-- Canonical {lean}`L2.CompatibleArith ℕ` (and {lean}`L2.Structure ℕ`) for standard arithmetic on
$`\mathbb{N}`, scoped to {name}`L2` so downstream models can attach nonstandard structures on
$`\mathbb{N}` without diamonds. -/
scoped instance instCompatibleArithNat : CompatibleArith ℕ :=
  compatibleArithOfArith ℕ

section CompatibleArithSimp

variable {M : Type w} [Zero M] [One M] [Add M] [Mul M] [LT M] [CompatibleArith M]

@[simp] theorem zero_eq : (zero : M) = 0 :=
  CompatibleArith.funMap_zero Fin.elim0

@[simp] theorem one_eq : (one : M) = 1 :=
  CompatibleArith.funMap_one Fin.elim0

@[simp] theorem add_eq (x y : M) : add x y = x + y :=
  CompatibleArith.funMap_add ![x, y]

@[simp] theorem mul_eq (x y : M) : mul x y = x * y :=
  CompatibleArith.funMap_mul ![x, y]

@[simp] theorem lt_iff (x y : M) : lt x y ↔ x < y :=
  CompatibleArith.relMap_lt ![x, y]

end CompatibleArithSimp

/-- In a {name}`CompatibleArith` partial order, {lean}`L2.le x y` agrees with $`x \le y`. -/
@[simp] theorem le_iff {M : Type w} [Zero M] [One M] [Add M] [Mul M] [PartialOrder M]
    [CompatibleArith M] (x y : M) : le x y ↔ x ≤ y := by
  simp [le_def, _root_.le_iff_lt_or_eq]

/-- In a {name}`CompatibleArith` structure with {name}`AddMonoidWithOne`, the interpreted numeral
{lean}`(numOfNat n : M)` equals $`(n : M)`. -/
@[simp] theorem numOfNat_eq {M : Type w} [AddMonoidWithOne M] [Mul M] [LT M]
    [CompatibleArith M] (n : ℕ) : (numOfNat n : M) = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih =>
    rw [numOfNat_add_two, add_eq, one_eq, ih, ← Nat.cast_succ]

section RealizeSimp

@[simp] theorem realize_zero {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) :
    Term.realize (L := L2) v (0 : L2.Term α) = zero := by
  rw [term_zero_def, Term.realize_constants, zero_def, funMap_eq_coe_constants]

@[simp] theorem realize_one {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) :
    Term.realize (L := L2) v (1 : L2.Term α) = one := by
  rw [term_one_def, Term.realize_constants, one_def, funMap_eq_coe_constants]

@[simp] theorem realize_add {M : Type w} [L2.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L2.Term α) :
    Term.realize (L := L2) v (t₁ + t₂) = add (t₁.realize v) (t₂.realize v) := by
  rw [term_add_def, Term.realize_functions_apply₂, add_def]

@[simp] theorem realize_mul {M : Type w} [L2.Structure M] {α : Type*} (v : α → M)
    (t₁ t₂ : L2.Term α) :
    Term.realize (L := L2) v (t₁ * t₂) = mul (t₁.realize v) (t₂.realize v) := by
  rw [term_mul_def, Term.realize_functions_apply₂, mul_def]

/-- The realization of the syntactic numeral {lean}`numTerm n` is {lean}`(numOfNat n : M)`. -/
@[simp] theorem realize_numTerm {M : Type w} [L2.Structure M] {α : Type*} (v : α → M) (n : ℕ) :
    Term.realize (L := L2) v (numTerm n : L2.Term α) = numOfNat n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih => simp [ih]

/-- {lean}`ltFormula t₁ t₂` holds iff {name}`L2.lt` holds of the realized terms {lean}`t₁` and
{lean}`t₂`. -/
@[simp] theorem realize_ltFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (ltFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      lt (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [ltFormula_def, SecondOrder.BoundedFormula.realize_rel, lt_def]
  exact iff_of_eq (congrArg (Structure.RelMap (L := L2) ltRel)
    (Matrix.comp_vec2 (Term.realize (Sum.elim v xs)) t₁ t₂))

/-- {lean}`leFormula t₁ t₂` holds iff {name}`L2.le` holds of the realized terms {lean}`t₁` and
{lean}`t₂`. -/
@[simp] theorem realize_leFormula {α : Type u'} {β : Type v'} {N : Type w}
    [L2.Structure N] {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t₁ t₂ : L2.Term (α ⊕ Fin n)) :
    (leFormula t₁ t₂ : SecondOrder.BoundedFormula L2 α β n s).Realize M v xs V Xs ↔
      le (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  rw [leFormula_def, SecondOrder.BoundedFormula.realize_sup, realize_ltFormula,
    SecondOrder.BoundedFormula.realize_equal, le_def]

/-- The bounded universal quantifier {lean}`allLtN t φ` holds iff {lean}`φ` holds at every $`x` with
{name}`L2.lt` applied to $`x` and {lean}`t.realize (Sum.elim v xs)`. -/
@[simp] theorem realize_allLtN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (allLtN t φ).Realize M v xs V Xs ↔
      ∀ x : N, lt x (t.realize (Sum.elim v xs)) → φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [allLtN_def, SecondOrder.BoundedFormula.realize_allN]
  simp

/-- The bounded existential quantifier {lean}`exLtN t φ` holds iff {lean}`φ` holds at some $`x` with
{name}`L2.lt` applied to $`x` and {lean}`t.realize (Sum.elim v xs)`. -/
@[simp] theorem realize_exLtN {α : Type u'} {β : Type v'} {N : Type w} [L2.Structure N]
    {M : SecondOrder.Model N} {n s : ℕ} {v : α → N} {xs : Fin n → N}
    {V : β → SecondOrder.CodedSet M} {Xs : Fin s → SecondOrder.CodedSet M}
    (t : L2.Term (α ⊕ Fin n)) (φ : SecondOrder.BoundedFormula L2 α β (n + 1) s) :
    (exLtN t φ).Realize M v xs V Xs ↔
      ∃ x : N, lt x (t.realize (Sum.elim v xs)) ∧ φ.Realize M v (Fin.snoc xs x) V Xs := by
  rw [exLtN_def, SecondOrder.BoundedFormula.realize_not, realize_allLtN]
  simp

end RealizeSimp

end L2

end TauCeti.SecondOrderArithmetic
