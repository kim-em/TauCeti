/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.Closure
import scripts.DocRoles

set_option doc.verso true

/-!
# Alternating quantifier prefixes for arithmetical normal forms

{forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix)}`QuantifierPrefix` represents the
alternating number-quantifier prefix of an arithmetical normal form:
{forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.zero)}`zero` for the
quantifier-free level Δ⁰₀,
{forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`sigma n` for Σ⁰ₙ₊₁,
and {forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`pi n` for Π⁰ₙ₊₁.
Because level zero is represented by a single constructor, there is no redundant polarity bit at
depth zero.

This module provides:
* the hierarchy partial order
  {forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix)}`∀ p q : QuantifierPrefix, p ≤ q ↔ p = q ∨ p.depth < q.depth`
  with least element {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.zero)}`zero`;
* prefix operations
  ({forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.depth)}`depth`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.dual)}`dual`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.ofSigma)}`ofSigma`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.ofPi)}`ofPi`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addExists)}`addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addForall)}`addForall`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.expandExists)}`expandExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.expandForall)}`expandForall`)
  together with a {name}`Primcodable` instance and primitive-recursiveness certificates;
* {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.Eval)}`QuantifierPrefix.Eval`,
  evaluating a prefix on a matrix predicate of variable lists, along with duality, quantifier
  addition with same-polarity contraction
  ({forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.eval_addExists)}`eval_addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.eval_addForall)}`eval_addForall`),
  simultaneous unpairing of conjunctions and disjunctions
  ({forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.eval_and_unpair_iff)}`eval_and_unpair_iff`,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.eval_or_unpair_iff)}`eval_or_unpair_iff`),
  pulling out bound-variable-independent connectives, and dropping dummy variables;
* {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`QuantifierPrefix.IsClass`,
  matching each prefix to the corresponding arithmetical pointclass
  {forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`IsSigma` or
  {forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`IsPi`, together with
  closure under conjunction, disjunction,
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addExists)}`addExists`, and
  {forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addForall)}`addForall`.

## References

* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable

namespace TauCeti.ArithmeticalHierarchy

/-- An alternating number-quantifier prefix for an arithmetical normal form.
{forward (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.zero)}`zero` represents the
quantifier-free level Δ⁰₀,
{forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`sigma n` represents
$`n + 1` alternating quantifiers starting with $`\exists` (Σ⁰ₙ₊₁), and
{forward_lean (ns := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.IsClass)}`pi n` represents
$`n + 1` alternating quantifiers starting with $`\forall` (Π⁰ₙ₊₁). -/
inductive QuantifierPrefix : Type
  | zero
  | sigma (n : ℕ)
  | pi (n : ℕ)
  deriving DecidableEq

namespace QuantifierPrefix

/-! ### Prefix operations and hierarchy order -/

/-- The number of alternating quantifiers in a prefix. -/
def depth : QuantifierPrefix → ℕ
  | .zero => 0
  | .sigma n => n + 1
  | .pi n => n + 1

/-- The quantifier-free prefix has depth zero. -/
@[simp]
theorem depth_zero : depth .zero = 0 := (rfl)

/-- An existential prefix {lean}`sigma n` has depth $`n + 1`. -/
@[simp]
theorem depth_sigma (n : ℕ) : depth (.sigma n) = n + 1 := (rfl)

/-- A universal prefix {lean}`pi n` has depth $`n + 1`. -/
@[simp]
theorem depth_pi (n : ℕ) : depth (.pi n) = n + 1 := (rfl)

/-- A prefix has depth zero if and only if it is {name}`zero`. -/
@[simp]
theorem depth_eq_zero {p : QuantifierPrefix} : p.depth = 0 ↔ p = .zero := by
  cases p <;> simp

/-- Dualize a quantifier prefix by exchanging $`\exists` and $`\forall` throughout. -/
def dual : QuantifierPrefix → QuantifierPrefix
  | .zero => .zero
  | .sigma n => .pi n
  | .pi n => .sigma n

/-- Dualizing the quantifier-free prefix fixes it. -/
@[simp]
theorem dual_zero : dual .zero = .zero := (rfl)

/-- Dualizing {lean}`sigma n` yields {lean}`pi n`. -/
@[simp]
theorem dual_sigma (n : ℕ) : dual (.sigma n) = .pi n := (rfl)

/-- Dualizing {lean}`pi n` yields {lean}`sigma n`. -/
@[simp]
theorem dual_pi (n : ℕ) : dual (.pi n) = .sigma n := (rfl)

/-- Dualization is an involution. -/
@[simp]
theorem dual_dual (p : QuantifierPrefix) : p.dual.dual = p := by
  cases p <;> rfl

/-- Dualization preserves quantifier depth. -/
@[simp]
theorem depth_dual (p : QuantifierPrefix) : p.dual.depth = p.depth := by
  cases p <;> rfl

/-- Dualization is injective. -/
theorem dual_injective : Function.Injective dual :=
  Function.LeftInverse.injective dual_dual

/-- The prefix representing Σ⁰ₙ (with $`0 \mapsto` {name}`zero` and
$`n + 1 \mapsto \operatorname{sigma}(n)`). -/
def ofSigma : ℕ → QuantifierPrefix
  | 0 => .zero
  | n + 1 => .sigma n

/-- The prefix representing Π⁰ₙ (with $`0 \mapsto` {name}`zero` and $`n + 1 \mapsto pi n`). -/
def ofPi : ℕ → QuantifierPrefix
  | 0 => .zero
  | n + 1 => .pi n

/-- {lean}`ofSigma 0` is {name}`zero`. -/
@[simp]
theorem ofSigma_zero : ofSigma 0 = .zero := (rfl)

/-- {lean}`ofSigma (n + 1)` is {lean}`sigma n`. -/
@[simp]
theorem ofSigma_succ (n : ℕ) : ofSigma (n + 1) = .sigma n := (rfl)

/-- {lean}`ofPi 0` is {name}`zero`. -/
@[simp]
theorem ofPi_zero : ofPi 0 = .zero := (rfl)

/-- {lean}`ofPi (n + 1)` is {lean}`pi n`. -/
@[simp]
theorem ofPi_succ (n : ℕ) : ofPi (n + 1) = .pi n := (rfl)

/-- {lean}`ofSigma n` has depth {lean}`n`. -/
@[simp]
theorem depth_ofSigma (n : ℕ) : (ofSigma n).depth = n := by
  cases n <;> rfl

/-- {lean}`ofPi n` has depth {lean}`n`. -/
@[simp]
theorem depth_ofPi (n : ℕ) : (ofPi n).depth = n := by
  cases n <;> rfl

/-- Dualizing {lean}`ofSigma n` produces {lean}`ofPi n`. -/
@[simp]
theorem dual_ofSigma (n : ℕ) : (ofSigma n).dual = ofPi n := by
  cases n <;> rfl

/-- Dualizing {lean}`ofPi n` produces {lean}`ofSigma n`. -/
@[simp]
theorem dual_ofPi (n : ℕ) : (ofPi n).dual = ofSigma n := by
  cases n <;> rfl

/-- The resulting prefix when prepending an existential quantifier, contracting with a leading
existential block if present. -/
def addExists : QuantifierPrefix → QuantifierPrefix
  | .zero => .sigma 0
  | .sigma n => .sigma n
  | .pi n => .sigma (n + 1)

/-- The resulting prefix when prepending a universal quantifier, contracting with a leading
universal block if present. -/
def addForall : QuantifierPrefix → QuantifierPrefix
  | .zero => .pi 0
  | .sigma n => .pi (n + 1)
  | .pi n => .pi n

/-- Prepending $`\exists` to {name}`zero` gives {lean}`sigma 0`. -/
@[simp]
theorem addExists_zero : addExists .zero = .sigma 0 := (rfl)

/-- Prepending $`\exists` to {lean}`sigma n` contracts to {lean}`sigma n`. -/
@[simp]
theorem addExists_sigma (n : ℕ) : addExists (.sigma n) = .sigma n := (rfl)

/-- Prepending $`\exists` to {lean}`pi n` alternates to {lean}`sigma (n + 1)`. -/
@[simp]
theorem addExists_pi (n : ℕ) : addExists (.pi n) = .sigma (n + 1) := (rfl)

/-- Prepending $`\forall` to {name}`zero` gives {lean}`pi 0`. -/
@[simp]
theorem addForall_zero : addForall .zero = .pi 0 := (rfl)

/-- Prepending $`\forall` to {lean}`sigma n` alternates to {lean}`pi (n + 1)`. -/
@[simp]
theorem addForall_sigma (n : ℕ) : addForall (.sigma n) = .pi (n + 1) := (rfl)

/-- Prepending $`\forall` to {lean}`pi n` contracts to {lean}`pi n`. -/
@[simp]
theorem addForall_pi (n : ℕ) : addForall (.pi n) = .pi n := (rfl)

/-- Dualizing {name}`addExists` yields {name}`addForall` on the dual prefix. -/
@[simp]
theorem dual_addExists (p : QuantifierPrefix) : p.addExists.dual = p.dual.addForall := by
  cases p <;> rfl

/-- Dualizing {name}`addForall` yields {name}`addExists` on the dual prefix. -/
@[simp]
theorem dual_addForall (p : QuantifierPrefix) : p.addForall.dual = p.dual.addExists := by
  cases p <;> rfl

/-- Adapt a variable list from {name}`addExists` of $`p` to $`p` with one extra free variable: when
$`p = \operatorname{sigma}(n)`, the outermost bound variable (at index $`n`) is unpaired into two
variables to undo same-polarity contraction; otherwise the list is unchanged. -/
def expandExists : QuantifierPrefix → List ℕ → List ℕ
  | .zero, l => l
  | .sigma n, l =>
    match l.drop n with
    | [] => l
    | w :: rest => l.take n ++ w.unpair.1 :: w.unpair.2 :: rest
  | .pi _, l => l

/-- Adapt a variable list from {lean}`p.addForall` to {lean}`p` with one extra free variable: when
$`p = \operatorname{pi}(n)`, the outermost bound variable (at index $`n`) is unpaired into two
variables to undo same-polarity contraction; otherwise the list is unchanged. -/
def expandForall (p : QuantifierPrefix) (l : List ℕ) : List ℕ :=
  p.dual.expandExists l

/-- {name}`expandExists` leaves variable lists unchanged at depth zero. -/
@[simp]
theorem expandExists_zero (l : List ℕ) : expandExists .zero l = l := (rfl)

/-- {name}`expandExists` leaves variable lists unchanged for universal prefixes. -/
@[simp]
theorem expandExists_pi (n : ℕ) (l : List ℕ) : expandExists (.pi n) l = l := (rfl)

/-- On an existential prefix {lean}`sigma n`, {name}`expandExists` unpairs the element at index
{lean}`n`. -/
theorem expandExists_sigma_append {n : ℕ} {bs xs : List ℕ} {w : ℕ} (hbs : bs.length = n) :
    expandExists (.sigma n) (bs ++ w :: xs) = bs ++ w.unpair.1 :: w.unpair.2 :: xs := by
  simp [expandExists, hbs]

/-- On an existential prefix {lean}`sigma n`, {name}`expandExists` leaves lists of length at most
{lean}`n` unchanged. -/
theorem expandExists_sigma_of_length_le {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) :
    expandExists (.sigma n) l = l := by
  simp [expandExists, List.drop_eq_nil_of_le hl]

/-- {name}`expandForall` leaves variable lists unchanged at depth zero. -/
@[simp]
theorem expandForall_zero (l : List ℕ) : expandForall .zero l = l := (rfl)

/-- {name}`expandForall` leaves variable lists unchanged for existential prefixes. -/
@[simp]
theorem expandForall_sigma (n : ℕ) (l : List ℕ) : expandForall (.sigma n) l = l := (rfl)

/-- On a universal prefix {lean}`pi n`, {name}`expandForall` unpairs the element at index {lean}`n`.
-/
theorem expandForall_pi_append {n : ℕ} {bs xs : List ℕ} {w : ℕ} (hbs : bs.length = n) :
    expandForall (.pi n) (bs ++ w :: xs) = bs ++ w.unpair.1 :: w.unpair.2 :: xs :=
  expandExists_sigma_append hbs

/-- On a universal prefix {lean}`pi n`, {name}`expandForall` leaves lists of length at most
{lean}`n` unchanged. -/
theorem expandForall_pi_of_length_le {n : ℕ} {l : List ℕ} (hl : l.length ≤ n) :
    expandForall (.pi n) l = l :=
  expandExists_sigma_of_length_le hl

/-- Dualizing the prefix exchanges {name}`expandExists` with {name}`expandForall`. -/
@[simp]
theorem expandExists_dual (p : QuantifierPrefix) (l : List ℕ) :
    p.dual.expandExists l = p.expandForall l := (rfl)

/-- Dualizing the prefix exchanges {name}`expandForall` with {name}`expandExists`. -/
@[simp]
theorem expandForall_dual (p : QuantifierPrefix) (l : List ℕ) :
    p.dual.expandForall l = p.expandExists l := by
  cases p <;> rfl

/-- Length relation for {name}`expandExists` on lists containing at least {lean}`p.addExists.depth`
variables. -/
theorem length_expandExists {p : QuantifierPrefix} {l : List ℕ}
    (hl : p.addExists.depth ≤ l.length) :
    (p.expandExists l).length + p.addExists.depth = l.length + p.depth + 1 := by
  cases p with
  | zero => simp
  | pi n => simp [Nat.add_assoc]
  | sigma n =>
    simp only [addExists_sigma, depth_sigma] at hl ⊢
    have hlt : n < l.length := Nat.lt_of_succ_le hl
    have hdrop : l.drop n = l[n] :: l.drop (n + 1) := List.drop_eq_getElem_cons hlt
    have hlen : (expandExists (.sigma n) l).length = l.length + 1 := by
      simp only [expandExists, hdrop, List.length_append, List.length_take, List.length_cons,
        List.length_drop]
      omega
    omega

/-- Length relation for {name}`expandForall` on lists containing at least {lean}`p.addForall.depth`
variables. -/
theorem length_expandForall {p : QuantifierPrefix} {l : List ℕ}
    (hl : p.addForall.depth ≤ l.length) :
    (p.expandForall l).length + p.addForall.depth = l.length + p.depth + 1 := by
  have hl' : p.dual.addExists.depth ≤ l.length := by
    simpa [← dual_addForall] using hl
  simpa [← dual_addForall] using length_expandExists hl'

/-- Hierarchy inclusion order on quantifier prefixes: $`p \le q` holds when $`p = q` or
$`\operatorname{depth}(p) < \operatorname{depth}(q)`. At each positive depth $`n + 1`,
{forward_lean}`sigma n` and {forward_lean}`pi n` are incomparable. -/
instance : PartialOrder QuantifierPrefix where
  le p q := p = q ∨ p.depth < q.depth
  lt p q := p.depth < q.depth
  le_refl _ := Or.inl rfl
  le_trans _ _ _ hpq hqr := by
    rcases hpq with rfl | hpq
    · exact hqr
    · rcases hqr with rfl | hqr
      · exact Or.inr hpq
      · exact Or.inr (hpq.trans hqr)
  lt_iff_le_not_ge _ _ := by
    constructor
    · intro h
      refine ⟨Or.inr h, ?_⟩
      rintro (rfl | h')
      · exact Nat.lt_irrefl _ h
      · exact Nat.lt_asymm h h'
    · rintro ⟨rfl | h, hng⟩
      · exact (hng (Or.inl rfl)).elim
      · exact h
  le_antisymm _ _ hpq hqp := by
    rcases hpq with rfl | hpq
    · rfl
    · rcases hqp with rfl | hqp
      · rfl
      · exact (Nat.lt_asymm hpq hqp).elim

/-- Decidability of the hierarchy order on quantifier prefixes. -/
instance : DecidableLE QuantifierPrefix := fun p q =>
  inferInstanceAs (Decidable (p = q ∨ p.depth < q.depth))

/-- Decidability of the strict hierarchy order on quantifier prefixes. -/
instance : DecidableLT QuantifierPrefix := fun p q =>
  inferInstanceAs (Decidable (p.depth < q.depth))

/-- Characterization of the hierarchy order on prefixes. -/
theorem le_iff {p q : QuantifierPrefix} : p ≤ q ↔ p = q ∨ p.depth < q.depth := (Iff.rfl)

/-- Strict order on prefixes is strict inequality of depth. -/
theorem lt_iff {p q : QuantifierPrefix} : p < q ↔ p.depth < q.depth := (Iff.rfl)

/-- The quantifier-free prefix {name}`zero` is the least element of the hierarchy order. -/
instance : OrderBot QuantifierPrefix where
  bot := .zero
  bot_le p := by
    cases p
    · exact le_iff.2 (Or.inl rfl)
    · exact le_iff.2 (Or.inr (Nat.zero_lt_succ _))
    · exact le_iff.2 (Or.inr (Nat.zero_lt_succ _))

/-- The bottom prefix is {name}`zero`. -/
@[simp]
theorem bot_eq_zero : (⊥ : QuantifierPrefix) = .zero := (rfl)

/-- Hierarchy inclusion implies depth inequality. -/
theorem depth_mono {p q : QuantifierPrefix} (h : p ≤ q) : p.depth ≤ q.depth := by
  rcases le_iff.1 h with rfl | h
  · exact le_rfl
  · exact h.le

/-- Dualization preserves and reflects the hierarchy order. -/
@[simp]
theorem dual_le_dual_iff {p q : QuantifierPrefix} : p.dual ≤ q.dual ↔ p ≤ q := by
  simp only [le_iff, dual_injective.eq_iff, depth_dual]

/-- Dualization preserves and reflects the strict hierarchy order. -/
@[simp]
theorem dual_lt_dual_iff {p q : QuantifierPrefix} : p.dual < q.dual ↔ p < q := by
  simp only [lt_iff, depth_dual]

/-- Adding an existential quantifier moves up (or stays) in the hierarchy order. -/
theorem le_addExists (p : QuantifierPrefix) : p ≤ p.addExists := by
  cases p <;> simp [le_iff]

/-- Adding a universal quantifier moves up (or stays) in the hierarchy order. -/
theorem le_addForall (p : QuantifierPrefix) : p ≤ p.addForall := by
  cases p <;> simp [le_iff]

/-! ### Encoding and primitive recursiveness -/

/-- Equivalence encoding quantifier prefixes as {lean}`Unit ⊕ (ℕ ⊕ ℕ)`. -/
def equivSum : QuantifierPrefix ≃ Unit ⊕ (ℕ ⊕ ℕ) where
  toFun
    | .zero => Sum.inl ()
    | .sigma n => Sum.inr (Sum.inl n)
    | .pi n => Sum.inr (Sum.inr n)
  invFun
    | Sum.inl () => .zero
    | Sum.inr (Sum.inl n) => .sigma n
    | Sum.inr (Sum.inr n) => .pi n
  left_inv p := by cases p <;> rfl
  right_inv s := by rcases s with ⟨⟩ | (n | n) <;> rfl

/-- Quantifier prefixes are primitive-codable via {name}`equivSum`. -/
instance : Primcodable QuantifierPrefix :=
  Primcodable.ofEquiv (Unit ⊕ (ℕ ⊕ ℕ)) equivSum

/-- {name}`equivSum` on {name}`zero`. -/
@[simp]
theorem equivSum_zero : equivSum .zero = Sum.inl () := (rfl)

/-- {name}`equivSum` on {lean}`sigma n`. -/
@[simp]
theorem equivSum_sigma (n : ℕ) : equivSum (.sigma n) = Sum.inr (Sum.inl n) := (rfl)

/-- {name}`equivSum` on {lean}`pi n`. -/
@[simp]
theorem equivSum_pi (n : ℕ) : equivSum (.pi n) = Sum.inr (Sum.inr n) := (rfl)

/-- {lean}`equivSum.symm` on {lean}`Sum.inl ()`. -/
@[simp]
theorem equivSum_symm_inl : equivSum.symm (Sum.inl ()) = .zero := (rfl)

/-- {lean}`equivSum.symm` on {lean}`Sum.inr (Sum.inl n)`. -/
@[simp]
theorem equivSum_symm_inr_inl (n : ℕ) : equivSum.symm (Sum.inr (Sum.inl n)) = .sigma n := (rfl)

/-- {lean}`equivSum.symm` on {lean}`Sum.inr (Sum.inr n)`. -/
@[simp]
theorem equivSum_symm_inr_inr (n : ℕ) : equivSum.symm (Sum.inr (Sum.inr n)) = .pi n := (rfl)

/-- Constructing {forward_lean}`sigma n` is primitive recursive. -/
theorem primrec_sigma : Primrec sigma :=
  (Primrec.of_equiv_symm (e := equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInl)

/-- Constructing {forward_lean}`pi n` is primitive recursive. -/
theorem primrec_pi : Primrec pi :=
  (Primrec.of_equiv_symm (e := equivSum)).comp
    (Primrec.sumInr.comp Primrec.sumInr)

/-- Case analysis on a quantifier prefix is primitive recursive. -/
theorem primrec_casesOn {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → QuantifierPrefix} {z : α → β} {fs fp : α → ℕ → β}
    (hp : Primrec p) (hz : Primrec z) (hfs : Primrec₂ fs) (hfp : Primrec₂ fp) :
    Primrec fun a => QuantifierPrefix.casesOn (motive := fun _ => β) (p a)
      (z a) (fs a) (fp a) := by
  have h := Primrec.sumCasesOn ((Primrec.of_equiv (e := equivSum)).comp hp)
    (hz.comp Primrec.fst).to₂
    (Primrec.sumCasesOn Primrec.snd
      (hfs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      (hfp.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact h.of_eq fun a => by cases p a <;> rfl

/-- Prefix depth is primitive recursive. -/
theorem primrec_depth : Primrec depth :=
  (primrec_casesOn Primrec.id (Primrec.const 0)
    (Primrec.succ.comp Primrec.snd).to₂ (Primrec.succ.comp Primrec.snd).to₂).of_eq fun p => by
      cases p <;> rfl

/-- Prefix dualization is primitive recursive. -/
theorem primrec_dual : Primrec dual :=
  (primrec_casesOn Primrec.id (Primrec.const .zero)
    (primrec_pi.comp Primrec.snd).to₂ (primrec_sigma.comp Primrec.snd).to₂).of_eq fun p => by
      cases p <;> rfl

/-- {name}`ofSigma` is primitive recursive. -/
theorem primrec_ofSigma : Primrec ofSigma :=
  (Primrec.nat_casesOn Primrec.id (Primrec.const .zero)
    (primrec_sigma.comp Primrec.snd).to₂).of_eq fun n => by
      cases n <;> rfl

/-- {name}`ofPi` is primitive recursive. -/
theorem primrec_ofPi : Primrec ofPi :=
  (Primrec.nat_casesOn Primrec.id (Primrec.const .zero)
    (primrec_pi.comp Primrec.snd).to₂).of_eq fun n => by
      cases n <;> rfl

/-- {name}`addExists` is primitive recursive. -/
theorem primrec_addExists : Primrec addExists :=
  (primrec_casesOn Primrec.id (Primrec.const (.sigma 0))
    (primrec_sigma.comp Primrec.snd).to₂
    (primrec_sigma.comp (Primrec.succ.comp Primrec.snd)).to₂).of_eq fun p => by
      cases p <;> rfl

/-- {name}`addForall` is primitive recursive. -/
theorem primrec_addForall : Primrec addForall :=
  (primrec_casesOn Primrec.id (Primrec.const (.pi 0))
    (primrec_pi.comp (Primrec.succ.comp Primrec.snd)).to₂
    (primrec_pi.comp Primrec.snd).to₂).of_eq fun p => by
      cases p <;> rfl

/-- {name}`expandExists` is primitive recursive. -/
theorem primrec₂_expandExists : Primrec₂ expandExists := by
  have hsigma :
      Primrec₂ fun (a : QuantifierPrefix × List ℕ) (n : ℕ) =>
        match a.2.drop n with
        | [] => a.2
        | w :: rest => a.2.take n ++ w.unpair.1 :: w.unpair.2 :: rest := by
    refine (Primrec.list_casesOn
      (Primrec.list_drop.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp
        (Primrec.list_take.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.list_cons.comp
          (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
          (Primrec.list_cons.comp
            (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.snd)))
            (Primrec.snd.comp Primrec.snd)))).to₂).to₂.of_eq fun a n => ?_
    cases a.2.drop n <;> rfl
  exact (primrec_casesOn Primrec.fst Primrec.snd hsigma
    (Primrec.snd.comp Primrec.fst).to₂).to₂.of_eq fun p l => by
      cases p <;> rfl

/-- {name}`expandForall` is primitive recursive. -/
theorem primrec₂_expandForall : Primrec₂ expandForall :=
  (primrec₂_expandExists.comp (primrec_dual.comp Primrec.fst) Primrec.snd).to₂

/-! ### Quantifier evaluation on variable lists -/

/-- Evaluate an alternating quantifier prefix on a matrix predicate $`R` of type
{lean}`List ℕ → Prop` and free variable list $`xs`. Each quantifier prepends its bound variable to
the list, so at depth $`d` the matrix receives $`bs \mathbin{++} xs` where
$`\operatorname{length}(bs) = d` lists the bound variables from innermost to outermost. -/
def Eval : QuantifierPrefix → (List ℕ → Prop) → List ℕ → Prop
  | .zero, R, xs => R xs
  | .sigma 0, R, xs => ∃ y, R (y :: xs)
  | .sigma (n + 1), R, xs => ∃ y, Eval (.pi n) R (y :: xs)
  | .pi 0, R, xs => ∀ y, R (y :: xs)
  | .pi (n + 1), R, xs => ∀ y, Eval (.sigma n) R (y :: xs)

/-- Evaluating {name}`zero` applies the matrix directly. -/
@[simp]
theorem eval_zero (R : List ℕ → Prop) (xs : List ℕ) :
    Eval .zero R xs ↔ R xs := by
  rw [Eval]

/-- Evaluating {lean}`sigma 0` adds one existential quantifier. -/
@[simp]
theorem eval_sigma_zero (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.sigma 0) R xs ↔ ∃ y, R (y :: xs) := by
  rw [Eval]

/-- Evaluating {lean}`sigma (n + 1)` peels off the leading existential quantifier. -/
@[simp]
theorem eval_sigma_succ (n : ℕ) (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.sigma (n + 1)) R xs ↔ ∃ y, Eval (.pi n) R (y :: xs) := by
  rw [Eval]

/-- Evaluating {lean}`pi 0` adds one universal quantifier. -/
@[simp]
theorem eval_pi_zero (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.pi 0) R xs ↔ ∀ y, R (y :: xs) := by
  rw [Eval]

/-- Evaluating {lean}`pi (n + 1)` peels off the leading universal quantifier. -/
@[simp]
theorem eval_pi_succ (n : ℕ) (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.pi (n + 1)) R xs ↔ ∀ y, Eval (.sigma n) R (y :: xs) := by
  rw [Eval]

/-- Evaluating {lean}`sigma 0` peels off an existential quantifier over {lean}`Eval .zero`. -/
theorem eval_sigma_zero_iff_exists_eval_zero (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.sigma 0) R xs ↔ ∃ y, Eval .zero R (y :: xs) := by
  simp

/-- Evaluating {lean}`pi 0` peels off a universal quantifier over {lean}`Eval .zero`. -/
theorem eval_pi_zero_iff_forall_eval_zero (R : List ℕ → Prop) (xs : List ℕ) :
    Eval (.pi 0) R xs ↔ ∀ y, Eval .zero R (y :: xs) := by
  simp

-- Simultaneous depth induction for `sigma n` and `pi n`, avoiding repeated mutual inductions.
private theorem eval_sigma_pi_induction (P : QuantifierPrefix → Prop)
    (hs0 : P (.sigma 0)) (hp0 : P (.pi 0))
    (hss : ∀ n, P (.pi n) → P (.sigma (n + 1)))
    (hps : ∀ n, P (.sigma n) → P (.pi (n + 1))) :
    ∀ n, P (.sigma n) ∧ P (.pi n)
  | 0 => ⟨hs0, hp0⟩
  | n + 1 =>
    let ⟨hs, hp⟩ := eval_sigma_pi_induction P hs0 hp0 hss hps n
    ⟨hss n hp, hps n hs⟩

/-- Induction principle following the recursive structure of {name}`Eval`. -/
theorem eval_induction {motive : QuantifierPrefix → Prop}
    (zero : motive .zero) (sigma_zero : motive (.sigma 0)) (pi_zero : motive (.pi 0))
    (sigma_succ : ∀ n, motive (.pi n) → motive (.sigma (n + 1)))
    (pi_succ : ∀ n, motive (.sigma n) → motive (.pi (n + 1)))
    (p : QuantifierPrefix) : motive p := by
  cases p with
  | zero => exact zero
  | sigma n => exact (eval_sigma_pi_induction motive sigma_zero pi_zero sigma_succ pi_succ n).1
  | pi n => exact (eval_sigma_pi_induction motive sigma_zero pi_zero sigma_succ pi_succ n).2

/-- {name}`Eval` applied to {lean}`p`, $`R` and $`xs` depends only on the values of $`R` on lists
$`bs \mathbin{++} xs` with $`\operatorname{length}(bs) = \operatorname{depth}(p)`, even across
distinct free-variable tails. -/
theorem eval_congr_append {p : QuantifierPrefix} {R₁ R₂ : List ℕ → Prop} {xs₁ xs₂ : List ℕ}
    (h : ∀ bs : List ℕ, bs.length = p.depth → (R₁ (bs ++ xs₁) ↔ R₂ (bs ++ xs₂))) :
    p.Eval R₁ xs₁ ↔ p.Eval R₂ xs₂ := by
  induction p using eval_induction generalizing xs₁ xs₂ with
  | zero => simpa using h [] rfl
  | sigma_zero =>
    simp only [eval_sigma_zero]
    exact exists_congr fun y => h [y] rfl
  | pi_zero =>
    simp only [eval_pi_zero]
    exact forall_congr' fun y => h [y] rfl
  | sigma_succ n ih =>
    simp only [eval_sigma_succ]
    refine exists_congr fun y => ih fun bs hbs => ?_
    simpa [List.append_assoc] using h (bs ++ [y]) (by simp [hbs])
  | pi_succ n ih =>
    simp only [eval_pi_succ]
    refine forall_congr' fun y => ih fun bs hbs => ?_
    simpa [List.append_assoc] using h (bs ++ [y]) (by simp [hbs])

/-- {name}`Eval` is extensional in its matrix predicate. -/
theorem eval_congr {p : QuantifierPrefix} {R₁ R₂ : List ℕ → Prop} {xs : List ℕ}
    (h : ∀ l, R₁ l ↔ R₂ l) : p.Eval R₁ xs ↔ p.Eval R₂ xs :=
  eval_congr_append fun bs _ => h (bs ++ xs)

/-- Evaluating a prefix on a constant matrix predicate returns that proposition, since $`\mathbb{N}`
is nonempty. -/
@[simp]
theorem eval_const_iff (p : QuantifierPrefix) (P : Prop) (xs : List ℕ) :
    p.Eval (fun _ => P) xs ↔ P := by
  induction p using eval_induction generalizing xs with
  | zero => simp
  | sigma_zero => simp
  | pi_zero => simp
  | sigma_succ n ih => simp [ih]
  | pi_succ n ih => simp [ih]

/-- Negating an evaluated prefix dualizes the prefix and negates the matrix. -/
theorem not_eval_iff (p : QuantifierPrefix) (R : List ℕ → Prop) (xs : List ℕ) :
    ¬p.Eval R xs ↔ p.dual.Eval (fun l => ¬R l) xs := by
  induction p using eval_induction generalizing xs with
  | zero => simp
  | sigma_zero => simp
  | pi_zero => simp
  | sigma_succ n ih => simp [ih]
  | pi_succ n ih => simp [ih]

/-- A proposition independent of the bound variables pulls out of any quantifier prefix under
conjunction, since $`\mathbb{N}` is nonempty. -/
@[simp]
theorem eval_and_const_iff (p : QuantifierPrefix) (P : Prop) (R : List ℕ → Prop) (xs : List ℕ) :
    p.Eval (fun l => P ∧ R l) xs ↔ P ∧ p.Eval R xs := by
  induction p using eval_induction generalizing xs with
  | zero => simp
  | sigma_zero => simp [exists_and_left]
  | pi_zero =>
    simp only [eval_pi_zero]
    exact ⟨fun h => ⟨(h 0).1, fun y => (h y).2⟩, fun ⟨hP, hR⟩ y => ⟨hP, hR y⟩⟩
  | sigma_succ n ih =>
    simp [ih, exists_and_left]
  | pi_succ n ih =>
    simp only [eval_pi_succ, ih]
    exact ⟨fun h => ⟨(h 0).1, fun y => (h y).2⟩, fun ⟨hP, hR⟩ y => ⟨hP, hR y⟩⟩

/-- A proposition independent of the bound variables pulls out of any quantifier prefix under
disjunction. -/
@[simp]
theorem eval_or_const_iff (p : QuantifierPrefix) (P : Prop) (R : List ℕ → Prop) (xs : List ℕ) :
    p.Eval (fun l => P ∨ R l) xs ↔ P ∨ p.Eval R xs := by
  classical
  have h := eval_and_const_iff p.dual (¬P) (fun l => ¬R l) xs
  simp only [← not_or, ← not_eval_iff] at h
  exact not_iff_not.1 h

/-- A premise independent of the bound variables pulls out of any quantifier prefix under
implication. -/
@[simp]
theorem eval_imp_const_iff (p : QuantifierPrefix) (P : Prop) (R : List ℕ → Prop) (xs : List ℕ) :
    p.Eval (fun l => P → R l) xs ↔ (P → p.Eval R xs) := by
  classical
  simp [imp_iff_not_or]

/-- Evaluating a prefix on a matrix that drops all {lean}`p.depth` bound variables reduces to the
underlying predicate on {lean}`xs`. -/
@[simp]
theorem eval_drop_iff (p : QuantifierPrefix) (R : List ℕ → Prop) (xs : List ℕ) :
    p.Eval (fun l => R (l.drop p.depth)) xs ↔ R xs :=
  (eval_congr_append fun bs hbs => by simp [hbs]).trans (eval_const_iff p (R xs) xs)

/-- Semantic characterization of {name}`addExists`: evaluating {lean}`p.addExists` on a matrix
adapted by {lean}`p.expandExists` prepends an existential quantifier to {lean}`p.Eval`, contracting
with a leading existential block when $`p = \operatorname{sigma}(n)`. -/
@[simp]
theorem eval_addExists (p : QuantifierPrefix) (R : List ℕ → Prop) (xs : List ℕ) :
    p.addExists.Eval (fun l => R (p.expandExists l)) xs ↔ ∃ y, p.Eval R (y :: xs) := by
  cases p with
  | zero => simp
  | pi n => simp
  | sigma n =>
    cases n with
    | zero =>
      simp only [addExists_sigma, eval_sigma_zero]
      have h : ∀ w : ℕ, expandExists (.sigma 0) (w :: xs) = w.unpair.1 :: w.unpair.2 :: xs :=
        fun w => expandExists_sigma_append (bs := []) rfl
      simp only [h]
      rw [Nat.pairEquiv.symm.exists_congr_left]
      simpa using (exists_comm (p := fun y₀ y => R (y₀ :: y :: xs)))
    | succ n =>
      simp only [addExists_sigma, eval_sigma_succ]
      have h (w : ℕ) :
          Eval (.pi n) (fun l => R (expandExists (.sigma (n + 1)) l)) (w :: xs) ↔
            Eval (.pi n) R (w.unpair.1 :: w.unpair.2 :: xs) :=
        eval_congr_append fun bs hbs => by
          rw [expandExists_sigma_append (by simpa using hbs)]
      refine (exists_congr h).trans ?_
      rw [Nat.pairEquiv.symm.exists_congr_left]
      simpa using (exists_comm (p := fun y₀ y => Eval (.pi n) R (y₀ :: y :: xs)))

/-- Semantic characterization of {name}`addForall`: evaluating {lean}`p.addForall` on a matrix
adapted by {lean}`p.expandForall` prepends a universal quantifier to {lean}`p.Eval`, contracting
with a leading universal block when $`p = \operatorname{pi}(n)`. -/
@[simp]
theorem eval_addForall (p : QuantifierPrefix) (R : List ℕ → Prop) (xs : List ℕ) :
    p.addForall.Eval (fun l => R (p.expandForall l)) xs ↔ ∀ y, p.Eval R (y :: xs) := by
  classical
  have h := eval_addExists p.dual (fun l => ¬R l) xs
  rw [← dual_addForall, ← not_eval_iff] at h
  simpa [← not_eval_iff] using h.not

-- Inductive step for `eval_and_unpair_iff`, peeling off the outermost paired variable `y`.
private theorem eval_and_unpair_step (q : QuantifierPrefix) (R₁ R₂ : List ℕ → Prop)
    (xs₁ xs₂ xs : List ℕ) (y : ℕ)
    (ih :
      q.Eval (fun l =>
        R₁ ((l.take q.depth).map (fun z => z.unpair.1) ++ (y.unpair.1 :: xs₁)) ∧
        R₂ ((l.take q.depth).map (fun z => z.unpair.2) ++ (y.unpair.2 :: xs₂))) (y :: xs) ↔
      q.Eval R₁ (y.unpair.1 :: xs₁) ∧ q.Eval R₂ (y.unpair.2 :: xs₂)) :
    q.Eval (fun l =>
      R₁ ((l.take (q.depth + 1)).map (fun z => z.unpair.1) ++ xs₁) ∧
      R₂ ((l.take (q.depth + 1)).map (fun z => z.unpair.2) ++ xs₂)) (y :: xs) ↔
    q.Eval R₁ (y.unpair.1 :: xs₁) ∧ q.Eval R₂ (y.unpair.2 :: xs₂) := by
  refine (eval_congr_append fun bs hbs => ?_).trans ih
  have htake (f : ℕ → ℕ) :
      ((bs ++ y :: xs).take (q.depth + 1)).map f = bs.map f ++ [f y] := by
    rw [← hbs, List.take_append, List.take_of_length_le (Nat.le_succ _)]
    simp
  simp [htake, List.take_left' hbs]

/-- Simultaneous unpairing of bound variables distributes any quantifier prefix over conjunction
of two matrices. -/
theorem eval_and_unpair_iff (p : QuantifierPrefix) (R₁ R₂ : List ℕ → Prop)
    (xs₁ xs₂ xs : List ℕ) :
    p.Eval (fun l =>
      R₁ ((l.take p.depth).map (fun y => y.unpair.1) ++ xs₁) ∧
      R₂ ((l.take p.depth).map (fun y => y.unpair.2) ++ xs₂)) xs ↔
    p.Eval R₁ xs₁ ∧ p.Eval R₂ xs₂ := by
  induction p using eval_induction generalizing xs₁ xs₂ xs with
  | zero => simp
  | sigma_zero =>
    simp only [eval_sigma_zero, depth_sigma, Nat.zero_add,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.singleton_append]
    rw [Nat.pairEquiv.symm.exists_congr_left]
    simp [exists_and_left, exists_and_right]
  | pi_zero =>
    simp only [eval_pi_zero, depth_pi, Nat.zero_add,
      List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.singleton_append]
    rw [Nat.pairEquiv.symm.forall_congr_left]
    simp [forall_and]
  | sigma_succ n ih =>
    simp only [eval_sigma_succ, depth_sigma]
    have hstep (y : ℕ) :=
      eval_and_unpair_step (.pi n) R₁ R₂ xs₁ xs₂ xs y
        (ih (y.unpair.1 :: xs₁) (y.unpair.2 :: xs₂) (y :: xs))
    simp only [depth_pi] at hstep
    refine (exists_congr hstep).trans ?_
    rw [Nat.pairEquiv.symm.exists_congr_left]
    simp [exists_and_left, exists_and_right]
  | pi_succ n ih =>
    simp only [eval_pi_succ, depth_pi]
    have hstep (y : ℕ) :=
      eval_and_unpair_step (.sigma n) R₁ R₂ xs₁ xs₂ xs y
        (ih (y.unpair.1 :: xs₁) (y.unpair.2 :: xs₂) (y :: xs))
    simp only [depth_sigma] at hstep
    refine (forall_congr' hstep).trans ?_
    rw [Nat.pairEquiv.symm.forall_congr_left]
    simp [forall_and]

/-- Simultaneous unpairing of bound variables distributes any quantifier prefix over disjunction
of two matrices. -/
theorem eval_or_unpair_iff (p : QuantifierPrefix) (R₁ R₂ : List ℕ → Prop)
    (xs₁ xs₂ xs : List ℕ) :
    p.Eval (fun l =>
      R₁ ((l.take p.depth).map (fun y => y.unpair.1) ++ xs₁) ∨
      R₂ ((l.take p.depth).map (fun y => y.unpair.2) ++ xs₂)) xs ↔
    p.Eval R₁ xs₁ ∨ p.Eval R₂ xs₂ := by
  classical
  have h := eval_and_unpair_iff p.dual (fun l => ¬R₁ l) (fun l => ¬R₂ l) xs₁ xs₂ xs
  simp only [depth_dual, ← not_or, ← not_eval_iff] at h
  exact not_iff_not.1 h

/-! ### Associated arithmetical pointclasses -/

/-- The arithmetical pointclass named by a quantifier prefix relative to {lean}`Z`: {name}`zero`
$`\mapsto` {lean}`IsSigma Z 0 (α := α)`,
$`\operatorname{sigma}(n) \mapsto \operatorname{IsSigma}(Z, n + 1)`,
$`\operatorname{pi}(n) \mapsto \operatorname{IsPi}(Z, n + 1)`. -/
def IsClass (Z : Set ℕ) : QuantifierPrefix → {α : Type*} → [Primcodable α] → (α → Prop) → Prop
  | .zero, _, _, P => IsSigma Z 0 P
  | .sigma n, _, _, P => IsSigma Z (n + 1) P
  | .pi n, _, _, P => IsPi Z (n + 1) P

/-- {name}`zero` names the quantifier-free class Σ⁰₀. -/
@[simp]
theorem isClass_zero {Z : Set ℕ} {α : Type*} [Primcodable α] {P : α → Prop} :
    IsClass Z .zero P ↔ IsSigma Z 0 P := (Iff.rfl)

/-- {lean}`sigma n` names Σ⁰ₙ₊₁. -/
@[simp]
theorem isClass_sigma {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {P : α → Prop} :
    IsClass Z (.sigma n) P ↔ IsSigma Z (n + 1) P := (Iff.rfl)

/-- {lean}`pi n` names Π⁰ₙ₊₁. -/
@[simp]
theorem isClass_pi {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {P : α → Prop} :
    IsClass Z (.pi n) P ↔ IsPi Z (n + 1) P := (Iff.rfl)

/-- {lean}`ofSigma n` names Σ⁰ₙ for every {lean}`n`. -/
@[simp]
theorem isClass_ofSigma {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {P : α → Prop} :
    IsClass Z (ofSigma n) P ↔ IsSigma Z n P := by
  cases n with
  | zero => rw [ofSigma_zero, isClass_zero]
  | succ n => rw [ofSigma_succ, isClass_sigma]

/-- {lean}`ofPi n` names Π⁰ₙ for every {lean}`n`. -/
@[simp]
theorem isClass_ofPi {Z : Set ℕ} {n : ℕ} {α : Type*} [Primcodable α] {P : α → Prop} :
    IsClass Z (ofPi n) P ↔ IsPi Z n P := by
  cases n with
  | zero => rw [ofPi_zero, isClass_zero, isPi_zero_iff]
  | succ n => rw [ofPi_succ, isClass_pi]

/-- Pointclass membership depends only on the extension of the predicate. -/
theorem IsClass.of_eq {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {P Q : α → Prop} (h : p.IsClass Z P) (hPQ : ∀ x, P x ↔ Q x) : p.IsClass Z Q := by
  cases p with
  | zero => exact isClass_zero.2 (IsSigma.of_eq (isClass_zero.1 h) hPQ)
  | sigma _ => exact isClass_sigma.2 (IsSigma.of_eq (isClass_sigma.1 h) hPQ)
  | pi _ => exact isClass_pi.2 (IsPi.of_eq (isClass_pi.1 h) hPQ)

/-- Every prefix pointclass is closed under {lean}`Z`-computable changes of parameters. -/
theorem IsClass.preimage {Z : Set ℕ} {p : QuantifierPrefix} {α β : Type*}
    [Primcodable α] [Primcodable β] {P : α → Prop} (h : p.IsClass Z P)
    {f : β → α} (hf : ComputableIn {Z.oracle} f) : p.IsClass Z (fun x => P (f x)) := by
  cases p with
  | zero => exact isClass_zero.2 (IsSigma.preimage (isClass_zero.1 h) hf)
  | sigma _ => exact isClass_sigma.2 (IsSigma.preimage (isClass_sigma.1 h) hf)
  | pi _ => exact isClass_pi.2 (IsPi.preimage (isClass_pi.1 h) hf)

/-- Complementation dualizes the prefix pointclass. -/
@[simp]
theorem isClass_not_iff {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {P : α → Prop} : p.IsClass Z (fun x => ¬P x) ↔ p.dual.IsClass Z P := by
  cases p with
  | zero => simp only [dual_zero, isClass_zero, isSigma_not_iff, isPi_zero_iff]
  | sigma _ => rw [dual_sigma, isClass_sigma, isClass_pi, isSigma_not_iff]
  | pi _ => rw [dual_pi, isClass_pi, isClass_sigma, isPi_not_iff]

/-- Every prefix pointclass is closed under conjunction. -/
theorem IsClass.and {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {P Q : α → Prop} (hP : p.IsClass Z P) (hQ : p.IsClass Z Q) :
    p.IsClass Z (fun x => P x ∧ Q x) := by
  cases p with
  | zero => exact isClass_zero.2 (IsSigma.and (isClass_zero.1 hP) (isClass_zero.1 hQ))
  | sigma _ => exact isClass_sigma.2 (IsSigma.and (isClass_sigma.1 hP) (isClass_sigma.1 hQ))
  | pi _ => exact isClass_pi.2 (IsPi.and (isClass_pi.1 hP) (isClass_pi.1 hQ))

/-- Every prefix pointclass is closed under disjunction. -/
theorem IsClass.or {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {P Q : α → Prop} (hP : p.IsClass Z P) (hQ : p.IsClass Z Q) :
    p.IsClass Z (fun x => P x ∨ Q x) := by
  cases p with
  | zero => exact isClass_zero.2 (IsSigma.or (isClass_zero.1 hP) (isClass_zero.1 hQ))
  | sigma _ => exact isClass_sigma.2 (IsSigma.or (isClass_sigma.1 hP) (isClass_sigma.1 hQ))
  | pi _ => exact isClass_pi.2 (IsPi.or (isClass_pi.1 hP) (isClass_pi.1 hQ))

/-- Hierarchy order on prefixes corresponds to inclusion of arithmetical pointclasses. -/
theorem IsClass.mono {Z : Set ℕ} {p q : QuantifierPrefix} {α : Type*} [Primcodable α]
    {P : α → Prop} (h : p.IsClass Z P) (hpq : p ≤ q) : q.IsClass Z P := by
  rcases le_iff.1 hpq with rfl | hlt
  · exact h
  · have hdep : p.depth + 1 ≤ q.depth := hlt
    cases p with
    | zero =>
      rw [isClass_zero] at h
      cases q with
      | zero => exact isClass_zero.2 h
      | sigma _ => exact isClass_sigma.2 (h.of_le (Nat.zero_le _))
      | pi _ => exact isClass_pi.2 ((isPi_zero_iff.2 h).of_le (Nat.zero_le _))
    | sigma _ =>
      rw [isClass_sigma] at h
      cases q with
      | zero => exact (Nat.not_lt_zero _ hlt).elim
      | sigma _ =>
        simp only [depth_sigma] at hlt
        exact isClass_sigma.2 (h.of_le hlt.le)
      | pi _ =>
        simp only [depth_sigma, depth_pi] at hdep
        exact isClass_pi.2 (h.pi_succ.of_le hdep)
    | pi _ =>
      rw [isClass_pi] at h
      cases q with
      | zero => exact (Nat.not_lt_zero _ hlt).elim
      | sigma _ =>
        simp only [depth_sigma, depth_pi] at hdep
        exact isClass_sigma.2 (h.sigma_succ.of_le hdep)
      | pi _ =>
        simp only [depth_pi] at hlt
        exact isClass_pi.2 (h.of_le hlt.le)

/-- Adding an existential number quantifier lands in {lean}`p.addExists.IsClass Z (α := α)`,
contracting with a leading existential block when {lean}`p` is already existential. -/
theorem IsClass.exists_nat {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {R : α × ℕ → Prop} (h : p.IsClass Z R) :
    p.addExists.IsClass Z (fun x => ∃ y, R (x, y)) := by
  cases p with
  | zero =>
    rw [addExists_zero, isClass_sigma]
    exact isSigma_succ_iff.2 ⟨R, isPi_zero_iff.2 (isClass_zero.1 h), fun _ => Iff.rfl⟩
  | sigma _ =>
    rw [addExists_sigma, isClass_sigma]
    exact IsSigma.exists_nat (isClass_sigma.1 h)
  | pi _ =>
    rw [addExists_pi, isClass_sigma]
    exact isSigma_succ_iff.2 ⟨R, isClass_pi.1 h, fun _ => Iff.rfl⟩

/-- Adding a universal number quantifier lands in {lean}`p.addForall.IsClass Z (α := α)`,
contracting with a leading universal block when {lean}`p` is already universal. -/
theorem IsClass.forall_nat {Z : Set ℕ} {p : QuantifierPrefix} {α : Type*} [Primcodable α]
    {R : α × ℕ → Prop} (h : p.IsClass Z R) :
    p.addForall.IsClass Z (fun x => ∀ y, R (x, y)) := by
  cases p with
  | zero =>
    rw [addForall_zero, isClass_pi]
    exact isPi_succ_iff.2 ⟨R, isClass_zero.1 h, fun _ => Iff.rfl⟩
  | sigma _ =>
    rw [addForall_sigma, isClass_pi]
    exact isPi_succ_iff.2 ⟨R, isClass_sigma.1 h, fun _ => Iff.rfl⟩
  | pi _ =>
    rw [addForall_pi, isClass_pi]
    exact IsPi.forall_nat (isClass_pi.1 h)

end QuantifierPrefix

end TauCeti.ArithmeticalHierarchy
