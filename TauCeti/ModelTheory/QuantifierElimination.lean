/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Complexity
public import TauCeti.ModelTheory.Complexity
public import TauCeti.ModelTheory.Equivalence
public import TauCeti.ModelTheory.Syntax
import scripts.DocRoles

set_option doc.verso true

/-!
# Quantifier elimination

Using Mathlib's {name (full := FirstOrder.Language.BoundedFormula.IsQF)}`BoundedFormula.IsQF` and
{name (full := FirstOrder.Language.Theory.Iff)}`Theory.Iff`, we define
{forward (full := FirstOrder.Language.Theory.IsQFEquivalent)}`Theory.IsQFEquivalent` and
{forward (full := FirstOrder.Language.Theory.HasQuantifierElimination)}`Theory.HasQuantifierElimination`.
The criterion
{forward (full := FirstOrder.Language.Theory.hasQuantifierElimination_iff_finite_isQFEquivalent)}`Theory.hasQuantifierElimination_iff_finite_isQFEquivalent`
reduces quantifier elimination to formulas over finite types of free variables. The defining
equivalences {forward_lean (ns := FirstOrder.Language.Theory.IsQFEquivalent)}`isQFEquivalent_iff`
and
{forward (full := FirstOrder.Language.Theory.hasQuantifierElimination_iff)}`hasQuantifierElimination_iff`
expose the representative API.

{forward (full := FirstOrder.Language.Theory.IsQFEquivalent)}`IsQFEquivalent` is invariant under
equivalence modulo the theory, closed under implication and negation, and unchanged by turning bound
positions into free variables
({forward (full := FirstOrder.Language.Theory.isQFEquivalent_toFormula_iff)}`Theory.isQFEquivalent_toFormula_iff`).
With these, induction on formulas proves the standard test
{forward (full := FirstOrder.Language.Theory.hasQuantifierElimination_iff_ex_isQFEquivalent_of_isQF)}`Theory.hasQuantifierElimination_iff_ex_isQFEquivalent_of_isQF`:
a theory eliminates quantifiers exactly when it eliminates a single existential quantifier in front
of a quantifier-free formula (Tent–Ziegler, _A Course in Model Theory_, Lemma 3.2.4). This is the
form in which elimination is verified for concrete theories, such as divisible ordered abelian
groups, where one solves for the quantified variable in a quantifier-free condition. The names and
statements follow the Mathlib quantifier elimination series
leanprover-community/mathlib4#41112–#41116, which adds a quantifier elimination file to
Mathlib's model theory library.

Quantifier elimination passes to larger theories
({forward (full := FirstOrder.Language.Theory.HasQuantifierElimination.mono)}`Theory.HasQuantifierElimination.mono`),
and {forward (full := FirstOrder.Language.Theory.IsQFEquivalent)}`IsQFEquivalent` is invariant under
renaming free variables along an equivalence
({forward (full := FirstOrder.Language.Theory.isQFEquivalent_relabel_equiv_iff)}`Theory.isQFEquivalent_relabel_equiv_iff`).
Since the finite types of free variables suffice, quantifier elimination does not depend on the
universe of the free-variable types
({forward (full := FirstOrder.Language.Theory.hasQuantifierElimination_iff_universe)}`Theory.hasQuantifierElimination_iff_universe`);
this lets it be applied to sentences and to formulas in {forward_lean}`Fin n`, whatever universe it
was stated in. Quantifier elimination also persists after naming constants
({forward (full := FirstOrder.Language.Theory.HasQuantifierElimination.onTheory_lhomWithConstants)}`Theory.HasQuantifierElimination.onTheory_lhomWithConstants`).
-/

public section

universe w w' u v

namespace FirstOrder.Language.Theory

variable {L : Language.{u, v}}

/-- A bounded formula is {name}`IsQFEquivalent` over {lean}`T` if it is equivalent in every model of
{lean}`T` to a quantifier-free bounded formula with the same variable types. -/
def IsQFEquivalent (T : L.Theory) {α : Type w} {n : ℕ} (φ : L.BoundedFormula α n) : Prop :=
  ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ)

/-- A bounded formula has {name}`IsQFEquivalent` exactly when it has a quantifier-free
representative modulo the theory. This is not a simp lemma so that simplification
keeps {name}`IsQFEquivalent` in its abstract form. -/
theorem isQFEquivalent_iff (T : L.Theory) {α : Type w} {n : ℕ}
    (φ : L.BoundedFormula α n) :
    T.IsQFEquivalent φ ↔ ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  Iff.rfl

/-- An equivalent quantifier-free bounded formula witnesses {name}`IsQFEquivalent`. -/
theorem IsQFEquivalent.of_isQF {T : L.Theory} {α : Type w} {n : ℕ}
    {φ ψ : L.BoundedFormula α n} (hQF : ψ.IsQF) (hEquiv : φ ⇔[T] ψ) :
    T.IsQFEquivalent φ :=
  (isQFEquivalent_iff T φ).2 ⟨ψ, hQF, hEquiv⟩

/-- A bounded formula satisfying {name}`IsQFEquivalent` admits a quantifier-free representative. -/
theorem IsQFEquivalent.exists_representative {T : L.Theory} {α : Type w} {n : ℕ}
    {φ : L.BoundedFormula α n} (h : T.IsQFEquivalent φ) :
    ∃ ψ : L.BoundedFormula α n, ψ.IsQF ∧ (φ ⇔[T] ψ) :=
  (isQFEquivalent_iff T φ).1 h

/-- A theory has {name}`HasQuantifierElimination` if every formula is equivalent over it to a
quantifier-free formula. -/
def HasQuantifierElimination (T : L.Theory) : Prop :=
  ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ

/-- A theory has {name}`HasQuantifierElimination` exactly when each formula has a
quantifier-free representative modulo the theory. This is not a simp lemma so that
simplification keeps {name}`HasQuantifierElimination` in its abstract form. -/
theorem hasQuantifierElimination_iff (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔ ∀ {α : Type w} (φ : L.Formula α), T.IsQFEquivalent φ :=
  Iff.rfl

/-- Specializing {name}`HasQuantifierElimination` gives {name}`IsQFEquivalent` for any formula. -/
theorem HasQuantifierElimination.isQFEquivalent {T : L.Theory}
    (h : HasQuantifierElimination.{w} T) {α : Type w} (φ : L.Formula α) :
    T.IsQFEquivalent φ :=
  (hasQuantifierElimination_iff T).1 h φ

/-- To prove {name}`HasQuantifierElimination`, it suffices to eliminate quantifiers from formulas
whose free-variable type is finite. -/
theorem hasQuantifierElimination_iff_finite_isQFEquivalent (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔
      ∀ {α : Type w} [Finite α] (φ : L.Formula α), T.IsQFEquivalent φ := by
  constructor
  · intro h α _ φ
    exact h.isQFEquivalent φ
  · intro hFinite
    refine (hasQuantifierElimination_iff T).2 ?_
    intro α φ
    classical
    let φ' : L.Formula φ.freeVarFinset := φ.restrictFreeVar id
    obtain ⟨ψ, hψ, hEquiv⟩ := (hFinite φ').exists_representative
    let incl : (↑φ.freeVarFinset : Type w) → α := Subtype.val
    have hQF : (Formula.relabel incl ψ).IsQF := hψ.relabel (Sum.inl ∘ incl)
    refine IsQFEquivalent.of_isQF hQF ?_
    intro M v xs
    have hRestrict : φ'.Realize (v ∘ incl) ↔ φ.Realize v :=
      BoundedFormula.realize_restrictFreeVar v (fun _ => rfl)
    have hRelabel : (Formula.relabel incl ψ).Realize v ↔ Formula.Realize ψ (v ∘ incl) :=
      Formula.realize_relabel
    have hRealize : φ.Realize v ↔ (Formula.relabel incl ψ).Realize v :=
      hRestrict.symm.trans (hEquiv.realize_iff.trans hRelabel.symm)
    rw [Subsingleton.elim xs (Fin.elim0 : Fin 0 → M)]
    exact Formula.realize_iff.mpr hRealize

section OneQuantifier

variable {T : L.Theory} {α : Type w} {n : ℕ}

/-- A quantifier-free formula is {name}`IsQFEquivalent`, being its own representative. -/
theorem _root_.FirstOrder.Language.BoundedFormula.IsQF.isQFEquivalent
    {φ : L.BoundedFormula α n} (h : φ.IsQF) : T.IsQFEquivalent φ :=
  .of_isQF h (Iff.refl _)

/-- Formulas equivalent over {lean}`T` are {name}`IsQFEquivalent` together. -/
theorem Iff.isQFEquivalent_iff {φ ψ : L.BoundedFormula α n} (h : φ ⇔[T] ψ) :
    T.IsQFEquivalent φ ↔ T.IsQFEquivalent ψ := by
  constructor <;> rintro ⟨χ, hχ, hχ'⟩
  exacts [.of_isQF hχ (h.symm.trans hχ'), .of_isQF hχ (h.trans hχ')]

/-- An implication between {name}`IsQFEquivalent` formulas is {name}`IsQFEquivalent`. -/
theorem IsQFEquivalent.imp {φ ψ : L.BoundedFormula α n} (hφ : T.IsQFEquivalent φ)
    (hψ : T.IsQFEquivalent ψ) : T.IsQFEquivalent (φ.imp ψ) := by
  obtain ⟨φ', hφ', hφφ'⟩ := hφ
  obtain ⟨ψ', hψ', hψψ'⟩ := hψ
  exact .of_isQF (hφ'.imp hψ') (hφφ'.imp hψψ')

/-- The negation of an {name}`IsQFEquivalent` formula is {name}`IsQFEquivalent`. -/
theorem IsQFEquivalent.not {φ : L.BoundedFormula α n} (hφ : T.IsQFEquivalent φ) :
    T.IsQFEquivalent φ.not := by
  obtain ⟨φ', hφ', hφφ'⟩ := hφ
  exact .of_isQF hφ'.not hφφ'.not

/-- A negation is {name}`IsQFEquivalent` exactly when the negated formula is. -/
@[simp]
theorem isQFEquivalent_not_iff {φ : L.BoundedFormula α n} :
    T.IsQFEquivalent φ.not ↔ T.IsQFEquivalent φ :=
  ⟨fun h => (BoundedFormula.iff_not_not φ).isQFEquivalent_iff.2 h.not, .not⟩

/-- A universal quantification is {name}`IsQFEquivalent` exactly when the existential quantification
of the negation is. -/
theorem isQFEquivalent_all_iff {φ : L.BoundedFormula α (n + 1)} :
    T.IsQFEquivalent φ.all ↔ T.IsQFEquivalent φ.not.ex := by
  refine ⟨fun h => ?_, fun h => (BoundedFormula.all_iff_not_ex_not φ).isQFEquivalent_iff.2 h.not⟩
  have hex : φ.not.ex ⇔[T] φ.all.not :=
    (BoundedFormula.ex_iff_not_all_not φ.not).trans
      (BoundedFormula.iff_not_not φ).symm.all.not
  exact hex.isQFEquivalent_iff.2 h.not

/-- A bounded formula is {name}`IsQFEquivalent` exactly when the formula obtained by turning its
bound positions into free variables is. -/
@[simp]
theorem isQFEquivalent_toFormula_iff (φ : L.BoundedFormula α n) :
    T.IsQFEquivalent φ.toFormula ↔ T.IsQFEquivalent φ := by
  constructor
  · rintro ⟨ψ, hψ, hφψ⟩
    refine .of_isQF (hψ.relabel id) fun M v xs => ?_
    have h := hφψ.realize_iff (M := M) (v := Sum.elim v xs)
    simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
    -- The bound-variable tuple left over by `ψ.relabel id` has type `Fin 0 → M`.
    simpa [Formula.Realize, Subsingleton.elim _ (default : Fin 0 → M)] using h
  · rintro ⟨ψ, hψ, hφψ⟩
    refine .of_isQF hψ.toFormula fun M v xs => ?_
    rw [Subsingleton.elim xs default]
    refine Formula.realize_iff.2 ?_
    simpa only [BoundedFormula.realize_toFormula] using hφψ.realize_bd_iff

/-- If eliminating one existential quantifier from quantifier-free formulas works over every
finite type of free variables, then every bounded formula with finitely many free variables is
{name}`IsQFEquivalent`. -/
theorem isQFEquivalent_of_forall_isQF_ex
    (h : ∀ {β : Type w} [Finite β] (θ : L.BoundedFormula β 1), θ.IsQF → T.IsQFEquivalent θ.ex)
    [Finite α] (φ : L.BoundedFormula α n) : T.IsQFEquivalent φ := by
  induction φ with
  | falsum => exact BoundedFormula.IsQF.falsum.isQFEquivalent
  | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal t₁ t₂).isQF.isQFEquivalent
  | rel R ts => exact (BoundedFormula.IsAtomic.rel R ts).isQF.isQFEquivalent
  | imp φ₁ φ₂ ih₁ ih₂ => exact ih₁.imp ih₂
  | @all k ψ ih =>
    obtain ⟨χ, hχ, hψχ⟩ := ih
    refine hψχ.all.isQFEquivalent_iff.2 (isQFEquivalent_all_iff.2 ?_)
    -- Turning the outer `k` bound positions of `χ.not` into free variables leaves a
    -- quantifier-free formula in one bound variable over the finite type `α ⊕ Fin k`
    -- (`BoundedFormula.toFormula_ex`).
    rw [← isQFEquivalent_toFormula_iff, BoundedFormula.toFormula_ex]
    exact h _ (hχ.not.toFormula.relabel _)

/-- A theory has {name}`HasQuantifierElimination` exactly when the existential quantification of
every quantifier-free formula of one bound variable, over a finite type of free variables, is
equivalent to a quantifier-free formula (Tent–Ziegler, _A Course in Model Theory_, Lemma 3.2.4). The
name and statement follow the Mathlib series leanprover-community/mathlib4#41112–#41116. -/
theorem hasQuantifierElimination_iff_ex_isQFEquivalent_of_isQF (T : L.Theory) :
    HasQuantifierElimination.{w} T ↔
      ∀ {α : Type w} [Finite α] (θ : L.BoundedFormula α 1), θ.IsQF → T.IsQFEquivalent θ.ex :=
  ⟨fun hT _ _ θ _ => hT.isQFEquivalent θ.ex, fun h =>
    (hasQuantifierElimination_iff_finite_isQFEquivalent T).2 fun φ =>
      isQFEquivalent_of_forall_isQF_ex h φ⟩

end OneQuantifier

section Invariance

variable {T : L.Theory}

/-- {name}`IsQFEquivalent` passes to larger theories. -/
theorem IsQFEquivalent.mono {T' : L.Theory} {α : Type w} {n : ℕ} {φ : L.BoundedFormula α n}
    (h : T.IsQFEquivalent φ) (hT : T ⊆ T') : T'.IsQFEquivalent φ := by
  obtain ⟨ψ, hψ, hφψ⟩ := h
  exact .of_isQF hψ (hφψ.mono hT)

/-- Quantifier elimination passes to larger theories, for instance to the union of the theory
with any further set of sentences. -/
theorem HasQuantifierElimination.mono {T' : L.Theory} (h : HasQuantifierElimination.{w} T)
    (hT : T ⊆ T') : HasQuantifierElimination.{w} T' :=
  fun φ => (h.isQFEquivalent φ).mono hT

/-- Renaming the free variables of an {name}`IsQFEquivalent` formula gives an {name}`IsQFEquivalent`
formula. -/
theorem IsQFEquivalent.relabel {α : Type*} {β : Type*} {φ : L.Formula α}
    (h : T.IsQFEquivalent φ) (g : α → β) : T.IsQFEquivalent (φ.relabel g) := by
  obtain ⟨ψ, hψ, hφψ⟩ := h
  refine .of_isQF (hψ.relabel (Sum.inl ∘ g)) fun M v xs => ?_
  rw [Subsingleton.elim xs default]
  exact Formula.realize_iff.2
    (Formula.realize_relabel.trans (hφψ.realize_iff.trans Formula.realize_relabel.symm))

/-- Renaming the free variables along an equivalence preserves and reflects
{name}`IsQFEquivalent`. -/
@[simp]
theorem isQFEquivalent_relabel_equiv_iff {α : Type*} {β : Type*} {φ : L.Formula α}
    (e : α ≃ β) : T.IsQFEquivalent (φ.relabel e) ↔ T.IsQFEquivalent φ := by
  refine ⟨fun h => ?_, (·.relabel e)⟩
  refine (Iff.isQFEquivalent_iff fun M v xs => ?_).1 (h.relabel e.symm)
  rw [Subsingleton.elim xs default]
  refine Formula.realize_iff.2 ?_
  rw [Formula.realize_relabel, Formula.realize_relabel]
  simp [Function.comp_def]

private theorem hasQuantifierElimination_of_universe (h : HasQuantifierElimination.{w} T) :
    HasQuantifierElimination.{w'} T := by
  refine (hasQuantifierElimination_iff_finite_isQFEquivalent T).2 fun {α} _ φ => ?_
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  exact (isQFEquivalent_relabel_equiv_iff (e.trans Equiv.ulift.{w}.symm)).1
    (h.isQFEquivalent _)

/-- Quantifier elimination does not depend on the universe of the free-variable types. -/
theorem hasQuantifierElimination_iff_universe :
    HasQuantifierElimination.{w} T ↔ HasQuantifierElimination.{w'} T :=
  ⟨hasQuantifierElimination_of_universe, hasQuantifierElimination_of_universe⟩

/-- Quantifier elimination persists after naming constants: if {lean}`T` eliminates quantifiers, so
does its image in the language $`L[[\gamma]]`. -/
theorem HasQuantifierElimination.onTheory_lhomWithConstants (h : HasQuantifierElimination.{w} T)
    (γ : Type*) :
    HasQuantifierElimination.{w} ((L.lhomWithConstants γ).onTheory T) := by
  refine (hasQuantifierElimination_iff _).2 fun {α} φ => ?_
  obtain ⟨ψ, hψ, hφψ⟩ := (HasQuantifierElimination.isQFEquivalent
    (hasQuantifierElimination_iff_universe.1 h)
    (BoundedFormula.constantsVarsEquiv φ)).exists_representative
  refine .of_isQF (BoundedFormula.isQF_constantsVarsEquiv_symm_iff.2 hψ) fun M v xs => ?_
  -- `M` is an `L[[γ]]`-structure; its reduct to `L` is a model of `T`, and the constants of `γ`
  -- are read off as the extra free variables of `constantsVarsEquiv φ`.
  let : L.Structure M := (L.lhomWithConstants γ).reduct M
  have : M ⊨ T := (LHom.onTheory_model _ _).1 M.is_model
  rw [BoundedFormula.realize_iff, ← BoundedFormula.realize_constantsVarsEquiv,
    ← BoundedFormula.realize_constantsVarsEquiv (φ := BoundedFormula.constantsVarsEquiv.symm ψ),
    BoundedFormula.constantsVarsEquiv.apply_symm_apply]
  exact hφψ.realize_bd_iff

end Invariance

end FirstOrder.Language.Theory
