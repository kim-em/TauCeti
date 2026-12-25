/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.Infinitary.ToFormula
public import TauCeti.ModelTheory.Infinitary.Subst.Bounds
import scripts.DocRoles

set_option doc.verso true

/-!
# Opening bound positions and bound substitution

An infinitary formula $`\varphi` with $`n` bound positions can be instantiated at a tuple
$`\mathit{ts}` of terms in two ways: open the bound positions into free variables with
{name (full := FirstOrder.Language.BoundedFormulaInf.toFormula)}`BoundedFormulaInf.toFormula` and
substitute $`\mathit{ts}` for those variables with {name}`TauCeti.BoundedFormulaInf.subst`, or
substitute the terms for the bound positions directly with
{name (full := FirstOrder.Language.BoundedFormulaInf.substBounds)}`BoundedFormulaInf.substBounds`.
This file proves that the two agree
({forward}`TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds`). The first way is how the
finitary instances of the sequent calculus are defined, through Mathlib's
{name (full := FirstOrder.Language.BoundedFormula.toFormula)}`BoundedFormula.toFormula`; the second
is the instantiation
{name (full := FirstOrder.Language.BoundedFormulaInf.inst)}`BoundedFormulaInf.inst` used by
consistency properties. Since
{name (full := FirstOrder.Language.BoundedFormula.toInf)}`BoundedFormula.toInf` commutes with
opening and with substitution, the agreement transfers finitary instances to infinitary ones.

The comparison rests on identities between the free-variable operations and the operations on
bound positions, each proved by induction on formulas:

* free substitution commutes with bound substitution
  ({name}`TauCeti.BoundedFormulaInf.subst_substBounds`, in
  {module}`TauCeti.ModelTheory.Infinitary.Subst.Bounds`), and with relabelling
  ({name}`TauCeti.BoundedFormulaInf.relabel_subst_eq_subst_relabel`, in
  {module}`TauCeti.ModelTheory.Infinitary.Substitution`);
* two relabellings compose to one, up to the reassociation $`m' + (m + n) = (m' + m) + n` of the
  bound positions, written as
  {name (full := FirstOrder.Language.BoundedFormulaInf.mapBound)}`BoundedFormulaInf.mapBound` along
  {name}`Fin.cast` ({forward (full := TauCeti.BoundedFormulaInf.relabel_relabel)}`relabel_relabel`),
  and relabelling along {name}`Sum.inl` only renames the bound positions
  ({forward (full := TauCeti.BoundedFormulaInf.relabel_sumInl)}`relabel_sumInl`);
* closing the opened positions again recovers the formula
  ({forward (full := TauCeti.BoundedFormulaInf.relabel_toFormula)}`relabel_toFormula`);
* opening after a bound substitution is substituting into the opened formula
  ({forward (full := FirstOrder.Language.BoundedFormulaInf.toFormula_substBounds)}`BoundedFormulaInf.toFormula_substBounds`).

## Main results

* {forward}`TauCeti.BoundedFormulaInf.subst_toFormula_eq_substBounds`: substituting terms into the
  opened formula is substituting them for the bound positions.
* {forward}`FirstOrder.Language.BoundedFormulaInf.toFormula_substBounds`: opening commutes with
  bound substitution.
* {forward}`TauCeti.BoundedFormulaInf.relabel_toFormula`: closing the opened positions is the
  identity.
* {forward}`TauCeti.BoundedFormulaInf.relabel_relabel`: composition of relabellings.

## References

The proof of
{forward (full := FirstOrder.Language.BoundedFormulaInf.toFormula_substBounds)}`toFormula_substBounds`
follows that of the finitary identity
{name (scope := "TauCeti.ModelTheory.Substitution")}`FirstOrder.Language.BoundedFormula.toFormula_subst`
of {module -checked}`TauCeti.ModelTheory.Substitution`, and
{forward (full := TauCeti.BoundedFormulaInf.relabel_sumInl)}`relabel_sumInl` is the infinitary form
of Mathlib's
{name (full := FirstOrder.Language.BoundedFormula.relabel_sumInl)}`BoundedFormula.relabel_sumInl`.
-/

public section

universe u v uι uα uβ uγ

open FirstOrder Language

namespace TauCeti.BoundedFormulaInf

open FirstOrder.Language.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα} {β : Type uβ} {γ : Type uγ}

/-! ### Relabelling -/

/-- Two successive relabellings are one relabelling, along the composite of {lean}`g` with
{lean}`BoundedFormula.relabelAux g' m`, followed by the cast of bound positions that reassociates
$`(m' + m) + n` as $`m' + (m + n)`. -/
theorem relabel_relabel {m m' : ℕ} (g : α → β ⊕ Fin m) (g' : β → γ ⊕ Fin m') :
    ∀ {n} (φ : L.BoundedFormulaInf ι α n),
      relabel g' (relabel g φ) =
        BoundedFormulaInf.mapBound (Fin.cast (Nat.add_assoc m' m n))
          (relabel (BoundedFormula.relabelAux g' m ∘ g) φ) := by
  have hterm {n : ℕ} :
      BoundedFormula.relabelAux g' (m + n) ∘ BoundedFormula.relabelAux g n =
        Sum.map id (Fin.cast (Nat.add_assoc m' m n)) ∘
          BoundedFormula.relabelAux (BoundedFormula.relabelAux g' m ∘ g) n := by
    funext x
    rcases x with a | i
    · rcases hg : g a with b | j
      · rcases hg' : g' b with c | l
        · simp [BoundedFormula.relabelAux, hg, hg']
        · simp [BoundedFormula.relabelAux, hg, hg', Fin.ext_iff]
      · simp [BoundedFormula.relabelAux, hg, Fin.ext_iff]
    · simp [BoundedFormula.relabelAux, Fin.ext_iff]; omega
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [Term.relabel_relabel, hterm]
  | rel R ts => simp [Term.relabel_relabel, hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => rw [relabel_all, relabel_all, relabel_all, mapBound_cast_all, ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Relabelling along {name}`Sum.inl` adds no bound positions: it only renames the {lean}`n`
positions as the $`0 + n` positions of the result. -/
@[simp]
theorem relabel_sumInl : ∀ {n} (φ : L.BoundedFormulaInf ι α n),
    relabel (Sum.inl : α → α ⊕ Fin 0) φ =
      BoundedFormulaInf.mapBound (Fin.cast (Nat.zero_add n).symm) φ := by
  have hterm {n : ℕ} : BoundedFormula.relabelAux (Sum.inl : α → α ⊕ Fin 0) n =
      Sum.map id (Fin.cast (Nat.zero_add n).symm) := by
    rw [BoundedFormula.relabelAux_sumInl]
    congr 1
    funext i
    simp
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [hterm]
  | rel R ts => simp [hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih => rw [relabel_all, mapBound_cast_all, ih]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]

/-- Closing the opened bound positions of {lean}`toFormula φ` again, by relabelling the right
summand of the free variables to bound positions, recovers {lean}`φ`. -/
@[simp]
theorem relabel_toFormula : ∀ {n} (φ : L.BoundedFormulaInf ι α n),
    relabel (id : α ⊕ Fin n → α ⊕ Fin n) (toFormula φ) = φ := by
  have hterm {n : ℕ} :
      BoundedFormula.relabelAux (id : α ⊕ Fin n → α ⊕ Fin n) 0 ∘ Sum.inl = id := by
    funext x
    rcases x with a | i
    · simp [BoundedFormula.relabelAux]
    · simp only [BoundedFormula.relabelAux, Function.comp_apply, Sum.map_inl,
        Equiv.sumAssoc_apply_inl_inr,
        Sum.map_inr, id_eq]
      exact congrArg _ (Fin.ext (by rw [finSumFinEquiv_apply_left]; rfl))
  have hall {n : ℕ} :
      BoundedFormula.relabelAux (id : α ⊕ Fin n → α ⊕ Fin n) 1 ∘
        (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.map Sum.inr id ∘ finSumFinEquiv.symm) :
          α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Fin 1) = id := by
    funext x
    rcases x with a | i
    · simp [BoundedFormula.relabelAux]
    · induction i using Fin.lastCases with
      | last => simp [BoundedFormula.relabelAux, Fin.ext_iff]
      | cast i => simp [BoundedFormula.relabelAux, Fin.ext_iff]
  intro n φ
  induction φ with
  | falsum => simp
  | equal t₁ t₂ => simp [Term.relabel_relabel, hterm]
  | rel R ts => simp [Term.relabel_relabel, hterm]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    rw [toFormula_all, relabel_all, relabel_relabel, hall, ih]
    simp
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]


end TauCeti.BoundedFormulaInf

namespace FirstOrder.Language.BoundedFormulaInf

open TauCeti.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-! ### Opening bound positions -/

/-- Opening the bound positions after substituting {lean}`σ` for them is substituting {lean}`σ` for
the opened positions of the original formula, keeping the other free variables. -/
theorem toFormula_substBounds : ∀ {m k : ℕ} (σ : Fin m → L.Term (α ⊕ Fin k))
    (φ : L.BoundedFormulaInf ι α m),
    toFormula (substBounds σ φ) =
      subst (toFormula φ) (Sum.elim (fun a => Term.var (Sum.inl a)) σ) := by
  intro m k σ φ
  induction φ generalizing k with
  | falsum => simp
  | equal t₁ t₂ => simp [Function.comp_def]
  | rel R ts => simp [Function.comp_def]
  | imp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | all φ ih =>
    rw [substBounds_all, toFormula_all, ih, toFormula_all, subst_all,
      relabel_subst_eq_subst_relabel]
    rintro (a | i)
    · simp
    · induction i using Fin.lastCases with
      | last => simp
      | cast i =>
        simp only [Sum.elim_inr, Term.liftSubst_castSucc, Term.relabel_relabel,
          Function.comp_apply, finSumFinEquiv_symm_apply_castSucc, Sum.map_inl, Sum.elim_inl]
        congr 1
        funext x
        rcases x with a | l
        · rfl
        · simp [finSumFinEquiv_symm_apply_castSucc]
  | iSup φs ih => simp [ih]
  | iInf φs ih => simp [ih]


end FirstOrder.Language.BoundedFormulaInf

namespace TauCeti.BoundedFormulaInf

open FirstOrder.Language.BoundedFormulaInf

variable {L : Language.{u, v}} {ι : Type uι} {α : Type uα}

/-- Substituting the terms {lean}`ts` for the opened bound positions of {lean}`φ` is substituting
them for the bound positions of {lean}`φ` directly. This is the agreement of the two ways of
instantiating a formula at a tuple of terms. -/
theorem subst_toFormula_eq_substBounds {n : ℕ} (φ : L.BoundedFormulaInf ι α n)
    (ts : Fin n → L.Term α) :
    subst (toFormula φ) (Sum.elim Term.var ts) =
      substBounds (fun i => (ts i).relabel Sum.inl) φ := by
  have h := congrArg (relabel (id : α ⊕ Fin 0 → α ⊕ Fin 0))
    (toFormula_substBounds (fun i => (ts i).relabel Sum.inl) φ)
  rw [relabel_toFormula, relabel_subst_eq_subst_relabel (g' := Sum.inl)
    (F' := Sum.elim Term.var ts), relabel_sumInl] at h
  · rw [h]
    congr 1
    have hcast : (Fin.cast (Nat.zero_add 0).symm : Fin 0 → Fin (0 + 0)) = id :=
      funext fun i => i.elim0
    rw [hcast, mapBound_id]
  · rintro (a | i) <;> simp

end TauCeti.BoundedFormulaInf
