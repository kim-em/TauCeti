/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.RepresentationTheory.DiscreteSeries.BlockRule
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic
import scripts.DocRoles

set_option doc.verso true

/-!
# Corresponding parameters and the chosen joint harmonic

Let $`E` be a CM field, $`s`, $`t` sign vectors on $`n` and $`n'`, and $`\gamma`, $`\gamma'` integer
weights and doubled Harish-Chandra parameters $`l`, $`l'` at the infinite places. The parameters
*correspond* when they satisfy the block rule with gap $`500 (n + n')^3` at every infinite place
({forward}`TauCeti.ParamsCorrespond`); the correspondence is symmetric and is preserved by negating
the parameters. At each infinite place a *joint harmonic* for the dual pair of the two sign vectors
is chosen by choice ({forward}`TauCeti.jointHarmonicAt`), and {forward}`TauCeti.jointHarmonic` is
the product of these polynomials over the infinite places, each in its own variables. These are the
parameter data from which the edge construction is built.

## Main definitions

* {forward}`TauCeti.ParamsCorrespond`: corresponding doubled parameters at every infinite place.
* {forward}`TauCeti.jointHarmonicAt`, {forward}`TauCeti.jointHarmonic`: the chosen joint harmonic at
  one place, and the product over the infinite places.

## Main results

* {forward}`TauCeti.paramsCorrespond_iff`: the parameters correspond if and only if they satisfy the
  block rule at every infinite place.
* {forward}`TauCeti.ParamsCorrespond.isMatching`: corresponding parameters match at every infinite
  place.
* {forward}`TauCeti.ParamsCorrespond.symm`: the correspondence is symmetric.
* {forward}`TauCeti.ParamsCorrespond.neg`: negating the parameters preserves the correspondence,
  with the signs $`(-s, t)` and the weights $`\operatorname{card} n - \gamma`,
  $`\operatorname{card} n' - \gamma'`.
* {forward}`TauCeti.jointHarmonic_def`: the joint harmonic is the product over the infinite places
  of the renamed chosen polynomials.
* {forward}`TauCeti.isJointHarmonic_jointHarmonicAt`: the chosen polynomial is a joint harmonic
  whenever one exists at that place.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
[grh/src/Lib/Weil/Lift.lean][Lift], declarations New.ParamsCorrespond,
New.jointHarmonicAt and New.jointHarmonic. Here the block rule is
{name}`TauCeti.DiscreteSeries.IsBlockRule` with the gap $`500 (n + n')^3` made explicit, and the
joint harmonics are those of {name}`TauCeti.IsJointHarmonic`.

[Lift]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Weil/Lift.lean
-/

public section

noncomputable section

open NumberField

namespace TauCeti

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {t : n' → ℤˣ}

/-! ### Corresponding parameters and the chosen joint harmonic -/

section ParamsCorrespondDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- The doubled parameters {lean}`l` for the signs {lean}`s` and {lean}`l'` for the signs {lean}`t`
*correspond* for the weights {lean}`γ`, {lean}`γ'`: at every infinite place $`w` they satisfy the
block rule ({name}`TauCeti.DiscreteSeries.IsBlockRule`) with gap
$`500 (\operatorname{card} n + \operatorname{card} n')^3` for the weights $`\gamma w` and
$`\gamma' w`. -/
def ParamsCorrespond (s : n → ℤˣ) (t : n' → ℤˣ) : Prop :=
  ∀ w : InfinitePlace E, DiscreteSeries.IsBlockRule
    (500 * (Fintype.card n + Fintype.card n') ^ 3) s t (γ w) (γ' w) (l w) (l' w)

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- The parameters correspond if and only if they satisfy the block rule at every infinite
place. -/
theorem paramsCorrespond_iff :
    ParamsCorrespond γ γ' l l' s t ↔ ∀ w : InfinitePlace E, DiscreteSeries.IsBlockRule
      (500 * (Fintype.card n + Fintype.card n') ^ 3) s t (γ w) (γ' w) (l w) (l' w) :=
  Iff.rfl

end ParamsCorrespondDef

section ParamsCorrespondLemmas

variable {γ γ' : InfinitePlace E → ℤ} {l : InfinitePlace E → n → ℤ}
  {l' : InfinitePlace E → n' → ℤ}

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters {lean}`l` and {lean}`l'` correspond for the weights {lean}`γ`, {lean}`γ'`,
then they *match* ({name}`TauCeti.DiscreteSeries.IsMatching`) at every infinite place. -/
theorem ParamsCorrespond.isMatching (h : ParamsCorrespond γ γ' l l' s t) (w : InfinitePlace E) :
    DiscreteSeries.IsMatching (500 * (Fintype.card n + Fintype.card n') ^ 3) s t
      (γ w) (γ' w) (l w) (l' w) :=
  DiscreteSeries.isBlockRule_iff_isMatching.1 (h w)

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- The correspondence of parameters is symmetric: if {lean}`l`, {lean}`l'` correspond for the signs
{lean}`s`, {lean}`t` and the weights {lean}`γ`, {lean}`γ'`, then {lean}`l'`, {lean}`l` correspond
for {lean}`t`, {lean}`s` and {lean}`γ'`, {lean}`γ`. -/
theorem ParamsCorrespond.symm (h : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond γ' γ l' l t s := by
  intro w
  have hw := (h w).symm
  rwa [Nat.add_comm (Fintype.card n) (Fintype.card n')] at hw

omit [NumberField E] [IsCMField E] [DecidableEq n] [DecidableEq n'] in
/-- If the parameters {lean}`l`, {lean}`l'` correspond for the signs {lean}`s`, {lean}`t` and the
weights {lean}`γ`, {lean}`γ'`, then the negated parameters $`-l`, $`-l'` correspond for the signs
$`-s`, {lean}`t` and the weights $`\operatorname{card} n - \gamma`,
$`\operatorname{card} n' - \gamma'`. -/
theorem ParamsCorrespond.neg (h : ParamsCorrespond γ γ' l l' s t) :
    ParamsCorrespond (fun w ↦ Fintype.card n - γ w) (fun w ↦ Fintype.card n' - γ' w)
      (-l) (-l') (-s) t :=
  fun w ↦ (h w).neg

end ParamsCorrespondLemmas

section JointHarmonicDef

variable (γ γ' : InfinitePlace E → ℤ) (l : InfinitePlace E → n → ℤ)
  (l' : InfinitePlace E → n' → ℤ)

/-- A chosen *joint harmonic* at the infinite place {lean}`w`: a polynomial in the variables indexed
by $`n' \times n` satisfying {name}`TauCeti.IsJointHarmonic` for the rows indexed by {lean}`n'` with
signs {lean}`t`, row shift {lean}`γ w` and row parameter {lean}`l' w`, and the columns indexed by
{lean}`n` with signs {lean}`s`, column shift {lean}`γ' w` and column parameter {lean}`l w`, if one
exists, and an arbitrary polynomial otherwise. -/
def jointHarmonicAt (s : n → ℤˣ) (t : n' → ℤˣ) (w : InfinitePlace E) :
    MvPolynomial (n' × n) ℂ :=
  Classical.epsilon fun P ↦ TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
    (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P

/-- The *joint harmonic* for the parameters {lean}`l`, {lean}`l'`: the product over the infinite
places $`w` of the chosen polynomials {lean}`jointHarmonicAt γ γ' l l' s t` at $`w`, each in the
variables of $`w`.
-/
def jointHarmonic (s : n → ℤˣ) (t : n' → ℤˣ) :
    MvPolynomial (InfinitePlace E × n' × n) ℂ :=
  ∏ w : InfinitePlace E, MvPolynomial.rename (fun p : n' × n ↦ (w, p))
    (jointHarmonicAt γ γ' l l' s t w)

omit [IsCMField E] in
/-- The joint harmonic is the product over the infinite places of the chosen polynomials,
each renamed into its own variables. -/
theorem jointHarmonic_def :
    jointHarmonic γ γ' l l' s t = ∏ w : InfinitePlace E, MvPolynomial.rename
      (fun p : n' × n ↦ (w, p)) (jointHarmonicAt γ γ' l l' s t w) := by
  simp only [jointHarmonic]

omit [NumberField E] [IsCMField E] in
/-- If a joint harmonic for the signs {lean}`t`, {lean}`s`, the weights {lean}`γ w`, {lean}`γ' w`
and the parameters {lean}`l' w`, {lean}`l w` exists at the infinite place {lean}`w`, then the chosen
polynomial {lean}`jointHarmonicAt γ γ' l l' s t w` is one. -/
theorem isJointHarmonic_jointHarmonicAt (w : InfinitePlace E)
    (h : ∃ P : MvPolynomial (n' × n) ℂ, TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1))
      (fun c ↦ decide (s c = 1)) (γ w) (γ' w) (l' w) (l w) P) :
    TauCeti.IsJointHarmonic ℂ (fun a ↦ decide (t a = 1)) (fun c ↦ decide (s c = 1))
      (γ w) (γ' w) (l' w) (l w) (jointHarmonicAt γ γ' l l' s t w) :=
  Classical.epsilon_spec h

end JointHarmonicDef

end TauCeti
