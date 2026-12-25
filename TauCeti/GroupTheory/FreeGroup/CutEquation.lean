/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fin.VecNotation
public import TauCeti.GroupTheory.FreeGroup.EqIneqSystem.Basic
public import TauCeti.GroupTheory.FreeGroup.Substitution
import scripts.DocRoles

set_option doc.verso true

/-!
# Cut equations over a free group

A _cut equation_ $`\Pi = (E, M, X, f_M, f_X)` over the free group $`F = F(A)`
(Kharlampovich–Myasnikov, Definition 21) consists of a set $`E` of intervals, a set $`M` of
variables (the _pieces_), a set $`X` of parameters and two labelling functions $`f_X : E \to F[X]`
and $`f_M : E \to F[M]`. The label $`f_M(\sigma)` is a word in the pieces $`M^{\pm1}` and the
letters of $`A^{\pm1}`, called a partition of $`f_X(\sigma)`: the interval $`\sigma` is cut into the
pieces listed by $`f_M(\sigma)`.

Given an $`F`-homomorphism $`\beta : F[X] \to F`, that is, a tuple $`\beta : X \to F`, a _solution_
of $`\Pi` with respect to $`\beta` (Definition 22) is a tuple $`\alpha` of nonempty reduced words
over $`A^{\pm1}`, one for each piece, such that for every interval $`\sigma` the word obtained from
$`f_M(\sigma)` by substituting $`\alpha` is reduced as written and is, letter by letter, the reduced
form of $`\beta(f_X(\sigma))`. If one only asks that $`\alpha(f_M(\sigma)) = \beta(f_X(\sigma))` in
the group $`F`, so that cancellation may occur in the substituted words, then $`\alpha` is a _group
solution_ of $`\Pi` with respect to $`\beta`.

Cut equations are the modification of Makanin's generalised equations used in the proof of the
implicit function theorem over free groups: the solutions in $`F` of a finite system $`S(X, Y) = 1`
are described by finitely many cut equations whose parameter labels are letters of $`X^{\pm1}`.

Here the piece label of an interval is a word, an element of {forward_lean}`List ((M ⊕ A) × Bool)`,
since being reduced as written is a property of words; the parameter label is an element of
$`F(A)[X]`, since only its values in $`F(A)` are used. The sets $`E`, $`M` and $`X` are arbitrary
types; the finiteness of the source is imposed by {name}`Finite` instances where it is needed.

## Main definitions

* {forward_lean}`TauCeti.CutEquation A E X M`: cut equations over $`F(A)` with intervals $`E`,
  parameters $`X` and pieces $`M`.
* {forward}`TauCeti.CutEquation.pieceElement`: the piece label of an interval as an element of
  $`F(A)[M]`.
* {forward}`TauCeti.CutEquation.IsGroupSolution`: group solutions with respect to a tuple of
  parameter values.
* {forward}`TauCeti.CutEquation.IsSolution`: solutions by nonempty reduced words, reduced as
  written.
* {forward}`TauCeti.CutEquation.oneInterval`: the cut equation with one interval, labelled by a
  parameter $`x` and by the product $`m_0 \cdots m_{n-1}` of $`n` pieces.
* {forward}`TauCeti.CutEquation.mapParam`: the cut equation whose parameter labels are substituted
  by words in other parameters.
* {forward}`TauCeti.CutEquation.IsBackSubst`: words in the parameters, the pieces of one cut
  equation and the constants of $`F(A)` that turn its group solutions into group solutions of
  another cut equation, at given parameter values.

## Main results

* {forward}`TauCeti.CutEquation.isSolution_iff_toWord`: a tuple of nonempty reduced words is a
  solution exactly when each substituted piece label is the reduced word of the value of the
  parameter label.
* {forward}`TauCeti.CutEquation.IsSolution.isReduced_pieceLabel`: the piece labels of a cut equation
  with a solution are reduced words.
* {forward}`TauCeti.CutEquation.isSolution_oneInterval_iff`: the solutions of the one-interval cut
  equation are the factorisations of the reduced word of $`\beta(x)` into $`n` nonempty subwords.
* {forward}`TauCeti.CutEquation.le_length_toWord_of_isSolution_oneInterval`: such a factorisation
  needs a word of length at least $`n`.
* {forward}`TauCeti.CutEquation.isSolution_oneInterval_one_iff`: for a single piece $`m`, the
  assignment $`\alpha(m) = \beta(x)` is a solution precisely when that word is nonempty.
* {forward}`TauCeti.CutEquation.isGroupSolution_oneInterval_cancel`,
  {forward}`TauCeti.CutEquation.not_isSolution_oneInterval_two_of_letter`: the pieces
  $`(a, a^{-1}b)` are a group solution of $`m_0m_1 = x` at $`x = b`, which has no solution with
  respect to that value.
* {forward}`TauCeti.CutEquation.eval_mapParam_paramLabel`: the substituted parameter label of an
  interval takes at a tuple $`v` the value of the original label at the values of the substituted
  words at $`v`.
* {forward}`TauCeti.CutEquation.isGroupSolution_mapParam_iff`,
  {forward}`TauCeti.CutEquation.isSolution_mapParam_iff`: a solution of the substituted cut equation
  with respect to parameter values $`\beta'` is a solution of the original one with respect to the
  values of the substituted words at $`\beta'`, and conversely.
* {forward}`TauCeti.CutEquation.IsBackSubst.trans`: back-substitutions compose by substituting words
  into words.
* {forward}`TauCeti.CutEquation.isBackSubst_mapParam_iff`: substituting words for the parameters of
  both cut equations and into the back-substituting words gives a back-substitution exactly when the
  original words back-substitute at the values of the substituted parameter words.
* {forward}`TauCeti.CutEquation.isBackSubst_oneInterval_prod`: the product of the pieces of
  $`m_0 \cdots m_{n-1} = x` back-substitutes this cut equation into $`m = x`.

## References

* O. Kharlampovich, A. Myasnikov, _Implicit function theorem over free groups_, J. Algebra 290
  (2005), §5.7, Definitions 21 and 22, Theorem 8, and §7.4 (the cut equation $`\Pi_{\varphi}`, Claim
  4, and Case 1 of the proof of Theorem 9).
* O. Kharlampovich, A. Myasnikov, *Algebraic geometry over free groups: lifting solutions into
  generic points*, Contemp. Math. 378 (2005), §3, Definitions 3.1 and 3.2.
-/

public section

namespace TauCeti

open Monoid.Coprod GroupAlgGeom
open FreeGroup (IsReduced substituteVars)

/-- A cut equation over the free group $`F(A)` (Kharlampovich–Myasnikov, Definition 21): a set
{lean}`E` of intervals, a set {lean}`X` of parameters, a set {lean}`M` of pieces, and for each
interval a label in $`F(A)[X]` and a partition of it, a word in the pieces $`M^{\pm1}` and the
letters of $`A^{\pm1}`. -/
@[ext]
structure CutEquation (A E X M : Type*) where
  /-- The label $`f_X(\sigma)` of an interval, an element of $`F(A)[X]`. -/
  paramLabel : E → GX (FreeGroup A) X
  /-- The label $`f_M(\sigma)` of an interval: the word in the pieces and the letters of {lean}`A`
  into which the interval is cut. -/
  pieceLabel : E → List ((M ⊕ A) × Bool)

namespace CutEquation

variable {A E X M : Type*} (P : CutEquation A E X M)

/-! ### Group solutions -/

/-- The piece label $`f_M(\sigma)` of an interval, read as an element of $`F(A)[M]`. -/
def pieceElement (σ : E) : GX (FreeGroup A) M :=
  EqIneqSystem.toGX M FreeGroup.of (FreeGroup.mk (P.pieceLabel σ))

theorem pieceElement_def (σ : E) :
    P.pieceElement σ = EqIneqSystem.toGX M FreeGroup.of (FreeGroup.mk (P.pieceLabel σ)) := (rfl)

/-- Evaluating the piece label of an interval at a tuple of values of the pieces evaluates the
word at the pieces and at the letters. -/
@[simp]
theorem eval_pieceElement {H : Type*} [Group H] (ι : FreeGroup A →* H) (α : M → H) (σ : E) :
    eval ι α (P.pieceElement σ) =
      FreeGroup.lift (Sum.elim α (ι ∘ FreeGroup.of)) (FreeGroup.mk (P.pieceLabel σ)) := by
  rw [pieceElement, EqIneqSystem.eval_toGX, EqIneqSystem.eval_eq_lift]

/-- Evaluating the piece label of an interval at a tuple of words is substitution of the words,
followed by free reduction. -/
theorem eval_pieceElement_mk (α : M → List (A × Bool)) (σ : E) :
    eval (MonoidHom.id (FreeGroup A)) (fun m => FreeGroup.mk (α m)) (P.pieceElement σ) =
      FreeGroup.mk (substituteVars α (P.pieceLabel σ)) := by
  rw [eval_pieceElement, FreeGroup.mk_substituteVars, MonoidHom.coe_id, Function.id_comp]

/-- A group solution of a cut equation with respect to the parameter values {lean}`β`
(Kharlampovich–Myasnikov, after Definition 22): values {lean}`α` of the pieces in $`F(A)` such that
for every interval the two labels have the same value in $`F(A)`. Cancellation may occur between the
values of the pieces. -/
def IsGroupSolution (β : X → FreeGroup A) (α : M → FreeGroup A) : Prop :=
  ∀ σ, eval (MonoidHom.id (FreeGroup A)) α (P.pieceElement σ) =
    eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ)

variable {P} {β : X → FreeGroup A}

theorem isGroupSolution_iff {α : M → FreeGroup A} :
    P.IsGroupSolution β α ↔ ∀ σ, eval (MonoidHom.id (FreeGroup A)) α (P.pieceElement σ) =
      eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ) :=
  Iff.rfl

/-- Values of the pieces are a group solution exactly when each piece label, evaluated at them,
is the value of the parameter label. -/
theorem isGroupSolution_iff_lift {α : M → FreeGroup A} :
    P.IsGroupSolution β α ↔ ∀ σ,
      FreeGroup.lift (Sum.elim α FreeGroup.of) (FreeGroup.mk (P.pieceLabel σ)) =
        eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ) := by
  simp [isGroupSolution_iff]

/-- A tuple of words is a group solution exactly when each substituted piece label represents
the value of the parameter label. -/
theorem isGroupSolution_mk_iff {α : M → List (A × Bool)} :
    (P.IsGroupSolution β fun m => FreeGroup.mk (α m)) ↔ ∀ σ,
      FreeGroup.mk (substituteVars α (P.pieceLabel σ)) =
        eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ) := by
  simp only [isGroupSolution_iff, eval_pieceElement_mk]

/-! ### Solutions -/

variable (P β) in
/-- A solution of a cut equation with respect to the parameter values {lean}`β`
(Kharlampovich–Myasnikov, Definition 22): a tuple of nonempty reduced words over $`A^{\pm1}`, one
for each piece, such that after substitution every piece label is reduced as written and represents
the value of the parameter label. Equivalently, every substituted piece label is, letter by letter,
the reduced word of the value of the parameter label
({forward}`TauCeti.CutEquation.isSolution_iff_toWord`). -/
structure IsSolution (α : M → List (A × Bool)) : Prop where
  /-- Each piece is assigned a nonempty word. -/
  ne_nil : ∀ m, α m ≠ []
  /-- Each piece is assigned a reduced word. -/
  isReduced : ∀ m, IsReduced (α m)
  /-- Every substituted piece label is reduced as written. -/
  isReduced_substituteVars : ∀ σ, IsReduced (substituteVars α (P.pieceLabel σ))
  /-- The words assigned to the pieces are a group solution. -/
  isGroupSolution : P.IsGroupSolution β fun m => FreeGroup.mk (α m)

variable {α : M → List (A × Bool)}

/-- A solution is a group solution by nonempty reduced words whose substituted piece labels are
reduced as written. -/
theorem isSolution_iff : P.IsSolution β α ↔ (∀ m, α m ≠ []) ∧ (∀ m, IsReduced (α m)) ∧
    (∀ σ, IsReduced (substituteVars α (P.pieceLabel σ))) ∧
      P.IsGroupSolution β fun m => FreeGroup.mk (α m) :=
  ⟨fun h => ⟨h.ne_nil, h.isReduced, h.isReduced_substituteVars, h.isGroupSolution⟩, fun h => ⟨h.1,
      h.2.1, h.2.2.1, h.2.2.2⟩⟩

namespace IsSolution

/-- The substituted piece label of an interval represents the value of its parameter label. -/
theorem mk_substituteVars (h : P.IsSolution β α) (σ : E) :
    FreeGroup.mk (substituteVars α (P.pieceLabel σ)) =
      eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ) :=
  isGroupSolution_mk_iff.1 h.isGroupSolution σ

/-- The substituted piece label of an interval is, letter by letter, the reduced word of the
value of its parameter label. -/
theorem substituteVars_eq_toWord [DecidableEq A] (h : P.IsSolution β α) (σ : E) :
    substituteVars α (P.pieceLabel σ) =
      (eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ)).toWord := by
  rw [← h.mk_substituteVars σ, FreeGroup.toWord_mk, (h.isReduced_substituteVars σ).reduce_eq]

/-- The piece labels of a cut equation with a solution are reduced words. -/
theorem isReduced_pieceLabel (h : P.IsSolution β α) (σ : E) : IsReduced (P.pieceLabel σ) :=
  (h.isReduced_substituteVars σ).of_substituteVars fun m _ _ => h.ne_nil m

end IsSolution

/-- A tuple of words is a solution exactly when the words are nonempty and reduced and each
substituted piece label is, letter by letter, the reduced word of the value of the parameter
label. -/
theorem isSolution_iff_toWord [DecidableEq A] :
    P.IsSolution β α ↔ (∀ m, α m ≠ []) ∧ (∀ m, IsReduced (α m)) ∧ ∀ σ,
      substituteVars α (P.pieceLabel σ) =
        (eval (MonoidHom.id (FreeGroup A)) β (P.paramLabel σ)).toWord := by
  refine ⟨fun h => ⟨h.ne_nil, h.isReduced, h.substituteVars_eq_toWord⟩, fun h => ?_⟩
  refine ⟨h.1, h.2.1, fun σ => h.2.2 σ ▸ FreeGroup.isReduced_toWord,
    isGroupSolution_mk_iff.2 fun σ => ?_⟩
  rw [h.2.2 σ, FreeGroup.mk_toWord]

/-! ### The cut equation of one interval -/

variable (A) in
/-- The cut equation with one interval, labelled by a parameter $`x` and cut into the {lean}`n`
pieces $`m_0 \cdots m_{n-1}`. -/
def oneInterval (n : ℕ) : CutEquation A Unit Unit (Fin n) where
  paramLabel _ := inr (FreeGroup.of ())
  pieceLabel _ := (List.finRange n).map fun i => (Sum.inl i, true)

variable {n : ℕ} {β : Unit → FreeGroup A}

@[simp]
theorem oneInterval_paramLabel (σ : Unit) :
    (oneInterval A n).paramLabel σ = inr (FreeGroup.of ()) := (rfl)

@[simp]
theorem oneInterval_pieceLabel (σ : Unit) :
    (oneInterval A n).pieceLabel σ = (List.finRange n).map fun i => (Sum.inl i, true) := (rfl)

/-- Values of the pieces are a group solution of $`m_0 \cdots m_{n-1} = x` exactly when their
product is the value of $`x`. -/
theorem isGroupSolution_oneInterval_iff {α : Fin n → FreeGroup A} :
    (oneInterval A n).IsGroupSolution β α ↔ (List.ofFn α).prod = β () := by
  simp [isGroupSolution_iff_lift, List.ofFn_eq_map, Function.comp_def]

/-- The solutions of $`m_0 \cdots m_{n-1} = x` with respect to a value of $`x` are the
factorisations of the reduced word of that value into {lean}`n` nonempty subwords. -/
theorem isSolution_oneInterval_iff [DecidableEq A] {α : Fin n → List (A × Bool)} :
    (oneInterval A n).IsSolution β α ↔ (∀ i, α i ≠ []) ∧ (List.ofFn α).flatten = (β ()).toWord := by
  have hsub : substituteVars α ((oneInterval A n).pieceLabel ()) = (List.ofFn α).flatten := by
    rw [oneInterval_pieceLabel, FreeGroup.substituteVars_map_inl, List.flatMap_def,
      List.ofFn_eq_map]
  simp only [isSolution_iff_toWord, forall_const, hsub, oneInterval_paramLabel, eval_inr_of]
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun i => ?_, h.2⟩⟩
  exact (h.2 ▸ FreeGroup.isReduced_toWord).infix
    (List.infix_of_mem_flatten ((List.mem_ofFn' α _).2 ⟨i, rfl⟩))

/-- A cut equation $`m_0 \cdots m_{n-1} = x` with a solution with respect to a value of $`x` cuts a
word of length at least {lean}`n`. -/
theorem le_length_toWord_of_isSolution_oneInterval [DecidableEq A] {α : Fin n → List (A × Bool)}
    (h : (oneInterval A n).IsSolution β α) : n ≤ (β ()).toWord.length := by
  obtain ⟨hne, hα⟩ := isSolution_oneInterval_iff.1 h
  rw [← hα, List.length_flatten]
  refine le_trans (by simp) (List.length_le_sum_of_one_le _ fun k hk => ?_)
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hk
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' α w).1 hw
  exact List.length_pos_iff.2 (hne i)

/-- If the reduced word of the value of $`x` has fewer than {lean}`n` letters, the cut equation
$`m_0 \cdots m_{n-1} = x` has no solution with respect to that value. -/
theorem not_isSolution_oneInterval_of_length_lt [DecidableEq A] {α : Fin n → List (A × Bool)}
    (h : (β ()).toWord.length < n) : ¬ (oneInterval A n).IsSolution β α :=
  fun hα => (le_length_toWord_of_isSolution_oneInterval hα).not_gt h

/-- For the one-interval cut equation labelled $`x` and $`m`, the assignment $`\alpha(m) = \beta(x)`
is a solution precisely when that word is nonempty. -/
theorem isSolution_oneInterval_one_iff [DecidableEq A] {α : Fin 1 → List (A × Bool)} :
    (oneInterval A 1).IsSolution β α ↔ α 0 = (β ()).toWord ∧ β () ≠ 1 := by
  rw [isSolution_oneInterval_iff, ← (FreeGroup.toWord_eq_nil_iff (x := β ())).ne]
  simp only [Fin.forall_fin_one, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  exact ⟨fun h => ⟨h.2, h.2 ▸ h.1⟩, fun h => ⟨h.1 ▸ h.2, h.1⟩⟩

/-- The pieces $`(a, a^{-1}b)` are a group solution of $`m_0m_1 = x` at $`x = b` in $`F(a, b)`, with
$`a = 0` and $`b = 1`: the product $`a \cdot a^{-1}b` is $`b` after cancellation. -/
theorem isGroupSolution_oneInterval_cancel :
    (oneInterval (Fin 2) 2).IsGroupSolution (fun _ => FreeGroup.of 1)
      fun i => FreeGroup.mk (![[(0, true)], [(0, false), (1, true)]] i) := by
  rw [isGroupSolution_oneInterval_iff]
  have h : FreeGroup.mk [((0 : Fin 2), true), (0, false), (1, true)] = FreeGroup.mk [(1, true)] :=
    Quot.sound (FreeGroup.Red.Step.not (L₁ := []))
  simpa [FreeGroup.of] using h

/-- The cut equation $`m_0m_1 = x` has no solution with respect to a value of $`x` that is a letter,
since a one-letter word is not a product of two nonempty words. In particular the pieces
$`(a, a^{-1}b)` are not a solution at $`x = b`: the word $`a a^{-1} b` is not reduced as written. -/
theorem not_isSolution_oneInterval_two_of_letter (a : A) {α : Fin 2 → List (A × Bool)} :
    ¬ (oneInterval A 2).IsSolution (fun _ => FreeGroup.of a) α := by
  classical exact not_isSolution_oneInterval_of_length_lt (by simp)

/-! ### Substituting the parameters -/

section MapParam

variable (P) {X' : Type*}

/-- The cut equation obtained from {lean}`P` by substituting the word $`l x \in F(A)[X']` for each
parameter $`x` in the parameter labels; the intervals and their partitions are unchanged. For a
labelling of parameters by letters this is the relabelling in the proof of Kharlampovich–Myasnikov,
Theorem 8; for an $`F(A)`-automorphism $`\varphi` of $`F(A)[X]`, with $`l x = \varphi x`, it is the
cut equation $`\Pi_{\varphi}` of their §7.4. -/
def mapParam (l : X → GX (FreeGroup A) X') : CutEquation A E X' M where
  paramLabel σ := eval (inl : FreeGroup A →* GX (FreeGroup A) X') l (P.paramLabel σ)
  pieceLabel := P.pieceLabel

@[simp]
theorem mapParam_paramLabel (l : X → GX (FreeGroup A) X') (σ : E) :
    (P.mapParam l).paramLabel σ =
      eval (inl : FreeGroup A →* GX (FreeGroup A) X') l (P.paramLabel σ) := (rfl)

@[simp]
theorem mapParam_pieceLabel (l : X → GX (FreeGroup A) X') (σ : E) :
    (P.mapParam l).pieceLabel σ = P.pieceLabel σ := (rfl)

/-- Substituting each parameter by itself leaves a cut equation unchanged. -/
@[simp]
theorem mapParam_inr_of : P.mapParam (fun x => inr (FreeGroup.of x)) = P :=
  CutEquation.ext (funext fun σ => by simp) rfl

/-- Substituting the words {lean}`l` and then the words {lean}`l'` is substituting the words
{lean}`l` with {lean}`l'` substituted into them. -/
@[simp]
theorem mapParam_mapParam {X'' : Type*} (l : X → GX (FreeGroup A) X')
    (l' : X' → GX (FreeGroup A) X'') :
    (P.mapParam l).mapParam l' =
      P.mapParam fun x => eval (inl : FreeGroup A →* GX (FreeGroup A) X'') l' (l x) := by
  refine CutEquation.ext (funext fun σ => ?_) rfl
  rw [mapParam_paramLabel, ← funext (wordMap_apply (ι := inl) l l')]
  exact DFunLike.congr_fun (eval_comp_eval l l') (P.paramLabel σ)

/-- The substituted parameter label of an interval takes at {lean}`v` the value of the original
label at the values of the substituted words at {lean}`v`. -/
theorem eval_mapParam_paramLabel {H : Type*} [Group H] (ι : FreeGroup A →* H)
    (l : X → GX (FreeGroup A) X') (v : X' → H) (σ : E) :
    eval ι v ((P.mapParam l).paramLabel σ) = eval ι (wordMap ι l v) (P.paramLabel σ) :=
  DFunLike.congr_fun (eval_comp_eval l v) (P.paramLabel σ)

variable {P} {l : X → GX (FreeGroup A) X'} {β' : X' → FreeGroup A}

/-- Values of the pieces are a group solution of the substituted cut equation with respect to
{lean}`β'` exactly when they are a group solution of the original one with respect to the values of
the substituted words at {lean}`β'`. -/
@[simp]
theorem isGroupSolution_mapParam_iff {α : M → FreeGroup A} : (P.mapParam l).IsGroupSolution β' α ↔
    P.IsGroupSolution (wordMap (MonoidHom.id (FreeGroup A)) l β') α := by
  simp only [isGroupSolution_iff, eval_mapParam_paramLabel, pieceElement_def, mapParam_pieceLabel]

/-- A tuple of words is a solution of the substituted cut equation with respect to {lean}`β'`
exactly when it is a solution of the original one with respect to the values of the substituted
words at {lean}`β'`. -/
@[simp]
theorem isSolution_mapParam_iff {α : M → List (A × Bool)} : (P.mapParam l).IsSolution β' α ↔
    P.IsSolution (wordMap (MonoidHom.id (FreeGroup A)) l β') α := by
  simp [isSolution_iff]

end MapParam

/-! ### Back-substitution of group solutions -/

section BackSubst

variable {E' M' E'' M'' : Type*}

/-- Words {lean}`μ` in the parameters {lean}`X`, the pieces {lean}`M'` of a cut equation {lean}`P'`
and the constants of $`F(A)` _back-substitute_ {lean}`P'` into {lean}`P` at the parameter values
{lean}`β` when, for every group solution $`\alpha'` of {lean}`P'` with respect to {lean}`β`, the
values of the words {lean}`μ` at {lean}`β` and $`\alpha'` form a group solution of {lean}`P` with
respect to {lean}`β`. Kharlampovich–Myasnikov (§7.4, Claim 4) give, for a transformation $`T` of a
cut equation $`\Pi`, words $`M_\mu` expressing the pieces of $`\Pi` through those of $`T(\Pi)` at
the given solution; in the proof of their Theorem 9 (Case 1) these words are composed along a
sequence of transformations and applied to group solutions other than the given one. Since the words
may contain constants, such words exist at a single {lean}`β` as soon as {lean}`P` has a group
solution there; the point is to use the same words {lean}`μ` for a family of parameter values. -/
def IsBackSubst (P' : CutEquation A E' X M') (P : CutEquation A E X M) (β : X → FreeGroup A)
    (μ : M → GX (FreeGroup A) (X ⊕ M')) : Prop :=
  ∀ α' : M' → FreeGroup A, P'.IsGroupSolution β α' →
    P.IsGroupSolution β (wordMap (MonoidHom.id (FreeGroup A)) μ (Sum.elim β α'))

variable {P' : CutEquation A E' X M'} {P : CutEquation A E X M} {β : X → FreeGroup A}
  {μ : M → GX (FreeGroup A) (X ⊕ M')}

theorem isBackSubst_iff : IsBackSubst P' P β μ ↔ ∀ α' : M' → FreeGroup A, P'.IsGroupSolution β α' →
    P.IsGroupSolution β (wordMap (MonoidHom.id (FreeGroup A)) μ (Sum.elim β α')) :=
  Iff.rfl

/-- A back-substitution turns every group solution of {lean}`P'` into a group solution of {lean}`P`
with respect to the same parameter values. -/
theorem IsBackSubst.isGroupSolution (h : IsBackSubst P' P β μ) {α' : M' → FreeGroup A}
    (hα' : P'.IsGroupSolution β α') :
    P.IsGroupSolution β (wordMap (MonoidHom.id (FreeGroup A)) μ (Sum.elim β α')) :=
  h α' hα'

variable (P β) in
/-- Every cut equation back-substitutes into itself by its own pieces. -/
theorem IsBackSubst.refl : IsBackSubst P P β fun m => inr (FreeGroup.of (Sum.inr m)) :=
  fun α' hα' => by simpa only [wordMap_inr_of, Sum.elim_comp_inr] using hα'

/-- Back-substitutions compose: substituting the words {lean}`μ'` for the pieces of {lean}`P'` in
the words {lean}`μ` back-substitutes {lean}`P''` into {lean}`P`. -/
theorem IsBackSubst.trans {P'' : CutEquation A E'' X M''} {μ' : M' → GX (FreeGroup A) (X ⊕ M'')}
    (h' : IsBackSubst P'' P' β μ') (h : IsBackSubst P' P β μ) :
    IsBackSubst P'' P β fun m => eval (inl : FreeGroup A →* GX (FreeGroup A) (X ⊕ M''))
      (Sum.elim (fun x => inr (FreeGroup.of (Sum.inl x))) μ') (μ m) := fun α'' hα'' => by
  simpa only [← wordMap_wordMap, wordMap_sumElim, wordMap_inr_of, Sum.elim_comp_inl] using
    h.isGroupSolution (h'.isGroupSolution hα'')

/-- Substituting the words {lean}`l` in the parameters {lean}`X'` for the parameters of {lean}`P'`
and {lean}`P`, and into the words {lean}`μ` by the extension of this substitution by the identity on
the pieces {lean}`M'`, gives a back-substitution at {lean}`β'` exactly when {lean}`μ`
back-substitutes {lean}`P'` into {lean}`P` at the values of the words {lean}`l` at {lean}`β'`. In
the proof of Kharlampovich–Myasnikov, Theorem 9 (Case 1), the composed words are words in
$`X^{\varphi}`, which are then read as words in {lean}`X`. -/
@[simp↓]
theorem isBackSubst_mapParam_iff {X' : Type*} {l : X → GX (FreeGroup A) X'}
    {β' : X' → FreeGroup A} :
    IsBackSubst (P'.mapParam l) (P.mapParam l) β' (fun m => sumExtend M' (evalGHom inl l) (μ m)) ↔
      IsBackSubst P' P (wordMap (MonoidHom.id (FreeGroup A)) l β') μ := by
  have h (α' : M' → FreeGroup A) : wordMap (MonoidHom.id (FreeGroup A))
      (fun m => sumExtend M' (evalGHom inl l) (μ m)) (Sum.elim β' α') =
      wordMap (MonoidHom.id (FreeGroup A)) μ (Sum.elim (wordMap (MonoidHom.id _) l β') α') :=
    funext fun m => by simp
  simp only [isBackSubst_iff, isGroupSolution_mapParam_iff, h]

/-- The product $`m_0 \cdots m_{n-1}` of the pieces of $`m_0 \cdots m_{n-1} = x` back-substitutes
this cut equation into the cut equation $`m = x` of one piece, at every value of $`x`. -/
theorem isBackSubst_oneInterval_prod (n : ℕ) {β : Unit → FreeGroup A} :
    IsBackSubst (oneInterval A n) (oneInterval A 1) β
      fun _ => (List.ofFn fun i => inr (FreeGroup.of (Sum.inr i))).prod := fun α' hα' => by
  simpa [isGroupSolution_oneInterval_iff, map_list_prod, List.map_ofFn, Function.comp_def] using hα'

end BackSubst

end CutEquation

end TauCeti
