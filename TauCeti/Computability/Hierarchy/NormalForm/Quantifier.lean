/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.Hierarchy.NormalForm.Basic
import TauCeti.Data.PFun.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Effective quantifier addition on arithmetical normal-form codes

This file implements number quantification of the first free variable as a primitive recursive,
oracle-independent map on displayed normal-form codes
({forward_lean (ns := TauCeti.ArithmeticalHierarchy.NormalFormCode.IsValid)}`NormalFormCode`):

* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.addExists)}`NormalFormCode.addExists`:
  existential quantification, with prefix
  {name (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addExists)}`QuantifierPrefix.addExists`
  applied to
  {name (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.quantifiers)}`NormalFormCode.quantifiers`
  of $`nf`;
* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.addForall)}`NormalFormCode.addForall`:
  universal quantification, with prefix
  {name (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.addForall)}`QuantifierPrefix.addForall`
  applied to
  {name (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.quantifiers)}`NormalFormCode.quantifiers`
  of $`nf`.

When the new quantifier has the same kind as the leading block of the prefix ($`\exists` in front of
$`\operatorname{sigma}(n)`, $`\forall` in front of $`\operatorname{pi}(n)`), the two adjacent
quantifiers are contracted into one through {name}`Nat.pair`, so the prefix stays alternating and
the depth does not grow; otherwise the prefix gains one alternation. The matrix program is the
original one, precomposed with a program adapting the variable list
({name (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.expandExists)}`QuantifierPrefix.expandExists`,
{name (full := TauCeti.ArithmeticalHierarchy.QuantifierPrefix.expandForall)}`QuantifierPrefix.expandForall`)
that unpairs the contracted bound variable. In particular $`\Sigma^0_{n+1}(Z)` is effectively closed
under $`\exists`, $`\Pi^0_{n+1}(Z)` under $`\forall`, and an $`\exists` in front of a $`\Pi^0_n(Z)`
code yields a $`\Sigma^0_{n+1}(Z)` code, uniformly in the code and for every oracle $`Z`.

## Main results

* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.primrec_addExists)}`NormalFormCode.primrec_addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.primrec_addForall)}`NormalFormCode.primrec_addForall`:
  the transformations are primitive recursive.
* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.evalList_addExists)}`NormalFormCode.evalList_addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.evalList_addForall)}`NormalFormCode.evalList_addForall`:
  the semantic equations, which hold for every code and every oracle.
* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.IsValid.addExists)}`NormalFormCode.IsValid.addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.IsValid.addForall)}`NormalFormCode.IsValid.addForall`:
  validity is preserved when there is a free variable to quantify.
* {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.holds_addExists)}`NormalFormCode.holds_addExists`,
  {forward (full := TauCeti.ArithmeticalHierarchy.NormalFormCode.holds_addForall)}`NormalFormCode.holds_addForall`:
  the semantic equations on tuples.

## References

* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, Chapter IV.1.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalHierarchy

namespace NormalFormCode

/-! ### The variable-list adapter -/

private noncomputable def expandExistsBase : Code :=
  (Code.exists_code_of_computable₂ QuantifierPrefix.primrec₂_expandExists.to_comp).choose

-- The program sending an encoded variable list `l` to the encoding of `p.expandExists l`.
private noncomputable def expandExistsCode (p : QuantifierPrefix) : Code :=
  Code.curry expandExistsBase (encode p)

private theorem eval_expandExistsCode (O : ℕ →. ℕ) (p : QuantifierPrefix) (l : List ℕ) :
    Code.eval O (expandExistsCode p) (encode l) = Part.some (encode (p.expandExists l)) := by
  rw [expandExistsCode, Code.eval_curry]
  exact (Code.exists_code_of_computable₂ QuantifierPrefix.primrec₂_expandExists.to_comp).choose_spec
    O p l

private theorem primrec_expandExistsCode : Primrec expandExistsCode :=
  Code.primrec₂_curry.comp (Primrec.const expandExistsBase) Primrec.encode

-- Precomposing a matrix with the adapter evaluates the matrix on the adapted list.
private theorem eval_comp_expandExistsCode (O : ℕ →. ℕ) (c : Code) (p : QuantifierPrefix)
    (l : List ℕ) :
    Code.eval O (Code.comp c (expandExistsCode p)) (encode l) =
      Code.eval O c (encode (p.expandExists l)) := by
  rw [Code.eval_comp, eval_expandExistsCode, PFun.some_bind]

/-! ### Existential quantification -/

/-- Effective existential quantification of the first free variable of a normal-form code. The
prefix becomes {lean}`nf.quantifiers.addExists`, contracting the new quantifier into a leading
existential block through {name}`Nat.pair`, and the arity becomes {lean}`nf.arity - 1`: one less
when {lean}`nf` has a free variable, unchanged at arity $`0`. -/
noncomputable def addExists (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers.addExists, nf.arity - 1, Code.comp nf.matrix (expandExistsCode nf.quantifiers)⟩

/-- Existential quantification applies {name}`QuantifierPrefix.addExists` to the prefix. -/
@[simp]
theorem quantifiers_addExists (nf : NormalFormCode) :
    nf.addExists.quantifiers = nf.quantifiers.addExists := (rfl)

/-- Existential quantification lowers the arity to {lean}`nf.arity - 1`, binding the first free
variable when there is one; arity $`0` is unchanged. -/
@[simp]
theorem arity_addExists (nf : NormalFormCode) : nf.addExists.arity = nf.arity - 1 := (rfl)

private theorem matrix_addExists (nf : NormalFormCode) :
    nf.addExists.matrix = Code.comp nf.matrix (expandExistsCode nf.quantifiers) := (rfl)

/-- Existential quantification builds its matrix program from {lean}`nf.matrix` precomposed with an
oracle-independent program applying {name}`QuantifierPrefix.expandExists` to the variable list. -/
theorem exists_matrix_addExists (nf : NormalFormCode) :
    ∃ c : Code, nf.addExists.matrix = Code.comp nf.matrix c ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c (encode l) = Part.some (encode (nf.quantifiers.expandExists l)) :=
  ⟨expandExistsCode nf.quantifiers, matrix_addExists nf, fun O l => eval_expandExistsCode O _ l⟩

/-- Existential quantification is primitive recursive on normal-form codes. -/
theorem primrec_addExists : Primrec addExists :=
  primrec_mk.comp
    ((QuantifierPrefix.primrec_addExists.comp primrec_quantifiers).pair
      ((Primrec.nat_sub.comp primrec_arity (Primrec.const 1)).pair
        (Code.primrec₂_comp.comp primrec_matrix
          (primrec_expandExistsCode.comp primrec_quantifiers))))

-- The matrix program of `nf.addExists` runs `nf.matrix` on the adapted variable list.
private theorem eval_matrix_addExists (O : ℕ →. ℕ) (nf : NormalFormCode) (l : List ℕ) :
    Code.eval O nf.addExists.matrix (encode l) =
      Code.eval O nf.matrix (encode (nf.quantifiers.expandExists l)) := by
  rw [matrix_addExists, eval_comp_expandExistsCode]

/-- The matrix of {lean}`nf.addExists` evaluates the matrix of {lean}`nf` on the adapted variable
list. -/
@[simp]
theorem matrixHolds_addExists (Z : Set ℕ) (nf : NormalFormCode) (l : List ℕ) :
    nf.addExists.MatrixHolds Z l ↔ nf.MatrixHolds Z (nf.quantifiers.expandExists l) := by
  rw [matrixHolds_iff, matrixHolds_iff, eval_matrix_addExists]

/-- Semantic equation for existential quantification: {lean}`nf.addExists` holds of {lean}`xs`
exactly when {lean}`nf` holds of $`y :: \mathit{xs}` for some $`y`. This holds for every code and
every oracle. -/
@[simp]
theorem evalList_addExists (Z : Set ℕ) (nf : NormalFormCode) (xs : List ℕ) :
    nf.addExists.EvalList Z xs ↔ ∃ y, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff]
  rw [quantifiers_addExists, ← QuantifierPrefix.eval_addExists]
  exact QuantifierPrefix.eval_congr fun l => matrixHolds_addExists Z nf l

/-- Existential quantification preserves validity when {lean}`nf` has a free variable to bind. -/
theorem IsValid.addExists {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) : nf.addExists.IsValid Z := by
  refine isValid_iff.2 fun l hl => ?_
  rw [quantifiers_addExists, arity_addExists] at hl
  have hle : nf.quantifiers.addExists.depth ≤ l.length := by omega
  have hlen := QuantifierPrefix.length_expandExists hle
  obtain ⟨b, hb⟩ := isValid_iff.1 h (nf.quantifiers.expandExists l) (by omega)
  exact ⟨b, by rwa [eval_matrix_addExists]⟩

/-- Binding one free variable lowers a positive arity by exactly one. -/
theorem arity_addExists_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) :
    nf.addExists.arity + 1 = nf.arity := by
  rw [arity_addExists]
  omega

/-- Semantic equation for existential quantification on tuples: the bound variable is the first
coordinate of the tuples of {lean}`nf`. -/
theorem holds_addExists (Z : Set ℕ) {nf : NormalFormCode} (ha : nf.arity ≠ 0)
    (x : Fin nf.addExists.arity → ℕ) :
    nf.addExists.Holds Z x ↔
      ∃ y, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_addExists_add_one ha).symm) := by
  simp only [holds_iff, evalList_addExists, Function.comp_def]
  refine exists_congr fun y => ?_
  rw [← List.ofFn_congr (arity_addExists_add_one ha) (Fin.cons y x), List.ofFn_cons]

/-! ### Universal quantification -/

/-- Effective universal quantification of the first free variable of a normal-form code. The prefix
becomes {lean}`nf.quantifiers.addForall`, contracting the new quantifier into a leading universal
block through {name}`Nat.pair`, and the arity becomes {lean}`nf.arity - 1`: one less when {lean}`nf`
has a free variable, unchanged at arity $`0`. -/
noncomputable def addForall (nf : NormalFormCode) : NormalFormCode :=
  ⟨nf.quantifiers.addForall, nf.arity - 1,
    Code.comp nf.matrix (expandExistsCode nf.quantifiers.dual)⟩

/-- Universal quantification applies {name}`QuantifierPrefix.addForall` to the prefix. -/
@[simp]
theorem quantifiers_addForall (nf : NormalFormCode) :
    nf.addForall.quantifiers = nf.quantifiers.addForall := (rfl)

/-- Universal quantification lowers the arity to {lean}`nf.arity - 1`, binding the first free
variable when there is one; arity $`0` is unchanged. -/
@[simp]
theorem arity_addForall (nf : NormalFormCode) : nf.addForall.arity = nf.arity - 1 := (rfl)

private theorem matrix_addForall (nf : NormalFormCode) :
    nf.addForall.matrix = Code.comp nf.matrix (expandExistsCode nf.quantifiers.dual) := (rfl)

/-- Universal quantification builds its matrix program from {lean}`nf.matrix` precomposed with an
oracle-independent program applying {name}`QuantifierPrefix.expandForall` to the variable list. -/
theorem exists_matrix_addForall (nf : NormalFormCode) :
    ∃ c : Code, nf.addForall.matrix = Code.comp nf.matrix c ∧
      ∀ (O : ℕ →. ℕ) (l : List ℕ),
        Code.eval O c (encode l) = Part.some (encode (nf.quantifiers.expandForall l)) :=
  ⟨expandExistsCode nf.quantifiers.dual, matrix_addForall nf, fun O l => by
    rw [eval_expandExistsCode, QuantifierPrefix.expandExists_dual]⟩

/-- Universal quantification is primitive recursive on normal-form codes. -/
theorem primrec_addForall : Primrec addForall :=
  primrec_mk.comp
    ((QuantifierPrefix.primrec_addForall.comp primrec_quantifiers).pair
      ((Primrec.nat_sub.comp primrec_arity (Primrec.const 1)).pair
        (Code.primrec₂_comp.comp primrec_matrix
          (primrec_expandExistsCode.comp
            (QuantifierPrefix.primrec_dual.comp primrec_quantifiers)))))

-- The matrix program of `nf.addForall` runs `nf.matrix` on the adapted variable list.
private theorem eval_matrix_addForall (O : ℕ →. ℕ) (nf : NormalFormCode) (l : List ℕ) :
    Code.eval O nf.addForall.matrix (encode l) =
      Code.eval O nf.matrix (encode (nf.quantifiers.expandForall l)) := by
  rw [matrix_addForall, eval_comp_expandExistsCode, QuantifierPrefix.expandExists_dual]

/-- The matrix of {lean}`nf.addForall` evaluates the matrix of {lean}`nf` on the adapted variable
list. -/
@[simp]
theorem matrixHolds_addForall (Z : Set ℕ) (nf : NormalFormCode) (l : List ℕ) :
    nf.addForall.MatrixHolds Z l ↔ nf.MatrixHolds Z (nf.quantifiers.expandForall l) := by
  rw [matrixHolds_iff, matrixHolds_iff, eval_matrix_addForall]

/-- Semantic equation for universal quantification: {lean}`nf.addForall` holds of {lean}`xs` exactly
when {lean}`nf` holds of $`y :: \mathit{xs}` for every $`y`. This holds for every code and every
oracle. -/
@[simp]
theorem evalList_addForall (Z : Set ℕ) (nf : NormalFormCode) (xs : List ℕ) :
    nf.addForall.EvalList Z xs ↔ ∀ y, nf.EvalList Z (y :: xs) := by
  simp only [evalList_iff]
  rw [quantifiers_addForall, ← QuantifierPrefix.eval_addForall]
  exact QuantifierPrefix.eval_congr fun l => matrixHolds_addForall Z nf l

/-- Universal quantification preserves validity when {lean}`nf` has a free variable to bind. -/
theorem IsValid.addForall {Z : Set ℕ} {nf : NormalFormCode} (h : nf.IsValid Z)
    (ha : nf.arity ≠ 0) : nf.addForall.IsValid Z := by
  refine isValid_iff.2 fun l hl => ?_
  rw [quantifiers_addForall, arity_addForall] at hl
  have hle : nf.quantifiers.addForall.depth ≤ l.length := by omega
  have hlen := QuantifierPrefix.length_expandForall hle
  obtain ⟨b, hb⟩ := isValid_iff.1 h (nf.quantifiers.expandForall l) (by omega)
  exact ⟨b, by rwa [eval_matrix_addForall]⟩

/-- Binding one free variable lowers a positive arity by exactly one. -/
theorem arity_addForall_add_one {nf : NormalFormCode} (ha : nf.arity ≠ 0) :
    nf.addForall.arity + 1 = nf.arity := by
  rw [arity_addForall]
  omega

/-- Semantic equation for universal quantification on tuples: the bound variable is the first
coordinate of the tuples of {lean}`nf`. -/
theorem holds_addForall (Z : Set ℕ) {nf : NormalFormCode} (ha : nf.arity ≠ 0)
    (x : Fin nf.addForall.arity → ℕ) :
    nf.addForall.Holds Z x ↔
      ∀ y, nf.Holds Z (Fin.cons y x ∘ Fin.cast (arity_addForall_add_one ha).symm) := by
  simp only [holds_iff, evalList_addForall, Function.comp_def]
  refine forall_congr' fun y => ?_
  rw [← List.ofFn_congr (arity_addForall_add_one ha) (Fin.cons y x), List.ofFn_cons]

end NormalFormCode

end TauCeti.ArithmeticalHierarchy
