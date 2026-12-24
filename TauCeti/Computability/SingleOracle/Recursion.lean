/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Computability.SingleOracle.Universal
import TauCeti.Data.PFun.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Recursion for oracle programs

{forward (full := TauCeti.Oracle.Single.Code.fixedPoint)}`Code.fixedPoint` uses
{forward_lean (ns := TauCeti.Oracle.Single.Code)}`Code.curry` to compile self-reference. The
compiler is primitive recursive on programs and supplies its own program number as data. Its
semantic equation holds for every partial oracle.

{forward (full := TauCeti.Oracle.Single.Code.fixed_point)}`Code.fixed_point` is the corresponding
Rogers theorem: every computable transformation of programs has one semantic fixed point
simultaneously for all total oracles. Totality is needed only for the Rogers theorems, because they
use the universal oracle interpreter. The parameterized versions
{forward (full := TauCeti.Oracle.Single.Code.fixedPointParam)}`Code.fixedPointParam` and
{forward (full := TauCeti.Oracle.Single.Code.fixed_point_param)}`Code.fixed_point_param` retain a
free numerical parameter while supplying the index of each specialized program to its own
computation.

## References

* R. I. Soare, _Recursively Enumerable Sets and Degrees_, Springer, 1987, I.3 and III.1.
* M. Carneiro, _Formalizing computability theory via partial recursive functions_, ITP 2019.
  Self-reference uses diagonal parameter specialization.
-/

public section

open Encodable Denumerable

namespace TauCeti.Oracle.Single.Code

/-! ### A self-reference compiler -/

/-- The number of the specialization of the program numbered {lean}`n` to {lean}`n`. -/
private def diagonal (n : ℕ) : ℕ :=
  encode (curry (ofNat Code n) n)

private theorem primrec_diagonal : Primrec diagonal :=
  Primrec.encode.comp (primrec₂_curry.comp (Primrec.ofNat Code) Primrec.id)

/-- One fixed ordinary program computes diagonal specialization. -/
private noncomputable def diagonalCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 primrec_diagonal.to_comp.partrec).choose

private theorem eval_diagonalCode (n : ℕ) :
    diagonalCode.eval n = Part.some (diagonal n) := by
  have h := (Nat.Partrec.Code.exists_code.1 primrec_diagonal.to_comp.partrec).choose_spec
  simpa [diagonalCode] using congrFun h n

/-- On input $`\langle n,x\rangle`, call {lean}`c` with
$`\langle\operatorname{diagonal}(n),x\rangle`. -/
private noncomputable def recursionBody (c : Code) : Code :=
  comp c (pair (comp diagonalCode.toSingleOracleCode left) right)

private theorem primrec_recursionBody : Primrec recursionBody :=
  primrec₂_comp.comp Primrec.id (Primrec.const _)

private theorem eval_recursionBody (O : ℕ →. ℕ) (c : Code) (n x : ℕ) :
    eval O (recursionBody c) (Nat.pair n x) = eval O c (Nat.pair (diagonal n) x) := by
  simp [recursionBody, eval_diagonalCode, Seq.seq]

/-- A primitive recursive self-reference compiler. The resulting program runs {lean}`c` with its
own number as the first input. The chosen ordinary diagonal program is fixed once and for all. -/
noncomputable def fixedPoint (c : Code) : Code :=
  curry (recursionBody c) (encode (recursionBody c))

/-- Self-reference is a primitive recursive transformation of program syntax. -/
theorem primrec_fixedPoint : Primrec fixedPoint :=
  primrec₂_curry.comp primrec_recursionBody (Primrec.encode.comp primrec_recursionBody)

/-- The compiled program supplies its own number to {lean}`c`, for every partial oracle. -/
@[simp]
theorem eval_fixedPoint (O : ℕ →. ℕ) (c : Code) (x : ℕ) :
    eval O (fixedPoint c) x = eval O c (Nat.pair (encode (fixedPoint c)) x) := by
  rw [fixedPoint, eval_curry, eval_recursionBody]
  simp only [diagonal, ofNat_encode]

/-! ### Self-reference with a free parameter -/

/-- Given a program number and a parameter, return the specialized program number. -/
private def specialize (n : ℕ) : ℕ :=
  encode (curry (ofNat Code n.unpair.1) n.unpair.2)

private theorem primrec_specialize : Primrec specialize :=
  Primrec.encode.comp (primrec₂_curry.comp
    ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair))

private noncomputable def specializeCode : Nat.Partrec.Code :=
  (Nat.Partrec.Code.exists_code.1 primrec_specialize.to_comp.partrec).choose

private theorem eval_specializeCode (n a : ℕ) :
    specializeCode.eval (Nat.pair n a) = Part.some (encode (curry (ofNat Code n) a)) := by
  have h := (Nat.Partrec.Code.exists_code.1 primrec_specialize.to_comp.partrec).choose_spec
  simpa [specializeCode, specialize] using congrFun h (Nat.pair n a)

/-- Rearrange $`\langle \mathit{self}, \langle a, x\rangle\rangle` into
$`\langle a, \langle \operatorname{specialize}(\mathit{self}, a), x\rangle\rangle`. -/
private noncomputable def parameterBody (c : Code) : Code :=
  comp c (pair (comp left right)
    (pair (comp specializeCode.toSingleOracleCode (pair left (comp left right)))
      (comp right right)))

private theorem primrec_parameterBody : Primrec parameterBody :=
  primrec₂_comp.comp Primrec.id (Primrec.const _)

private theorem eval_parameterBody (O : ℕ →. ℕ) (c : Code) (n a x : ℕ) :
    eval O (parameterBody c) (Nat.pair n (Nat.pair a x)) =
      eval O c (Nat.pair a (Nat.pair (encode (curry (ofNat Code n) a)) x)) := by
  simp [parameterBody, eval_specializeCode, Seq.seq]

/-- The parameterized self-reference compiler. On input $`x` the compiled program passes
$`\langle a, \langle \text{its own number}, x\rangle\rangle` to {lean}`c`. -/
noncomputable def fixedPointParam (c : Code) (a : ℕ) : Code :=
  curry (fixedPoint (parameterBody c)) a

/-- Parameterized self-reference is primitive recursive in both the source and the parameter. -/
theorem primrec₂_fixedPointParam : Primrec₂ fixedPointParam :=
  primrec₂_curry.comp
    (primrec_fixedPoint.comp (primrec_parameterBody.comp Primrec.fst)) Primrec.snd

/-- The specialized program supplies its own, parameter-specific number, not the number of
the unspecialized family. The equation holds for every partial oracle. -/
@[simp]
theorem eval_fixedPointParam (O : ℕ →. ℕ) (c : Code) (a x : ℕ) :
    eval O (fixedPointParam c a) x =
      eval O c (Nat.pair a (Nat.pair (encode (fixedPointParam c a)) x)) := by
  rw [fixedPointParam, eval_curry, eval_fixedPoint, eval_parameterBody]
  simp only [ofNat_encode]

/-! ### Rogers' theorem -/

/-- The parameterized Rogers theorem. A computable family of program transformations admits
a primitive recursive family of fixed points, uniformly for all total oracles. -/
theorem fixed_point_param {f : ℕ → Code → Code} (hf : Computable₂ f) :
    ∃ g : ℕ → Code, Primrec g ∧ ∀ (O : ℕ → ℕ) a,
      eval (O : ℕ →. ℕ) (f a (g a)) = eval (O : ℕ →. ℕ) (g a) := by
  have h : Computable fun n : ℕ => encode (f n.unpair.1 (ofNat Code n.unpair.2)) :=
    Computable.encode.comp (hf.comp (Computable.fst.comp Computable.unpair)
      ((Computable.ofNat Code).comp (Computable.snd.comp Computable.unpair)))
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.exists_code.1 h.partrec
  have ht' (a n : ℕ) : t.eval (Nat.pair a n) = Part.some (encode (f a (ofNat Code n))) := by
    simpa using congrFun ht (Nat.pair a n)
  let body := comp universal
    (pair (comp t.toSingleOracleCode (pair left (comp left right))) (comp right right))
  refine ⟨fixedPointParam body,
    primrec₂_fixedPointParam.comp (Primrec.const body) Primrec.id, fun O a => funext fun x => ?_⟩
  rw [eval_fixedPointParam]
  simp [body, ht', Seq.seq]

/-- Every computable transformation of oracle programs has a single semantic fixed point
simultaneously for all total oracles. The program is chosen before the oracle. -/
theorem fixed_point {f : Code → Code} (hf : Computable f) :
    ∃ c : Code, ∀ O : ℕ → ℕ, eval (O : ℕ →. ℕ) (f c) = eval (O : ℕ →. ℕ) c := by
  obtain ⟨g, -, hg⟩ := fixed_point_param (f := fun _ c => f c) (hf.comp Computable.snd)
  exact ⟨g 0, fun O => hg O 0⟩

end TauCeti.Oracle.Single.Code
