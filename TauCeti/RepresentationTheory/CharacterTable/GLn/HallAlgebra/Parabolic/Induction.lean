/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Block.Character
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import scripts.DocRoles

set_option doc.verso true

/-!
# Parabolic induction of characters from the Hall algebra

Let $`k` be a finite field, $`n` a finite index type, and $`b : n \to \iota` a ranking into a linear
order with all levels contained in a finset $`s`. The block upper-triangular matrices form the
parabolic subgroup $`P_b` = {forward_lean}`TauCeti.blockTriangularGroup k b` of
$`\operatorname{GL}(n, k)`, with diagonal block homomorphisms
{name (full := TauCeti.BlockTriangularGroup.diagBlock)}`BlockTriangularGroup.diagBlock` $`b` $`a`, a
group homomorphism from $`P_b` to $`\operatorname{GL}(\{i \mid b(i) = a\}, k)`.

By Frobenius reciprocity in the Hall algebra
({name}`TauCeti.HallAlgebra.expect_toClassFunction_prod_rankPart`) and for induced class functions
({name}`TauCeti.characterPairing_ind`), together with nondegeneracy of
{name (full := TauCeti.ClassFunction.characterPairing)}`ClassFunction.characterPairing`
({name}`TauCeti.ClassFunction.characterPairing_nondegenerate`), the restriction to
$`\operatorname{GL}(n, k)` of the Hall-algebra product
$`\prod_{a \in s} \operatorname{rankPart}(\#\{i \mid b(i) = a\}, F(a))` agrees pointwise with the
induced class function
$`\operatorname{indClassFun}_{P_b}\left(p \mapsto \prod_{a \in s} F(a)(p_a)\right)`
({forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun`).

When each $`F(a)` is a determinant character $`\operatorname{detChar}(\chi(a))` for
$`\chi : \iota \to \operatorname{MulChar}(k, \mathbb{C})`, this class function is the character of
the representation of $`\operatorname{GL}(n, k)` induced from the one-dimensional character
$`p \mapsto \prod_{a \in s} \chi(a)(\det p_a)` of $`P_b`
({forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_character_indFDRep`), and
its degree at the identity matrix is the parabolic index $`[\operatorname{GL} n k : P_b]`
({forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_one`).

## Main results

* {forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_eq_indClassFun`: pointwise
  identification of the Hall-algebra product on $`\operatorname{GL}(n, k)` with
  {name}`Subgroup.indClassFun` from $`\operatorname{blockTriangularGroup}(k, b)`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_character_indFDRep`: for
  determinant characters $`\operatorname{detChar}(\chi(a))`, the Hall-algebra product on
  $`\operatorname{GL}(n, k)` is the character of the induced representation from
  $`\operatorname{blockTriangularGroup}(k, b)`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_one`: evaluation at
  $`1 \in \operatorname{GL} n k` gives the parabolic index {name}`Subgroup.index` of
  {name (full := TauCeti.blockTriangularGroup)}`blockTriangularGroup` $`k` $`b`.
* {forward}`TauCeti.HallAlgebra.toClassFunction_prod_rankPart_detChar_eq_indClassFun`:
  pointwise identification of the determinant-character product with {name}`Subgroup.indClassFun` of
  {name (full := TauCeti.BlockTriangularGroup.detProdChar)}`BlockTriangularGroup.detProdChar`.
* {forward}`TauCeti.HallAlgebra.star_toClassFunction_prod_rankPart_detChar`: complex conjugation of
  the determinant-character product equals {name}`Subgroup.indClassFun` of the inverse
  {name (full := TauCeti.BlockTriangularGroup.detProdChar)}`detProdChar`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.
* A. V. Zelevinsky, _Representations of finite classical groups: a Hopf algebra approach_,
  Lecture Notes in Math. 869 (1981).
* Adapted from src/Lib/LocalGL/Iwahori/SortedExponents.lean in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  the parabolic-induction identification underlying
  the source's reindexing lemma for nonzero finite sums, generalized here to arbitrary families
  in {name}`TauCeti.HallAlgebra` $`k` and arbitrary finite linear-order rankings $`b : n \to \iota`.
-/

public section

open Matrix
open scoped BigOperators

namespace TauCeti.HallAlgebra

variable {k : Type*} [Field k] [Finite k] {ι : Type*} [LinearOrder ι]

/-- Pointwise identification of the Hall-algebra product on {lean}`GL n k` with the induced class
function from the parabolic subgroup {lean}`blockTriangularGroup k b`. -/
theorem toClassFunction_prod_rankPart_eq_indClassFun {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (F : ι → HallAlgebra k) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun (fun p ↦
        ∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val
          (BlockTriangularGroup.diagBlock b a p)) := by
  classical
  let _ := Fintype.ofFinite k
  set P := blockTriangularGroup k b
  let lhs := (∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n
  let f : ClassFunction ℂ P :=
    ⟨fun p ↦ ∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val
        (BlockTriangularGroup.diagBlock b a p), ClassFunction.mem_iff.mpr fun p q ↦
      Finset.prod_congr rfl fun a _ ↦ by
        rw [map_mul, map_mul, map_inv]; exact ClassFunction.apply_conj _ _ _⟩
  have hG : IsUnit (Nat.card (GL n k) : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (GL n k) : ℂ) := hG.invertible
  have heq : lhs = P.indClassFunction f := by
    refine sub_eq_zero.mp (ClassFunction.characterPairing_nondegenerate.left _ fun Z ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, characterPairing_ind hG f Z,
      ClassFunction.characterPairing_apply, ClassFunction.characterPairing_apply]
    have hrec := congrArg (starRingEnd ℂ) (expect_toClassFunction_prod_rankPart b F hs
      (ClassFunction.map (starRingEnd ℂ) (ClassFunction.invMap Z)))
    simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, map_mul, map_inv₀, map_natCast,
      map_sum, ClassFunction.map_apply, ClassFunction.invMap_apply, starRingEnd_self_apply] at hrec
    simpa only [lhs, f, P, Nat.card_eq_fintype_card, ClassFunction.comap_apply,
      Subgroup.coe_subtype, Subgroup.coe_inv] using hrec
  exact (congrArg Subtype.val heq).trans (funext (Subgroup.indClassFunction_apply P f))

/-- Evaluating the Hall-algebra product on {lean}`GL n k` at $`1` gives the parabolic index
$`[\operatorname{GL}(n, k) : \operatorname{blockTriangularGroup}(k, b)]` times the product of the
values at $`1` on the diagonal blocks. -/
theorem toClassFunction_prod_rankPart_one {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (F : ι → HallAlgebra k) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (F a)).toClassFunction n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) *
        ∏ a ∈ s, ((F a).toClassFunction {i // b i = a}).val 1 := by
  rw [congrFun (toClassFunction_prod_rankPart_eq_indClassFun b F hs) 1,
    Subgroup.indClassFun_apply_one, nsmul_eq_mul]
  simp only [map_one]

/-- For multiplicative characters {lean}`χ : ι → MulChar k ℂ`, the restriction to {lean}`GL n k` of
the Hall-algebra product of $`\operatorname{detChar}(\chi(a))` in the block sizes of {lean}`b` is
the character of the representation induced from the determinant-product linear character of
{lean}`blockTriangularGroup k b`.
-/
theorem toClassFunction_prod_rankPart_detChar_eq_character_indFDRep {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction n).val =
      (indFDRep (k := ℂ) (G := GL n k) (S := blockTriangularGroup k b)
        (FDRep.ofLinearCharacter
          (∏ a ∈ s, (χ a).toUnitHom.comp
            (Matrix.GeneralLinearGroup.det.comp (BlockTriangularGroup.diagBlock b a))))).character
      := by
  rw [toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ (χ a).detChar) hs,
    ← Subgroup.indClassFun_ofFDRep_character]
  congr 1; funext p
  rw [FDRep.char_ofLinearCharacter, MonoidHom.finsetProd_apply,
    ← Units.coeHom_apply, map_prod (Units.coeHom ℂ)]
  exact Finset.prod_congr rfl fun a _ ↦ by
    rw [MulChar.toClassFunction_detChar, Units.coeHom_apply, MonoidHom.comp_apply,
      MonoidHom.comp_apply, MulChar.coe_toUnitHom, Matrix.GeneralLinearGroup.val_det_apply]

/-- The degree (value at $`1`) of the parabolically induced determinant character on {lean}`GL n k`
is the index of the parabolic subgroup {lean}`blockTriangularGroup k b`. -/
theorem toClassFunction_prod_rankPart_detChar_one {n : Type*} [Fintype n] [DecidableEq n]
    (b : n → ι) (χ : ι → MulChar k ℂ) {s : Finset ι} (hs : ∀ i, b i ∈ s) :
    ((∏ a ∈ s, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction
        n).val 1 =
      ((blockTriangularGroup k b).index : ℂ) := by
  rw [toClassFunction_prod_rankPart_one b (fun a ↦ (χ a).detChar) hs]
  simp

/-- On {lean}`GL n k`, the Hall-algebra product of $`\operatorname{detChar}(\chi(a))` in the block
sizes of $`b : n \to \iota` equals {lean}`(blockTriangularGroup k b).indClassFun (k := ℂ)` of
{name}`BlockTriangularGroup.detProdChar`. -/
theorem toClassFunction_prod_rankPart_detChar_eq_indClassFun [Fintype ι] {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) :
    ((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction n).val =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ)) := by
  rw [toClassFunction_prod_rankPart_eq_indClassFun b (fun a ↦ (χ a).detChar)
    (fun _ ↦ Finset.mem_univ _)]
  congr 1; funext p
  simp [BlockTriangularGroup.detProdChar_apply, Units.coe_prod,
    Matrix.GeneralLinearGroup.val_det_apply]

/-- Complex conjugation of the Hall-algebra determinant-character product on {lean}`GL n k` equals
the induced class function of the inverse determinant-product character on
{lean}`blockTriangularGroup k b`.
-/
theorem star_toClassFunction_prod_rankPart_detChar [Fintype ι] {n : Type*} [Fintype n]
    [DecidableEq n] (b : n → ι) (χ : ι → MulChar k ℂ) (g : GL n k) :
    star (((∏ a : ι, rankPart (Fintype.card {i // b i = a}) (χ a).detChar).toClassFunction
        n).val g) =
      (blockTriangularGroup k b).indClassFun
        (fun p ↦ ((BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p⁻¹ : ℂˣ) : ℂ))
        g := by
  rw [toClassFunction_prod_rankPart_detChar_eq_indClassFun]
  have hcomp := congrFun (Subgroup.indClassFun_comp (blockTriangularGroup k b)
    (starRingEnd ℂ).toAddMonoidHom
    (fun p ↦ (BlockTriangularGroup.detProdChar b (fun a ↦ (χ a).toUnitHom) p : ℂ))) g
  refine hcomp.symm.trans (congrFun (congrArg (blockTriangularGroup k b).indClassFun ?_) g)
  funext p
  simp [BlockTriangularGroup.detProdChar_apply, ← Complex.star_def, -RCLike.star_def,
    MulChar.star_apply', MulChar.inv_apply_eq_inv']

end TauCeti.HallAlgebra
