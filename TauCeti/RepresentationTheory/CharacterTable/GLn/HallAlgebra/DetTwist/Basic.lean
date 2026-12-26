/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Basic

import Mathlib.LinearAlgebra.Charpoly.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant character and twisting endomorphisms on the Hall algebra

For a multiplicative character $`\chi`, a {name}`MulChar` from $`k` to $`\mathbb{C}` of a field
$`k`, the determinant character $`\operatorname{detChar}(\chi)` sends a similarity class $`c` to
$`\chi((-1)^{\operatorname{dim}(c)} \cdot \operatorname{coeff}(\operatorname{charpoly}(c), 0))`
(which equals $`\chi(\det(g))` at $`\operatorname{ofEnd}(g)`). Because the determinant is
multiplicative along invariant subspaces and quotients ({name}`LinearMap.det_eq_det_mul_det`),
pointwise multiplication by $`\operatorname{detChar}(\chi)` defines a $`\mathbb{C}`-algebra
endomorphism $`\operatorname{detTwist}(\chi)` of {name}`TauCeti.HallAlgebra` over $`k` when $`k` is
finite. Restricting $`\operatorname{detTwist}(\chi)(F)` to $`\operatorname{GL}_n(k)` via
{name}`TauCeti.HallAlgebra.toClassFunction` gives the restriction of $`F` multiplied pointwise by
$`\chi \circ \det`.

* {forward}`MulChar.detChar`: the class function
  $`c \mapsto \chi((-1)^{\operatorname{dim}(c)} \cdot \operatorname{coeff}(\operatorname{charpoly}(c), 0))`.
* {forward}`MulChar.detChar_apply`: explicit coefficient formula for
  $`\operatorname{detChar}(\chi)(c)`.
* {forward}`MulChar.detChar_ofEnd`:
  $`\operatorname{detChar}(\chi)(\operatorname{ofEnd}(g)) = \chi(\det(g))`.
* {forward}`MulChar.detChar_eq_one_of_dim_eq_zero`: $`\operatorname{detChar}(\chi)(o) = 1` when
  $`\operatorname{dim}(o) = 0`.
* {forward}`MulChar.detChar_ne_zero`: $`\operatorname{detChar}(\chi) \ne 0`.
* {forward}`MulChar.detChar_ofEnd_eq_mul`: multiplicativity of $`\operatorname{detChar}(\chi)` along
  an invariant subspace and its quotient.
* {forward}`MulChar.detTwist`: the $`\mathbb{C}`-algebra endomorphism
  $`F \mapsto (c \mapsto \operatorname{detChar}(\chi)(c) \cdot F(c))` of
  {name (full := TauCeti.HallAlgebra)}`HallAlgebra` over $`k` for finite $`k`.
* {forward}`MulChar.detTwist_apply`: evaluation rule
  $`\operatorname{detTwist}(\chi)(F)(c) = \operatorname{detChar}(\chi)(c) \cdot F(c)`.
* {forward}`MulChar.detTwist_mul`: composition law
  $`\operatorname{detTwist}(\chi_1 \chi_2)(F) = \operatorname{detTwist}(\chi_1)(\operatorname{detTwist}(\chi_2)(F))`.
* {forward}`MulChar.detTwist_constOne`:
  $`\operatorname{detTwist}(\chi)(\operatorname{constOne}) = \operatorname{detChar}(\chi)`.
* {forward}`MulChar.detTwist_rankPart`: $`\operatorname{detTwist}(\chi)` commutes with
  {name}`TauCeti.HallAlgebra.rankPart`.
* {forward}`MulChar.toClassFunction_detChar` and {forward}`MulChar.toClassFunction_detTwist`:
  evaluation of $`\operatorname{detChar}(\chi)` and $`\operatorname{detTwist}(\chi)(F)` on
  $`\operatorname{GL}_n(k)` via {name}`TauCeti.HallAlgebra.toClassFunction`.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic,
  PBC), files
  [src/Lib/LocalGL/Green/TauFunctions.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/TauFunctions.lean)
  (the source's determinant character definition) and
  [src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/main/src/Lib/LocalGL/Green/LabelCharacters.lean)
  (the source's lemma evaluating a label character twisted by the determinant on GL).
-/

public section

open TauCeti TauCeti.HallAlgebra TauCeti.SimilarityClass

namespace MulChar

section Field

variable {k : Type*} [Field k]

/-- The determinant character $`\chi \circ \det` as an element of {lean}`HallAlgebra k`, defined on
a similarity class $`c` via the constant term of its characteristic polynomial. -/
noncomputable def detChar (χ : MulChar k ℂ) : HallAlgebra k :=
  fun c ↦ χ ((-1) ^ c.dim * c.charpoly.coeff 0)

/-- Coefficient formula for the determinant character {lean}`χ.detChar` on an arbitrary similarity
class. -/
theorem detChar_apply (χ : MulChar k ℂ) (c : SimilarityClass k) :
    χ.detChar c = χ ((-1) ^ c.dim * c.charpoly.coeff 0) := by
  rfl

/-- At the similarity class of an endomorphism {lean}`g`, {lean}`χ.detChar` evaluates to
{lean}`χ g.det`. -/
@[simp]
theorem detChar_ofEnd (χ : MulChar k ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] (g : Module.End k V) :
    χ.detChar (ofEnd g) = χ (LinearMap.det g) := by
  simp only [detChar_apply, dim_ofEnd, charpoly_ofEnd]
  rw [LinearMap.det_eq_sign_charpoly_coeff]

/-- On a dimension-zero similarity class, {lean}`χ.detChar` takes the value $`1`. -/
@[simp]
theorem detChar_eq_one_of_dim_eq_zero (χ : MulChar k ℂ) {o : SimilarityClass k} (h : o.dim = 0) :
    χ.detChar o = 1 := by
  have : Subsingleton (Fin o.dim → k) := by rw [h]; infer_instance
  rw [← ofEnd_rep o]
  simp [-ofEnd_rep, LinearMap.det_eq_one_of_subsingleton]

/-- Every determinant character {lean}`χ.detChar` is nonzero (it equals $`1` on the rank-$`0`
class). -/
@[simp]
theorem detChar_ne_zero (χ : MulChar k ℂ) : χ.detChar ≠ 0 := by
  intro h
  have h0 : χ.detChar (ofEnd (0 : Module.End k (Fin 0 → k))) = 1 :=
    detChar_eq_one_of_dim_eq_zero χ (by simp)
  rw [h] at h0
  exact zero_ne_one h0

/-- The determinant character is multiplicative along an invariant subspace and its quotient. -/
theorem detChar_ofEnd_eq_mul (χ : MulChar k ℂ) {V : Type*} [AddCommGroup V] [Module k V]
    [Module.Finite k V] {g : Module.End k V} {U : Submodule k V} (hU : U ∈ g.invtSubmodule) :
    χ.detChar (ofEnd g) =
      χ.detChar (ofEnd (g.invtRestrict hU)) * χ.detChar (ofEnd (g.invtQuot hU)) := by
  simp only [detChar_ofEnd, Module.End.invtRestrict_def, Module.End.invtQuot_def, ← map_mul]
  rw [LinearMap.det_eq_det_mul_det U g ((Module.End.mem_invtSubmodule g).1 hU)]

/-- Restricting {lean}`χ.detChar` to $`\operatorname{GL}_n(k)` via {name}`toClassFunction` gives
$`\chi \circ \det`. -/
theorem toClassFunction_detChar (χ : MulChar k ℂ) {n : Type*} [Fintype n] [DecidableEq n]
    (g : Matrix.GeneralLinearGroup n k) :
    (χ.detChar.toClassFunction n).val g = χ (g : Matrix n n k).det := by
  simp only [toClassFunction_apply, detChar_ofEnd, Matrix.toLin'_apply', Matrix.det_mulVecLin]

end Field

section Finite

variable {k : Type*} [Field k] [Finite k]

/-- Pointwise multiplication by {lean}`χ.detChar` defines a $`\mathbb{C}`-algebra endomorphism of
{lean}`HallAlgebra k`. -/
noncomputable def detTwist (χ : MulChar k ℂ) : HallAlgebra k →ₐ[ℂ] HallAlgebra k :=
  let f : HallAlgebra k →ₗ[ℂ] HallAlgebra k :=
    { toFun F c := χ.detChar c * F c
      map_add' F H := by ext c; simp [mul_add]
      map_smul' a F := by ext c; simp [mul_left_comm] }
  have hf (F : HallAlgebra k) (c : SimilarityClass k) : f F c = χ.detChar c * F c := rfl
  AlgHom.ofLinearMap f
    (by
      ext c
      by_cases h : c.dim = 0
      · simp [hf, h, detChar_eq_one_of_dim_eq_zero]
      · simp [hf, h])
    (by
      intro F H
      refine ext_ofEnd fun n g ↦ ?_
      simp only [hf, HallAlgebra.mul_ofEnd, mul_finsum]
      refine finsum_congr fun U ↦ ?_
      rw [detChar_ofEnd_eq_mul χ U.property]
      ring)

/-- Evaluating {lean}`χ.detTwist F` at a similarity class {lean}`c` multiplies {lean}`F c` by
{lean}`χ.detChar c`. -/
@[simp]
theorem detTwist_apply (χ : MulChar k ℂ) (F : HallAlgebra k) (c : SimilarityClass k) :
    χ.detTwist F c = χ.detChar c * F c := by
  simp only [detTwist, AlgHom.ofLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Twisting by a product of characters is the composition of the individual determinant twists. -/
theorem detTwist_mul (χ₁ χ₂ : MulChar k ℂ) (F : HallAlgebra k) :
    (χ₁ * χ₂).detTwist F = χ₁.detTwist (χ₂.detTwist F) := by
  ext c
  simp [detTwist_apply, detChar_apply, mul_assoc]

/-- Twisting the constant function $`𝟙` by {lean}`χ` yields the determinant character
{lean}`χ.detChar`. -/
@[simp]
theorem detTwist_constOne (χ : MulChar k ℂ) : χ.detTwist constOne = χ.detChar := by
  ext c
  simp [detTwist_apply, constOne_apply]

/-- Twisting by {lean}`χ.detChar` commutes with restriction to similarity classes of a given rank.
-/
@[simp]
theorem detTwist_rankPart (χ : MulChar k ℂ) (n : ℕ) (F : HallAlgebra k) :
    χ.detTwist (rankPart n F) = rankPart n (χ.detTwist F) := by
  ext c
  by_cases h : c.dim = n <;> simp [rankPart_apply, h]

/-- Restricting {lean}`χ.detTwist F` to $`\operatorname{GL}_n(k)` via {name}`toClassFunction`
multiplies {lean}`F` pointwise by $`\chi \circ \det`. -/
theorem toClassFunction_detTwist (χ : MulChar k ℂ) (F : HallAlgebra k) {n : Type*} [Fintype n]
    [DecidableEq n] (g : Matrix.GeneralLinearGroup n k) :
    ((χ.detTwist F).toClassFunction n).val g =
      χ (g : Matrix n n k).det * (F.toClassFunction n).val g := by
  simp only [toClassFunction_apply, detTwist_apply]
  rw [← toClassFunction_apply χ.detChar, toClassFunction_detChar]

end Finite

end MulChar
