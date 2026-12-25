/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import scripts.DocRoles

set_option doc.verso true

/-!
# Invertibility and lattice transport for unit-diagonal period matrices

For a commutative semiring $`R`, an $`R`-algebra $`K` (such as $`B_{dR}^+ \subseteq B_{dR}`), an
invertible matrix $`W : \operatorname{Matrix}(\iota, \iota, R)^\times`, and a family of units
$`d : \iota \to K^x`, the product
$`H = \operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))` is a
unit in {forward_lean}`Matrix ι ι K` ({forward}`Matrix.mapMulDiagonalUnit`). Left multiplication by
its inverse defines a canonical $`K`-linear automorphism {forward}`Matrix.mapMulDiagonalEquiv` $`W`,
$`d` of $`\iota \to K` that maps $`R^{\iota}` onto
$`\prod_i d(i)^{-1} \cdot R` ({forward}`Matrix.exists_mapMulDiagonalEquiv_comp_iff`) and intertwines
any twisted coordinate action preserving $`H` with the corresponding entrywise action
({forward}`Matrix.mapMulDiagonalEquiv_mulVec_comp`).

## Main definitions and results

* {forward}`Matrix.mapMulDiagonalUnit`: the product
  $`\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))` as a
  unit of {forward_lean}`Matrix ι ι K`, with {forward}`Matrix.mapMulDiagonalUnit_val` and
  {forward}`Matrix.mapMulDiagonalUnit_inv_val`.
* {forward}`Matrix.mapMulDiagonalEquiv`: the $`K`-linear automorphism of $`\iota \to K` given by
  left multiplication by the inverse of {forward}`Matrix.mapMulDiagonalUnit` $`W`, $`d`, with
  {forward}`Matrix.mapMulDiagonalEquiv_apply` and {forward}`Matrix.mapMulDiagonalEquiv_symm_apply`.
* {forward}`Matrix.mul_diagonal_mulVec_mul_inv`: left multiplication by
  $`\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))` sends
  $`i \mapsto \operatorname{algebraMap}(R, K)(f(i)) \cdot d(i)^{-1}` to
  $`\operatorname{algebraMap}(R, K) \circ (W \cdot f)`.
* {forward}`Matrix.exists_comp_eq_mul_diagonal_mulVec_iff`: a vector $`b : \iota \to K` has
  $`H \cdot b` in the image of $`\iota \to R` if and only if each coordinate $`b(i)` lies in
  $`(d i)^{-1} \cdot R`.
* {forward}`Matrix.mapMulDiagonalEquiv_mulVec_comp`: if
  $`M \cdot \operatorname{map}(H, \varphi) = H`, then {forward}`Matrix.mapMulDiagonalEquiv` $`W`,
  $`d` intertwines $`y \mapsto M \cdot (\varphi \circ y)` with $`y \mapsto \varphi \circ y`.
* {forward}`Matrix.exists_mapMulDiagonalEquiv_comp_iff`: {forward}`Matrix.mapMulDiagonalEquiv` $`W`,
  $`d` maps the image of $`\iota \to R` onto $`\prod_i d(i)^{-1} \cdot R`.

## Provenance

Adapted and generalized from the source's lemma on multiplying the Hodge matrix by inverse powers,
the source's characterization of vectors with integral image under the Hodge matrix, and the
algebraic basis-change steps of
[New.Period.IsPotentiallyCrystalline.exists_hodge_basis][BlochKato-168] in
[src/Lib/PadicHodge/BlochKato.lean][BlochKato] of grh-lean (https://github.com/lsernau/grh-lean at
commit [72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1], Apache 2.0, Copyright 2026
Anthropic, PBC).

[BlochKato]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean
[BlochKato-168]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/PadicHodge/BlochKato.lean#L168
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

namespace Matrix

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]
  [CommSemiring R] [CommSemiring K] [Algebra R K]

/-- The matrix
$`\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))` as a unit
of {lean}`Matrix ι ι K`. -/
def mapMulDiagonalUnit (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) : (Matrix ι ι K)ˣ :=
  Units.map (algebraMap R K).mapMatrix.toMonoidHom W * Matrix.GeneralLinearGroup.diagonal d

@[simp]
theorem mapMulDiagonalUnit_val (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) :
    (mapMulDiagonalUnit W d : Matrix ι ι K) =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K) := by
  simp [mapMulDiagonalUnit, RingHom.mapMatrix_apply]

@[simp]
theorem mapMulDiagonalUnit_inv_val (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) :
    (↑(mapMulDiagonalUnit W d)⁻¹ : Matrix ι ι K) =
      (Matrix.diagonal fun i ↦ (↑(d i)⁻¹ : K)) * (↑W⁻¹ : Matrix ι ι R).map (algebraMap R K) := by
  rw [mapMulDiagonalUnit, _root_.mul_inv_rev]
  simp [← map_inv, RingHom.mapMatrix_apply]

/-- The {lean}`K`-linear automorphism of $`\iota \to K` given by left multiplication by the inverse
of $`\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))`. -/
def mapMulDiagonalEquiv (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) : (ι → K) ≃ₗ[K] (ι → K) :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv K (ι → K)
    (Units.map Matrix.mulVecModuleEnd (mapMulDiagonalUnit W d)⁻¹)

@[simp]
theorem mapMulDiagonalEquiv_apply (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (v : ι → K) :
    mapMulDiagonalEquiv W d v = (↑(mapMulDiagonalUnit W d)⁻¹ : Matrix ι ι K) *ᵥ v := by
  rw [mapMulDiagonalEquiv, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv]
  simp [Matrix.mulVecModuleEnd_apply]

@[simp]
theorem mapMulDiagonalEquiv_symm_apply (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (v : ι → K) :
    (mapMulDiagonalEquiv W d).symm v =
      (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ v := by
  apply (mapMulDiagonalEquiv W d).injective
  simp only [LinearEquiv.apply_symm_apply, mapMulDiagonalEquiv_apply, Matrix.mulVec_mulVec,
    ← mapMulDiagonalUnit_val, Units.inv_mul, Matrix.one_mulVec]

/-- Left multiplication by
$`\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))` sends the
vector with coordinates $`\operatorname{algebraMap}(R, K)(f(i)) \cdot d(i)^{-1}` to
{lean}`algebraMap R K ∘ (W *ᵥ f)`. -/
theorem mul_diagonal_mulVec_mul_inv (W : Matrix ι ι R) (d : ι → Kˣ) (f : ι → R) :
    (W.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ
        (fun i ↦ algebraMap R K (f i) * (↑(d i)⁻¹ : K)) =
      algebraMap R K ∘ (W *ᵥ f) := by
  have hdiag : (Matrix.diagonal fun i ↦ (d i : K)) *ᵥ
      (fun i ↦ algebraMap R K (f i) * (↑(d i)⁻¹ : K)) = algebraMap R K ∘ f :=
    funext fun i ↦ by rw [Matrix.mulVec_diagonal, Function.comp_apply,
      mul_comm (algebraMap R K (f i)), Units.mul_inv_cancel_left]
  rw [← Matrix.mulVec_mulVec, hdiag]
  exact (funext ((algebraMap R K).map_mulVec W f)).symm

/-- For an invertible matrix {lean}`W : (Matrix ι ι R)ˣ`, a vector $`b : \iota \to K` has
$`(\operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))) \cdot b`
in the image of $`\iota \to R` if and only if each coordinate $`b(i)` lies in $`(d i)^{-1} \cdot R`.
-/
theorem exists_comp_eq_mul_diagonal_mulVec_iff (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (b : ι → K) :
    (∃ x : ι → R, algebraMap R K ∘ x =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * (↑(d i)⁻¹ : K) := by
  constructor
  · rintro ⟨x, hx⟩
    let f : ι → R := (↑W⁻¹ : Matrix ι ι R) *ᵥ x
    have hWf : algebraMap R K ∘ (W.val *ᵥ f) =
        (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)) *ᵥ b := by
      simpa [f, Matrix.mulVec_mulVec] using hx
    have heq : (fun i ↦ algebraMap R K (f i) * (↑(d i)⁻¹ : K)) = b := by
      rw [← (mapMulDiagonalEquiv W d).symm.injective.eq_iff,
        mapMulDiagonalEquiv_symm_apply, mapMulDiagonalEquiv_symm_apply,
        mul_diagonal_mulVec_mul_inv, hWf]
    exact fun i ↦ ⟨f i, (congrFun heq i).symm⟩
  · intro hb; choose f hf using hb
    exact ⟨W.val *ᵥ f, by
      rw [← mul_diagonal_mulVec_mul_inv W.val d f]
      exact congrArg _ (funext fun i ↦ (hf i).symm)⟩

/-- If $`M \cdot \operatorname{map}(H, \varphi) = H` for
$`H = \operatorname{map}(W, \operatorname{algebraMap}(R, K)) \cdot \operatorname{diag}(d(i))`, then
{lean}`mapMulDiagonalEquiv W d` intertwines $`y \mapsto M \cdot (\varphi \circ y)` with
$`y \mapsto \varphi \circ y`. -/
theorem mapMulDiagonalEquiv_mulVec_comp (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ)
    {M : Matrix ι ι K} {φ : K →+* K}
    (hinv : M * (W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K)).map φ =
      W.val.map (algebraMap R K) * Matrix.diagonal fun i ↦ (d i : K))
    (y : ι → K) :
    mapMulDiagonalEquiv W d (M *ᵥ (φ ∘ y)) = φ ∘ mapMulDiagonalEquiv W d y := by
  simpa only [mapMulDiagonalEquiv_apply] using
    inv_mulVec_mulVec_comp (mapMulDiagonalUnit W d)
      (by simpa only [mapMulDiagonalUnit_val] using hinv) y

/-- {lean}`mapMulDiagonalEquiv W d` maps the image of $`\iota \to R` onto
$`\prod_i d(i)^{-1} \cdot R`. -/
theorem exists_mapMulDiagonalEquiv_comp_iff (W : (Matrix ι ι R)ˣ) (d : ι → Kˣ) (b : ι → K) :
    (∃ x : ι → R, mapMulDiagonalEquiv W d (algebraMap R K ∘ x) = b) ↔
      ∀ i : ι, ∃ r : R, b i = algebraMap R K r * (↑(d i)⁻¹ : K) := by
  simpa only [← (mapMulDiagonalEquiv W d).eq_symm_apply, mapMulDiagonalEquiv_symm_apply] using
    exists_comp_eq_mul_diagonal_mulVec_iff W d b

end Matrix
