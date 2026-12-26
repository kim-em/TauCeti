/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Adjunction
public import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.DetTwist.Basic

import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.RepresentationTheory.CharacterTable.GLn.HallAlgebra.Frobenius
import scripts.DocRoles

set_option doc.verso true

/-!
# Determinant twisting, cuspidality, and Hall-algebra adjunction

For a multiplicative character $`\chi`, a {name}`MulChar` from $`k` to $`\mathbb{C}` of a finite
field $`k`, the determinant-twisting $`\mathbb{C}`-algebra endomorphism
$`\operatorname{detTwist}_\chi` of {name}`TauCeti.HallAlgebra` over $`k` interacts cleanly with
Harish-Chandra restriction ({name (full := TauCeti.HallAlgebra.blockAverage)}`blockAverage`),
cuspidality ({name (full := TauCeti.HallAlgebra.IsCuspidal)}`IsCuspidal`), the rank inner product
({name (full := TauCeti.HallAlgebra.rankInner)}`rankInner`), and the multiplication adjoint
({name (full := TauCeti.HallAlgebra.mulAdjoint)}`mulAdjoint`):

* {forward}`TauCeti.HallAlgebra.blockAverage_detTwist`,
  {forward}`TauCeti.HallAlgebra.blockAverage_detChar`:
  $`\operatorname{blockAverage}(\operatorname{detTwist}_\chi(F), a) = \operatorname{detChar}_\chi(a) \cdot \operatorname{detTwist}_\chi(\operatorname{blockAverage}(F, a))`
  and
  $`\operatorname{blockAverage}(\operatorname{detChar}_\chi, a) = \operatorname{detChar}_\chi(a) \cdot \operatorname{detChar}_\chi`.
* {forward}`TauCeti.HallAlgebra.IsCuspidal.detTwist`: determinant twisting preserves cuspidality.
* {forward}`TauCeti.HallAlgebra.rankInner_detTwist_left`,
  {forward}`TauCeti.HallAlgebra.rankInner_detTwist_right`,
  {forward}`TauCeti.HallAlgebra.rankInner_detTwist`: $`\operatorname{detTwist}_\chi` is unitary for
  $`\operatorname{rankInner}(n)` with adjoint $`\operatorname{detTwist}_{\chi^{-1}}`.
* {forward}`TauCeti.HallAlgebra.mulAdjoint_detTwist`: equivariance
  $`\operatorname{mulAdjoint}(d, \operatorname{detTwist}_\chi(f), \operatorname{detTwist}_\chi(F)) = \operatorname{detTwist}_\chi(\operatorname{mulAdjoint}(d, f, F))`.
* {forward}`TauCeti.HallAlgebra.mulAdjoint_detChar`,
  {forward}`TauCeti.HallAlgebra.mulAdjoint_detChar_eq_zero_iff`:
  $`\operatorname{mulAdjoint}(d, f, \operatorname{detChar}_\chi) = \operatorname{rankInner}(d, f, \operatorname{detChar}_\chi) \cdot \operatorname{detChar}_\chi`,
  generalizing {name (full := TauCeti.HallAlgebra.mulAdjoint_constOne)}`mulAdjoint_constOne` to
  arbitrary determinant characters.

## References

* J. A. Green, _The characters of the finite general linear groups_, Trans. Amer. Math. Soc. 80
  (1955), 402–447.

## Provenance

* Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  [647eeedb4f0aad9f7b0068b7d46818b5e505f4fe](https://github.com/lsernau/grh-lean/commit/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe), Apache 2.0, Copyright 2026 Anthropic, PBC), files
  [src/Lib/LocalGL/Green/TauFunctions.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/LocalGL/Green/TauFunctions.lean)
  (the source's determinant character definition) and
  [src/Lib/LocalGL/Green/LabelCharacters.lean](https://github.com/lsernau/grh-lean/blob/647eeedb4f0aad9f7b0068b7d46818b5e505f4fe/src/Lib/LocalGL/Green/LabelCharacters.lean)
  (the source's lemma evaluating a label character times the determinant, the source's lemma on the
  vanishing of the skew of a determinant character against a label character), extending
  {name}`MulChar.detTwist` to its compatibility with block averages, cuspidality, rank inner
  products, and multiplication adjoints.
-/

public section

open TauCeti TauCeti.SimilarityClass

namespace TauCeti.HallAlgebra

section BlockAverage

variable {k : Type*} [Field k] [Fintype k]

/-- Determinant twisting pulls out of {name}`blockAverage` via multiplicativity of the determinant
on block upper triangular matrices. -/
theorem blockAverage_detTwist (χ : MulChar k ℂ) (F : HallAlgebra k) (a : SimilarityClass k) :
    blockAverage (χ.detTwist F) a = χ.detChar a • χ.detTwist (blockAverage F a) := by
  ext b
  rw [← ofEnd_rep a, ← ofEnd_rep b, ← LinearMap.mulVecLin_toMatrix' a.rep,
    ← LinearMap.mulVecLin_toMatrix' b.rep, ← Matrix.toLin'_apply', ← Matrix.toLin'_apply']
  simp only [smul_apply, MulChar.detTwist_apply, blockAverage_toLin']
  simp only [MulChar.detChar_ofEnd, Matrix.toLin'_apply', Matrix.det_mulVecLin,
    Matrix.det_fromBlocks_zero₂₁, map_mul, mul_assoc, Finset.mul_expect]

/-- The block average of {lean}`χ.detChar` at {lean}`a` is {lean}`χ.detChar a • χ.detChar`. -/
@[simp]
theorem blockAverage_detChar (χ : MulChar k ℂ) (a : SimilarityClass k) :
    blockAverage χ.detChar a = χ.detChar a • χ.detChar := by
  rw [← MulChar.detTwist_constOne χ, blockAverage_detTwist, blockAverage_constOne,
    MulChar.detTwist_constOne]

/-- Determinant twisting preserves cuspidality in the Hall algebra. -/
theorem IsCuspidal.detTwist {F : HallAlgebra k} (hF : F.IsCuspidal) (χ : MulChar k ℂ) :
    (χ.detTwist F).IsCuspidal :=
  isCuspidal_iff.mpr fun a b ha hb ↦ by
    rw [blockAverage_detTwist, smul_apply, MulChar.detTwist_apply, hF.blockAverage_eq_zero ha hb,
      mul_zero, mul_zero]

end BlockAverage

section Adjunction

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k]

/-- Moving a determinant twist from the left to the right argument of {name}`rankInner` replaces
{lean}`χ` by $`\chi^{-1}`. -/
theorem rankInner_detTwist_left (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n (χ.detTwist F) H = rankInner n F (χ⁻¹.detTwist H) := by
  simp only [rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [MulChar.detTwist_apply, MulChar.detChar_ofEnd, Matrix.toLin'_apply',
    Matrix.det_mulVecLin, map_mul, ← Complex.star_def, MulChar.star_apply']
  ring

/-- Moving a determinant twist from the right to the left argument of {name}`rankInner` replaces
{lean}`χ` by $`\chi^{-1}`. -/
theorem rankInner_detTwist_right (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n F (χ.detTwist H) = rankInner n (χ⁻¹.detTwist F) H := by
  rw [rankInner_detTwist_left, inv_inv]

/-- Determinant twisting is unitary for the rank inner product $`\operatorname{rankInner}(n)`. -/
@[simp]
theorem rankInner_detTwist (n : ℕ) (χ : MulChar k ℂ) (F H : HallAlgebra k) :
    rankInner n (χ.detTwist F) (χ.detTwist H) = rankInner n F H := by
  rw [rankInner_detTwist_left, ← MulChar.detTwist_mul, inv_mul_cancel]
  simp only [rankInner_def]
  refine Finset.expect_congr rfl fun g _ ↦ ?_
  simp only [MulChar.detTwist_apply, MulChar.detChar_ofEnd, Matrix.toLin'_apply',
    Matrix.det_mulVecLin,
    MulChar.one_apply (Matrix.GeneralLinearGroup.val_det_apply g ▸ g.det.isUnit), one_mul]

/-- The multiplication adjoint {name}`mulAdjoint` is equivariant under simultaneous determinant
twisting of both arguments. -/
theorem mulAdjoint_detTwist (d : ℕ) (χ : MulChar k ℂ) (f F : HallAlgebra k) :
    mulAdjoint d (χ.detTwist f) (χ.detTwist F) = χ.detTwist (mulAdjoint d f F) := by
  ext a
  rw [mulAdjoint_apply, blockAverage_detTwist, rankInner_smul_right, rankInner_detTwist,
    MulChar.detTwist_apply, mulAdjoint_apply]

/-- The multiplication adjoint $`\partial_{d,f}` acts on {lean}`χ.detChar` by the scalar
$`\langle f, \operatorname{detChar}_\chi \rangle_d`.
-/
theorem mulAdjoint_detChar (d : ℕ) (f : HallAlgebra k) (χ : MulChar k ℂ) :
    mulAdjoint d f χ.detChar = rankInner d f χ.detChar • χ.detChar := by
  ext a
  rw [mulAdjoint_apply, blockAverage_detChar, rankInner_smul_right, smul_apply, mul_comm]

/-- $`\partial_{d,f}` {lean}`χ.detChar` vanishes if and only if {lean}`f` is orthogonal to
{lean}`χ.detChar` in rank {lean}`d`. -/
@[simp]
theorem mulAdjoint_detChar_eq_zero_iff (d : ℕ) (f : HallAlgebra k) (χ : MulChar k ℂ) :
    mulAdjoint d f χ.detChar = 0 ↔ rankInner d f χ.detChar = 0 := by
  rw [mulAdjoint_detChar, smul_eq_zero_iff_left χ.detChar_ne_zero]

end Adjunction

end TauCeti.HallAlgebra
