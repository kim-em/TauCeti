/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Product
public import TauCeti.Algebra.Matrix.BaseChange
import scripts.DocRoles

set_option doc.verso true

/-!
# Endomorphisms of a power of an abelian variety are matrices

A homomorphism between finite products of abelian varieties is given by its matrix of components
({name (full := TauCeti.AlgebraicGeometry.AbelianVariety.piHomMulEquiv)}`AbelianVariety.piHomMulEquiv`,
in {module}`TauCeti.AlgebraicGeometry.AbelianVariety.Product`), built from the inclusions
{name (full := TauCeti.AlgebraicGeometry.AbelianVariety.piι)}`AbelianVariety.piι` of the factors.

For a finite type $`\iota`, an endomorphism of the power $`\prod_{i \in \iota} A` is in particular
given by its matrix of components $`A \to A`. The entry $`(i, j)` is the component from the $`j`-th
factor to the $`i`-th one. This identifies the endomorphism ring of the power with the ring of
$`\iota \times \iota` matrices over $`\operatorname{End} A`
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.endPiRingEquivMatrix)}`AbelianVariety.endPiRingEquivMatrix`);
the statement and its indexing convention follow Mathlib's {name}`endVecRingEquivMatrixEnd` for
endomorphisms of $`\iota \to M` for a module $`M`. Composition becomes matrix multiplication because
multiplication in $`\operatorname{End} A` is composition in the order of {name}`Function.comp`.
Tensoring with $`\mathbb{Q}` gives the same description of the rational endomorphism algebra,
$`\operatorname{End0}(\prod_{i \in \iota} A) \simeq_{\mathbb{Q}\text{-alg}} \operatorname{Matrix}(\iota, \iota, \operatorname{End0}(A))`
({forward (full := TauCeti.AlgebraicGeometry.AbelianVariety.end0PiAlgEquivMatrix)}`AbelianVariety.end0PiAlgEquivMatrix`),
using {name}`TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv`.

These identifications reduce the endomorphism algebra of an isotypic abelian variety $`A^n` to the
endomorphism algebra of $`A`: once $`\operatorname{End0}(A)` is a division algebra,
$`\operatorname{End0}(A^n)` is a matrix algebra over it.

## References

* J. S. Milne, [_Abelian Varieties_, course notes,
  §10](https://www.jmilne.org/math/CourseNotes/AV.pdf#page=52).
-/

public section

open CategoryTheory Limits TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u v

variable {K : Type u} [Field K]

noncomputable section

/-! ### The endomorphism ring of a power -/

section Matrix

variable (A : AbelianVariety K) (ι : Type v) [Fintype ι] [DecidableEq ι]

/-- The endomorphism ring of the power {lean}`∏ᶜ fun _ : ι ↦ A` of an abelian variety is the ring of
$`\iota \times \iota` matrices over {lean}`End A`. The $`(i, j)` entry of an endomorphism is its
component from the $`j`-th factor to the $`i`-th factor. -/
def endPiRingEquivMatrix : End (∏ᶜ fun _ : ι ↦ A) ≃+* Matrix ι ι (End A) where
  toFun α := .of fun i j ↦ End.ofHom (piHomMulEquiv _ _ α.toHom i j)
  invFun M := End.ofHom ((piHomMulEquiv (fun _ : ι ↦ A) _).symm fun i j ↦ (M i j).toHom)
  left_inv α := by simp only [Matrix.of_apply, End.toHom_ofHom, MulEquiv.symm_apply_apply,
    End.ofHom_toHom]
  right_inv M := Matrix.ext fun i j ↦ by
    simp only [Matrix.of_apply, End.toHom_ofHom, MulEquiv.apply_symm_apply, End.ofHom_toHom]
  map_mul' α β := by
    ext i j : 1
    refine End.toHom_injective ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, End.toHom_ofHom, End.toHom_mul, End.toHom_sum,
      piHomMulEquiv_apply, Category.assoc]
    rw [← comp_finset_prod, ← comp_finset_prod, finset_prod_π_comp_piι_comp]
  map_add' α β := Matrix.ext fun i j ↦ End.toHom_injective <| by
    simp only [Matrix.of_apply, Matrix.add_apply, End.toHom_ofHom, End.toHom_add, map_mul,
      Pi.mul_apply]

/-- The $`(i, j)` entry of the matrix of an endomorphism of a power is its component from the
{lean}`j`-th factor to the {lean}`i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_apply (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    (endPiRingEquivMatrix A ι α i j).toHom = piι (fun _ : ι ↦ A) j ≫ α.toHom ≫ Pi.π _ i :=
  (End.toHom_ofHom _).trans (piHomMulEquiv_apply _ _ _ _ _)

/-- The endomorphism of a power with a given matrix: the product over all entries $`(i, j)` of the
projection to the $`j`-th factor, the entry, and the inclusion of the $`i`-th factor. -/
@[simp]
lemma toHom_endPiRingEquivMatrix_symm_apply (M : Matrix ι ι (End A)) :
    ((endPiRingEquivMatrix A ι).symm M).toHom =
      ∏ i, ∏ j, Pi.π _ j ≫ (M i j).toHom ≫ piι (fun _ : ι ↦ A) i :=
  (End.toHom_ofHom _).trans (piHomMulEquiv_symm_apply _ _ _)

/-- The product of endomorphisms of the factors has the diagonal matrix of those
endomorphisms. -/
@[simp]
lemma endPiRingEquivMatrix_ofHom_piMap (a : ι → End A) :
    endPiRingEquivMatrix A ι (End.ofHom (Limits.Pi.map fun i ↦ (a i).toHom)) =
      Matrix.diagonal a := by
  ext i j : 1
  refine End.toHom_injective ?_
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [Matrix.diagonal_apply_ne _ h, piι_π_of_ne_assoc _ h.symm]

/-- The rational endomorphism algebra of the power {lean}`∏ᶜ fun _ : ι ↦ A` of an abelian variety is
the algebra of $`\iota \times \iota` matrices over the rational endomorphism algebra of {lean}`A`.
It is obtained from {name}`AbelianVariety.endPiRingEquivMatrix` by tensoring with $`\mathbb{Q}`. -/
def end0PiAlgEquivMatrix : End0 (∏ᶜ fun _ : ι ↦ A) ≃ₐ[ℚ] Matrix ι ι (End0 A) :=
  (Algebra.TensorProduct.congr AlgEquiv.refl (endPiRingEquivMatrix A ι).toIntAlgEquiv).trans
    (TauCeti.Algebra.matrixCoeffBaseChangeAlgEquiv ℤ ℚ ι (End A))

/-- On a pure tensor $`q \otimes \alpha`, each entry of the rational matrix of an endomorphism of a
power is {lean}`q` tensored with the corresponding entry of the matrix of {lean}`α`. -/
@[simp]
lemma end0PiAlgEquivMatrix_tmul_apply (q : ℚ) (α : End (∏ᶜ fun _ : ι ↦ A)) (i j : ι) :
    end0PiAlgEquivMatrix A ι (q ⊗ₜ α) i j = q ⊗ₜ endPiRingEquivMatrix A ι α i j := by
  simp [end0PiAlgEquivMatrix]

end Matrix

end

end TauCeti.AlgebraicGeometry.AbelianVariety
