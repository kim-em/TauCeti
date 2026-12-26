/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.CellSet
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Skew.Schur
import scripts.DocRoles

set_option doc.verso true

/-!
# Skew Schur functions depend only on the cells of the skew shape

The skew Schur function $`s_{\lambda/\mu}` in the ring $`\Lambda_R` of symmetric functions over a
commutative ring $`R` depends on the skew shape $`\lambda/\mu` only through its cell set
$`\lambda \setminus \mu`, up to translations and half turns of the plane, and it factors over a
decomposition of that cell set into two pieces with no row and no column in common. To compare the
cells of different diagrams, the cell $`(i, j)` is placed at the point $`(i, j)` of
$`\mathbb{Z} \times \mathbb{Z}`. For skew shapes $`\mu \le \lambda`, $`\mu' \le \lambda'`,
$`\mu_1 \le \lambda_1` and $`\mu_2 \le \lambda_2`:

* if $`\lambda' \setminus \mu'` is the translate of $`\lambda \setminus \mu` by a vector of
  $`\mathbb{Z} \times \mathbb{Z}`, then $`s_{\lambda'/\mu'} = s_{\lambda/\mu}`;
* if $`\lambda' \setminus \mu'` is the image of $`\lambda \setminus \mu` under a half turn
  $`c \mapsto v - c` of the plane, then $`s_{\lambda'/\mu'} = s_{\lambda/\mu}`;
* if $`\lambda \setminus \mu` is the union of a translate of $`\lambda_1 \setminus \mu_1` and a
  translate of $`\lambda_2 \setminus \mu_2`, no cell of the first sharing a row or a column with a
  cell of the second, then $`s_{\lambda/\mu} = s_{\lambda_1/\mu_1} s_{\lambda_2/\mu_2}`.

A symmetric function is determined by its specializations to the finite alphabets
({name}`TauCeti.SymmetricFunction.ext_specialization`), and the specialization of $`s_{\lambda/\mu}`
to $`d` variables is the skew Schur polynomial
({name}`TauCeti.SymmetricFunction.specialization_skewSchur`). So the three statements follow from
their versions for skew Schur polynomials in
{module}`TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.CellSet`. In finitely many variables a half
turn reverses the alphabet ({name}`TauCeti.skewSchurPoly_eq_rename_rev_of_image_sub`); since a
specialization is symmetric ({name}`TauCeti.SymmetricFunction.rename_specialization`), this reversal
is invisible in $`\Lambda_R`.

## Main results

* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_mul_of_image_add`: the skew Schur function of a
  union of translates with no common row or column is the product.
* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_of_image_add`: skew Schur functions are invariant
  under translation of the cell set.
* {forward}`TauCeti.SymmetricFunction.skewSchur_eq_of_image_sub`: skew Schur functions are invariant
  under a half turn of the cell set.

## References

* {cite "macdonald1995"}[I. G. Macdonald, _Symmetric Functions and Hall Polynomials_], Chapter I,
  Section 5.
* R. P. Stanley, _Enumerative Combinatorics, Vol. 2_, Section 7.10.
* D. Grinberg, V. Reiner, _Hopf algebras in combinatorics_, Exercise 2.3.4(b) (a half turn of
  the skew diagram) and Exercise 2.3.5 (the product of the parts of a skew diagram above and below
  a row $`k` with $`\mu_k \ge \lambda_{k+1}`, a case of the product rule).
-/

public section

open MvPolynomial

namespace TauCeti.SymmetricFunction

variable {R : Type*} [CommRing R]

/-- If the cells of the skew shape {lean}`outer` / {lean}`inner`, placed in
$`\mathbb{Z} \times \mathbb{Z}`, are the union of the cells of {lean}`outer₁` / {lean}`inner₁`
translated by {lean}`v₁` and those of {lean}`outer₂` / {lean}`inner₂` translated by {lean}`v₂`, and
no cell of the first translate lies in the same row or column as a cell of the second, then the skew
Schur function of {lean}`outer` / {lean}`inner` is the product of the other two.
-/
theorem skewSchur_eq_mul_of_image_add {inner outer inner₁ outer₁ inner₂ outer₂ : YoungDiagram}
    (hle : inner ≤ outer) (hle₁ : inner₁ ≤ outer₁) (hle₂ : inner₂ ≤ outer₂) (v₁ v₂ : ℤ × ℤ)
    (h : (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer₁.cells \ inner₁.cells).image (fun c => ((c.1 : ℤ) + v₁.1, (c.2 : ℤ) + v₁.2)) ∪
        (outer₂.cells \ inner₂.cells).image (fun c => ((c.1 : ℤ) + v₂.1, (c.2 : ℤ) + v₂.2)))
    (hrow : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.1 : ℤ) + v₁.1 ≠ c₂.1 + v₂.1)
    (hcol : ∀ c₁ ∈ outer₁.cells \ inner₁.cells, ∀ c₂ ∈ outer₂.cells \ inner₂.cells,
      (c₁.2 : ℤ) + v₁.2 ≠ c₂.2 + v₂.2) :
    skewSchur R inner outer = skewSchur R inner₁ outer₁ * skewSchur R inner₂ outer₂ :=
  ext_specialization fun d => by
    simpa only [map_mul, specialization_skewSchur] using
      skewSchurPoly_eq_mul_of_image_add hle hle₁ hle₂ v₁ v₂ h hrow hcol

/-- Skew Schur functions are invariant under translation of the cell set: if the cells of
{lean}`outer'` / {lean}`inner'`, placed in $`\mathbb{Z} \times \mathbb{Z}`, are those of
{lean}`outer` / {lean}`inner` translated by {lean}`v`, the two skew Schur functions are equal. -/
theorem skewSchur_eq_of_image_add {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => ((c.1 : ℤ) + v.1, (c.2 : ℤ) + v.2))) :
    skewSchur R inner' outer' = skewSchur R inner outer :=
  ext_specialization fun d => by
    simpa only [specialization_skewSchur] using skewSchurPoly_eq_of_image_add hle hle' v h

/-- Skew Schur functions are invariant under a half turn of the cell set: if the cells of
{lean}`outer'` / {lean}`inner'`, placed in $`\mathbb{Z} \times \mathbb{Z}`, are the images of those
of {lean}`outer` / {lean}`inner` under the half turn $`c \mapsto v - c`, the two skew Schur
functions are equal. -/
theorem skewSchur_eq_of_image_sub {inner outer inner' outer' : YoungDiagram}
    (hle : inner ≤ outer) (hle' : inner' ≤ outer') (v : ℤ × ℤ)
    (h : (outer'.cells \ inner'.cells).image (fun c => ((c.1 : ℤ), (c.2 : ℤ))) =
      (outer.cells \ inner.cells).image (fun c => (v.1 - c.1, v.2 - c.2))) :
    skewSchur R inner' outer' = skewSchur R inner outer :=
  ext_specialization fun d => by
    -- `Fin.revPerm_apply` turns `rename Fin.rev` into a renaming along the permutation
    -- `Fin.revPerm`, which fixes every specialization.
    rw [specialization_skewSchur, skewSchurPoly_eq_rename_rev_of_image_sub hle hle' v h,
      ← specialization_skewSchur, ← funext (Fin.revPerm_apply (n := d)),
      rename_specialization]

end TauCeti.SymmetricFunction
