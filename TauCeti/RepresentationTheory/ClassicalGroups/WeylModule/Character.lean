/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.SchurWeyl
public import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import scripts.DocRoles

set_option doc.verso true

/-!
# The character of a Weyl module is a Schur polynomial

The Weyl module $`\mathbb{S}^\mu(k^n)` = {forward_lean (ns := TauCeti)}`weylModuleOfShape k n μ` is
the subrepresentation of $`(k^n)^{\otimes|\mu|}` cut out by a Young symmetrizer of the shape $`\mu`,
and the classical statement about its character is that on the diagonal torus
{name}`Matrix.GeneralLinearGroup.diagonal` it is the Schur polynomial of $`\mu`:

$`\operatorname{char}(\mathbb{S}^{\mu}(k^n), \operatorname{diag}(t)) = s_{\mu}(t_0, \ldots, t_{n-1})`.

Over a field of characteristic zero this file proves that identity for *every partition* $`\mu`
({forward}`TauCeti.char_weylRepOfShape_ofPartition_diagonal`). The character of
$`\mathbb{S}^{\mu}(k^n)` on the torus is
$`(1 / d!) \cdot \sum_{\sigma \in S_d} \chi^{\mu}(\sigma) \cdot p_{\rho(\sigma)}`, the Specht
character $`\chi^{\mu}` weighting the power sums over the cycle types
({name}`TauCeti.char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar`), and the inverse of
Frobenius's formula ({name}`TauCeti.sum_spechtChar_smul_psumPart`) identifies that average with
$`s_{\mu}`. Read at the identity element, the identity is a dimension count: the Weyl module of
$`\mu` has dimension the number of semistandard tableaux of shape $`\mu` with entries below $`n`.

The two extreme shapes need no separate statement. For a shape with at most one row the Weyl
module is a symmetric power of the standard representation and the formula reads
$`s_{(d)} = h_d`, a complete homogeneous symmetric polynomial; for a shape with at most one column
it is an exterior power and the formula reads $`s_{(1^d)} = e_d`, an elementary symmetric
polynomial.

## Main results

* {forward}`TauCeti.char_weylRepOfShape_ofPartition_diagonal` and its bundled form
  {forward}`TauCeti.char_weylFDRepOfShape_ofPartition_diagonal`: *the character of the Weyl module
  of a partition $`\mu` is the Schur polynomial $`s_{\mu}`* on the diagonal torus.
* {forward}`TauCeti.char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly` and
  {forward}`TauCeti.char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly`:
  the same formula for every Young diagram, expressed using {name}`TauCeti.diagramSchurPoly`.
* {forward}`TauCeti.finrank_weylModuleOfShape`: *the dimension of the Weyl module of a Young diagram
  is the number of semistandard tableaux of its shape in the $`n`-letter alphabet*, the value of its
  Schur polynomial at one.

The $`k = \mathbb{C}` case of the bundled statements is the statement for
{name}`TauCeti.schurFunctor`, which is a definitional re-export of {name}`TauCeti.weylFDRepOfShape`
over $`\mathbb{C}`, so it needs no separate declaration.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 6, §6.1, where
  the character of $`\mathbb{S}_\lambda V` is shown to be the Schur polynomial through Frobenius's
  formula, and Appendix A.1 for the Schur polynomials of the extreme shapes, $`s_{(d)} = h_d` and
  $`s_{(1^d)} = e_d`.
* I. G. Macdonald, _Symmetric Functions and Hall Polynomials_, 2nd ed., Chapter I, Section 7.
-/

public section

open Matrix MvPolynomial
open scoped TensorProduct

universe u

namespace TauCeti

open YoungDiagram (ofPartition)

/-! ### Every partition -/

section Partition

variable (k : Type u) [Field k] [CharZero k] (n : ℕ)

/-- *The character of the Weyl module of a partition is its Schur polynomial*: for a partition
{lean}`μ` of {lean}`d`, the character of $`\mathbb{S}^{\mu}(k^n)` at the diagonal matrix
{forward_lean}`diag t` is $`s_{\mu}(t_0, \ldots, t_{n-1})`. When {lean}`μ` has more than {lean}`n`
parts both sides vanish. -/
@[simp]
theorem char_weylRepOfShape_ofPartition_diagonal {d : ℕ} (μ : d.Partition) (t : Fin n → kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k n (ofPartition μ)).toSubmodule)
        (weylRepOfShape k n (ofPartition μ)) (GeneralLinearGroup.diagonal t) =
      eval (fun i => (t i : k)) (schurPoly (Fin n) k μ) := by
  have hd : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  rw [char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar, sum_spechtChar_smul_psumPart,
    map_nsmul, nsmul_eq_mul, inv_mul_cancel_left₀ hd]

/-- *The character of the bundled Weyl module of a partition is its Schur polynomial*, evaluated
at the diagonal entries. -/
@[simp]
theorem char_weylFDRepOfShape_ofPartition_diagonal {d : ℕ} (μ : d.Partition) (t : Fin n → kˣ) :
    (weylFDRepOfShape k n (ofPartition μ)).character (GeneralLinearGroup.diagonal t) =
      eval (fun i => (t i : k)) (schurPoly (Fin n) k μ) :=
  char_weylRepOfShape_ofPartition_diagonal k n μ t

/-- The character of the Weyl module of any Young diagram is its Schur polynomial,
evaluated at the diagonal entries. -/
theorem char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly
    (μ : YoungDiagram) (t : Fin n → kˣ) :
    Representation.character (V := ↥(weylModuleOfShape k n μ).toSubmodule)
        (weylRepOfShape k n μ) (GeneralLinearGroup.diagonal t) =
      eval (fun i => (t i : k)) (diagramSchurPoly n k μ) := by
  have h := char_weylRepOfShape_ofPartition_diagonal k n (shapePartition μ) t
  rw [ofPartition_shapePartition, schurPoly_fin_shapePartition] at h
  exact h

/-- The character of the bundled Weyl module of any Young diagram is its Schur polynomial,
evaluated at the diagonal entries. -/
theorem char_weylFDRepOfShape_diagonal_eq_eval_diagramSchurPoly
    (μ : YoungDiagram) (t : Fin n → kˣ) :
    (weylFDRepOfShape k n μ).character (GeneralLinearGroup.diagonal t) =
      eval (fun i => (t i : k)) (diagramSchurPoly n k μ) :=
  char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly k n μ t

/-- *The dimension of the Weyl module of a Young diagram* {lean}`μ` is the number of semistandard
tableaux of shape {lean}`μ` in the alphabet $`\{0, \ldots, n - 1\}`: the character at the identity
is the dimension, and the Schur polynomial of the partition with diagram {lean}`μ` counts those
tableaux at one. When {lean}`μ` has more than {lean}`n` rows both sides vanish. -/
theorem finrank_weylModuleOfShape (μ : YoungDiagram) :
    Module.finrank k (weylModuleOfShape k n μ).toSubmodule = Nat.card (BoundedSSYT n μ) := by
  have key := char_weylRepOfShape_ofPartition_diagonal k n (shapePartition μ) 1
  rw [map_one] at key
  simp only [Pi.one_apply, Units.val_one] at key
  let _ : AddCommGroup (weylModuleOfShape k n (ofPartition (shapePartition μ))).toSubmodule :=
    inferInstance
  rw [Representation.char_one, eval_one_schurPoly_eq_card_boundedSSYT, Fintype.card_fin,
    ofPartition_shapePartition] at key
  exact Nat.cast_injective key

end Partition

end TauCeti
