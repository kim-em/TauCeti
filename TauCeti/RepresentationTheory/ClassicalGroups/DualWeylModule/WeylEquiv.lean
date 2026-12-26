/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.SchurMatrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rational
public import TauCeti.RepresentationTheory.OfGL

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.PolynomialFunctions.Basic
import TauCeti.RepresentationTheory.Character.OfGL
import TauCeti.RepresentationTheory.ClassicalGroups.Unitary.Trick
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Laurent
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Rationality
import scripts.DocRoles

set_option doc.verso true

/-!
# Equivalence between the Schur-matrix model and the rational Weyl modules

Over $`\mathbb{C}`, the untwisted Schur representation {name}`Representation.ofGL` of
{name (full := TauCeti.DualWeylModule.schurRep)}`schurRep` $`\mu\ 0` is a polynomial representation
({forward}`TauCeti.DualWeylModule.isPolynomialRep_ofGL_schurRep_zero`) because the entries of
$`\operatorname{schurMatrix}(\mu, g)` are polynomials in the entries of $`g`
({name}`TauCeti.DualWeylModule.map_schurMatrix_mvPolynomialX`), and twisting by $`\det^e` preserves
rationality ({forward}`TauCeti.DualWeylModule.isRationalRep_ofGL_schurRep`). On the diagonal torus
{name}`Matrix.GeneralLinearGroup.diagonal` of $`t`, its character equals
$`\left(\prod_i t_i\right)^e \cdot s_\mu(t)` by {name}`Representation.character_ofGL_apply` and
{name}`TauCeti.DualWeylModule.trace_schurMatrix_diagonal`. When
{forward_lean}`(μ : YoungDiagram).colLen 0 ≤ N`, this matches the character of
{forward_lean (ns := TauCeti.DualWeylModule)}`TauCeti.rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`,
so by {name}`TauCeti.IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq` the two
representations are equivalent
({forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep`), and in particular
{name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
$`\mu\ e` is irreducible ({forward}`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`).

## Main results

* {forward}`TauCeti.DualWeylModule.isPolynomialRep_ofGL_schurRep_zero`:
  {name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
  $`\mu\ 0` is a polynomial representation.
* {forward}`TauCeti.DualWeylModule.isRationalRep_ofGL_schurRep`:
  {name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
  $`\mu\ e` is a rational representation for every $`e : \mathbb{Z}`.
* {forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_rationalWeylRep`: equivalence of
  {name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
  $`\mu\ e` with
  {forward_lean (ns := TauCeti.DualWeylModule)}`rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`
  whenever {forward_lean}`(μ : YoungDiagram).colLen 0 ≤ N`.
* {forward}`TauCeti.DualWeylModule.nonempty_equiv_ofGL_schurRep_weylRepOfShape`: equivalence of
  {name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
  $`\mu\ 0` with {forward_lean (ns := TauCeti.DualWeylModule)}`weylRepOfShape ℂ N μ`.
* {forward}`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep`:
  {name}`Representation.ofGL` of {name (full := TauCeti.DualWeylModule.schurRep)}`schurRep`
  $`\mu\ e` is irreducible whenever {forward_lean}`(μ : YoungDiagram).colLen 0 ≤ N`.
* {forward}`TauCeti.DualWeylModule.isIrreducible_ofGL_schurRep_comp_toUnits`: its restriction to
  {forward_lean}`Matrix.unitaryGroup (Fin N) ℂ` is irreducible whenever
  {forward_lean}`(μ : YoungDiagram).colLen 0 ≤ N`.

## References

* W. Fulton and J. Harris, _Representation Theory: A First Course_ (1991), Lecture 15.
* R. Goodman and N. R. Wallach, _Symmetry, Representations, and Invariants_ (2009), Chapter 5.
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

variable (N : ℕ) (μ : YoungDiagram) [DecidableEq (BoundedSSYT N μ)]

/-- Over $`\mathbb{C}`, the untwisted Schur representation
{lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)` is polynomial. -/
@[simp]
theorem isPolynomialRep_ofGL_schurRep_zero :
    IsPolynomialRep (Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)) := by
  rw [isPolynomialRep_iff_forall_mem_polynomialFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  intro T U
  refine TauCeti.Matrix.GeneralLinearGroup.mem_polynomialFunctions.mpr
    ⟨(schurMatrix μ (mvPolynomialX (Fin N) (Fin N) ℤ) T U).map (algebraMap ℤ ℂ), fun g ↦ ?_⟩
  simpa [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply', eval_map, aeval_def] using
    (congrFun (congrFun (map_schurMatrix_mvPolynomialX μ (g : Matrix (Fin N) (Fin N) ℂ)) T)
      U).symm

/-- Over $`\mathbb{C}`, the determinant-twisted Schur representation
{lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is rational for every
$`e : \mathbb{Z}`. -/
@[simp]
theorem isRationalRep_ofGL_schurRep (e : ℤ) :
    IsRationalRep (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)) := by
  rw [isRationalRep_iff_forall_mem_rationalFunctions (Pi.basisFun ℂ (BoundedSSYT N μ))]
  have hpoly := (isPolynomialRep_iff_forall_mem_polynomialFunctions
    (Pi.basisFun ℂ (BoundedSSYT N μ))).mp (isPolynomialRep_ofGL_schurRep_zero N μ)
  intro T U
  have heq : (fun g : GL (Fin N) ℂ ↦
        LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
          (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e) g) T U) =
      (fun g : GL (Fin N) ℂ ↦ ((Matrix.GeneralLinearGroup.det g ^ e : ℂˣ) : ℂ)) *
        (fun g : GL (Fin N) ℂ ↦
          LinearMap.toMatrix (Pi.basisFun ℂ _) (Pi.basisFun ℂ _)
            (Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0) g) T U) := by
    funext g
    simp [LinearMap.toMatrix_eq_toMatrix', Matrix.toLin'_apply']
  rw [heq]
  exact Subalgebra.mul_mem _
    (TauCeti.Matrix.GeneralLinearGroup.det_zpow_mem_rationalFunctions e)
    (TauCeti.Matrix.GeneralLinearGroup.polynomialFunctions_le_rationalFunctions (hpoly T U))

/-- *Comparison with the rational Weyl module.* For any Young diagram {lean}`μ` with at most
{lean}`N` rows and any integer {lean}`e`,
{lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is equivalent as a
{lean}`GL (Fin N) ℂ`-representation to {lean}`rationalWeylRep ℂ N ((weightOfShape N μ).shift e)`. -/
theorem nonempty_equiv_ofGL_schurRep_rationalWeylRep (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Nonempty ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).Equiv
      (rationalWeylRep ℂ N ((weightOfShape N μ).shift e))) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ)
    (W' := ↥(weylModuleOfShape ℂ N ((weightOfShape N μ).shift e).detShiftShape).toSubmodule)
    (isRationalRep_ofGL_schurRep N μ e)
    (isRationalRep_rationalWeylRep N ((weightOfShape N μ).shift e)) fun t ↦ ?_
  rw [Representation.character_ofGL_apply,
    char_rationalWeylRep_shift_weightOfShape_diagonal ℂ N hμ]
  simp [trace_schurMatrix_diagonal]

/-- *Comparison with the polynomial Weyl module.* For any Young diagram {lean}`μ`,
{lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)` is equivalent as a
{lean}`GL (Fin N) ℂ`-representation to {lean}`weylRepOfShape ℂ N μ`. -/
theorem nonempty_equiv_ofGL_schurRep_weylRepOfShape :
    Nonempty ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ 0)).Equiv
      (weylRepOfShape ℂ N μ)) := by
  refine IsRationalRep.nonempty_equiv_of_forall_character_diagGL_eq
    (W := BoundedSSYT N μ → ℂ) (W' := ↥(weylModuleOfShape ℂ N μ).toSubmodule)
    (isPolynomialRep_ofGL_schurRep_zero N μ).isRationalRep
    (isPolynomialRep_weylRepOfShape N μ).isRationalRep fun t ↦ ?_
  rw [Representation.character_ofGL_apply,
    char_weylRepOfShape_diagonal_eq_eval_diagramSchurPoly]
  simp [trace_schurMatrix_diagonal]

/-- For any Young diagram {lean}`μ` with at most {lean}`N` rows and any $`e : \mathbb{Z}`,
{lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` is an irreducible representation of
{lean}`GL (Fin N) ℂ`. -/
theorem isIrreducible_ofGL_schurRep (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    (Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).IsIrreducible := by
  obtain ⟨eW⟩ := nonempty_equiv_ofGL_schurRep_rationalWeylRep N μ hμ e
  exact eW.symm.isIrreducible (isIrreducible_rationalWeylRep ℂ N ((weightOfShape N μ).shift e))

/-- For any Young diagram {lean}`μ` with at most {lean}`N` rows and any $`e : \mathbb{Z}`, the
restriction of {lean}`Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)` to
{lean}`unitaryGroup (Fin N) ℂ` is irreducible. -/
theorem isIrreducible_ofGL_schurRep_comp_toUnits (hμ : μ.colLen 0 ≤ N) (e : ℤ) :
    Representation.IsIrreducible
      ((Representation.ofGL (schurRep (R := ℂ) (N := N) μ e)).comp Unitary.toUnits) :=
  (isRationalRep_ofGL_schurRep N μ e).isIrreducible_comp_toUnits_iff.mpr
    (isIrreducible_ofGL_schurRep N μ hμ e)

end TauCeti.DualWeylModule
