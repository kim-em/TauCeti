/-
Copyright (c) 2026 Chris Birkbeck. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fricke matrix

The Fricke matrix {forward_lean}`W = !![0, -1; N, 0]`, as an element of $`\operatorname{GL}_2(K)`
for a field $`K` in which $`N` is invertible. Its determinant is $`N`, which is nonzero exactly
under the standing $`N \neq 0` in $`K` hypothesis, so $`W` is a unit.

The base field is a parameter rather than $`\mathbb{Q}`: the two consumers sit over different
fields. The weight-$`k` slash is an action of $`\operatorname{GL}_2(\mathbb{R})`, while the
{lean}`GL (Fin 2) ℚ` Hecke-ring stack of
{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Delta0` wants the rational form; both are
{forward}`TauCeti.frickeGL` at the respective field and the same $`N`, with no transport lemmas
between them. Over $`\mathbb{Q}` and $`\mathbb{R}` a caller
holding {forward_lean}`NeZero (N : ℕ)` on the natural number gets the standing
{forward_lean}`NeZero ((N : ℕ) : ℚ)` (respectively over $`\mathbb{R}`) by instance search,
through {name}`NeZero.charZero`; the instance runs only in that direction.

This file is only the matrix. {module -checked}`TauCeti.NumberTheory.ModularForms.Fricke.Operator`
builds the Fricke _slash operator_ on $`M_k(\Gamma_1(N))` on top of it: the raw
$`f \mapsto f \mid[k] W`, carrying no normalizing scalar and so not an involution. The normalization
$`\mathcal{W}_N = (\sqrt{N})^{2 - k} \cdot (\cdot \mid[k] W)` rescales that map to an involution in
even weight.

## Main definitions

* {forward}`TauCeti.frickeGL`: the Fricke matrix as an element of $`\operatorname{GL}_2(K)`.

## Main results

* {forward}`TauCeti.coe_frickeGL`: the underlying matrix is {forward_lean}`!![0, -1; N, 0]`.
* {forward}`TauCeti.val_det_frickeGL`: the determinant is $`N`.
* {forward}`TauCeti.val_det_frickeGL_pos`: over an ordered ring, that determinant is positive. This
  is about the single matrix $`W`, deliberately not a general statement about
  $`\operatorname{SL}`-type elements.
* {forward}`TauCeti.coe_inv_frickeGL`:
  $`W^{-1} = \begin{pmatrix} 0 & N^{-1} \\ -1 & 0 \end{pmatrix}`.
* {forward}`TauCeti.frickeGL_sq`: $`W^2 = (-N) \cdot 1`, as a scalar element of
  $`\operatorname{GL}_2(K)`.

## Relation to the Atkin–Lehner anti-involution

Both this matrix and the conjugating matrix of
{module -checked}`TauCeti.NumberTheory.HeckeRing.GL2.Gamma0.AtkinLehner` are called "Atkin–Lehner"
in the literature, and they are *different matrices*. That file conjugates by
{name (scope := "TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic")}`HeckeRing.GLn.natDiagGL` at
$`n = 2` and $`(1, N)`, that is $`\operatorname{diag}(1, N)`, the diagonal rescaling repairing the
transpose's failure to preserve $`\Gamma_0(N)`; its docstring already records that it is _not_
{forward_lean}`!![0, -1; N, 0]`. This file is the latter.

At $`N = 1` the Fricke matrix coincides numerically with the level-one
{forward_lean}`S = !![0, -1; 1, 0]` of
{module -checked}`TauCeti.NumberTheory.ModularForms.STransform` and with
{name (scope := "TauCeti.RepresentationTheory.SU2.Weyl.Basic")}`TauCeti.SU2.weylMatrix`. Those are
different objects in different settings — neither carries a determinant-$`N` normalization — so
{forward (full := TauCeti.frickeGL)}`frickeGL` is not a restatement of either.

Ported from the AINTLIB LeanModularForms project
(file projects/LeanModularForms/LeanModularForms/HeckeRIngs/GL2/Fricke.lean, Chris Birkbeck,
Apache-2.0, {url}`https://github.com/CBirkbeck/AINTLIB`).
-/

open Matrix

namespace TauCeti

variable {K : Type*} [Field K] {N : ℕ} [NeZero (N : K)]

/-- The Fricke matrix {forward_lean}`W = !![0, -1; N, 0]` as an element of {lean}`GL (Fin 2) K`, of
determinant {lean}`N`. -/
public noncomputable def frickeGL (K : Type*) [Field K] (N : ℕ) [NeZero (N : K)] : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; (N : K), 0]
    (by simp [NeZero.ne])

/-- The underlying matrix of {lean}`frickeGL K N`. -/
@[simp]
public theorem coe_frickeGL :
    (↑(frickeGL K N) : Matrix (Fin 2) (Fin 2) K) = !![0, -1; (N : K), 0] := by
  simp [frickeGL]

/-- The determinant of {lean}`frickeGL K N` is {lean}`N`. -/
public theorem val_det_frickeGL : ((frickeGL K N).det : K) = N := by
  simp [Matrix.GeneralLinearGroup.val_det_apply]

/-- Over an ordered ring the determinant of {lean}`frickeGL K N` is positive. This is about the
single matrix $`W`; it is deliberately not a general statement about determinants of
$`\operatorname{SL}`-type elements. -/
public theorem val_det_frickeGL_pos [PartialOrder K] [IsOrderedRing K] :
    0 < ((frickeGL K N).det : K) := by
  rw [val_det_frickeGL]
  exact (Nat.cast_nonneg N).lt_of_ne' (NeZero.ne (N : K))

/-- $`W^{-1} = \begin{pmatrix} 0 & N^{-1} \\ -1 & 0 \end{pmatrix}`.

Deliberately not {attr}`@[simp]`: {name}`Matrix.coe_units_inv` is itself {tactic}`simp`, so simp
rewrites this left-hand side to {forward_lean}`(!![0, -1; N, 0])⁻¹` and it is not in simp-normal
form. -/
public theorem coe_inv_frickeGL :
    (↑(frickeGL K N)⁻¹ : Matrix (Fin 2) (Fin 2) K) = !![0, (N : K)⁻¹; -1, 0] := by
  simp [Matrix.inv_def, Matrix.adjugate_fin_two_of, NeZero.ne (N : K)]

/-- $`W^2 = (-N) \cdot 1`, as the scalar element {name}`Matrix.GeneralLinearGroup.scalar` of
{lean}`GL (Fin 2) K`. This is the identity behind the centrality of $`W^2` and the scalar the
normalized Fricke operator divides out; the scalar form is the one that mathlib's
{name (scope := "Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction")}`UpperHalfPlane.glScalar_smul`
and {name (scope := "TauCeti.NumberTheory.ModularForms.Basic")}`ModularForm.slash_scalar` consume.
-/
@[simp]
public theorem frickeGL_sq :
    frickeGL K N ^ 2 =
      Matrix.GeneralLinearGroup.scalar (Fin 2)
        (Units.mk0 (-(N : K)) (neg_ne_zero.mpr (NeZero.ne _))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq]

end TauCeti
