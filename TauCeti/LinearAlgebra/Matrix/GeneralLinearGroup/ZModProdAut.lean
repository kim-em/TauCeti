/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.Fin
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` is the automorphism group of
$`(\mathbb{Z}/N\mathbb{Z})^2`

Every additive map between $`\mathbb{Z}/N\mathbb{Z}`-modules is $`\mathbb{Z}/N\mathbb{Z}`-linear
({name}`ZMod.map_smul`), so the group automorphisms of $`(\mathbb{Z}/N\mathbb{Z})^2` are its linear
automorphisms, and those are the invertible $`2 \times 2` matrices over $`\mathbb{Z}/N\mathbb{Z}` in
the standard basis ({name}`Module.Basis.toGL`). The group $`(\mathbb{Z}/N\mathbb{Z})^2` is written
multiplicatively, as {forward_lean}`Multiplicative (ZMod N × ZMod N)`, as for the homomorphisms out
of it in {name (scope := "TauCeti.Data.ZMod.MonoidHomEquiv")}`TauCeti.zmodProdMonoidHomEquiv`.

A matrix {forward_lean}`g = !![a, b; c, d]` acts on column vectors,
$`(x, y) \mapsto (a x + b y, c x + d y)` ({forward}`TauCeti.zmodProdMulAutEquiv_apply`).
Precomposing a monoid homomorphism $`\varphi : (\mathbb{Z}/N\mathbb{Z})^2 \to G` with this
automorphism replaces the pair
$`(P, Q) = (\varphi (1, 0), \varphi (0, 1))` by $`(aP + cQ, bP + dQ)`: it is the right action of
$`g` on the row vector $`(P, Q)`, the convention used by Katz and Mazur for level structures on
elliptic curves. The actions of $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on full level
structures
({name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.NaiveLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveAction`,
{name (scope := "TauCeti.AlgebraicGeometry.ModularCurve.FullLevel")}`TauCeti.AlgebraicGeometry.ModuliProblem.gammaAction`)
are instead the adjugate right action: they precompose with the automorphism of the adjugate
transpose $`\operatorname{adj}(g)^T`
({name (scope := "TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Adjugate")}`Matrix.GeneralLinearGroup.adjugateTranspose`),
sending the column frame $`(P, Q)^T` to $`\operatorname{adj}(g) (P, Q)^T = (dP - bQ, -cP + aQ)^T`;
in the source coordinates $`(A, B) = (Q, -P)` this is the row action
$`(A, B) g = (aA + cB, bA + dB)` above.

## Main definitions

* {forward_lean}`TauCeti.zmodProdMulAutEquiv N`: the group isomorphism
  $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z}) \simeq_{*} \operatorname{Aut}((\mathbb{Z}/N\mathbb{Z})^2)`.

## Main results

* {forward}`TauCeti.zmodProdMulAutEquiv_apply`: the automorphism of a matrix is multiplication of
  column vectors by it.
* {forward}`TauCeti.coe_zmodProdMulAutEquiv_symm_apply`: the matrix of an automorphism $`\sigma` has
  columns $`\sigma (1, 0)` and $`\sigma (0, 1)`.

## References

* N. M. Katz and B. Mazur, _Arithmetic Moduli of Elliptic Curves_, §3.1 and §7.1, for the action of
  $`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` on level structures.
-/

public section

open scoped MatrixGroups

namespace TauCeti

variable (N : ℕ)

/-- *$`\operatorname{GL}_2(\mathbb{Z}/N\mathbb{Z})` is the automorphism group of
$`(\mathbb{Z}/N\mathbb{Z})^2`.* An invertible matrix acts on $`(\mathbb{Z}/N\mathbb{Z})^2` by
multiplication of column vectors ({forward}`zmodProdMulAutEquiv_apply`), and every group
automorphism of $`(\mathbb{Z}/N\mathbb{Z})^2` arises from a unique invertible matrix, whose columns
are the images of $`(1, 0)` and $`(0, 1)` ({forward}`coe_zmodProdMulAutEquiv_symm_apply`). -/
noncomputable def zmodProdMulAutEquiv :
    GL (Fin 2) (ZMod N) ≃* MulAut (Multiplicative (ZMod N × ZMod N)) where
  toFun g := AddEquiv.toMultiplicative ((Module.Basis.finTwoProd (ZMod N)).toGL.symm g).toAddEquiv
  invFun σ := (Module.Basis.finTwoProd (ZMod N)).toGL
    { AddEquiv.toMultiplicative.symm σ with
      map_smul' := ZMod.map_smul (AddEquiv.toMultiplicative.symm σ) }
  left_inv g := (congrArg _ (LinearEquiv.ext fun _ ↦ by simp)).trans (MulEquiv.apply_symm_apply _ g)
  right_inv _ := MulEquiv.ext fun _ ↦ by simp
  map_mul' _ _ := MulEquiv.ext fun _ ↦ by simp

variable {N}

/-- The automorphism of $`(\mathbb{Z}/N\mathbb{Z})^2` of an invertible matrix {lean}`g` is
multiplication of column vectors by {lean}`g`: it sends $`(x, y)` to
$`(g_{00} x + g_{01} y, g_{10} x + g_{11} y)`. -/
@[simp]
theorem zmodProdMulAutEquiv_apply (g : GL (Fin 2) (ZMod N)) (x y : ZMod N) :
    zmodProdMulAutEquiv N g (.ofAdd (x, y)) =
      .ofAdd (g 0 0 * x + g 0 1 * y, g 1 0 * x + g 1 1 * y) := by
  simp [zmodProdMulAutEquiv]

/-- The matrix of an automorphism {lean}`σ` of $`(\mathbb{Z}/N\mathbb{Z})^2` has columns the images
{lean}`σ (1, 0)` and {lean}`σ (0, 1)` of the standard basis vectors. -/
@[simp]
theorem coe_zmodProdMulAutEquiv_symm_apply (σ : MulAut (Multiplicative (ZMod N × ZMod N))) :
    ((zmodProdMulAutEquiv N).symm σ : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      !![(σ (.ofAdd (1, 0))).toAdd.1, (σ (.ofAdd (0, 1))).toAdd.1;
        (σ (.ofAdd (1, 0))).toAdd.2, (σ (.ofAdd (0, 1))).toAdd.2] := by
  obtain ⟨g, rfl⟩ := (zmodProdMulAutEquiv N).surjective σ
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end TauCeti
