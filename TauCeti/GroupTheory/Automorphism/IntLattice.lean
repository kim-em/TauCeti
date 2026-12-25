/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Equiv.IntLinear
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import scripts.DocRoles

set_option doc.verso true

/-!
# The outer automorphism group of a free abelian group of finite rank

For a finite index type $`\iota`, the free abelian group $`\mathbb{Z}^{\iota}`, written
multiplicatively as $`\operatorname{Multiplicative}(\iota \to \mathbb{Z})`, is commutative, so it
has no nontrivial inner automorphisms and its outer automorphism group is its automorphism group
({name}`TauCeti.OuterAut.mulEquivOfIsMulCommutative`). Its automorphisms are its
$`\mathbb{Z}`-linear automorphisms ({name}`TauCeti.mulAutMultiplicativeEquivIntLinearEquiv`), that
is, the invertible $`\iota \times \iota` integer matrices, through the standard basis
({name}`Module.Basis.toGL`). For {forward_lean}`ι = Fin 2` this is
$`\operatorname{OuterAut}(\mathbb{Z}^2) \cong \operatorname{GL}_2(\mathbb{Z})`, the target of the
Dehn–Nielsen–Baer theorem for the torus.

## Main definitions

* {forward}`TauCeti.outerAutIntPiEquiv`:
  $`\operatorname{OuterAut}(\operatorname{Multiplicative}(\iota \to \mathbb{Z})) \simeq_{*} \operatorname{GL}_{\iota}(\mathbb{Z})`.

## Main results

* {forward}`TauCeti.outerAutIntPiEquiv_mk_apply`: the $`j`-th column of the matrix of the outer
  class of $`\varphi` is the image under $`\varphi` of the $`j`-th standard basis vector.
* {forward}`TauCeti.outerAutIntPiEquiv_symm_apply`: the outer class attached to an invertible matrix
  $`A` is the class of the automorphism $`v \mapsto A \cdot v`.
-/

public section

namespace TauCeti

open Multiplicative

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- *$`\operatorname{OuterAut}(\mathbb{Z}^{\iota}) \cong \operatorname{GL}_{\iota}(\mathbb{Z})`*:
the outer automorphisms of the abelian group $`\mathbb{Z}^{\iota}` are its automorphisms, the
invertible $`\iota \times \iota` integer matrices. -/
noncomputable def outerAutIntPiEquiv :
    OuterAut (Multiplicative (ι → ℤ)) ≃* Matrix.GeneralLinearGroup ι ℤ :=
  OuterAut.mulEquivOfIsMulCommutative.trans <|
    (mulAutMultiplicativeEquivIntLinearEquiv _).trans (Pi.basisFun ℤ ι).toGL

variable {ι}

/-- The matrix of the outer class of {lean}`φ` has as its {lean}`j`-th column the image under
{lean}`φ` of the {lean}`j`-th standard basis vector. -/
@[simp]
theorem outerAutIntPiEquiv_mk_apply (φ : MulAut (Multiplicative (ι → ℤ))) (i j : ι) :
    (outerAutIntPiEquiv ι (φ : OuterAut _) : Matrix ι ι ℤ) i j =
      (φ (ofAdd (Pi.single j 1))).toAdd i := by
  simp [outerAutIntPiEquiv]

/-- The outer class attached to an invertible integer matrix {lean}`A` is the class of the
automorphism $`v \mapsto A \cdot v` of $`\mathbb{Z}^{\iota}`. -/
theorem outerAutIntPiEquiv_symm_apply (A : Matrix.GeneralLinearGroup ι ℤ) :
    (outerAutIntPiEquiv ι).symm A =
      ((mulAutMultiplicativeEquivIntLinearEquiv _).symm
        (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv : OuterAut _) := by
  rw [MulEquiv.symm_apply_eq]
  ext i j
  simp

end TauCeti
