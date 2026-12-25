/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Pi
import scripts.DocRoles

set_option doc.verso true

/-!
# The characteristic polynomial of a coordinatewise endomorphism

A family of endomorphisms $`f_i` of free modules of finite rank $`M_i`, indexed by a finite type,
acts coordinatewise on the product {forward_lean}`∀ i, Mᵢ` ({name}`LinearMap.piMap`). Its
characteristic polynomial is the product of the characteristic polynomials of the $`f_i`. In the
product basis its matrix is the block-diagonal matrix {name}`Matrix.blockDiagonal'` of the matrices
of the $`f_i` ({name}`LinearMap.toMatrix_piMap`), whose characteristic polynomial is the product of
those of its blocks ({name}`Matrix.charpoly_blockDiagonal'`). This extends Mathlib's
{name}`LinearMap.charpoly_prodMap` from two factors to finitely many. In particular, multiplication
by an element of a finite product of algebras acts coordinatewise, so its characteristic polynomial
is the product of those of multiplication by the coordinates.

## Main results

* {forward}`LinearMap.charpoly_piMap`: the characteristic polynomial of {name}`LinearMap.piMap`
  applied to $`f` is $`\prod_i \operatorname{charpoly}(f(i))`.
* {forward}`Algebra.charpoly_lmul_pi`: the characteristic polynomial of multiplication by $`x` on
  $`\forall i,\ A(i)` is $`\prod_i \operatorname{charpoly}(\operatorname{lmul}_R(x(i)))`, the
  product of the characteristic polynomials of multiplication by $`x(i)` on $`A(i)`.
-/

public section

namespace LinearMap

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
  [∀ i, Module.Finite R (M i)]

/-- The characteristic polynomial of an endomorphism of a finite product of free modules of finite
rank acting coordinatewise is the product of the characteristic polynomials of its coordinates. -/
@[simp]
theorem charpoly_piMap (f : ∀ i, Module.End R (M i)) :
    (piMap f).charpoly = ∏ i, (f i).charpoly := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← charpoly_toMatrix _ (Pi.basis b), toMatrix_piMap b b, Matrix.charpoly_blockDiagonal']
  simp only [charpoly_toMatrix]

end LinearMap

namespace Algebra

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Ring (A i)]
  [∀ i, Algebra R (A i)] [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]

/-- Multiplication by {lean}`x` on a finite product of algebras that are free of finite rank has as
characteristic polynomial the product of the characteristic polynomials of multiplication by the
coordinates of {lean}`x`. -/
theorem charpoly_lmul_pi (x : ∀ i, A i) :
    (lmul R (∀ i, A i) x).charpoly = ∏ i, (lmul R (A i) (x i)).charpoly := by
  rw [lmul_pi, LinearMap.charpoly_piMap]

end Algebra
