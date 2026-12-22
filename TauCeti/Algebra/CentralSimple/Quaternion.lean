/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- `TauCeti.Algebra.CentralSimple.Opposite` is imported publicly: it supplies
-- `TauCeti.Algebra.tensorOpAlgEquivMatrix`, of which everything below is an instance, and it
-- re-exports `TauCeti.Algebra.CentralSimple.Degree` (hence `TauCeti.Algebra.deg`) together with
-- the `⊗[ℝ]` notation and the matrix algebras, which is why none of those is imported again here.
public import TauCeti.Algebra.CentralSimple.Opposite
-- `TauCeti.Algebra.Central.Quaternion` is imported publicly for two reasons: `ℍ[ℝ]` occurs in every
-- statement below, and it is the instance `TauCeti.Quaternion.instIsCentral` proved there that puts
-- `ℍ[ℝ]` in the scope of the opposite isomorphism at all. It re-exports
-- `Mathlib.Algebra.Quaternion`, hence the `ℍ[·]` notation, quaternion conjugation
-- `Quaternion.starAe`, and `Quaternion.finrank_eq_four`.
public import TauCeti.Algebra.Central.Quaternion
-- `Mathlib.Data.Real.Basic` is imported publicly because the field structure on `ℝ` is what makes
-- the statements below typecheck: the public imports above reach `Mathlib.Algebra.Quaternion`,
-- which supplies `ℍ[·]` over an arbitrary base but not `ℝ` itself, so without this import `ℝ` is
-- not even in scope as a name.
public import Mathlib.Basic.Real.Basic
-- `Mathlib.LinearAlgebra.Complex.Module` is imported publicly because `ℂ`, as an `ℝ`-algebra,
-- occurs in the statement of `TauCeti.Quaternion.complexTensorAlgEquivMatrix`.
public import Mathlib.LinearAlgebra.Complex.Module
-- Non-public: these supply the splitting of a central simple algebra by an algebraically closed
-- field, and `IsAlgClosed ℂ`, both used only in the proof of
-- `TauCeti.Quaternion.complexTensorAlgEquivMatrix`.
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.CentralSimple.Splitting
import scripts.DocRoles

set_option doc.verso true

/-!
# Splitting the real quaternions

The real quaternions $`\mathbb{H}[\mathbb{R}]` are a central division algebra of dimension $`4` over
$`\mathbb{R}`, hence a central simple $`\mathbb{R}`-algebra of degree $`2`. They are not a matrix
algebra over $`\mathbb{R}`, but they become one in two ways: after tensoring with their opposite, or
with themselves, over $`\mathbb{R}`, and after extending scalars to $`\mathbb{C}`.

For the first, this file runs the opposite isomorphism of
{module}`TauCeti.Algebra.CentralSimple.Opposite` on $`\mathbb{H}[\mathbb{R}]`, in the two forms

$`\mathbb{H}[\mathbb{R}] \otimes_{\mathbb{R}} \mathbb{H}[\mathbb{R}]^{\mathrm{op}} \simeq_{\mathbb{R}\text{-alg}} M_4(\mathbb{R})`
and
$`\mathbb{H}[\mathbb{R}] \otimes_{\mathbb{R}} \mathbb{H}[\mathbb{R}] \simeq_{\mathbb{R}\text{-alg}} M_4(\mathbb{R})`.

The tensor-square form follows from the opposite form because quaternion conjugation is an
$`\mathbb{R}`-algebra isomorphism
$`\mathbb{H}[\mathbb{R}] \simeq_{\mathbb{R}\text{-alg}} \mathbb{H}[\mathbb{R}]^{\mathrm{op}}`
(Mathlib's {name}`Quaternion.starAe`): the quaternions are their own opposite.

For the second, $`\mathbb{C}` is algebraically closed, so it splits $`\mathbb{H}[\mathbb{R}]`
already at its degree:
$`\mathbb{C} \otimes_{\mathbb{R}} \mathbb{H}[\mathbb{R}] \simeq_{\mathbb{C}\text{-alg}} M_2(\mathbb{C})`.
That is, the complexification of the quaternions is the full matrix algebra $`M_2(\mathbb{C})`.

Nothing below is a statement about the Brauer group
{name (scope := "Mathlib.Algebra.BrauerGroup.Defs")}`BrauerGroup` of $`\mathbb{R}`: the main results
are algebra isomorphisms, and the two examples closing the file are a degree computation and a
nonexistence statement.
Informally, the tensor-square isomorphisms exhibit the Brauer class of $`\mathbb{H}[\mathbb{R}]` as
*self-inverse*; that the class is moreover not the identity, so that its order is exactly $`2`, is
{name (scope := "TauCeti.Algebra.BrauerGroup.Quaternion")}`TauCeti.Quaternion.orderOf_mk_eq_two` in
{module -checked}`TauCeti.Algebra.BrauerGroup.Quaternion`. Saying that
$`\operatorname{BrauerGroup}(\mathbb{R}) \simeq \mathbb{Z}/2` is a further and independent matter,
needing the classification of real division algebras to know the class generates; that is
{name (scope := "TauCeti.Algebra.BrauerGroup.RealClosed")}`TauCeti.BrauerGroup.mulEquivZModTwo` in
{module -checked}`TauCeti.Algebra.BrauerGroup.RealClosed`.

The matrix size is $`4` and not $`2`: it is the *dimension*
{lean}`Module.finrank ℝ (Quaternion ℝ) = 4` of the algebra, not its degree
{lean}`TauCeti.Algebra.deg ℝ (Quaternion ℝ) = 2`. Squaring the degree is exactly what taking the
tensor product with the opposite algebra does, and the degree example at the end of the file checks
it.

## Main results

* {forward}`TauCeti.Quaternion.tensorOpAlgEquivMatrix`:
  {lean}`TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ)ᵐᵒᵖ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`.
* {forward}`TauCeti.Quaternion.tensorSelfAlgEquivMatrix`:
  {lean}`TensorProduct ℝ (Quaternion ℝ) (Quaternion ℝ) ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`, the
  splitting of the tensor square.
* {forward}`TauCeti.Quaternion.complexTensorAlgEquivMatrix`:
  {lean}`TensorProduct ℝ ℂ (Quaternion ℝ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`, the splitting of
  $`\mathbb{H}[\mathbb{R}]` by $`\mathbb{C}` at its degree.

## References

* P. Gille, T. Szamuely, _Central Simple Algebras and Galois Cohomology_, CUP (2006), §1.1 and
  §2.1.
-/

public section

open scoped Quaternion TensorProduct

namespace TauCeti

namespace Quaternion

/-- *{lean}`ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`*: the opposite isomorphism at the real
quaternions. {name}`TauCeti.Algebra.tensorOpAlgEquivMatrix` asks for {lean}`IsAzumaya ℝ ℍ[ℝ]`, which
{name}`IsSimpleRing.isAzumaya` supplies and which is not an instance, so it is installed by hand;
its own three hypotheses are found by instance search -- {lean}`Algebra.IsCentral ℝ ℍ[ℝ]` from
{name}`TauCeti.Quaternion.instIsCentral`, {lean}`IsSimpleRing ℍ[ℝ]` because a division ring is
simple, and {lean}`FiniteDimensional ℝ ℍ[ℝ]` -- so beyond it only the dimension
{name}`Quaternion.finrank_eq_four` has to be supplied. -/
noncomputable def tensorOpAlgEquivMatrix :
    ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]ᵐᵒᵖ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  haveI := IsSimpleRing.isAzumaya ℝ ℍ[ℝ]
  Algebra.tensorOpAlgEquivMatrix ℝ ℍ[ℝ] _root_.Quaternion.finrank_eq_four

/-- *{lean}`ℍ[ℝ] ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ`.* Quaternion conjugation is an
$`\mathbb{R}`-algebra isomorphism {lean}`ℍ[ℝ] ≃ₐ[ℝ] ℍ[ℝ]ᵐᵒᵖ` ({name}`Quaternion.starAe`), so the
tensor square of $`\mathbb{H}[\mathbb{R}]` is its tensor product with its own opposite, which
{name}`TauCeti.Quaternion.tensorOpAlgEquivMatrix` splits.

In Brauer-group language this exhibits the class of $`\mathbb{H}[\mathbb{R}]` as its own inverse.
Whether that class is the identity is a separate question, not settled by this isomorphism; see the
module docstring. -/
noncomputable def tensorSelfAlgEquivMatrix :
    ℍ[ℝ] ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl (A₁ := ℍ[ℝ])) _root_.Quaternion.starAe).trans
    tensorOpAlgEquivMatrix

/-- *{lean}`ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ`*: the complex numbers split the real
quaternions at their degree $`2`, so after extending scalars to $`\mathbb{C}` the quaternions become
the full matrix algebra $`M_2(\mathbb{C})`. -/
noncomputable def complexTensorAlgEquivMatrix :
    ℂ ⊗[ℝ] ℍ[ℝ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := by
  have hdeg : Algebra.deg ℝ ℍ[ℝ] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  exact Classical.choice <| hdeg ▸
    (Algebra.isSplittingField_of_isSepClosed ℝ ℍ[ℝ] ℂ).nonempty_algEquiv_matrix_deg ..

/-- The tensor square of the real quaternions has degree `4`, by the multiplicativity of the degree
and `TauCeti.Algebra.deg ℝ ℍ[ℝ] = 2`. This is an independent check on the matrix size in
`TauCeti.Quaternion.tensorSelfAlgEquivMatrix`: `4` really is `2 · 2`, and not the degree `2` of
either factor. A caller wanting the numeral gets it the same way, from
`TauCeti.Algebra.deg_tensorProduct`, so this is an example rather than a lemma. -/
example : Algebra.deg ℝ (ℍ[ℝ] ⊗[ℝ] ℍ[ℝ]) = 4 := by
  have h : Algebra.deg ℝ ℍ[ℝ] = 2 :=
    Algebra.deg_eq_of_finrank_eq_sq (by rw [_root_.Quaternion.finrank_eq_four]; norm_num)
  rw [Algebra.deg_tensorProduct, h]

/-- The tensor square is split, but `ℍ[ℝ]` itself is not: the only matrix algebra over `ℝ` of
dimension `4` is `Matrix (Fin 2) (Fin 2) ℝ`, and `ℍ[ℝ]` is a division algebra, so no isomorphism
exists. It is this nonsplitting that makes the self-inverse class of `ℍ[ℝ]` different from the
identity, and so of order exactly `2` (`TauCeti.Quaternion.orderOf_mk_eq_two`). -/
example : IsEmpty (ℍ[ℝ] ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :=
  isEmpty_algEquiv_matrix ℝ (Fin 2)

end Quaternion

end TauCeti
