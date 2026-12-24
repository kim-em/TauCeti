/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CommonDeterminant
import scripts.DocRoles

set_option doc.verso true

/-!
# The real determinant fibre product for the Hilbert group

Given a splitting of the coefficient algebra as a product of copies of $`\mathbb{R}`,
{forward}`TauCeti.ShimuraData.hilbertRealPointsMulEquivCommonDeterminant` identifies the pullback of
{name}`Matrix.GeneralLinearGroup.det` along the scalar map with the subgroup of tuples having equal
determinants. The computation rules for
{name}`Matrix.GeneralLinearGroup.detScalarMulEquivCommonDeterminant` also apply to this
specialization. See Milne, _Introduction to Shimura Varieties_, Example 5.24.
-/

public section

namespace TauCeti.ShimuraData

open scoped Matrix
open Matrix.GeneralLinearGroup

/-- The real determinant fibre product for the Hilbert group, given an algebra splitting
indexed by its real embeddings. This specializes {name}`detScalarMulEquivCommonDeterminant`
to base ring $`\mathbb{R}` and matrices indexed by {lean}`Fin 2`. -/
noncomputable abbrev hilbertRealPointsMulEquivCommonDeterminant {A ι : Type*}
    [CommRing A] [Algebra ℝ A] [Nonempty ι] (e : A ≃ₐ[ℝ] (ι → ℝ)) :=
  detScalarMulEquivCommonDeterminant (n := Fin 2) e

end TauCeti.ShimuraData
