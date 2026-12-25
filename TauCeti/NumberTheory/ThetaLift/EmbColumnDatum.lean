/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.EmbRowStabilizer
import scripts.DocRoles

set_option doc.verso true

/-!
# The column datum of an embedding

Let $`\varphi` from $`R` to $`S` be a ring homomorphism, $`e : r \hookrightarrow n` an embedding of
finite index types and $`w` a matrix over $`S` with columns indexed by $`n`. For a function
$`\chi : R \to C`, typically a multiplicative character, the column datum
{forward}`TauCeti.embColumnDatum` of $`(\chi, \varphi, w, e)` is the function of an
$`n \times r` matrix $`\sigma` over $`R` equal to
$`\chi(\det(\operatorname{submatrix}(\sigma, e, \operatorname{id})))` if
$`w \cdot \operatorname{map}(\sigma, \varphi)` is the matrix of the columns $`e` of $`w`, and $`0`
otherwise. The columns $`e` of $`w` are $`w` times the inclusion matrix of $`e`.

The main result concerns a matrix $`z \in \operatorname{GL} n R` with standard columns off $`e` and
a function $`F` invariant under left multiplication by the row stabiliser
$`\operatorname{embRowStabilizer}(\varphi, w, e)`: the column datum at the columns $`e` of $`z`
times $`F(y)` is $`\chi(\det z) \cdot F(z^{-1} \cdot y)` if $`z` lies in the row stabiliser, and
$`0` otherwise.

The column datum is unrelated to the standard row and column data
{name (scope := "TauCeti.NumberTheory.ThetaLift.StandardData.Basic")}`Subring.standardRowDatum` and
{name (scope := "TauCeti.NumberTheory.ThetaLift.StandardData.Basic")}`Subring.standardColDatum`.

## Main definitions

* {forward}`TauCeti.embColumnDatum`: the column datum of $`(\chi, \varphi, w, e)`.

## Main results

* {forward}`TauCeti.embColumnDatum_mul_eq_ite_mem_embRowStabilizer`: the column datum identity.

## References

The statements follow the formal proof in the folder grh of https://github.com/lsernau/grh-lean at
commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
[New/OneLift/ComparisonOperator/OneExchange.lean][OneExchange] (the source's definition of the
column datum, the source's theorem relating the column datum to the row stabiliser).

[OneExchange]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/ComparisonOperator/OneExchange.lean
-/

public section

open Matrix

namespace TauCeti

variable {n r m R S C : Type*} [Fintype n] [Fintype r] [DecidableEq r]
  [CommRing R] [Semiring S]

open Classical in
/-- The column datum of {lean}`χ` for $`(\varphi, w, e)`: at an $`n \times r` matrix {lean}`σ` over
{lean}`R`, it is {lean}`χ` of the determinant of the rows {lean}`e` of {lean}`σ` if
{lean}`w * σ.map φ` is the matrix of the columns {lean}`e` of {lean}`w` (that is, {lean}`w` times
the inclusion matrix of {lean}`e`), and $`0` otherwise. -/
noncomputable def embColumnDatum [Zero C] (χ : R → C) (φ : R →+* S) (w : Matrix m n S)
    (e : r ↪ n) (σ : Matrix n r R) : C :=
  if w * σ.map φ = w.submatrix id e then χ (σ.submatrix e id).det else 0

variable {χ : R → C} {φ : R →+* S} {w : Matrix m n S} {e : r ↪ n} {σ : Matrix n r R}

/-- The column datum as a conditional, for any decidability instance of its condition. -/
theorem embColumnDatum_def [Zero C] [Decidable (w * σ.map φ = w.submatrix id e)] :
    embColumnDatum χ φ w e σ =
      if w * σ.map φ = w.submatrix id e then χ (σ.submatrix e id).det else 0 := by
  unfold embColumnDatum
  congr

/-- Where {lean}`w * σ.map φ` is the matrix of the columns {lean}`e` of {lean}`w`, the column datum
is {lean}`χ` of the determinant of the rows {lean}`e` of {lean}`σ`. -/
@[simp]
theorem embColumnDatum_of_mul_map_eq [Zero C] (h : w * σ.map φ = w.submatrix id e) :
    embColumnDatum χ φ w e σ = χ (σ.submatrix e id).det := by
  simp [embColumnDatum, h]

/-- Where {lean}`w * σ.map φ` is not the matrix of the columns {lean}`e` of {lean}`w`, the column
datum vanishes. -/
@[simp]
theorem embColumnDatum_eq_zero_of_mul_map_ne [Zero C] (h : w * σ.map φ ≠ w.submatrix id e) :
    embColumnDatum χ φ w e σ = 0 := by
  simp [embColumnDatum, h]

/-- *The column datum identity.* Let {lean}`F` be a function of $`n \times c` matrices over
{lean}`R` that is invariant under left multiplication by the row stabiliser $`H(\varphi, w, e)`, and
let $`z \in \operatorname{GL} n R` have the columns of the identity matrix off the image of
{lean}`e`. Then the column datum at the columns {lean}`e` of {lean}`z` times {lean}`F y` equals
$`\chi(\det z) \cdot F(z^{-1} \cdot y)` if $`z \in H(\varphi, w, e)`, and $`0` otherwise. -/
theorem embColumnDatum_mul_eq_ite_mem_embRowStabilizer [DecidableEq n] [MulZeroClass C]
    {c : Type*} {F : Matrix n c R → C}
    (hF : ∀ A ∈ embRowStabilizer φ w e, ∀ y, F ((A : Matrix n n R) * y) = F y) {z : GL n R}
    [Decidable (z ∈ embRowStabilizer φ w e)]
    (hz : z ∈ columnRowFixingSubgroup R (Set.range e)ᶜ ∅) (y : Matrix n c R) :
    embColumnDatum χ φ w e ((z : Matrix n n R).submatrix id e) * F y =
      if z ∈ embRowStabilizer φ w e then
        χ (z : Matrix n n R).det * F ((↑z⁻¹ : Matrix n n R) * y)
      else 0 := by
  have hmem := mem_embRowStabilizer_iff_of_mem_columnRowFixingSubgroup (φ := φ) (w := w) hz
  split_ifs with hzH
  · rw [embColumnDatum_of_mul_map_eq (hmem.mp hzH), submatrix_submatrix, Function.id_comp,
      Function.comp_id, det_eq_det_submatrix_of_col_eq_one _ e
        (mem_columnRowFixingSubgroup_iff.mp hz).1, hF _ (inv_mem hzH)]
  · rw [embColumnDatum_eq_zero_of_mul_map_ne (mt hmem.mpr hzH), zero_mul]

end TauCeti
