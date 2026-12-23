/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Accretive
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.NoncompactPart
import Mathlib.Tactic.Module
import TauCeti.LinearAlgebra.Matrix.Diagonal
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict accretivity of $`a_g^{-1} g` in an indefinite unitary group

Let $`\varepsilon : n \to \mathbb{Z}^x` be a sign assignment and
$`J = \operatorname{diagonal}(i \mapsto (\varepsilon(i) : \mathbb{C}))`. For a complex matrix $`g`
preserving the hermitian form of $`J` ($`g^{\mathsf{H}} \cdot J \cdot g = J`), the compact part
$`a_g = \operatorname{compactPart}(\varepsilon, g)` ({name}`Matrix.compactPart`), the block diagonal
part of $`g` for the splitting of the indices by sign, is invertible and $`a_g^{-1} \cdot g` is
strictly accretive. Indeed $`J \cdot g \cdot J = (g^{-1})^{\mathsf{H}}`, so
$`a_g = (g + J \cdot g \cdot J) / 2` and
$`g^{-1} \cdot a_g = (1 + (g \cdot J)^{\mathsf{H}} \cdot (g \cdot J)) / 2` is positive definite;
hence $`a_g^{-1} \cdot g`, the inverse of a strictly accretive matrix, is strictly accretive.

This factorization $`g = a_g \cdot (a_g^{-1} \cdot g)` of $`g` into an invertible block diagonal
matrix and a strictly accretive one is what makes the products of principal minors
$`\operatorname{principalMinorProd}(k^{\mathsf{H}} \cdot (a_g^{-1} \cdot g) \cdot k, w)`, for
unitary block diagonal $`k`, nonzero
({name}`Matrix.IsStrictlyAccretive.principalMinorProd_ne_zero`), and it persists for matrices near
$`g` ({name}`Matrix.IsStrictlyAccretive.eventually_nhds_mul_left`).

## Main results

* {forward}`Matrix.isStrictlyAccretive_inv_compactPart_mul`: if
  $`g^{\mathsf{H}} \cdot J \cdot g = J`, then
  $`\operatorname{compactPart}(\varepsilon, g)^{-1} \cdot g` is strictly accretive.

## References

* The shorter formal proof of the Riemann hypothesis for Dirichlet $`L`-functions,
  {url}`https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh`
  (Apache 2.0, Copyright 2026 Anthropic, PBC):
  {forward}`Matrix.isStrictlyAccretive_inv_compactPart_mul` is adapted from the source's lemma on
  the accretivity of the inverse block diagonal part times $`g` in
  [src/Lib/General/LinearAlgebra/PolarDecomposition.lean][PolarDecomposition], with the source's
  block diagonal part replaced by {name}`Matrix.compactPart` and the source's hypothesis that $`g`
  is unitary for the signs $`\varepsilon` by the hypothesis $`g^{\mathsf{H}} \cdot J \cdot g = J`.

[PolarDecomposition]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/General/LinearAlgebra/PolarDecomposition.lean
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For {lean}`g` preserving $`J = \operatorname{diagonal}(i \mapsto (\varepsilon(i) : \mathbb{C}))`
($`g^{\mathsf{H}} \cdot J \cdot g = J`) and its compact part
$`a_g = \operatorname{compactPart}(\varepsilon, g)`, the matrix $`a_g^{-1} \cdot g` is strictly
accretive. In particular its determinant is nonzero, so $`a_g` is invertible. -/
theorem isStrictlyAccretive_inv_compactPart_mul (ε : n → ℤˣ) {g : Matrix n n ℂ}
    (hg : gᴴ * diagonal (fun i ↦ (ε i : ℂ)) * g = diagonal (fun i ↦ (ε i : ℂ))) :
    ((compactPart ε g)⁻¹ * g).IsStrictlyAccretive := by
  set J : Matrix n n ℂ := diagonal fun i ↦ (ε i : ℂ) with hJ
  -- Each sign squares to one and is real.
  have hJJ : J * J = 1 := TauCeti.diagonal_intCast_units_mul_self ε
  have hJ_star : Jᴴ = J := by simp [hJ, diagonal_conjTranspose]
  -- The compact part keeps the entries on which `g` and `J * g * J` agree.
  have hc : compactPart ε g = (2 : ℂ)⁻¹ • (g + J * g * J) := by
    have h := compactPart_add_noncompactPart ε (J * g * J)
    rw [hJ, compactPart_diagonal_mul_mul_diagonal, noncompactPart_diagonal_mul_mul_diagonal] at h
    rw [hJ, ← h]
    calc compactPart ε g = (2 : ℂ)⁻¹ • ((compactPart ε g + noncompactPart ε g) +
          (compactPart ε g + -noncompactPart ε g)) := by module
      _ = _ := by rw [compactPart_add_noncompactPart]
  have hleft : J * gᴴ * J * g = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc gᴴ, hg, hJJ]
  have hleft' : J * (gᴴ * (J * g)) = 1 := by simpa only [Matrix.mul_assoc] using hleft
  have hJJ' (M : Matrix n n ℂ) : J * (J * M) = M := by rw [← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have key : g⁻¹ * compactPart ε g = (2 : ℂ)⁻¹ • (1 + (g * J)ᴴ * (g * J)) := by
    rw [inv_eq_left_inv hleft, hc]
    simp only [Matrix.mul_smul, Matrix.mul_add, conjTranspose_mul, hJ_star, Matrix.mul_assoc,
      hleft', hJJ']
  have hpos : (g⁻¹ * compactPart ε g).PosDef := by
    rw [key]
    exact (PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)).smul (by norm_num)
  exact isStrictlyAccretive_inv_mul_comm.mp hpos.isStrictlyAccretive

end Matrix
