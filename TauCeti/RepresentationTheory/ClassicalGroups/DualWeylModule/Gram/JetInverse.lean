/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Poly
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.JetPairing.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Denominator
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible
import scripts.DocRoles

set_option doc.verso true

/-!
# The Fock (jet) pairing inverts the Weyl Gram matrix up to the hook number

For a Young diagram $`\mu` with $`\operatorname{colLen}(\mu, 0) \le N` and
$`\operatorname{colLen}(\mu, 0) \le n`, let $`\operatorname{jetPairingMatrix}(R, N, \mu, h_\mu)` be
the matrix of jet (Fock) pairings of the standard bideterminant basis, and let
$`\operatorname{hookNumber}(R, \mu, h_N, h_\mu)` be the hook number (the self-pairing of the
highest-weight bideterminant).

By {name}`TauCeti.DualWeylModule.jetPairingMatrix_mul_schurMatrix_transpose` and
{name}`TauCeti.DualWeylModule.gramMatrix_mul_schurMatrix`, the product $`F \cdot G` commutes with
$`\operatorname{schurMatrix}(\mu, g)` for every square matrix $`g`. Over $`\mathbb{C}`, Schur's
lemma ({name}`TauCeti.DualWeylModule.exists_eq_smul_one_of_commute_schurMatrix`) forces
$`F \cdot G = c \cdot 1`. Evaluating at the highest-weight basis vector {name}`Pi.single` $`T_0`
$`1` — which is the $`T_0`-th column of $`G`
({name}`TauCeti.DualWeylModule.col_gramMatrix_highestWeight`)
— identifies $`c = \operatorname{hookNumber}(\mathbb{C}, \mu, h_N, h_\mu)`. Since $`G` is invertible
over $`\mathbb{C}` ({name}`TauCeti.DualWeylModule.det_gramMatrix_ne_zero`),
$`G \cdot F = \operatorname{hookNumber} \cdot 1` holds over $`\mathbb{C}`, descends to
$`\mathbb{Z}`, base-changes to every commutative ring $`R`, and extends to multi-place Kronecker
products.

## Main results

* {forward}`TauCeti.DualWeylModule.gramMatrix_mul_jetPairingMatrix` and
  {forward}`TauCeti.DualWeylModule.prodGramMatrix_mul_kroneckerPi_jetPairingMatrix`: single-place
  and multi-place Fock-inversion identities $`G \cdot F = \operatorname{hookNumber} \cdot 1` over
  every commutative ring $`R`.
* {forward}`TauCeti.DualWeylModule.jetPairing_gramPoly_bideterminant` and
  {forward}`TauCeti.DualWeylModule.jetPairing_gramPoly_gramPoly`: pairing
  {forward_lean (ns := TauCeti.DualWeylModule)}`gramPoly` with a standard bideterminant or another
  {forward_lean (ns := TauCeti.DualWeylModule)}`gramPoly` recovers
  $`\operatorname{hookNumber} \cdot \xi(U)` and
  $`\operatorname{hookNumber} \cdot (\xi \cdot (G \eta))`.

## References

* J. C. Jantzen, _Representations of algebraic groups_, 2nd ed., Math. Surveys Monogr. *107*,
  Amer. Math. Soc. (2003): duality of Weyl and dual Weyl lattices.

## Provenance

Adapted and generalized from the source's Gram–Fock matrix product lemma, the source's lemma pairing
a polynomial with the nabla basis, and the source's lemma pairing two polynomials in
[src/Lib/GLn/SchurModule/GramMatrix.lean][GramMatrix] of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), revision
[72fead1][grhlean-72fead1], formulated here in the semistandard-tableau basis using
{forward_lean (ns := TauCeti.DualWeylModule)}`gramMatrix`,
{forward_lean (ns := TauCeti.DualWeylModule)}`jetPairingMatrix`,
{forward_lean (ns := TauCeti.DualWeylModule)}`hookNumber`, and Schur's lemma from
{module}`TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.UnitaryIrreducible`.

[GramMatrix]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/GLn/SchurModule/GramMatrix.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/

public section

open Matrix MvPolynomial

namespace TauCeti.DualWeylModule

section SinglePlace

variable {R : Type*} [CommRing R] {N n : ℕ} {μ : YoungDiagram}

/-- *Fock-pairing inversion of the Weyl Gram matrix (single place).* Over every commutative ring
{lean}`R`, {lean}`gramMatrix R N μ * jetPairingMatrix R N μ hμ = hookNumber R μ hN hμ • 1`. -/
theorem gramMatrix_mul_jetPairingMatrix [DecidableEq (BoundedSSYT N μ)]
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) :
    gramMatrix R N μ * jetPairingMatrix R N μ hμ = hookNumber R μ hN hμ • 1 := by
  suffices hℤ : gramMatrix ℤ N μ * jetPairingMatrix ℤ N μ hμ = hookNumber ℤ μ hN hμ • 1 by
    simpa only [jetPairingMatrix_map (Int.castRingHom R) hμ,
      hookNumber_map (Int.castRingHom R) hN hμ] using
      gramMatrix_mul_map_eq_smul (Int.castRingHom R) hℤ
  have hℂ : gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ = hookNumber ℂ μ hN hμ • 1 := by
    obtain ⟨c, hFG⟩ := exists_eq_smul_one_of_commute_schurMatrix
      (M := jetPairingMatrix ℂ N μ hμ * gramMatrix ℂ N μ) fun u ↦ by
        rw [Matrix.mul_assoc, gramMatrix_mul_schurMatrix, ← Matrix.mul_assoc,
          jetPairingMatrix_mul_schurMatrix_transpose hμ u.valᵀ,
          Matrix.transpose_transpose, Matrix.mul_assoc]
    have hcH : c = hookNumber ℂ μ hN hμ := by
      have hT₀ := congrFun (congrArg (· *ᵥ Pi.single (BoundedSSYT.highestWeight μ hN) (1 : ℂ)) hFG)
        (BoundedSSYT.highestWeight μ hN)
      rw [← Matrix.mulVec_mulVec] at hT₀
      simpa [hookNumber_def, Matrix.mulVec_single, Pi.single_apply] using hT₀.symm
    obtain ⟨Ginv, hGinv⟩ := (Matrix.isUnit_iff_isUnit_det (gramMatrix ℂ N μ)).mpr
      (det_gramMatrix_ne_zero (R := ℂ) (N := N) (μ := μ)).isUnit
    calc gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ
        = gramMatrix ℂ N μ * jetPairingMatrix ℂ N μ hμ * (Ginv.val * (Ginv⁻¹).val) := by simp
      _ = gramMatrix ℂ N μ * (jetPairingMatrix ℂ N μ hμ * gramMatrix ℂ N μ) * (Ginv⁻¹).val := by
          simp only [hGinv, Matrix.mul_assoc]
      _ = hookNumber ℂ μ hN hμ • 1 := by
          rw [hFG, hcH, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hGinv, Units.mul_inv]
  ext T U
  have hTU := congrFun (congrFun hℂ T) U
  rw [← jetPairingMatrix_map (Int.castRingHom ℂ) hμ, ← hookNumber_map (Int.castRingHom ℂ) hN hμ,
    ← gramMatrix_map (Int.castRingHom ℂ), ← Matrix.map_mul] at hTU
  exact Int.cast_injective (by simpa [Matrix.one_apply] using hTU)

/-- Pairing {lean}`gramPoly R N μ hμ ξ` with a standard bideterminant $`b_U` recovers
$`\operatorname{hookNumber} \cdot \xi(U)`, over every commutative ring {lean}`R`. -/
theorem jetPairing_gramPoly_bideterminant
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ : BoundedSSYT N μ → R) (U : BoundedSSYT N μ) :
    jetPairing (gramPoly R N μ hμ ξ)
        (bideterminant R μ hμ (ssytFilling U) : MvPowerSeries (Fin N × Fin n) R) =
      hookNumber R μ hN hμ * ξ U := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_bideterminant hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ U

/-- Pairing two Gram polynomials {lean}`gramPoly R N μ hμ ξ` and {lean}`gramPoly R N μ hμ η`
recovers
$`\operatorname{hookNumber} \cdot (\xi \cdot (\operatorname{gramMatrix}(R, N, \mu) \, \eta))`, over
every commutative ring {lean}`R`. -/
theorem jetPairing_gramPoly_gramPoly
    (hN : μ.colLen 0 ≤ N) (hμ : μ.colLen 0 ≤ n) (ξ η : BoundedSSYT N μ → R) :
    jetPairing (gramPoly R N μ hμ ξ)
        (gramPoly R N μ hμ η : MvPowerSeries (Fin N × Fin n) R) =
      hookNumber R μ hN hμ * (ξ ⬝ᵥ (gramMatrix R N μ *ᵥ η)) := by
  classical
  simpa [gramPoly_apply] using
    jetPairing_sum_gramMatrix_mulVec_sum hμ (gramMatrix_mul_jetPairingMatrix hN hμ) ξ η

end SinglePlace

section MultiPlace

/-- *Multi-place Fock-pairing inversion of the Weyl Gram matrix.* Over every commutative ring
{lean}`R` and finite family of places {lean}`Φ`, the multi-place Gram matrix
{lean}`prodGramMatrix R N μ` times the Kronecker product of the jet-pairing matrices equals the
product of the hook numbers times the identity. -/
theorem prodGramMatrix_mul_kroneckerPi_jetPairingMatrix {R : Type*} [CommRing R]
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N n : Φ → ℕ} {μ : Φ → YoungDiagram}
    [∀ τ, DecidableEq (BoundedSSYT (N τ) (μ τ))]
    (hN : ∀ τ, (μ τ).colLen 0 ≤ N τ) (hμ : ∀ τ, (μ τ).colLen 0 ≤ n τ) :
    prodGramMatrix R N μ *
        kroneckerPi (fun τ ↦ jetPairingMatrix R (N τ) (μ τ) (hμ τ)) =
      (∏ τ, hookNumber R (μ τ) (hN τ) (hμ τ)) • 1 := by
  rw [prodGramMatrix_def, ← Matrix.kroneckerPi_mul]
  simp_rw [gramMatrix_mul_jetPairingMatrix (hN _) (hμ _)]
  rw [Matrix.kroneckerPi_smul, Matrix.kroneckerPi_one]

end MultiPlace

end TauCeti.DualWeylModule
