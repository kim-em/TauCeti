/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.TightFrame.Basic
public import TauCeti.RingTheory.Trace.EmbeddingsMatrix
import TauCeti.RingTheory.RootsOfUnity.Complex
import scripts.DocRoles

set_option doc.verso true

/-!
# Pairing inverse powers of a root of unity with trace-dual vectors

Let $`\zeta` be a root of unity generating a power basis of a finite separable extension $`E` of
$`K`, and $`d_i` the basis of $`E` dual to the powers $`\zeta^i` under the trace. Read through the
complex embeddings, the inverse powers $`\zeta^{-i}` and the scaled dual vectors $`a \cdot d_i`
($`a \in K`) are paired by the scalar $`a`: the matrix $`X^{\mathsf{H}} Y` of the embeddings
matrices $`X` of the $`\zeta^{-i}` and $`Y` of the $`a \cdot d_i` is $`a \cdot 1`
({forward}`PowerBasis.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual`). This rests on the
duality of embeddings $`\sum_i \sigma(\zeta^i) \cdot \tau(d_i) = \delta_{\sigma\tau}`
({name}`Module.Basis.sum_apply_mul_apply_traceDual`) and on
$`\operatorname{conj}(\sigma(\zeta^{-i})) = \sigma(\zeta^i)`.

So the cross term $`X^{\mathsf{H}} Y + Y^{\mathsf{H}} X` is $`(a + \operatorname{conj}(a)) \cdot 1`
({forward}`PowerBasis.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add`), and replacing the
pairs $`(\zeta^{-i}, a \cdot d_i)` of a tight frame by their sums adds $`a + \operatorname{conj}(a)`
to its length
({name (scope := "TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned")}`Matrix.conjTranspose_mul_self_fromRows_add`,
with {name}`Algebra.embeddingsMatrix_sumElim` and {name}`Algebra.embeddingsMatrix_add`). With
$`a = \operatorname{conj}(\beta)^j` this is the step of the cyclotomic tight frames that adds
$`\beta^j + \operatorname{conj}(\beta)^j` to the length.

The pairing uses the first $`[E : K]` inverse powers. The orbit frame of
{name (scope := "TauCeti.NumberTheory.Cyclotomic.TightFrame.Orbit")}`PowerBasis.conjTranspose_mul_self_embeddingsMatrix_inv_pow_sumElim_galois_orbit_pow`
lists the inverse powers over all residues modulo the order of $`\zeta`, so applying the replacement
to it first splits off those of index less than $`[E : K]`.

## Provenance

The pair replacement is the source's tight-frame pair-replacement lemma, and its use with the scaled
trace-dual vectors is part of
[New.Parameters.exists_isTightFrame_coprime][ShortVectors-508], in lsernau/grh-lean
([72fead1][grhlean-72fead1], [grh/src/New/Derivatives/Vacuum/ShortVectors.lean][ShortVectors];
Apache 2.0, Copyright 2026 Anthropic, PBC).

[ShortVectors-508]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/ShortVectors.lean#L508
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
[ShortVectors]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Vacuum/ShortVectors.lean
-/

public section

open Matrix
open scoped ComplexConjugate

namespace PowerBasis

variable {K E : Type*} [Field K] [Field E] [Algebra K E] [Algebra K ℂ]
  [FiniteDimensional K E] [Algebra.IsSeparable K E]

open Classical in
/-- For a root of unity $`\zeta` generating a power basis, the embeddings matrices $`X` of the
inverse powers $`\zeta^{-i}` ($`i < [E : K]`) and $`Y` of the trace-dual vectors scaled by
$`a \in K` satisfy $`X^{\mathsf{H}} Y = a \cdot 1`. -/
theorem conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual (pb : PowerBasis K E) {n : ℕ}
    (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K) :
    (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) =
      algebraMap K ℂ a • 1 := by
  ext σ τ
  have h := pb.basis.sum_apply_mul_apply_traceDual σ τ
  simp only [coe_basis] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Algebra.embeddingsMatrix_apply,
    RCLike.star_def, TauCeti.map_inv_pow_eq_conj hn hζ, Complex.conj_conj, map_mul,
    AlgHom.commutes, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    mul_left_comm _ (algebraMap K ℂ a), ← Finset.mul_sum, h]

open Classical in
/-- The cross term of the inverse powers of $`\zeta` with the scaled trace-dual vectors is the
scalar $`a + \operatorname{conj}(a)`:
$`X^{\mathsf{H}} Y + Y^{\mathsf{H}} X = (a + \operatorname{conj}(a)) \cdot 1`. -/
theorem conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual_add (pb : PowerBasis K E) {n : ℕ}
    (hn : n ≠ 0) (hζ : pb.gen ^ n = 1) (a : K) :
    (Algebra.embeddingsMatrix K ℂ fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ))ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i ↦ algebraMap K E a * pb.basis.traceDual i) +
      (Algebra.embeddingsMatrix K ℂ fun i ↦ algebraMap K E a * pb.basis.traceDual i)ᴴ *
        Algebra.embeddingsMatrix K ℂ (fun i : Fin pb.dim ↦ pb.gen⁻¹ ^ (i : ℕ)) =
      (algebraMap K ℂ a + conj (algebraMap K ℂ a)) • 1 := by
  have hX := pb.conjTranspose_embeddingsMatrix_inv_pow_mul_traceDual hn hζ a
  have hY := congrArg conjTranspose hX
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one]
    at hY
  rw [hX, hY, add_smul, RCLike.star_def]

end PowerBasis
