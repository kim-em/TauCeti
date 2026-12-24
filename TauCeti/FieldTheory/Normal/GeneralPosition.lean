/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.LinearAlgebra.LinearIndependent.GeneralPosition
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.RingTheory.Trace.Basic
import TauCeti.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Trace.EmbeddingsMatrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Conjugate linear forms in general position

Let $`K` be a finite-dimensional algebra over a field $`F`, let $`\Omega` be a field over $`F`
admitting $`[K : F]` algebra maps $`K \to \Omega` over $`F`, and let
$`\alpha_1, \ldots, \alpha_n \in K` be linearly independent over $`F`. Every
$`\sigma \colon K \to \Omega` over $`F` gives a conjugate linear form
$`\sum_i \sigma(\alpha_i) X_i`, whose coefficient vector
$`(\sigma(\alpha_1), \ldots, \sigma(\alpha_n))` is the column at $`\sigma` of the matrix
{name}`Algebra.embeddingsMatrix` applied to $`F`, $`\Omega` and $`\alpha`.

The automorphism group $`\operatorname{Aut}_F(\Omega)` acts on these maps by postcomposition. If it
acts $`n`-pretransitively, the conjugate forms are in general position: any $`n` of them are
linearly independent. Indeed the rows of the embeddings matrix are independent
({name}`Algebra.linearIndependent_embeddingsMatrix_row`), so some $`n \times n` minor is nonzero.
Any other $`n` columns are the image of these under an automorphism $`\tau` of $`\Omega`, so their
minor is the image of a nonzero minor under $`\tau`, and is nonzero as well.

The hypothesis holds when the automorphism group induces every permutation of the maps
$`K \to \Omega` over $`F`. For a number field $`K = \mathbb{Q}(\theta)` of degree $`d` and a normal
closure $`\Omega` of $`K`, this is the condition that the Galois group of $`\Omega / \mathbb{Q}` is
the full symmetric group $`S_d`. In that case the norm form
$`N_{K/\mathbb{Q}}(\alpha_1 X_1 + \cdots + \alpha_n X_n)`, the product of the $`d` conjugate forms,
is a product of linear forms in general position, to which the Subspace Theorem applies.

## Main results

* {forward}`TauCeti.inGeneralPosition_embeddingsMatrix_col`: if $`\operatorname{Aut}_F(\Omega)` acts
  $`n`-pretransitively on $`K \to \Omega` over $`F`, the conjugate forms of independent
  $`\alpha_1, \ldots, \alpha_n` are in general position.
* {forward}`TauCeti.inGeneralPosition_embeddingsMatrix_col_of_surjective`: the same when
  $`\operatorname{Aut}_F(\Omega)` induces every permutation of $`K \to \Omega` over $`F`.

## References

* J.-H. Evertse, _Diophantine Approximation_, lecture notes (2019), Chapter 7, Lemma 7.11.
-/

public section

open MulAction

namespace TauCeti

variable {F K Ω : Type*} [Field F] [CommRing K] [Algebra F K] [Field Ω] [Algebra F Ω]
  [FiniteDimensional F K] {n : ℕ}

/-- *Conjugate linear forms are in general position.* Suppose that there are $`[K : F]` algebra maps
{lean}`K →ₐ[F] Ω` and that {lean}`Ω ≃ₐ[F] Ω` acts {lean}`n`-pretransitively on them. If
$`\alpha_1, \ldots, \alpha_n \in K` are linearly independent over {lean}`F`, then the coefficient
vectors $`(\sigma(\alpha_1), \ldots, \sigma(\alpha_n))` of the conjugate forms
$`\sum_i \sigma(\alpha_i) X_i`, for $`\sigma \colon K \to \Omega` over $`F`, are in general
position. -/
theorem inGeneralPosition_embeddingsMatrix_col
    [IsMultiplyPretransitive (Ω ≃ₐ[F] Ω) (K →ₐ[F] Ω) n]
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K) {α : Fin n → K}
    (hα : LinearIndependent F α) :
    InGeneralPosition (Algebra.embeddingsMatrix F Ω α).col := by
  classical
  -- Some `n` columns of the embeddings matrix have a nonzero minor.
  obtain ⟨e₀, he₀⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp
    (Algebra.linearIndependent_embeddingsMatrix_row hcard.ge hα)
  rw [inGeneralPosition_iff_det_ne_zero]
  intro e he
  -- Any other `n` columns are obtained by applying an automorphism `τ` to those.
  obtain ⟨τ, hτ⟩ := exists_smul_eq (Ω ≃ₐ[F] Ω) e₀ ⟨e, he⟩
  have hminor : Matrix.of (fun k i ↦ (Algebra.embeddingsMatrix F Ω α).col (e k) i) =
      (τ : Ω →+* Ω).mapMatrix ((Algebra.embeddingsMatrix F Ω α).submatrix id e₀).transpose := by
    ext k i
    have hk : e k = τ • e₀ k := by
      simpa [smul_apply] using (DFunLike.congr_fun hτ k).symm
    simp [hk, Matrix.col]
  rw [hminor, ← RingHom.map_det, Matrix.det_transpose]
  exact (map_ne_zero _).mpr he₀

/-- *Conjugate linear forms are in general position, full symmetric case.* Suppose that there are
$`[K : F]` algebra maps {lean}`K →ₐ[F] Ω` and that every permutation of them is induced by an
automorphism of {lean}`Ω`. If $`\alpha_1, \ldots, \alpha_n \in K` are linearly independent over
{lean}`F`, then the coefficient vectors $`(\sigma(\alpha_1), \ldots, \sigma(\alpha_n))` of the
conjugate forms $`\sum_i \sigma(\alpha_i) X_i` are in general position. -/
theorem inGeneralPosition_embeddingsMatrix_col_of_surjective
    (hG : Function.Surjective (toPermHom (Ω ≃ₐ[F] Ω) (K →ₐ[F] Ω)))
    (hcard : Nat.card (K →ₐ[F] Ω) = Module.finrank F K) {α : Fin n → K}
    (hα : LinearIndependent F α) :
    InGeneralPosition (Algebra.embeddingsMatrix F Ω α).col :=
  have := isMultiplyPretransitive_of_surjective_toPermHom hG n
  inGeneralPosition_embeddingsMatrix_col hcard hα

end TauCeti
