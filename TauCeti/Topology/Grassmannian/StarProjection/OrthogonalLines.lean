/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.Action
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Orthogonal families of lines in the projection-form Grassmannian

Let $`E` be an inner product space over $`\mathbb{k} = \mathbb{R}` or $`\mathbb{C}`, with its lines
recorded by their orthogonal projectors, the points of the Grassmannian $`G(E, 1)` in projection
form ({name}`Euclidean.grassmannian` applied to 𝕜, E and 1). This file studies families
$`L : \iota \to G(E, 1)` of pairwise orthogonal lines
({forward}`Euclidean.grassmannian.orthogonalLines` applied to 𝕜, E and ι). The unitary group of $`E`
acts on them pointwise, $`(u \cdot L) i = u \cdot L i`.

When $`\iota` has as many elements as the dimension of $`E`, such a family is an orthogonal
decomposition $`E = \bigoplus_i L_i` into lines. For {forward_lean}`ι = Fin n` it is the same as a
complete flag $`0 \subset V_1 \subset \cdots \subset V_n = E`, with
$`V_k = L_0 \oplus \cdots \oplus L_{k-1}` and $`L_k = V_{k+1} \ominus V_k`; this is the unitary
model of the full flag manifold $`U(n) / T^n`. In that case:

* *Orthonormal frames.* The lines of a family are spanned by the vectors of an orthonormal family
  ({forward}`Euclidean.grassmannian.exists_orthonormal_eq_spanLine`), and conversely the lines
  spanned by an orthonormal family are pairwise orthogonal
  ({forward}`Euclidean.grassmannian.spanLine_mem_orthogonalLines`).
* *Transitivity.* The unitary group of a finite-dimensional $`E` acts transitively on the orthogonal
  decompositions into $`\dim E` lines
  ({forward}`Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`): a unitary
  carries one orthonormal basis to another.
* *Spectral determination.* For pairwise distinct scalars $`c_i`, the operator $`\sum_i c_i \Pi_i`
  built from the projectors $`\Pi_i` of the lines determines the decomposition
  ({forward}`Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`): the line $`L_j` is its
  $`c_j`-eigenspace.

These are the facts behind the identification of the regular coadjoint orbits of $`U(n)` with the
full flag manifold.

## Main definitions

* {forward}`Euclidean.grassmannian.orthogonalLines` applied to 𝕜, E and ι: the families of pairwise
  orthogonal lines of $`E` indexed by $`\iota`, as a set invariant under the unitary group of $`E`.

## Main results

* {forward}`Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`: transitivity of
  the unitary group on orthogonal decompositions into lines.
* {forward}`Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`: an orthogonal decomposition into
  lines is determined by any combination of its projectors with distinct coefficients.

## References

* V. Guillemin and S. Sternberg, _Symplectic Techniques in Physics_, Cambridge University Press,
  1984, Section 26 (flag manifolds as coadjoint orbits of $`U(n)`).
-/

public section

noncomputable section

open Module Submodule

open scoped InnerProductSpace

namespace Euclidean

namespace grassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {ι : Type*}

variable (𝕜 E ι) in
/-- The families $`L : \iota \to G(E, 1)` of pairwise orthogonal lines of {lean}`E`, as a set
invariant under the unitary group of {lean}`E` acting pointwise. When {lean}`ι` has $`\dim E`
elements, these are the orthogonal decompositions $`E = \bigoplus_i L_i` into lines; for
{forward_lean}`ι = Fin n` they correspond to the complete flags of {lean}`E` through the partial
sums $`L_0 \oplus \cdots \oplus L_{k-1}`. -/
def orthogonalLines : SubMulAction (unitary (E →L[𝕜] E)) (ι → grassmannian 𝕜 E 1) where
  carrier := {L | Pairwise fun i j ↦ (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range}
  smul_mem' u L hL i j hij := by
    simp only [Pi.smul_apply, range_coe_smul]
    exact (hL hij).map (Unitary.linearIsometryEquiv u).toLinearIsometry

/-- A family of lines lies in {lean}`orthogonalLines 𝕜 E ι` when its lines are pairwise orthogonal.
-/
theorem mem_orthogonalLines_iff {L : ι → grassmannian 𝕜 E 1} :
    L ∈ orthogonalLines 𝕜 E ι ↔
      Pairwise fun i j ↦ (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range :=
  Iff.rfl

/-- *The lines of an orthonormal family are pairwise orthogonal.* -/
theorem spanLine_mem_orthogonalLines {v : ι → E} (hv : Orthonormal 𝕜 v) :
    (fun i ↦ spanLine 𝕜 (v i) (hv.ne_zero i)) ∈ orthogonalLines 𝕜 E ι := by
  intro i j hij
  simp only [range_coe_spanLine]
  exact isOrtho_span.2 fun x hx y hy ↦ by
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact hv.2 hij

/-- *The lines of a family of pairwise orthogonal lines are spanned by an orthonormal family.* -/
theorem exists_orthonormal_eq_spanLine {L : ι → grassmannian 𝕜 E 1}
    (hL : L ∈ orthogonalLines 𝕜 E ι) :
    ∃ (v : ι → E) (hv : Orthonormal 𝕜 v), L = fun i ↦ spanLine 𝕜 (v i) (hv.ne_zero i) := by
  choose v hv0 hv1 hvL using fun i ↦ exists_norm_eq_one_eq_spanLine (L i)
  have hv : Orthonormal 𝕜 v := by
    refine ⟨hv1, fun i j hij ↦ ?_⟩
    have h : (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range := hL hij
    rw [hvL i, hvL j, range_coe_spanLine, range_coe_spanLine] at h
    exact h.inner_eq (mem_span_singleton_self _) (mem_span_singleton_self _)
  exact ⟨v, hv, funext hvL⟩

variable [Fintype ι] [FiniteDimensional 𝕜 E]

/-- *The unitary group acts transitively on the orthogonal decompositions of {lean}`E` into
$`\dim E` lines*: a unitary carries an orthonormal basis spanning the lines of one decomposition
onto one spanning the lines of the other. -/
theorem exists_unitary_smul_eq_of_mem_orthogonalLines (hι : Fintype.card ι = finrank 𝕜 E)
    {L L' : ι → grassmannian 𝕜 E 1} (hL : L ∈ orthogonalLines 𝕜 E ι)
    (hL' : L' ∈ orthogonalLines 𝕜 E ι) : ∃ u : unitary (E →L[𝕜] E), u • L = L' := by
  obtain ⟨v, hv, rfl⟩ := exists_orthonormal_eq_spanLine hL
  obtain ⟨v', hv', rfl⟩ := exists_orthonormal_eq_spanLine hL'
  -- The orthonormal families `v` and `v'` of `dim E` vectors are orthonormal bases, and the
  -- unitary sending `b i = v i` to `b' i = v' i` moves `L` to `L'`.
  obtain ⟨b, rfl⟩ := hv.exists_orthonormalBasis_coe_eq hι.symm
  obtain ⟨b', rfl⟩ := hv'.exists_orthonormalBasis_coe_eq hι.symm
  refine ⟨Unitary.linearIsometryEquiv.symm (b.equiv b' (Equiv.refl ι)), funext fun i ↦ ?_⟩
  rw [Pi.smul_apply, smul_spanLine]
  congr 1
  rw [Unitary.coe_symm_linearIsometryEquiv_apply]
  simp

/-- One inclusion behind {forward}`Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`: if the
combinations of the projectors of two orthonormal bases with the same distinct coefficients agree,
then each vector of the first basis lies on the corresponding line of the second. -/
private theorem mem_span_singleton_of_sum_smul_eq {v w : ι → E} (hv : Orthonormal 𝕜 v)
    (hw : Orthonormal 𝕜 w) (hι : Fintype.card ι = finrank 𝕜 E) {c : ι → 𝕜}
    (hc : Function.Injective c)
    (h : ∑ i, c i • (spanLine 𝕜 (v i) (hv.ne_zero i) : E →L[𝕜] E) =
      ∑ i, c i • (spanLine 𝕜 (w i) (hw.ne_zero i) : E →L[𝕜] E)) (j : ι) :
    v j ∈ 𝕜 ∙ w j := by
  classical
  -- Pairing `(∑ cᵢ Πᵢ) vⱼ` with `w k` in both forms gives `cⱼ ⟪w k, vⱼ⟫ = c k ⟪w k, vⱼ⟫`.
  have hk (k : ι) (hk : k ≠ j) : ⟪w k, v j⟫_𝕜 = 0 := by
    have h' := congrArg (fun T : E →L[𝕜] E ↦ ⟪w k, T (v j)⟫_𝕜) h
    simp [starProjection_unit_singleton _ (hv.1 _), starProjection_unit_singleton _ (hw.1 _),
      inner_sum, inner_smul_right, orthonormal_iff_ite.1 hv, orthonormal_iff_ite.1 hw] at h'
    exact h'.resolve_left (hc.ne hk.symm)
  -- Expanding `vⱼ` in the basis `w`, only the `j`-th coefficient survives.
  obtain ⟨b, hb⟩ := hw.exists_orthonormalBasis_coe_eq hι.symm
  have hexp := b.sum_repr' (v j)
  rw [hb, Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hk k hkj, zero_smul])
    (by simp)] at hexp
  rw [← hexp]
  exact smul_mem _ _ (mem_span_singleton_self _)

/-- *An orthogonal decomposition into lines is determined by a combination of its projectors with
distinct coefficients*: if $`\sum_i c_i \Pi_i = \sum_i c_i \Pi_i'` for two orthogonal decompositions
of {lean}`E` into $`\dim E` lines and pairwise distinct $`c_i`, the decompositions agree. The line
$`L_j` is the $`c_j`-eigenspace of $`\sum_i c_i \Pi_i`. -/
theorem eq_of_sum_smul_eq_sum_smul (hι : Fintype.card ι = finrank 𝕜 E)
    {L L' : ι → grassmannian 𝕜 E 1} (hL : L ∈ orthogonalLines 𝕜 E ι)
    (hL' : L' ∈ orthogonalLines 𝕜 E ι) {c : ι → 𝕜} (hc : Function.Injective c)
    (h : ∑ i, c i • (L i : E →L[𝕜] E) = ∑ i, c i • (L' i : E →L[𝕜] E)) : L = L' := by
  obtain ⟨v, hv, rfl⟩ := exists_orthonormal_eq_spanLine hL
  obtain ⟨w, hw, rfl⟩ := exists_orthonormal_eq_spanLine hL'
  refine funext fun j ↦ ext_range ?_
  simp only [range_coe_spanLine]
  refine le_antisymm ?_ ?_
  · exact (span_singleton_le_iff_mem _ _).2 (mem_span_singleton_of_sum_smul_eq hv hw hι hc h j)
  · exact (span_singleton_le_iff_mem _ _).2
      (mem_span_singleton_of_sum_smul_eq hw hv hι hc h.symm j)

end grassmannian

end Euclidean
