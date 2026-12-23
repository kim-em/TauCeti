/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import TauCeti.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
public import TauCeti.Analysis.InnerProductSpace.Positive.SquareRoot
public import TauCeti.Analysis.InnerProductSpace.RangeProjection
public import TauCeti.Data.Finsupp.Antitone
public import TauCeti.Data.Finsupp.Card
public import TauCeti.LinearAlgebra.Eigenspace.Comp
import TauCeti.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.InnerProductSpace.Trace
import scripts.DocRoles

set_option doc.verso true

/-!
# Singular values, the two Gram spectra, and the singular system

Mathlib defines the singular values of a linear map $`A \colon E \to F` over $`\Bbbk` between
finite-dimensional inner product spaces from the source Gram operator $`A^\dagger A`
({name}`LinearMap.singularValues`). This file shows that the target Gram operator $`A A^\dagger`
carries the same information: the nonzero eigenvalues of $`A^\dagger A` and $`A A^\dagger` agree
with multiplicity, so their sorted eigenvalue lists agree through the common dimension and vanish
beyond the rank of $`A`. Equivalently, $`A` and $`A^\dagger` have the same singular values.

The multiplicity statement is {name}`Module.End.finrank_eigenspace_comp_comm` applied to $`A` and
$`A^\dagger`. A positive value $`s` occurs among the singular values of $`A` as often as $`s^2`
occurs among the eigenvalues of $`A^\dagger A`
({forward}`LinearMap.ncard_ofPred_singularValues_eq`), and a sorted zero-padded sequence is
determined by these multiplicities ({name}`Finsupp.eq_of_antitone_of_ncard_eq`).

## Main declarations

* {forward}`LinearMap.ncard_ofPred_singularValues_eq`: the multiplicity of a positive singular value
  $`s` is the dimension of the $`s^2`-eigenspace of $`A^\dagger A`.
* {forward}`LinearMap.singularValues_adjoint`: $`A^\dagger` has the same singular values as $`A`.
* {forward}`LinearMap.sq_singularValues_eq_eigenvalues_self_comp_adjoint`: the squared singular
  values are also the sorted eigenvalues of $`A A^\dagger`.
* {forward}`LinearMap.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint`: the sorted
  eigenvalues of $`A^\dagger A` and $`A A^\dagger` agree at every index below both dimensions.
* {forward}`LinearMap.eigenvalues_adjoint_comp_self_eq_zero_iff`,
  {forward}`LinearMap.eigenvalues_self_comp_adjoint_eq_zero_iff`: both sorted eigenvalue lists
  vanish exactly from the rank of $`A` on.

## The singular system

The second half of the file builds the singular system of $`A` from these spectra. The right
singular basis $`(v_i)`, given by {forward}`LinearMap.rightSingularBasis` of $`A`, is the ordered
orthonormal eigenbasis of $`A^\dagger A`, in whose order the singular values are listed
({name}`LinearMap.sq_singularValues_fin`), and the left singular vectors are
$`u_i = \sigma_i^{-1} A v_i`, given by {forward}`LinearMap.leftSingularVector` of $`A` at $`i`,,
using total field inversion so that $`u_i = 0` when $`\sigma_i = 0`. The singular relations hold at
every index, which lets the expansion of $`A` run over the whole basis without splitting off the
kernel.

* {forward}`LinearMap.sq_singularValues_antitone`: the squared singular values are nonincreasing.
* {forward}`LinearMap.prod_singularValues_le_prod_range`: a product
  $`\sigma_{f 0} \cdots \sigma_{f (k-1)}` of singular values at indices $`f j \ge j` is at most the
  product $`\sigma_0 \cdots \sigma_{k-1}` of the $`k` largest ones.
* {forward}`LinearMap.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis`: any sorted orthonormal
  Gram eigenbasis recovers the squared singular values, with a zero tail.
* {forward}`LinearMap.IsPositive.eigenvalues_eq_singularValues`: the sorted eigenvalues of a
  positive endomorphism are its singular values.
* {forward}`LinearMap.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis`: an upper
  bound for $`\|A x\|` on a span of Gram eigenvectors with bounded eigenvalues.
* {forward}`LinearMap.adjoint_comp_self_rightSingularBasis`: $`A^\dagger A v_i = \sigma_i^2 v_i`.
* {forward}`LinearMap.operatorAbs_rightSingularBasis`: $`|A| v_i = \sigma_i v_i`.
* {forward}`LinearMap.singularValues_eq_single_of_finrank_eq_one`: on a one-dimensional source the
  only singular value is $`\|A x\|` for a unit vector $`x`.
* {forward}`LinearMap.singularValues_mul_norm_le_norm_apply`,
  {forward}`LinearMap.norm_apply_le_singularValues_mul_norm`: $`\sigma_n \|x\| \le \|A x\|` on the
  span of the $`v_i` with $`i \le n`, and $`\|A x\| \le \sigma_n \|x\|` on the span of the $`v_i`
  with $`n \le i`.
* {forward}`LinearMap.exists_unit_vector_norm_apply_le_singularValues`: every subspace of dimension
  at least $`k + 1` contains a unit vector $`x` with $`\|A x\| \le \sigma_k`.
* {forward}`LinearMap.apply_rightSingularBasis`: $`A v_i = \sigma_i u_i`.
* {forward}`LinearMap.adjoint_leftSingularVector`: $`A^\dagger u_i = \sigma_i v_i`.
* {forward}`LinearMap.self_comp_adjoint_leftSingularVector`: $`A A^\dagger u_i = \sigma_i^2 u_i`.
* {forward}`LinearMap.orthonormal_leftSingularVector`: the $`u_i` with $`\sigma_i \ne 0` are
  orthonormal.
* {forward}`LinearMap.sum_norm_inner_leftSingularVector_sq_le`: Bessel's inequality for the whole
  family $`(u_i)`, zero vectors included.
* {forward}`LinearMap.apply_eq_sum_singularValues_smul`:
  $`A x = \sum_i \sigma_i \langle v_i, x\rangle u_i`.
* {forward}`LinearMap.eq_sum_singularValues_smul_rankOne`: $`A = \sum_i \sigma_i u_i \otimes v_i`,
  the singular value decomposition in rank-one form.
* {forward}`LinearMap.exists_orthonormalBasis_apply_eq_leftSingularVector`: the nonzero left
  singular vectors extend, index by index, to an orthonormal basis of the codomain.
* {forward}`LinearMap.trace_adjoint_comp_eq_sum_singularValues_mul_inner`:
  $`\operatorname{tr}(A^\dagger B) = \sum_i \sigma_i(B) \langle A v_i, u_i\rangle`.

## Comparison of singular values

The comparison section compares the singular values of two maps with the same source through the
Courant–Fischer min–max principle for their source Gram operators.

* {forward}`LinearMap.singularValues_le_mul_of_norm_apply_le`: if $`\|B x\| \le c \|A x\|` for every
  $`x`, then $`\sigma_i(B) \le c \sigma_i(A)` for every $`i`.
* {forward}`LinearMap.singularValues_comp_le`: if $`\|C y\| \le c \|y\|` for every $`y`, then
  $`\sigma_i(C A) \le c \sigma_i(A)` for every $`i`.
* {forward}`LinearMap.singularValues_comp_le_right`: if $`\|C x\| \le c \|x\|` for every $`x`, with
  $`c \ge 0`, then $`\sigma_i(A C) \le c \sigma_i(A)` for every $`i`.
* {forward}`LinearMap.singularValues_le_of_norm_apply_le`: if $`\|A x\| \le c \|x\|` for every $`x`,
  with $`c \ge 0`, then $`\sigma_i(A) \le c` for every $`i`.
* {forward}`LinearMap.singularValues_eq_of_norm_apply_eq`: if $`\|B x\| = \|A x\|` for every $`x`,
  then $`A` and $`B` have the same singular values.
* {forward}`LinearMap.singularValues_operatorAbs`: the modulus $`|A| = \sqrt{A^\dagger A}` has the
  same singular values as $`A`.
* {forward}`LinearMap.singularValues_linearIsometry_comp`,
  {forward}`LinearMap.singularValues_comp_adjoint_linearIsometry`: composing on the left with a
  linear isometry, or on the right with the adjoint of one, leaves the singular values unchanged.
* {forward}`LinearMap.singularValues_linearIsometryEquiv_comp`,
  {forward}`LinearMap.singularValues_comp_linearIsometryEquiv`: composing with isometric
  isomorphisms on either side leaves the singular values unchanged.
* {forward}`LinearMap.eigenvalues_conj_operatorAbs_eq_singularValues`: the sorted eigenvalues of a
  unitary conjugate $`U |A| U^{-1}` of the modulus of $`A` are the singular values of $`A`.
* {forward}`ContinuousLinearMap.singularValues_comp_starProjection_range`: an operator into any
  finite- dimensional inner product space has the same singular values after a range projection as
  after the corresponding isometric trial map.
* {forward}`LinearMap.singularValues_rpow_sum_le_mul`,
  {forward}`LinearMap.singularValues_rpow_sum_eq_mul`: lifting pointwise singular-value comparison
  and scaling to rooted $`L^p` sums for $`0 < p`.

## Diagonal models

For an orthonormal basis $`(e_i)` of $`E` and scalars $`(d_i)`, the diagonal operator with $`e_i` as
eigenvectors and diagonal entries $`d_i` is Mathlib's {name}`Matrix.toLin` applied to the basis
{name}`OrthonormalBasis.toBasis` of $`e` on both sides and to the matrix {name}`Matrix.diagonal` of
$`d`. Its additivity in $`d` ({name}`Matrix.diagonal_add`), its adjoint
({name}`Matrix.toLin_conjTranspose` with {name}`Matrix.diagonal_conjTranspose`) and its symmetry for
real entries ({name (scope := "Mathlib.Analysis.Matrix.Hermitian")}`Matrix.isSymmetric_toLin_iff`)
are in Mathlib. The diagonal section computes its singular values and shows that every map is a
diagonal map up to isometries on both sides.

* {forward}`Matrix.toLin_diagonal_apply_self`: the diagonal operator sends $`e_i` to $`d_i e_i`.
* {forward}`Matrix.adjoint_comp_self_toLin_diagonal_apply`: the Gram operator sends $`e_i` to
  $`\|d_i\|^2 e_i`.
* {forward}`OrthonormalBasis.adjoint_comp_self_toLin_diagonal_reindex_apply`: the same Gram relation
  in a reordered diagonal basis.
* {forward}`Matrix.singularValues_toLin_diagonal`: the singular values of the diagonal operator are
  the norms $`\|d_i\|` listed in nonincreasing order.
* {forward}`Matrix.toLin_of_ite_val_eq_apply`: the rectangular diagonal map with entries $`d_k`
  sends $`e_i` to $`d_i f_i` when $`i` is also an index of $`(f_j)`, and to $`0` otherwise.
* {forward}`LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp`: every map $`A \colon E \to F`
  over $`\Bbbk` is $`U D V` for linear isometric equivalences $`U` of $`F` and $`V` of $`E` and the
  rectangular diagonal map $`D` with the singular values of $`A` on its diagonal, in any prescribed
  orthonormal bases.
* {forward}`LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp`: every endomorphism
  $`A` is $`U D V` for linear isometric equivalences $`U`, $`V` and the diagonal operator $`D` with
  the singular values of $`A` as entries, in any prescribed orthonormal basis.
* {forward}`LinearMap.exists_orthonormal_eq_sum_singularValues_smul_rankOne`: the compact singular
  value decomposition $`A = \sum_{i < p} \sigma_i w_i \otimes v_i`, with $`p = \min(\dim E, \dim F)`
  and both families orthonormal.

## Orthogonal-tail bound for bounded maps

The final section transfers the Gram-eigenbasis estimate to bounded maps, supplying the tail
bound used in the Eckart–Young and attainment theorems.

* {forward}`ContinuousLinearMap.norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis`:
  the norm on the orthogonal complement of the first $`n` vectors of a sorted Gram eigenbasis is at
  most the $`n`-th singular value, including indices beyond the source dimension.

## Source

The singular-system definitions {forward}`LinearMap.rightSingularBasis` and
{forward}`LinearMap.leftSingularVector` are adapted from the
[AIQ-Kitware DKPS formalization](https://github.com/AIQ-Kitware/aiq-dkps-formalization).
Original copyright (c) 2026 Kitware, Inc.; Apache-2.0.

## References

* R. A. Horn and C. R. Johnson, _Matrix Analysis_, second edition, Cambridge University Press,
  2013, Theorem 1.3.22, Theorem 2.6.3 and Section 7.3.
* R. A. Horn and C. R. Johnson, _Topics in Matrix Analysis_, Cambridge University Press, 1991,
  Section 3.3.
* R. Bhatia, _Matrix Analysis_, Graduate Texts in Mathematics 169, Springer, 1997, Section I.2
  (the singular value decomposition).
-/

public section

open Module Module.End

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- A positive value {lean}`s` occurs among the singular values of {lean}`T` as many times as the
dimension of the $`s^2`-eigenspace of $`T^\dagger T`. -/
theorem ncard_ofPred_singularValues_eq (T : E →ₗ[𝕜] F) {s : ℝ} (hs : 0 < s) :
    {i | T.singularValues i = s}.ncard =
      finrank 𝕜 (eigenspace (adjoint T ∘ₗ T) ((s ^ 2 : ℝ) : 𝕜)) := by
  have hT := T.isSymmetric_adjoint_comp_self
  have hset : {i | T.singularValues i = s} =
      Fin.val '' {k | (hT.eigenvalues rfl k : 𝕜) = ((s ^ 2 : ℝ) : 𝕜)} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_image, RCLike.ofReal_inj]
    constructor
    · intro hi
      have hlt : i < finrank 𝕜 E :=
        lt_of_not_ge fun h ↦ hs.ne' (hi ▸ T.singularValues_of_finrank_le h)
      exact ⟨⟨i, hlt⟩, by rw [← T.sq_singularValues_of_lt rfl hlt, hi], rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rwa [← T.sq_singularValues_fin rfl k, sq_eq_sq₀ (T.singularValues_nonneg _) hs.le] at hk
  rw [hset, Set.ncard_image_of_injective _ Fin.val_injective, ← hT.card_filter_eigenvalues_eq rfl,
    ← Set.ncard_coe_finset, Finset.coe_filter_univ]

/-- A value $`s \le 0` occurs among the singular values of {lean}`T` either never ($`s < 0`) or
infinitely often ($`s = 0`), so its {name}`Set.ncard` is $`0`. -/
@[simp]
theorem ncard_ofPred_singularValues_eq_zero_of_nonpos (T : E →ₗ[𝕜] F) {s : ℝ} (hs : s ≤ 0) :
    {i | T.singularValues i = s}.ncard = 0 :=
  Finsupp.ncard_ofPred_eq_zero_of_nonneg_of_not_pos T.singularValues_nonneg hs.not_gt

/-- A linear map and its adjoint have the same singular values. -/
@[simp]
theorem singularValues_adjoint (A : E →ₗ[𝕜] F) :
    (adjoint A).singularValues = A.singularValues := by
  refine Finsupp.eq_of_antitone_of_ncard_eq (singularValues_antitone _)
    (singularValues_antitone _) fun s hs ↦ ?_
  rw [ncard_ofPred_singularValues_eq _ hs, ncard_ofPred_singularValues_eq _ hs, adjoint_adjoint,
    finrank_eigenspace_comp_comm A (adjoint A) (by simpa using hs.ne')]

/-- The singular values of {lean}`A : E →ₗ[𝕜] F` vanish from the dimension of the target on. -/
theorem singularValues_of_finrank_le_right (A : E →ₗ[𝕜] F) {i : ℕ} (hi : finrank 𝕜 F ≤ i) :
    A.singularValues i = 0 := by
  rw [← singularValues_adjoint]
  exact (adjoint A).singularValues_of_finrank_le hi

/-- A singular value of {lean}`A` is nonzero exactly at the indices below the rank of {lean}`A`. -/
theorem singularValues_ne_zero_iff_lt_finrank_range (A : E →ₗ[𝕜] F) {n : ℕ} :
    A.singularValues n ≠ 0 ↔ n < finrank 𝕜 (range A) := by
  rw [← singularValues_pos_iff_ne_zero, singularValues_pos_iff_lt_finrank_range]

/-- A sum $`\sum_i f(\sigma_i(A))` over the first $`\dim E` singular values is the {name}`Finsupp`
sum of {lean}`f` over all singular values, provided {lean}`f 0 = 0`. -/
theorem sum_fin_singularValues {M : Type*} [AddCommMonoid M] (A : E →ₗ[𝕜] F) (f : ℝ → M)
    (hf : f 0 = 0) :
    ∑ i : Fin (finrank 𝕜 E), f (A.singularValues i) = A.singularValues.sum fun _ s ↦ f s := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (A.singularValues i)),
    Finsupp.sum_of_support_subset _ (A.support_singularValues ▸
      Finset.range_subset_range.mpr A.finrank_range_le) _ fun _ _ ↦ hf]

/-- The squared singular values of {lean}`A` are the sorted eigenvalues of the target Gram operator
$`A A^\dagger`, at every index below the dimension of the target. -/
theorem sq_singularValues_eq_eigenvalues_self_comp_adjoint (A : E →ₗ[𝕜] F) {n : ℕ}
    (hn : finrank 𝕜 F = n) {i : ℕ} (hin : i < n) :
    A.singularValues i ^ 2 = A.isSymmetric_self_comp_adjoint.eigenvalues hn ⟨i, hin⟩ := by
  simpa only [adjoint_adjoint, singularValues_adjoint] using
    (adjoint A).sq_singularValues_of_lt hn hin

/-- The sorted eigenvalues of the source Gram operator $`A^\dagger A` and the target Gram operator
$`A A^\dagger` agree at every index below both dimensions. -/
theorem eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint (A : E →ₗ[𝕜] F)
    {m n : ℕ} (hm : finrank 𝕜 E = m) (hn : finrank 𝕜 F = n) {i : ℕ} (him : i < m) (hin : i < n) :
    A.isSymmetric_adjoint_comp_self.eigenvalues hm ⟨i, him⟩ =
      A.isSymmetric_self_comp_adjoint.eigenvalues hn ⟨i, hin⟩ := by
  rw [← A.sq_singularValues_of_lt hm him, A.sq_singularValues_eq_eigenvalues_self_comp_adjoint]

/-- The sorted eigenvalues of the source Gram operator $`A^\dagger A` vanish exactly from the rank
of {lean}`A` on. -/
theorem eigenvalues_adjoint_comp_self_eq_zero_iff (A : E →ₗ[𝕜] F) {m : ℕ}
    (hm : finrank 𝕜 E = m) {i : ℕ} (him : i < m) :
    A.isSymmetric_adjoint_comp_self.eigenvalues hm ⟨i, him⟩ = 0 ↔ finrank 𝕜 (range A) ≤ i := by
  rw [← A.sq_singularValues_of_lt hm him, sq_eq_zero_iff,
    singularValues_eq_zero_iff_le_finrank_range]

/-- The sorted eigenvalues of the target Gram operator $`A A^\dagger` vanish exactly from the rank
of {lean}`A` on. -/
theorem eigenvalues_self_comp_adjoint_eq_zero_iff (A : E →ₗ[𝕜] F) {n : ℕ}
    (hn : finrank 𝕜 F = n) {i : ℕ} (hin : i < n) :
    A.isSymmetric_self_comp_adjoint.eigenvalues hn ⟨i, hin⟩ = 0 ↔ finrank 𝕜 (range A) ≤ i := by
  rw [← A.sq_singularValues_eq_eigenvalues_self_comp_adjoint hn hin, sq_eq_zero_iff,
    singularValues_eq_zero_iff_le_finrank_range]

section SingularSystem

open InnerProductSpace

variable (A : E →ₗ[𝕜] F)

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-- The squared singular values are nonincreasing, including the zero tail. -/
theorem sq_singularValues_antitone : Antitone fun i : ℕ ↦ A.singularValues i ^ 2 :=
  fun _ _ hij ↦ pow_le_pow_left₀ (A.singularValues_nonneg _)
    (A.singularValues_antitone hij) 2

/-- A product $`\sigma_{f 0} \cdots \sigma_{f (k-1)}` of singular values at indices $`f j \ge j`,
such as the singular values indexed by a {lean}`k`-subset, is at most the product
$`\sigma_0 \cdots \sigma_{k-1}` of the {lean}`k` largest singular values. -/
theorem prod_singularValues_le_prod_range {k : ℕ} {f : Fin k → ℕ}
    (hf : ∀ j : Fin k, (j : ℕ) ≤ f j) :
    ∏ j, A.singularValues (f j) ≤ ∏ i ∈ Finset.range k, A.singularValues i := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_le_prod₀ (fun j _ ↦ A.singularValues_nonneg _)
    fun j _ ↦ A.singularValues_antitone (hf j)

/-- The *right singular basis* of {lean}`A`: the orthonormal eigenbasis $`(v_i)` of the source Gram
operator $`A^\dagger A`, ordered so that $`A^\dagger A v_i = \sigma_i^2 v_i` for the singular values
$`\sigma_i` of {lean}`A` (the values of {lean}`A.singularValues`), listed in nonincreasing order. -/
noncomputable def rightSingularBasis : OrthonormalBasis (Fin (finrank 𝕜 E)) 𝕜 E :=
  A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl

/-- The right singular basis is Mathlib's ordered eigenbasis of $`A^\dagger A`; this connects it to
the {name}`LinearMap.IsSymmetric.eigenvectorBasis` API. -/
theorem rightSingularBasis_def :
    A.rightSingularBasis = A.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl :=
  (rfl)

/-- The right singular vectors are eigenvectors of $`A^\dagger A` for the squared singular values.
-/
theorem adjoint_comp_self_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    (adjoint A ∘ₗ A) (A.rightSingularBasis i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.rightSingularBasis i := by
  rw [A.sq_singularValues_fin rfl, rightSingularBasis_def]
  exact A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis rfl i

/-- Inner products of $`A v_i` against the range of {lean}`A`:
$`\langle A v_i, A x\rangle = \sigma_i^2 \langle v_i, x\rangle` for a right singular vector $`v_i`.
-/
theorem inner_apply_rightSingularBasis (i : Fin (finrank 𝕜 E)) (x : E) :
    ⟪A (A.rightSingularBasis i), A x⟫ =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) * ⟪A.rightSingularBasis i, x⟫ := by
  rw [← adjoint_inner_left, ← comp_apply, adjoint_comp_self_rightSingularBasis, inner_smul_left,
    RCLike.conj_ofReal]

/-- {lean}`A` stretches the {lean}`i`-th right singular vector by the {lean}`i`-th singular value:
$`\|A v_i\| = \sigma_i`. -/
@[simp]
theorem norm_apply_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    ‖A (A.rightSingularBasis i)‖ = A.singularValues i := by
  have h := A.inner_apply_rightSingularBasis i (A.rightSingularBasis i)
  simp only [inner_self_eq_norm_sq_to_K, OrthonormalBasis.norm_eq_one, RCLike.ofReal_one,
    one_pow, mul_one] at h
  norm_cast at h
  exact (sq_eq_sq₀ (norm_nonneg _) (A.singularValues_nonneg _)).mp h

/-- On a one-dimensional source, the singular values of {lean}`A` are {lean}`‖A x‖` for any unit
vector {lean}`x`, followed by zeros. -/
theorem singularValues_eq_single_of_finrank_eq_one (hE : finrank 𝕜 E = 1) {x : E}
    (hx : ‖x‖ = 1) : A.singularValues = Finsupp.single 0 ‖A x‖ := by
  ext i
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have h0 : 0 < finrank 𝕜 E := hE ▸ one_pos
    -- The right singular vector `v₀` is a unit multiple `c • x` of `x`.
    obtain ⟨c,
      hc⟩ := (_root_.finrank_eq_one_iff_of_ne_zero' x (norm_ne_zero_iff.mp (by simp [hx]))).mp
      hE (A.rightSingularBasis ⟨0, h0⟩)
    have hc1 : ‖c‖ = 1 := by
      simpa [← hc, norm_smul, hx] using A.rightSingularBasis.norm_eq_one ⟨0, h0⟩
    have h := A.norm_apply_rightSingularBasis ⟨0, h0⟩
    rw [Fin.val_mk, ← hc, map_smul, norm_smul, hc1, one_mul] at h
    rw [Finsupp.single_eq_same, h]
  · rw [Finsupp.single_eq_of_ne (by omega), A.singularValues_of_finrank_le (by omega)]

/-- A right singular vector lies in the kernel of {lean}`A` exactly when its singular value
vanishes. -/
@[simp]
theorem apply_rightSingularBasis_eq_zero_iff {i : Fin (finrank 𝕜 E)} :
    A (A.rightSingularBasis i) = 0 ↔ A.singularValues i = 0 := by
  rw [← norm_eq_zero, norm_apply_rightSingularBasis]

/-- Applying the operator modulus $`|A| = \sqrt{A^\dagger A}` to a right singular vector $`v_i`
scales it by the singular value $`\sigma_i`. -/
theorem operatorAbs_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    A.operatorAbs (A.rightSingularBasis i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.rightSingularBasis i := by
  rw [(isPositive_adjoint_comp_self A).sqrt_unique A.isPositive_operatorAbs A.operatorAbs_sq,
    (isPositive_adjoint_comp_self A).sqrt_apply_of_apply_eq_smul
      (A.adjoint_comp_self_rightSingularBasis i), Real.sqrt_sq (A.singularValues_nonneg i)]

/-- On the span of the right singular vectors $`v_i` with $`i \le n`, {lean}`A` stretches every
vector by at least the {lean}`n`-th singular value: $`\sigma_n \|x\| \le \|A x\|`. -/
theorem singularValues_mul_norm_le_norm_apply {n : ℕ} {x : E}
    (hx : x ∈ A.rightSingularBasis.spanIndices {i | (i : ℕ) ≤ n}) :
    A.singularValues n * ‖x‖ ≤ ‖A x‖ := by
  have h := LinearMap.le_re_inner_of_eigenbasis _ A.rightSingularBasis
    A.adjoint_comp_self_rightSingularBasis (c := A.singularValues n ^ 2)
    (fun i hi ↦ A.sq_singularValues_antitone hi) hx
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (mul_nonneg (A.singularValues_nonneg n) (norm_nonneg x))
    (norm_nonneg _) two_ne_zero).mp h

/-- An upper bound on the Gram eigenvalues of a selected span bounds the norm of {lean}`A` there. -/
theorem norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis
    (A : E →ₗ[𝕜] F) {m : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 E) {μ : Fin m → ℝ}
    (he : ∀ i, (adjoint A ∘ₗ A) (e i) = (μ i : 𝕜) • e i)
    {s : Set (Fin m)} {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ i ∈ s, μ i ≤ c ^ 2)
    {x : E} (hx : x ∈ e.spanIndices s) : ‖A x‖ ≤ c * ‖x‖ := by
  have h := LinearMap.re_inner_le_of_eigenbasis _ e he hμ hx
  rw [comp_apply, adjoint_inner_left, inner_self_eq_norm_sq, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg hc (norm_nonneg x)) two_ne_zero).mp h

/-- A sorted orthonormal eigenbasis of the Gram operator computes the squared singular values. -/
theorem sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (A : E →ₗ[𝕜] F) {m : ℕ}
    (e : OrthonormalBasis (Fin m) 𝕜 E) {μ : Fin m → ℝ} (hμ : Antitone μ)
    (he : ∀ i, (adjoint A ∘ₗ A) (e i) = (μ i : 𝕜) • e i) (k : Fin m) :
    A.singularValues k ^ 2 = μ k := by
  have hm : finrank 𝕜 E = m := by
    rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  rw [A.sq_singularValues_fin hm k,
    A.isSymmetric_adjoint_comp_self.eigenvalues_eq_of_eigenbasis hm e.toBasis hμ
      (by simpa using he)]

/-- The sorted eigenvalues of a positive endomorphism are its singular values. -/
theorem IsPositive.eigenvalues_eq_singularValues {P : E →ₗ[𝕜] E} (hP : P.IsPositive) {n : ℕ}
    (hn : finrank 𝕜 E = n) (j : Fin n) :
    hP.isSymmetric.eigenvalues hn j = P.singularValues j := by
  -- The eigenbasis of `P` is a Gram eigenbasis with the sorted eigenvalues `λᵢ²`.
  have hsq := P.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
    (hP.isSymmetric.eigenvectorBasis hn) (μ := fun i ↦ hP.isSymmetric.eigenvalues hn i ^ 2)
    (fun _ k hik ↦ pow_le_pow_left₀ (hP.nonneg_eigenvalues hn k)
      (hP.isSymmetric.eigenvalues_antitone hn hik) 2)
    (fun i ↦ by
      simp [hP.isSymmetric.adjoint_eq, hP.isSymmetric.apply_eigenvectorBasis, smul_smul, sq]) j
  exact (sq_eq_sq₀ (hP.nonneg_eigenvalues hn j) (P.singularValues_nonneg j)).mp hsq.symm

/-- On the span of the right singular vectors $`v_i` with $`n \le i`, {lean}`A` stretches every
vector by at most the {lean}`n`-th singular value: $`\|A x\| \le \sigma_n \|x\|`. -/
theorem norm_apply_le_singularValues_mul_norm {n : ℕ} {x : E}
    (hx : x ∈ A.rightSingularBasis.spanIndices {i | n ≤ (i : ℕ)}) :
    ‖A x‖ ≤ A.singularValues n * ‖x‖ := by
  exact A.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis
    A.rightSingularBasis A.adjoint_comp_self_rightSingularBasis (A.singularValues_nonneg n)
    (fun i hi ↦ A.sq_singularValues_antitone hi) hx

/-- *Courant–Fischer for singular values, upper direction.* Every subspace {lean}`V` of dimension at
least $`k + 1` contains a unit vector $`x` with $`\|A x\| \le \sigma_k(A)`. -/
theorem exists_unit_vector_norm_apply_le_singularValues {k : ℕ} (V : Submodule 𝕜 E)
    (hV : k + 1 ≤ finrank 𝕜 V) : ∃ x ∈ V, ‖x‖ = 1 ∧ ‖A x‖ ≤ A.singularValues k := by
  have hk : k < finrank 𝕜 E := hV.trans (Submodule.finrank_le V)
  obtain ⟨x, hxV, hx1, hx⟩ :=
    A.isSymmetric_adjoint_comp_self.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank rfl
      ⟨k, hk⟩ V hV
  refine ⟨x, hxV, hx1, ?_⟩
  rw [← A.sq_singularValues_of_lt rfl hk, comp_apply, adjoint_inner_left,
    inner_self_eq_norm_sq] at hx
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (A.singularValues_nonneg k) two_ne_zero).mp hx

/-- A right singular vector with singular value zero lies in the kernel, so $`A v_i` is fixed by
the scalar $`\sigma_i^{-2} \sigma_i^2` (with total field inversion) even when $`\sigma_i = 0`. -/
theorem inv_mul_smul_apply_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    (((A.singularValues i ^ 2 : ℝ) : 𝕜)⁻¹ * ((A.singularValues i ^ 2 : ℝ) : 𝕜)) •
      A (A.rightSingularBasis i) = A (A.rightSingularBasis i) := by
  by_cases hc : A.singularValues i = 0
  · rw [(A.apply_rightSingularBasis_eq_zero_iff).mpr hc, smul_zero]
  · rw [inv_mul_cancel₀ (by simpa using hc), one_smul]

/-- The *left singular vectors* of {lean}`A`: $`u_i = \sigma_i^{-1} A v_i` for the right singular
basis $`(v_i)`, with total field inversion, so that $`u_i = 0` when $`\sigma_i = 0`. The vectors
with $`\sigma_i \ne 0` form an orthonormal family
({forward}`LinearMap.orthonormal_leftSingularVector`). -/
noncomputable def leftSingularVector (i : Fin (finrank 𝕜 E)) : F :=
  ((A.singularValues i : ℝ) : 𝕜)⁻¹ • A (A.rightSingularBasis i)

/-- Unfolds the left singular vector $`u_i = \sigma_i^{-1} A v_i`. -/
theorem leftSingularVector_def (i : Fin (finrank 𝕜 E)) :
    A.leftSingularVector i = ((A.singularValues i : ℝ) : 𝕜)⁻¹ • A (A.rightSingularBasis i) :=
  (rfl)

/-- The singular relation $`A v_i = \sigma_i u_i`, valid at every index, including those with
$`\sigma_i = 0`. -/
theorem apply_rightSingularBasis (i : Fin (finrank 𝕜 E)) :
    A (A.rightSingularBasis i) = ((A.singularValues i : ℝ) : 𝕜) • A.leftSingularVector i := by
  rw [leftSingularVector_def, smul_smul]
  by_cases hc : A.singularValues i = 0
  · rw [(A.apply_rightSingularBasis_eq_zero_iff).mpr hc, smul_zero]
  · rw [mul_inv_cancel₀ (by simpa using hc), one_smul]

/-- A map factors {lean}`A` through its modulus exactly when it sends each right singular
vector of nonzero singular value to its corresponding left singular vector. -/
theorem comp_operatorAbs_eq_iff_apply_rightSingularBasis (D : E →ₗ[𝕜] F) :
    D ∘ₗ A.operatorAbs = A ↔
      ∀ i : Fin (finrank 𝕜 E), A.singularValues i ≠ 0 →
        D (A.rightSingularBasis i) = A.leftSingularVector i := by
  constructor
  · intro h i hi
    have hσ : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by simpa using hi
    have hv := LinearMap.congr_fun h (A.rightSingularBasis i)
    rw [comp_apply, A.operatorAbs_rightSingularBasis, map_smul, A.apply_rightSingularBasis i] at hv
    exact smul_right_injective F hσ hv
  · intro h
    apply A.rightSingularBasis.toBasis.ext
    intro i
    simp only [OrthonormalBasis.coe_toBasis, comp_apply, A.operatorAbs_rightSingularBasis,
      map_smul]
    rw [A.apply_rightSingularBasis i]
    by_cases hi : A.singularValues i = 0
    · simp [hi]
    · rw [h i hi]

/-- The left singular vectors are orthonormal up to the zero vectors at the vanishing singular
values: $`\langle u_i, u_j\rangle` is $`1` if $`i = j` and $`\sigma_i \ne 0`, and $`0` otherwise. -/
theorem inner_leftSingularVector (i j : Fin (finrank 𝕜 E)) :
    ⟪A.leftSingularVector i, A.leftSingularVector j⟫ =
      if i = j ∧ A.singularValues i ≠ 0 then 1 else 0 := by
  simp only [leftSingularVector_def, inner_smul_left, inner_smul_right,
    inner_apply_rightSingularBasis, orthonormal_iff_ite.mp (A.rightSingularBasis).orthonormal]
  rcases eq_or_ne i j with rfl | hij
  · by_cases hc : A.singularValues i = 0
    · simp [hc]
    · have hc' : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := by simpa using hc
      simp [hc]
      field_simp [hc']
  · simp [hij]

/-- The left singular vectors with nonzero singular value form an orthonormal family. -/
theorem orthonormal_leftSingularVector :
    Orthonormal 𝕜 fun i : {i : Fin (finrank 𝕜 E) // A.singularValues i ≠ 0} ↦
      A.leftSingularVector i := by
  classical
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  simp [inner_leftSingularVector, i.property, Subtype.ext_iff]

/-- A left singular vector vanishes exactly when its singular value does. -/
@[simp]
theorem leftSingularVector_eq_zero_iff {i : Fin (finrank 𝕜 E)} :
    A.leftSingularVector i = 0 ↔ A.singularValues i = 0 := by
  rw [← inner_self_eq_zero (𝕜 := 𝕜), inner_leftSingularVector]
  simp

/-- A left singular vector with nonzero singular value is a unit vector. -/
theorem norm_leftSingularVector {i : Fin (finrank 𝕜 E)} (hi : A.singularValues i ≠ 0) :
    ‖A.leftSingularVector i‖ = 1 :=
  A.orthonormal_leftSingularVector.1 ⟨i, hi⟩

/-- A left singular vector has norm at most one: it is a unit vector when its singular value is
nonzero and zero otherwise. -/
theorem norm_leftSingularVector_le_one (i : Fin (finrank 𝕜 E)) : ‖A.leftSingularVector i‖ ≤ 1 := by
  by_cases hσ : A.singularValues i = 0
  · simp [(A.leftSingularVector_eq_zero_iff).mpr hσ]
  · exact (A.norm_leftSingularVector hσ).le

/-- *Bessel's inequality* for the left singular vectors:
$`\sum_i \|\langle u_i, x\rangle\|^2 \le \|x\|^2`. The vectors at the vanishing singular values are
zero, so the orthonormal subfamily carries the whole sum. -/
theorem sum_norm_inner_leftSingularVector_sq_le (x : F) :
    ∑ i, ‖⟪A.leftSingularVector i, x⟫‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  classical
  calc ∑ i, ‖⟪A.leftSingularVector i, x⟫‖ ^ 2
      = ∑ i : {i : Fin (finrank 𝕜 E) // A.singularValues i ≠ 0},
          ‖⟪A.leftSingularVector i, x⟫‖ ^ 2 := by
        rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i ↦ A.singularValues i ≠ 0)
          (f := fun i ↦ ‖⟪A.leftSingularVector i, x⟫‖ ^ 2) fun i _ h hσ ↦ h (by
            simp [(A.leftSingularVector_eq_zero_iff).mpr hσ])]
        exact Finset.sum_subtype _ (by simp) _
    _ ≤ ‖x‖ ^ 2 := A.orthonormal_leftSingularVector.sum_inner_products_le x

/-- The adjoint singular relation $`A^\dagger u_i = \sigma_i v_i`, valid at every index, including
those with $`\sigma_i = 0`. -/
@[simp]
theorem adjoint_leftSingularVector (i : Fin (finrank 𝕜 E)) :
    adjoint A (A.leftSingularVector i) =
      ((A.singularValues i : ℝ) : 𝕜) • A.rightSingularBasis i := by
  rw [leftSingularVector_def, map_smul, ← comp_apply, adjoint_comp_self_rightSingularBasis]
  simp [smul_smul, sq, ← mul_assoc]

/-- The eigenvalue equation $`A A^\dagger u_i = \sigma_i^2 u_i` for the target Gram operator, at
every index. When $`\sigma_i \ne 0`, $`u_i` is an eigenvector of $`A A^\dagger` for $`\sigma_i^2`;
when $`\sigma_i = 0`, $`u_i = 0`. -/
theorem self_comp_adjoint_leftSingularVector (i : Fin (finrank 𝕜 E)) :
    (A ∘ₗ adjoint A) (A.leftSingularVector i) =
      ((A.singularValues i ^ 2 : ℝ) : 𝕜) • A.leftSingularVector i := by
  simp [adjoint_leftSingularVector, apply_rightSingularBasis, smul_smul, sq]

/-- The *singular expansion* of a vector: $`A x = \sum_i \sigma_i \langle v_i, x\rangle u_i`. -/
theorem apply_eq_sum_singularValues_smul (x : E) :
    A x = ∑ i : Fin (finrank 𝕜 E), ((A.singularValues i : ℝ) : 𝕜) • ⟪A.rightSingularBasis i, x⟫ •
      A.leftSingularVector i := by
  conv_lhs => rw [← (A.rightSingularBasis).sum_repr' x]
  simp only [map_sum, map_smul, apply_rightSingularBasis]
  exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _

/-- The *singular value decomposition* in rank-one form: $`A = \sum_i \sigma_i u_i \otimes v_i`,
where $`u \otimes v` is the rank-one map $`x \mapsto \langle v, x\rangle u`. -/
theorem eq_sum_singularValues_smul_rankOne :
    A = ∑ i : Fin (finrank 𝕜 E), ((A.singularValues i : ℝ) : 𝕜) •
      (rankOne 𝕜 (A.leftSingularVector i) (A.rightSingularBasis i)).toLinearMap := by
  ext x
  simp [A.apply_eq_sum_singularValues_smul x]

/-- The left singular vectors with nonzero singular value extend to an orthonormal basis of the
codomain, indexed compatibly with the right singular basis: there is an orthonormal basis $`(w_j)`
of {lean}`F` with $`w_i = u_i` whenever $`\sigma_i \ne 0`. Together with
{name}`LinearMap.apply_rightSingularBasis` this gives $`A v_i = \sigma_i w_i` at every index below
both dimensions. -/
theorem exists_orthonormalBasis_apply_eq_leftSingularVector :
    ∃ w : OrthonormalBasis (Fin (finrank 𝕜 F)) 𝕜 F, ∀ (i : Fin (finrank 𝕜 E))
      (j : Fin (finrank 𝕜 F)), (i : ℕ) = j → A.singularValues i ≠ 0 →
        w j = A.leftSingularVector i := by
  -- Reindex the left singular vectors by `Fin (finrank 𝕜 F)`, padding with zero, and extend the
  -- orthonormal subfamily at the nonzero singular values.
  have hlt {j : ℕ} (hj : A.singularValues j ≠ 0) : j < finrank 𝕜 E :=
    lt_of_not_ge fun h ↦ hj (A.singularValues_of_finrank_le h)
  let u : Fin (finrank 𝕜 F) → F := fun j ↦
    if h : (j : ℕ) < finrank 𝕜 E then A.leftSingularVector ⟨j, h⟩ else 0
  let s : Set (Fin (finrank 𝕜 F)) := {j | A.singularValues j ≠ 0}
  have hu : s.domRestrict u = (fun i : {i : Fin (finrank 𝕜 E) // A.singularValues i ≠ 0} ↦
      A.leftSingularVector i) ∘ fun j ↦ ⟨⟨j.val, hlt j.property⟩, j.property⟩ := by
    ext j
    simp [u, hlt j.property]
  have hs : Orthonormal 𝕜 (s.domRestrict u) := by
    rw [hu]
    exact A.orthonormal_leftSingularVector.comp _ fun j k h ↦ by
      simpa [Subtype.ext_iff, Fin.ext_iff] using h
  obtain ⟨w, hw⟩ := hs.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨w, fun i j hij hi ↦ ?_⟩
  have hj : j ∈ s := by simpa [s, ← hij] using hi
  rw [hw j hj]
  simp [u, ← hij]

/-- The Hilbert–Schmidt trace pairing $`\operatorname{tr}(A^\dagger B)` expanded in the singular
system of {lean}`B`:
$`\operatorname{tr}(A^\dagger B) = \sum_i \sigma_i(B) \langle A v_i, u_i\rangle`. -/
theorem trace_adjoint_comp_eq_sum_singularValues_mul_inner (B : E →ₗ[𝕜] F) :
    trace 𝕜 E (adjoint A ∘ₗ B) =
      ∑ i : Fin (finrank 𝕜 E), ((B.singularValues i : ℝ) : 𝕜) *
        ⟪A (B.rightSingularBasis i), B.leftSingularVector i⟫ := by
  rw [trace_eq_sum_inner _ B.rightSingularBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [comp_apply, adjoint_inner_right, B.apply_rightSingularBasis i, inner_smul_right]

end SingularSystem

section Comparison

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- If $`\|B x\| \le c \cdot \|A x\|` for every $`x`, then every singular value of {lean}`B` is at
most {lean}`c` times the corresponding singular value of {lean}`A`. -/
theorem singularValues_le_mul_of_norm_apply_le {A : E →ₗ[𝕜] F} {B : E →ₗ[𝕜] G} {c : ℝ}
    (h : ∀ x, ‖B x‖ ≤ c * ‖A x‖) (i : ℕ) :
    B.singularValues i ≤ c * A.singularValues i := by
  rcases lt_or_ge c 0 with hc | hc
  · -- A negative constant forces `A = 0` and `B = 0`.
    have hA : A = 0 := ext fun x ↦ norm_le_zero_iff.mp <|
      nonpos_of_mul_nonneg_right ((norm_nonneg _).trans (h x)) hc
    have hB : B = 0 := ext fun x ↦ norm_le_zero_iff.mp <| by simpa [hA] using h x
    simp [hA, hB]
  rcases lt_or_ge i (finrank 𝕜 E) with hi | hi
  swap
  · simp [B.singularValues_of_finrank_le hi, A.singularValues_of_finrank_le hi]
  -- Courant–Fischer: on an `(i + 1)`-dimensional subspace where the Rayleigh quotient of `B† B` is
  -- at least `σᵢ(B)²`, find a unit vector `x` with `‖A x‖ ≤ σᵢ(A)`.
  obtain ⟨V, hV, hBV⟩ :=
    B.isSymmetric_adjoint_comp_self.exists_submodule_forall_unit_eigenvalue_le_re_inner rfl ⟨i, hi⟩
  obtain ⟨x, hxV, hx, hAx⟩ := A.exists_unit_vector_norm_apply_le_singularValues V hV.ge
  have hBx := hBV x hxV hx
  rw [← B.sq_singularValues_of_lt rfl hi, comp_apply, adjoint_inner_left,
    inner_self_eq_norm_sq] at hBx
  calc B.singularValues i
      ≤ ‖B x‖ := (pow_le_pow_iff_left₀ (B.singularValues_nonneg i) (norm_nonneg _)
        two_ne_zero).mp hBx
    _ ≤ c * ‖A x‖ := h x
    _ ≤ c * A.singularValues i := mul_le_mul_of_nonneg_left hAx hc

/-- *Bounded-factor domination.* If $`\|C y\| \le c \cdot \|y\|` for every $`y` (for $`c \ge 0`: if
{lean}`C` has operator norm at most {lean}`c`), then $`\sigma_i(C A) \le c \sigma_i(A)` for every
{lean}`i`.
-/
theorem singularValues_comp_le (C : F →ₗ[𝕜] G) (A : E →ₗ[𝕜] F) {c : ℝ}
    (hC : ∀ y, ‖C y‖ ≤ c * ‖y‖) (i : ℕ) :
    (C ∘ₗ A).singularValues i ≤ c * A.singularValues i :=
  singularValues_le_mul_of_norm_apply_le (fun x ↦ hC (A x)) i

/-- *Bounded-factor domination on the right.* If $`\|C x\| \le c \cdot \|x\|` for every $`x` and
$`0 \le c`, then $`\sigma_i(A C) \le c \sigma_i(A)` for every {lean}`i`. -/
theorem singularValues_comp_le_right (A : F →ₗ[𝕜] G) (C : E →ₗ[𝕜] F) {c : ℝ} (hc : 0 ≤ c)
    (hC : ∀ x, ‖C x‖ ≤ c * ‖x‖) (i : ℕ) :
    (A ∘ₗ C).singularValues i ≤ c * A.singularValues i := by
  rw [← singularValues_adjoint, adjoint_comp, ← A.singularValues_adjoint]
  exact singularValues_comp_le _ _ (norm_adjoint_apply_le hc hC) i

/-- If $`\|A x\| \le c \cdot \|x\|` for every $`x` (for $`c \ge 0`: if {lean}`A` has operator norm
at most {lean}`c`), then every singular value of {lean}`A` is at most {lean}`c`. -/
theorem singularValues_le_of_norm_apply_le {A : E →ₗ[𝕜] F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖A x‖ ≤ c * ‖x‖) (i : ℕ) : A.singularValues i ≤ c := by
  rcases lt_or_ge i (finrank 𝕜 E) with hi | hi
  · simpa [norm_apply_rightSingularBasis] using h (A.rightSingularBasis ⟨i, hi⟩)
  · rw [A.singularValues_of_finrank_le hi]
    exact hc

/-- Two maps with the same source and $`\|B x\| = \|A x\|` for every $`x` have the same singular
values. -/
theorem singularValues_eq_of_norm_apply_eq {A : E →ₗ[𝕜] F} {B : E →ₗ[𝕜] G}
    (h : ∀ x, ‖B x‖ = ‖A x‖) : B.singularValues = A.singularValues := by
  ext i
  exact le_antisymm
    (by simpa using singularValues_le_mul_of_norm_apply_le (c := 1) (by simp [h]) i)
    (by simpa using singularValues_le_mul_of_norm_apply_le (c := 1) (by simp [h]) i)

/-- The modulus $`|A| = \sqrt{A^\dagger A}` of a map has the same singular values as the map itself.
-/
@[simp]
theorem singularValues_operatorAbs (A : E →ₗ[𝕜] F) :
    A.operatorAbs.singularValues = A.singularValues :=
  singularValues_eq_of_norm_apply_eq A.norm_operatorAbs_apply

/-- Every eigenvalue of the modulus $`|A|` is a singular value of {lean}`A`. -/
theorem exists_singularValues_eq_of_hasEigenvalue_operatorAbs (A : E →ₗ[𝕜] F) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A.operatorAbs (μ : 𝕜)) :
    ∃ i : Fin (finrank 𝕜 E), A.singularValues i = μ := by
  obtain ⟨i, hi⟩ := A.isSymmetric_operatorAbs.exists_eigenvalues_eq rfl hμ
  refine ⟨i, ?_⟩
  rw [← A.singularValues_operatorAbs,
    ← A.isPositive_operatorAbs.eigenvalues_eq_singularValues rfl i]
  exact_mod_cast hi

/-- Composing on the left with a linear isometry leaves the singular values unchanged. -/
@[simp]
theorem singularValues_linearIsometry_comp (W : F →ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) :
    (W.toLinearMap ∘ₗ A).singularValues = A.singularValues :=
  singularValues_eq_of_norm_apply_eq fun x ↦ by simp

/-- Composing on the right with the adjoint of a linear isometry leaves the singular values
unchanged. -/
@[simp]
theorem singularValues_comp_adjoint_linearIsometry (A : E →ₗ[𝕜] F) (W : E →ₗᵢ[𝕜] G) :
    (A ∘ₗ adjoint W.toLinearMap).singularValues = A.singularValues := by
  rw [← singularValues_adjoint, adjoint_comp, adjoint_adjoint, singularValues_linearIsometry_comp,
    singularValues_adjoint]

/-- Composing on the left with an isometric isomorphism leaves the singular values unchanged. -/
@[simp]
theorem singularValues_linearIsometryEquiv_comp (U : F ≃ₗᵢ[𝕜] G) (A : E →ₗ[𝕜] F) :
    ((U : F →ₗ[𝕜] G) ∘ₗ A).singularValues = A.singularValues :=
  singularValues_linearIsometry_comp U.toLinearIsometry A

/-- Composing on the right with an isometric isomorphism leaves the singular values unchanged. -/
@[simp]
theorem singularValues_comp_linearIsometryEquiv (A : E →ₗ[𝕜] F) (V : G ≃ₗᵢ[𝕜] E) :
    (A ∘ₗ (V : G →ₗ[𝕜] E)).singularValues = A.singularValues := by
  rw [← singularValues_adjoint, adjoint_comp, V.adjoint_coe_eq_symm,
    singularValues_linearIsometryEquiv_comp, singularValues_adjoint]

/-- The sorted eigenvalues of a unitary conjugate $`U |A| U^{-1}` of the modulus of {lean}`A` are
the singular values of {lean}`A`. -/
theorem eigenvalues_conj_operatorAbs_eq_singularValues (A : E →ₗ[𝕜] F) (U : E ≃ₗᵢ[𝕜] G)
    (hG : ((U : E →ₗ[𝕜] G) ∘ₗ A.operatorAbs ∘ₗ (U.symm : G →ₗ[𝕜] E)).IsPositive) {n : ℕ}
    (hn : finrank 𝕜 G = n) (j : Fin n) :
    hG.isSymmetric.eigenvalues hn j = A.singularValues j := by
  rw [hG.eigenvalues_eq_singularValues, ← comp_assoc, singularValues_comp_linearIsometryEquiv,
    singularValues_linearIsometryEquiv_comp, singularValues_operatorAbs]

/-- Scaling a map by {lean}`c` scales its singular values by $`\|c\|`. -/
@[simp]
theorem singularValues_smul (c : 𝕜) (A : E →ₗ[𝕜] F) :
    (c • A).singularValues = ‖c‖ • A.singularValues := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  ext i
  rw [smul_apply, smul_eq_mul]
  refine le_antisymm (singularValues_le_mul_of_norm_apply_le (fun x ↦ by simp [norm_smul]) i) ?_
  have h := singularValues_le_mul_of_norm_apply_le (A := c • A) (B := A) (c := ‖c‖⁻¹)
    (fun x ↦ by simp [norm_smul, inv_mul_cancel_left₀ hc'.ne']) i
  rwa [le_inv_mul_iff₀ hc'] at h

/-- Lifting a pointwise singular-value bound $`\sigma_i(A) \le c \cdot \sigma_i(B)` (with
$`0 \le c`) to the rooted singular-value $`L^p` sums for any $`0 < p` (including $`0 < p < 1`). -/
theorem singularValues_rpow_sum_le_mul {p : ℝ} (hp : 0 < p) (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G)
    {c : ℝ} (hc : 0 ≤ c) (hσ : ∀ i : ℕ, A.singularValues i ≤ c * B.singularValues i) :
    (A.singularValues.sum fun _ s ↦ s ^ p) ^ (1 / p) ≤
      c * (B.singularValues.sum fun _ s ↦ s ^ p) ^ (1 / p) := by
  have hsum : A.singularValues.sum (fun _ s ↦ s ^ p) ≤
      c ^ p * B.singularValues.sum (fun _ s ↦ s ^ p) := by
    rw [← A.sum_fin_singularValues (· ^ p) (Real.zero_rpow hp.ne'),
      ← B.sum_fin_singularValues (· ^ p) (Real.zero_rpow hp.ne'), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Real.mul_rpow hc (B.singularValues_nonneg i)]
    exact Real.rpow_le_rpow (A.singularValues_nonneg i) (hσ i) hp.le
  have hA : 0 ≤ A.singularValues.sum (fun _ s ↦ s ^ p) :=
    Finsupp.sum_nonneg fun i _ ↦ Real.rpow_nonneg (A.singularValues_nonneg i) _
  have hB : 0 ≤ B.singularValues.sum (fun _ s ↦ s ^ p) :=
    Finsupp.sum_nonneg fun i _ ↦ Real.rpow_nonneg (B.singularValues_nonneg i) _
  refine (Real.rpow_le_rpow hA hsum (by positivity)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hc _) hB, one_div, Real.rpow_rpow_inv hc hp.ne']

/-- Lifting a pointwise singular-value scaling $`\sigma_i(A) = c \cdot \sigma_i(B)` (with
$`0 \le c`) to the rooted singular-value $`L^p` sums for any $`0 < p` (including $`0 < p < 1`). -/
theorem singularValues_rpow_sum_eq_mul {p : ℝ} (hp : 0 < p) (A : E →ₗ[𝕜] F) (B : E →ₗ[𝕜] G)
    {c : ℝ} (hc : 0 ≤ c) (hσ : ∀ i : ℕ, A.singularValues i = c * B.singularValues i) :
    (A.singularValues.sum fun _ s ↦ s ^ p) ^ (1 / p) =
      c * (B.singularValues.sum fun _ s ↦ s ^ p) ^ (1 / p) := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hA : A.singularValues = 0 := Finsupp.ext fun i ↦ by simpa using hσ i
    simp [hA, Real.zero_rpow (inv_ne_zero hp.ne')]
  · refine le_antisymm (singularValues_rpow_sum_le_mul hp A B hc_pos.le fun i ↦ (hσ i).le) ?_
    have hinv : ∀ i, B.singularValues i ≤ c⁻¹ * A.singularValues i := fun i ↦ by
      rw [hσ i, inv_mul_cancel_left₀ hc_pos.ne']
    exact (le_inv_mul_iff₀ hc_pos).mp (singularValues_rpow_sum_le_mul hp B A (by positivity) hinv)

end Comparison

section Diagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [FiniteDimensional 𝕜 E] in
/-- The diagonal operator of an orthonormal basis $`(e_i)` with entries $`(d_i)` has $`e_i` as an
eigenvector with eigenvalue $`d_i`. -/
@[simp]
theorem _root_.Matrix.toLin_diagonal_apply_self (e : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜)
    (i : ι) : Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d) (e i) = d i • e i := by
  simpa using (hasEigenvector_toLin_diagonal d i e.toBasis).apply_eq_smul

omit [FiniteDimensional 𝕜 E] in
/-- The Gram operator of a diagonal map has eigenvalues equal to the squared diagonal norms. -/
@[simp]
theorem _root_.Matrix.adjoint_comp_self_toLin_diagonal_apply
    (e : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) (i : ι) :
    let := Module.Finite.of_basis e.toBasis
    let D := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
    (adjoint D ∘ₗ D) (e i) = ((‖d i‖ ^ 2 : ℝ) : 𝕜) • e i := by
  let := Module.Finite.of_basis e.toBasis
  have hDadj : adjoint (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)) =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal (star d)) := by
    rw [← Matrix.toLin_conjTranspose, Matrix.diagonal_conjTranspose]
  simp [hDadj, smul_smul, RCLike.mul_conj]

omit [FiniteDimensional 𝕜 E] in
/-- Reindexing a diagonal basis preserves the Gram eigenvector equations, with the squared
diagonal norms reindexed by the same equivalence. -/
theorem _root_.OrthonormalBasis.adjoint_comp_self_toLin_diagonal_reindex_apply
    (e : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) {κ : Type*} [Fintype κ]
    (π : κ ≃ ι) (i : κ) :
    let := Module.Finite.of_basis e.toBasis
    let D := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
    (adjoint D ∘ₗ D) ((e.reindex π.symm) i) =
      ((‖d (π i)‖ ^ 2 : ℝ) : 𝕜) • (e.reindex π.symm) i := by
  simpa only [OrthonormalBasis.reindex_apply, Equiv.symm_symm] using
    Matrix.adjoint_comp_self_toLin_diagonal_apply e d (π i)

/-- *Singular values of a diagonal operator.* If {lean}`π` lists the indices so that the norms
{lean}`‖d (π k)‖` are nonincreasing, then the {lean}`k`-th singular value of the diagonal operator
with entries {lean}`d` in an orthonormal basis is {lean}`‖d (π k)‖`. The singular values from
{lean}`Fintype.card ι` on vanish ({name}`LinearMap.singularValues_of_finrank_le`). -/
theorem _root_.Matrix.singularValues_toLin_diagonal (e : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜)
    {n : ℕ} (π : Fin n ≃ ι) (hπ : Antitone fun k ↦ ‖d (π k)‖) (k : Fin n) :
    (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)).singularValues k = ‖d (π k)‖ := by
  set D := Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d)
  rw [← sq_eq_sq₀ (D.singularValues_nonneg _) (norm_nonneg _)]
  exact D.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis (e.reindex π.symm)
    (fun i j hij ↦ pow_le_pow_left₀ (norm_nonneg _) (hπ hij) 2)
    (e.adjoint_comp_self_toLin_diagonal_reindex_apply d π) k

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- The rectangular diagonal map with entries {lean}`d` in orthonormal bases $`(e_i)_{i < m}` and
$`(f_j)_{j < n}` sends $`e_i` to $`d_i f_i` when $`i < n`, and to $`0` otherwise. -/
theorem _root_.Matrix.toLin_of_ite_val_eq_apply {m n : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 E)
    (f : OrthonormalBasis (Fin n) 𝕜 F) (d : ℕ → 𝕜) (i : Fin m) :
    Matrix.toLin e.toBasis f.toBasis (Matrix.of fun (j : Fin n) (i : Fin m) ↦
      if (j : ℕ) = i then d i else 0) (e i) =
      if h : (i : ℕ) < n then d i • f ⟨i, h⟩ else 0 := by
  rw [← e.coe_toBasis, Matrix.toLin_self]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun j _ hj ↦ by
      simp [show (j : ℕ) ≠ i from fun h' ↦ hj (Fin.ext h')]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [show (j : ℕ) ≠ i from fun h' ↦ h (h' ▸ j.isLt)]

/-- *Rectangular singular-value factorization.* Every linear map {lean}`A : E →ₗ[𝕜] F` between
finite-dimensional inner product spaces factors as $`A = U D V`, where $`U` and $`V` are linear
isometric equivalences of {lean}`F` and {lean}`E`, and $`D` is the rectangular diagonal map whose
matrix in prescribed orthonormal bases $`(e_i)` of {lean}`E` and $`(f_j)` of {lean}`F` has the
singular values of {lean}`A` on its diagonal: $`D e_i = \sigma_i f_i` when $`i` is also an index of
$`(f_j)`, and $`D e_i = 0` otherwise. -/
theorem exists_linearIsometryEquiv_eq_comp_toLin_comp (A : E →ₗ[𝕜] F) {m n : ℕ}
    (e : OrthonormalBasis (Fin m) 𝕜 E) (f : OrthonormalBasis (Fin n) 𝕜 F) :
    ∃ (U : F ≃ₗᵢ[𝕜] F) (V : E ≃ₗᵢ[𝕜] E), A = (U : F →ₗ[𝕜] F) ∘ₗ
      Matrix.toLin e.toBasis f.toBasis
        (Matrix.of fun j i ↦ if (j : ℕ) = i then (A.singularValues i : 𝕜) else 0) ∘ₗ
        (V : E →ₗ[𝕜] E) := by
  have hm : finrank 𝕜 E = m := by rw [finrank_eq_card_basis e.toBasis, Fintype.card_fin]
  have hn : finrank 𝕜 F = n := by rw [finrank_eq_card_basis f.toBasis, Fintype.card_fin]
  subst hm hn
  -- `V` sends the right singular basis `(vᵢ)` to `(eᵢ)`, and `U` sends `(fⱼ)` to an orthonormal
  -- basis `(wⱼ)` extending the left singular vectors, so both sides send `vᵢ` to `σᵢ wᵢ`, read
  -- as `0` when `i` is not an index of `(wⱼ)`.
  obtain ⟨w, hw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  refine ⟨f.equiv w (.refl _), A.rightSingularBasis.equiv e (.refl _), ?_⟩
  refine A.rightSingularBasis.toBasis.ext fun i ↦ ?_
  simp only [coe_comp, Function.comp_apply, OrthonormalBasis.coe_toBasis, apply_rightSingularBasis,
    LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, OrthonormalBasis.equiv_apply_basis,
    Equiv.refl_apply]
  rw [Matrix.toLin_of_ite_val_eq_apply (d := fun i ↦ (A.singularValues i : 𝕜))]
  split_ifs with hi
  · rcases eq_or_ne (A.singularValues i) 0 with hσ | hσ
    · simp [hσ]
    · simp [hw i ⟨i, hi⟩ rfl hσ]
  · simp [A.singularValues_of_finrank_le_right (not_lt.mp hi)]

/-- *Singular-value diagonal factorization.* Every endomorphism {lean}`A` of a finite-dimensional
inner product space factors as $`A = U D V`, where $`U` and $`V` are linear isometric equivalences
and $`D` is the diagonal operator whose entries in a prescribed orthonormal basis $`(e_i)` are the
singular values of {lean}`A`. -/
theorem exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp (A : E →ₗ[𝕜] E) {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 E) :
    ∃ U V : E ≃ₗᵢ[𝕜] E, A = (U : E →ₗ[𝕜] E) ∘ₗ
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal fun i ↦ (A.singularValues i : 𝕜)) ∘ₗ
        (V : E →ₗ[𝕜] E) := by
  have hD : (Matrix.diagonal fun i : Fin n ↦ (A.singularValues i : 𝕜)) =
      Matrix.of fun j i : Fin n ↦ if (j : ℕ) = i then (A.singularValues i : 𝕜) else 0 := by
    ext j i
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, Fin.val_ne_of_ne h]
  rw [hD]
  exact A.exists_linearIsometryEquiv_eq_comp_toLin_comp e e

/-- *Compact singular value decomposition.* With $`p = \min(\dim E, \dim F)`, every map
{lean}`A : E →ₗ[𝕜] F` is $`\sum_{i < p} \sigma_i w_i \otimes v_i` for orthonormal families $`(v_i)`
in {lean}`E` and $`(w_i)` in {lean}`F`, where $`u \otimes v` is the rank-one map
$`x \mapsto \langle v, x\rangle u`. Unlike {name}`LinearMap.eq_sum_singularValues_smul_rankOne`,
both families are orthonormal, including at the indices where $`\sigma_i = 0`. -/
theorem exists_orthonormal_eq_sum_singularValues_smul_rankOne (A : E →ₗ[𝕜] F) :
    ∃ (v : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → E)
      (w : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → F), Orthonormal 𝕜 v ∧ Orthonormal 𝕜 w ∧
        A = ∑ i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)), ((A.singularValues i : ℝ) : 𝕜) •
          (InnerProductSpace.rankOne 𝕜 (w i) (v i)).toLinearMap := by
  let e := stdOrthonormalBasis 𝕜 E
  let f := stdOrthonormalBasis 𝕜 F
  obtain ⟨U, V, hA⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let iE : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → Fin (finrank 𝕜 E) :=
    Fin.castLE (min_le_left _ _)
  let iF : Fin (min (finrank 𝕜 E) (finrank 𝕜 F)) → Fin (finrank 𝕜 F) :=
    Fin.castLE (min_le_right _ _)
  refine ⟨V.symm ∘ e ∘ iE, U ∘ f ∘ iF,
    (e.orthonormal.comp _ (Fin.castLE_injective _)).comp_linearIsometryEquiv _,
    (f.orthonormal.comp _ (Fin.castLE_injective _)).comp_linearIsometryEquiv _, ?_⟩
  -- Compare both sides on the orthonormal basis `(V⁻¹ eₖ)`: each sends `V⁻¹ eₖ` to `σₖ U fₖ`,
  -- read as `0` when `k` is not an index of `(fⱼ)`.
  refine (e.map V.symm).toBasis.ext fun k ↦ ?_
  conv_lhs => rw [hA]
  simp only [OrthonormalBasis.toBasis_map, LinearIsometryEquiv.toLinearEquiv_symm,
    Basis.map_apply, OrthonormalBasis.coe_toBasis, LinearIsometryEquiv.coe_symm_toLinearEquiv,
    coe_comp, LinearEquiv.coe_toLinearMap, ContinuousLinearEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, Function.comp_apply,
    LinearIsometryEquiv.apply_symm_apply, coe_sum, coe_smul, ContinuousLinearMap.coe_coe,
    Finset.sum_apply, Pi.smul_apply, InnerProductSpace.rankOne_apply,
    LinearIsometryEquiv.inner_map_map, orthonormal_iff_ite.mp e.orthonormal, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero]
  rw [Matrix.toLin_of_ite_val_eq_apply (d := fun i ↦ (A.singularValues i : 𝕜))]
  have hiE (i : Fin (min (finrank 𝕜 E) (finrank 𝕜 F))) : iE i = k ↔ (i : ℕ) = k := Fin.ext_iff
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, lt_min k.isLt hk⟩
      (fun i _ hi ↦ by simp [hiE, show (i : ℕ) ≠ k from fun h ↦ hi (Fin.ext h)]) (by simp)]
    simp [hiE, iF, f]
  · rw [Finset.sum_eq_zero fun i _ ↦ by
      simp [hiE, show (i : ℕ) ≠ k from fun h ↦ hk (h ▸ i.isLt.trans_le (min_le_right _ _))]]
    simp

end Diagonal

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- For a sorted orthonormal eigenbasis of $`T^\dagger T`, the norm on the orthogonal complement of
its first {lean}`n` vectors is at most the {lean}`n`-th singular value, including the zero tail. -/
theorem norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis
    (T : E →L[𝕜] F) {m : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 E) {μ : Fin m → ℝ}
    (hμ : Antitone μ)
    (he : ∀ i, (LinearMap.adjoint (T : E →ₗ[𝕜] F) ∘ₗ (T : E →ₗ[𝕜] F)) (e i) =
      (μ i : 𝕜) • e i) (n : ℕ) :
    ‖T ∘L (e.spanIndices ↑({i | (i : ℕ) < n} : Finset (Fin m)))ᗮ.subtypeL‖ ≤
      (T : E →ₗ[𝕜] F).singularValues n := by
  let A : E →ₗ[𝕜] F := T
  refine opNorm_le_bound _ (A.singularValues_nonneg n) fun x ↦ ?_
  have hx := e.mem_spanIndices_le_of_mem_orthogonal x.property
  by_cases hn : n < m
  · exact A.norm_apply_le_of_mem_spanIndices_of_adjoint_comp_self_eigenbasis e he
      (A.singularValues_nonneg n) (fun i hi ↦ by
        rw [A.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he ⟨n, hn⟩]
        exact hμ hi) hx
  · have htail : {i : Fin m | n ≤ (i : ℕ)} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_le.mpr (i.isLt.trans_le (le_of_not_gt hn))
    have hx0 : (x : E) = 0 := by
      simpa only [htail, e.spanIndices_eq_span, Set.image_empty, Submodule.span_empty,
        Submodule.mem_bot] using hx
    simp [hx0]

section RangeProjection

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [FiniteDimensional 𝕜 G]

/-- For an isometry {lean}`X`, an operator {lean}`T` has the same singular values after the
projection onto $`\operatorname{range}(X)` as after {lean}`X` itself:
$`T P_{\operatorname{range}(X)} = (T X) X^\dagger` and $`X^\dagger` is the adjoint of an isometry.
-/
theorem singularValues_comp_starProjection_range {X : F →L[𝕜] E}
    (hX : Isometry X) (T : E →L[𝕜] G) :
    ((T ∘L X.range.starProjection : E →L[𝕜] G) : E →ₗ[𝕜] G).singularValues =
      ((T ∘L X : F →L[𝕜] G) : F →ₗ[𝕜] G).singularValues := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  let W : F →ₗᵢ[𝕜] E := ⟨X, AddMonoidHomClass.isometry_iff_norm _ |>.1 hX⟩
  -- The linear map underlying `W` is `X` by construction.
  have hW : W.toLinearMap = X := rfl
  rw [← comp_adjoint_eq_starProjection_range hX, ← comp_assoc, toLinearMap_comp,
    ← adjoint_toLinearMap, ← hW, LinearMap.singularValues_comp_adjoint_linearIsometry]

end RangeProjection

end ContinuousLinearMap
