/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.LinearAlgebra.Matrix.DotProduct
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortBasis
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Hyperbolic
public import TauCeti.Algebra.Lie.Orthogonal.Basic
public import TauCeti.Analysis.SpecialFunctions.Log.Base
import scripts.DocRoles

set_option doc.verso true

/-!
# Dual bases for framed Hermitian spaces, and dyadic profiles in the definite case

For a framed Hermitian space $`V` over a CM field $`E` — the dual-basis apparatus below needs no
definiteness hypothesis on $`V` — and, in the definite case, a full lattice $`L`, the short-basis
theorem
({name (full := TauCeti.FramedHermitianSpace.exists_basis_traceCoords_sq_le_discr_relIndex)}`exists_basis_traceCoords_sq_le_discr_relIndex`)
supplies a basis of $`E^n` by vectors of $`L` whose trace lengths are bounded by a quantity
depending only on $`E`, the rank and the dual index $`[L^v : L \cap L^v]`. This file builds the two
pieces of reduction data that the finite-volume argument reads off such a basis.

* The *dyadic profile*: each basis vector has a length in $`(2^{x i - 1}, 2^{x i}]`
  for an integer $`x(i)`, so rescaling its archimedean coordinates by $`2^{-x i}` lands
  in the closed unit ball of the Euclidean space of archimedean coordinates — a fixed
  compact set, independent of the basis. The exponents satisfy $`\sum_i x(i) \le c` for an
  explicit $`c` built from the short-basis bound. This is the dyadic-profile package of
  adelic reduction theory, expressed through the archimedean coordinates and the vector
  length of the FirstMinimum file in place of a frame length at an adelic matrix.

* The *dual basis*: the basis dual to a rational basis for the Gram form,
  {forward (full := TauCeti.FramedHermitianSpace.formDual)}`formDual`, obtained by inverting
  $`M^{\mathsf{H}} J` for a matrix $`M` of basis vectors, with the columns indexed by a finset
  optionally set to zero ({forward (full := TauCeti.FramedHermitianSpace.formDualOff)}`formDualOff`,
  through the diagonal matrix of the indicator of the complement of the finset). These facts hold
  for _every_ basis and carry no integrality information about the lattice: for every basis $`b` of
  $`E^n`, $`M^{\mathsf{H}} J` has unit determinant
  ({forward (full := TauCeti.FramedHermitianSpace.isUnit_det_star_toMatrix_mul_gram)}`isUnit_det_star_toMatrix_mul_gram`),
  so the dual vectors pair with the columns to the Kronecker delta
  ({forward (full := TauCeti.FramedHermitianSpace.gramForm_col_dualVec)}`gramForm_col_dualVec`); and
  for every matrix the dual vectors lie in the Hermitian dual of the integral span of the columns
  ({forward (full := TauCeti.FramedHermitianSpace.dualVec_mem_gramDual_span)}`dualVec_mem_gramDual_span`;
  for singular $`M^{\mathsf{H}} J` the inverse is zero). That span may be a proper sublattice of
  $`L`, so this is weaker than membership in the dual of $`L`. The predicate
  {forward (full := TauCeti.FramedHermitianSpace.IsNondegenerateIsotropicOn)}`IsNondegenerateIsotropicOn`
  records the two conditions of the source's dual-basis package that are not automatic for the
  discarded finset — unit determinant, and isotropy of the columns indexed by it. The source's
  integrality and boundedness conditions (pairings and frames ranging in fixed finite or compact
  sets) are not part of the predicate defined here.

The definitions {forward (full := TauCeti.FramedHermitianSpace.formDual)}`formDual` and
{forward (full := TauCeti.FramedHermitianSpace.formDualOff)}`formDualOff` and the pairing identity
follow the source's New.formDual and the source's New.formDualOff in
[src/Lib/Adelic/Reduction/FiniteVolume.lean][FiniteVolume] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh), where the form is carried
by an invertible matrix over $`E`; here the form is the Gram matrix of the framed space, a plain
matrix, so {forward (full := TauCeti.FramedHermitianSpace.formDual)}`formDual` is matrix-valued. The
profile statement is the analogue, for one definite space and its lattice, of the source's
compact-profile-bases theorem in the same file: the compact set there is a set of adelic matrices
and the bound on the sum of the profile there is in terms of the module of a determinant; here the
compact set is the closed unit ball of archimedean coordinates and the bound is the explicit
short-basis bound.

[FiniteVolume]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/FiniteVolume.lean
-/

public section

open Matrix Module NumberField

namespace TauCeti.FramedHermitianSpace

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-! ## The dual basis of a rational basis -/

/-- The matrix dual to the basis with columns {lean}`M` for the Gram form of {lean}`V`: the inverse
of $`M^{\mathsf{H}} J`, where {name}`J` is the Gram matrix. When $`M^{\mathsf{H}} J` is invertible,
its columns pair with the columns of {lean}`M` to the Kronecker delta
({forward}`gramForm_col_dualVec`). -/
noncomputable def formDual (M : Matrix ι ι E) : Matrix ι ι E :=
  (star M * V.gram)⁻¹

/-- The defining equation of the dual matrix:
$`\operatorname{formDual}(M) = (M^{\mathsf{H}} J)^{-1}`. -/
theorem formDual_def (M : Matrix ι ι E) : V.formDual M = (star M * V.gram)⁻¹ := by
  simp only [formDual]

/-- The dual basis with the columns indexed by {lean}`t` set to zero: the product of the dual
matrix with the diagonal matrix of the indicator of the complement of {lean}`t`. -/
noncomputable def formDualOff (M : Matrix ι ι E) (t : Finset ι) : Matrix ι ι E :=
  V.formDual M * Matrix.diagonal ((↑t : Set ι)ᶜ.indicator 1)

/-- The defining equation of {name}`formDualOff`: the dual matrix times the diagonal matrix
of the indicator of the complement of {lean}`t`. -/
theorem formDualOff_def (M : Matrix ι ι E) (t : Finset ι) :
    V.formDualOff M t =
      V.formDual M * Matrix.diagonal ((↑t : Set ι)ᶜ.indicator 1) := by
  simp only [formDualOff]

@[simp]
theorem formDualOff_apply (M : Matrix ι ι E) (t : Finset ι) (i j : ι) :
    V.formDualOff M t i j = if j ∈ t then 0 else V.formDual M i j := by
  rw [formDualOff_def, Matrix.mul_diagonal]
  by_cases hj : j ∈ t <;> simp [hj]

/-- The {lean}`j`-th vector of the dual basis: the {lean}`j`-th column of the dual matrix. -/
noncomputable def dualVec (M : Matrix ι ι E) (j : ι) : ι → E :=
  fun i ↦ V.formDual M i j

@[simp]
theorem dualVec_apply (M : Matrix ι ι E) (j k : ι) :
    V.dualVec M j k = V.formDual M k j := by
  simp only [dualVec]

/-- The Gram pairing of the {lean}`i`-th column of {lean}`M` with the {lean}`j`-th dual vector is
the Kronecker delta, provided $`M^{\mathsf{H}} J` has unit determinant. -/
theorem gramForm_col_dualVec (M : Matrix ι ι E) (hM : IsUnit (star M * V.gram).det)
    (i j : ι) :
    V.gramForm (fun k ↦ M k i) (V.dualVec M j) = if i = j then 1 else 0 := by
  have hW : star M * V.gram * V.formDual M = 1 := Matrix.mul_nonsing_inv _ hM
  have hcol : (fun k ↦ M k i) = M.col i := by
    funext k
    rw [Matrix.col_apply']
  have hdv : V.dualVec M j = (V.formDual M).col j := by
    funext k
    rw [dualVec_apply, Matrix.col_apply']
  rw [gramForm_apply, hcol, hdv, ← Matrix.conjTranspose_mul_mul_apply,
    ← Matrix.star_eq_conjTranspose, hW, Matrix.one_apply]

/-- The columns of the truncated dual matrix {lean}`V.formDualOff M t` pair with the
columns of {lean}`M` to zero over the discarded indices {lean}`t` and to the Kronecker delta
off {lean}`t`, provided $`M^{\mathsf{H}} J` has unit determinant: the truncation exactly deletes the
dual vectors indexed by {lean}`t`. -/
theorem gramForm_col_formDualOff (M : Matrix ι ι E) (t : Finset ι)
    (hM : IsUnit (star M * V.gram).det) (i j : ι) :
    V.gramForm (fun k ↦ M k i) (fun k ↦ V.formDualOff M t k j) =
      if j ∈ t then 0 else if i = j then 1 else 0 := by
  by_cases hj : j ∈ t
  · have hzero : (fun k ↦ V.formDualOff M t k j) = 0 := by
      funext k
      simp [hj]
    rw [hzero]
    simp [hj]
  · have hdual : (fun k ↦ V.formDualOff M t k j) = V.dualVec M j := by
      funext k
      simp [hj]
    rw [hdual, V.gramForm_col_dualVec M hM i j]
    by_cases h : i = j <;> simp [h, hj]

/-- The dual vectors of a matrix with $`M^{\mathsf{H}} J` of unit determinant lie in the
Hermitian dual of the integral span of its columns: their pairings with every
integral combination of the columns are integral. -/
private theorem dualVec_mem_gramDual_span_of_isUnit_det (M : Matrix ι ι E)
    (hM : IsUnit (star M * V.gram).det) (j : ι) :
    V.dualVec M j ∈ V.gramDual
      (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i)) := by
  rw [mem_gramDual_iff]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    rw [← V.star_gramForm, V.gramForm_col_dualVec M hM i j]
    by_cases h : i = j
    · simp only [h, ite_true, star_one]
      exact ⟨1, map_one _⟩
    · simp only [h, ite_false, star_zero]
      exact ⟨0, map_zero _⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact add_mem hy hz
  | smul a y _ hy =>
    rw [← algebraMap_smul E a y, map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := hy
    exact ⟨a * b, by rw [map_mul, hb]⟩

/-- The dual vectors of any matrix lie in the Hermitian dual of the integral span
of its columns. When $`M^{\mathsf{H}} J` is singular its inverse is zero, so every dual vector
is zero. -/
theorem dualVec_mem_gramDual_span (M : Matrix ι ι E) (j : ι) :
    V.dualVec M j ∈ V.gramDual
      (Submodule.span (𝓞 E) (Set.range fun i ↦ fun k ↦ M k i)) := by
  by_cases hM : IsUnit (star M * V.gram).det
  · exact V.dualVec_mem_gramDual_span_of_isUnit_det M hM j
  · have hfd : V.formDual M = 0 := by
      rw [formDual_def, Matrix.nonsing_inv_apply_not_isUnit _ hM]
    have hzero : V.dualVec M j = 0 := by
      funext i
      simp [dualVec_apply, hfd]
    rw [hzero]
    exact zero_mem _

/-- The columns of {lean}`M` admit a dual basis for the Gram form of {lean}`V` ($`M^{\mathsf{H}} J`
has unit determinant), and the columns indexed by {lean}`t` span an isotropic subspace for the Gram
form.

This predicate carries no integrality condition. It is the nondegeneracy and isotropy part of the
source's bounded-dual-basis predicate in the source, which also requires the Gram pairings, the
adelic frame and the finite part to range in fixed finite or compact sets. No such boundedness is
asserted here: in rank one with Gram matrix $`1`, the matrix $`M = 1 / N` satisfies this predicate
at {lean}`(∅ : Finset ι)` while its dual vector is $`N`, of arbitrary archimedean length. -/
structure IsNondegenerateIsotropicOn (M : Matrix ι ι E) (t : Finset ι) : Prop where
  /-- $`M^{\mathsf{H}} J` has unit determinant, so the dual vectors pair with the columns of
  {lean}`M` to the Kronecker delta ({name}`gramForm_col_dualVec`). -/
  unit_det : IsUnit (star M * V.gram).det
  /-- The columns indexed by {lean}`t` are pairwise isotropic. -/
  isotropic : ∀ i ∈ t, ∀ j ∈ t, V.gramForm (fun k ↦ M k i) (fun k ↦ M k j) = 0

/-- Any matrix with $`M^{\mathsf{H}} J` of unit determinant satisfies the predicate at the empty
index set: no columns need to be discarded. -/
theorem isNondegenerateIsotropicOn_empty (M : Matrix ι ι E)
    (hM : IsUnit (star M * V.gram).det) :
    V.IsNondegenerateIsotropicOn M ∅ :=
  ⟨hM, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩

open scoped NumberField.AdeleRing in
/-- *The isotropic field at a nonempty index set, when {lean}`p` is nonempty.* In the hyperbolic
space $`H_p`, the identity matrix satisfies the predicate with the whole first summand discarded:
the columns indexed by {name}`Sum.inl` are pairwise isotropic for the hyperbolic Gram matrix
$`\operatorname{JD}(p, E)`, whose {name (full := Sum.inl)}`inl`/{name (full := Sum.inl)}`inl` block
vanishes, and $`\operatorname{JD}(p, E)` has unit determinant (it is its own inverse). So, when
{lean}`p` is nonempty, the predicate has content at a nonempty $`t`, not only at $`\emptyset` as in
{name}`isNondegenerateIsotropicOn_empty`.

The hypotheses {lean}`hc : star c * c = -1` and {lean}`hε : ε + star ε = 1` are exactly the inputs
of {name}`FramedHermitianSpace.hyperbolic`. Such a {lean}`c` is supplied by
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.IntegralAdeleNorm")}`NumberField.IsCMField.exists_star_mul_self_eq_neg_one`
when {lean}`E` contains a primitive fourth and a primitive seventh root of unity, and such an
{lean}`ε` is supplied by
{name (scope := "TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Data")}`TauCeti.WeilData.traceOne`,
from Weil data. The witness is therefore conditional on those existence hypotheses. -/
theorem isNondegenerateIsotropicOn_hyperbolic_inl (p : Type*) [Fintype p] [DecidableEq p]
    {c ε : 𝔸ᶠ[E]} (hc : star c * c = -1) (hε : ε + star ε = 1) :
    (FramedHermitianSpace.hyperbolic p hc hε).IsNondegenerateIsotropicOn 1
      (Finset.univ.image Sum.inl) := by
  refine ⟨?_, ?_⟩
  · rw [FramedHermitianSpace.gram_hyperbolic]
    simpa using (Matrix.isUnit_iff_isUnit_det _).mp
      (LieAlgebra.Orthogonal.isUnit_JD (ι := p) (R := E))
  · intro i hi j hj
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj
    have hcol : ∀ a : p, (fun k ↦ (1 : Matrix (p ⊕ p) (p ⊕ p) E) k (Sum.inl a)) =
        Pi.single (Sum.inl a) 1 := by
      intro a
      funext k
      simp [Pi.single_apply, Matrix.one_apply]
    rw [hcol a, hcol b, FramedHermitianSpace.gramForm_apply,
      FramedHermitianSpace.gram_hyperbolic, Matrix.mulVec_single_one]
    simp [dotProduct, LieAlgebra.Orthogonal.JD, Matrix.fromBlocks_apply₁₁]

/-- For every basis {lean}`b` of $`E^n`, with $`M` its matrix of columns, $`M^{\mathsf{H}} J` has
unit determinant. So every basis has a dual basis for the Gram form ({name}`gramForm_col_dualVec`),
and it satisfies {name}`IsNondegenerateIsotropicOn` at {lean}`(∅ : Finset ι)`. -/
theorem isUnit_det_star_toMatrix_mul_gram (b : Basis ι E (ι → E)) :
    IsUnit (star ((Pi.basisFun E ι).toMatrix b) * V.gram).det := by
  have hdetM : IsUnit ((Pi.basisFun E ι).toMatrix b).det := by
    rw [← Basis.det_apply]
    exact (Pi.basisFun E ι).isUnit_det b
  have hdetStar : IsUnit (star ((Pi.basisFun E ι).toMatrix b)).det := by
    rw [Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
    exact isUnit_star.mpr hdetM
  rw [Matrix.det_mul]
  exact hdetStar.mul ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit_gram)

/-! ### Dyadic profiles -/

/-- *Short basis with dyadic profile.* A full lattice {lean}`L` in a definite Hermitian space has a
basis $`b` over {lean}`E` by vectors of {lean}`L` with squared trace length at most
{lean}`shortBound V L`, together with a dyadic profile $`x : \iota \to \mathbb{Z}` trapping each
vector length: $`2^{x(i) - 1} < \operatorname{vectorLength}_V(b(i)) \le 2^{x(i)}`, so
$`2^{-x(i)} \cdot \operatorname{vectorLength}_V(b(i)) \in (1/2, 1]`, i.e. the rescaled archimedean
coordinates have norm in $`(1 / 2, 1]`, and
$`\sum_i x(i) \le \operatorname{card}(\iota) \cdot \lceil \log_2 \sqrt{2 \cdot \operatorname{shortBound}(V, L)} \rceil`.

The dual basis of $`b` needs no separate statement: it exists for every basis
({name}`isUnit_det_star_toMatrix_mul_gram`, {name}`gramForm_col_dualVec`). -/
theorem exists_short_basis_dyadicProfile
    (V : FramedHermitianSpace E (1 : ι → ℤˣ)) (L : Submodule (𝓞 E) (ι → E))
    [(L.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ (b : Basis ι E (ι → E)) (x : ι → ℤ),
      (∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ V.shortBound L) ∧
      (∀ i, (2 : ℝ) ^ (x i - 1) < V.vectorLength (b i) ∧
        V.vectorLength (b i) ≤ (2 : ℝ) ^ (x i) ∧
        (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i) ≤ 1 ∧
        1 / 2 < (2 : ℝ) ^ (-(x i)) * V.vectorLength (b i)) ∧
      ∑ i, x i ≤ (Fintype.card ι : ℤ) * ⌈Real.logb 2 (Real.sqrt (2 * V.shortBound L))⌉ := by
  -- The short basis, and its vector lengths bounded by `√B / √2`.
  obtain ⟨b, hb⟩ := V.exists_basis_traceCoords_sq_le_discr_relIndex L
  have hb' : ∀ i, b i ∈ L ∧ ‖V.traceCoords (b i)‖ ^ 2 ≤ V.shortBound L :=
    fun i ↦ ⟨(hb i).1, by rw [shortBound_def]; exact (hb i).2⟩
  have hnorm' : ∀ i, Real.sqrt 2 * V.vectorLength (b i) ≤ Real.sqrt (V.shortBound L) := by
    intro i
    rw [← norm_traceCoords]
    exact Real.le_sqrt_of_sq_le (hb' i).2
  -- The dyadic profile: `x i = n i + 1` with `2 ^ n i < ‖b i‖ ≤ 2 ^ (n i + 1)`.
  choose n hn using fun i ↦ exists_mem_Ioc_zpow (V.vectorLength_pos (b.ne_zero i))
    (by norm_num : (1 : ℝ) < 2)
  have hx : ∀ i, (2 : ℝ) ^ (n i) < V.vectorLength (b i) ∧
      V.vectorLength (b i) ≤ (2 : ℝ) ^ (n i + 1) := fun i ↦ hn i
  refine ⟨b, fun i ↦ n i + 1, hb', fun i ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using (hx i).1
  · exact (hx i).2
  · rw [_root_.zpow_neg, inv_mul_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    simpa using (hx i).2
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(n i + 1)) := zpow_pos (by norm_num) _
    have h : -(n i + 1) + n i = -1 := by ring
    have e : (2 : ℝ) ^ (-(n i + 1)) * (2 : ℝ) ^ (n i) = 1 / 2 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), h]
      norm_num
    calc (1 : ℝ) / 2 = (2 : ℝ) ^ (-(n i + 1)) * (2 : ℝ) ^ (n i) := e.symm
      _ < (2 : ℝ) ^ (-(n i + 1)) * V.vectorLength (b i) :=
        mul_lt_mul_of_pos_left (hx i).1 hpos
  -- The profile sum, from the length bound `√(2B) / 2 = √B / √2`.
  · have hv : ∀ i, V.vectorLength (b i) ≤ Real.sqrt (2 * V.shortBound L) / 2 := by
      intro i
      rw [Real.sqrt_mul zero_le_two, le_div_iff₀ two_pos]
      have h := mul_le_mul_of_nonneg_left (hnorm' i) (Real.sqrt_nonneg 2)
      rw [← mul_assoc, Real.mul_self_sqrt zero_le_two] at h
      linarith
    have hsum := Real.sum_le_card_mul_ceil_logb_two_mul (fun i ↦ n i + 1)
      (fun i ↦ by simpa using (hx i).1) hv
    rwa [mul_div_cancel₀ _ two_ne_zero] at hsum

end TauCeti.FramedHermitianSpace
