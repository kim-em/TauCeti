/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.Analysis.InnerProductSpace.SingularValues
import scripts.DocRoles

set_option doc.verso true

/-!
# Finite frames: analysis, synthesis, frame and Gram operators

A finite family $`v : \iota \to E` in an inner product space sits between $`E` and the coefficient
space {forward_lean}`EuclideanSpace 𝕜 ι` through two maps:

* the _analysis map_ $`x \mapsto (\langle v_i, x\rangle)_i`, from $`E` to coefficient space;
* the _synthesis map_ $`a \mapsto \sum_i a_i v_i`, from coefficient space to $`E`.

They are adjoint to each other. Composing them in the two orders gives the _frame operator_
$`x \mapsto \sum_i \langle v_i, x\rangle v_i` on $`E` and the _Gram operator_ on coefficient space,
whose matrix is Mathlib's Gram matrix $`\operatorname{gram}(\mathbb{k}, v)`. Both are positive. They
record the same quadratic data on opposite carriers: the frame operator's form is
$`x \mapsto \sum_i \|\langle v_i, x\rangle\|^2`, and since the two operators are $`A^\dagger A` and
$`A A^\dagger` for the analysis map $`A`, their sorted eigenvalues agree through the smaller
dimension ({name}`LinearMap.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint`).

This turns lower frame bounds into Gram-spectrum bounds and back: the inequality
$`a \|x\|^2 \le \sum_i \|\langle v_i, x\rangle\|^2` for all $`x` holds exactly when the sorted Gram
eigenvalues below $`\operatorname{finrank}(\mathbb{k}, E)` are at least $`a`, provided the family
has at least $`\operatorname{finrank}(\mathbb{k}, E)` members.

For two finite families $`u` and $`v`, analysis by $`u` after synthesis by $`v` is their *overlap
operator*, whose matrix is $`(\langle u_i, v_j\rangle)_{ij}`; on the diagonal it is the Gram
operator.

A _Parseval frame_ is a family whose frame operator is the identity. Its analysis map is an isometry
and its synthesis map a contraction. A weighted decomposition
$`\sum_i c_i \langle u_i, x\rangle u_i = x` with nonnegative weights, such as the contact-point
decomposition of John's theorem, makes $`\sqrt{c}_i \cdot u_i` a Parseval frame, which gives the
synthesis bound $`\|\sum_i c_i b_i u_i\| \le (\sum_i c_i \|b_i\|^2)^{1/2}`.

The definitions and the algebraic identities need no finiteness of $`E`. The comparisons with
adjoints need completeness (bounded-map forms) or finite dimension (linear-map forms), and those
with eigenvalues assume $`E` finite-dimensional.

## Main declarations

* {forward}`TauCeti.analysisMap`, {forward}`TauCeti.synthesisMap`: the analysis and synthesis maps
  of a family.
* {forward}`TauCeti.inner_synthesisMap_left`, {forward}`TauCeti.adjoint_analysisMap`: synthesis is
  the adjoint of analysis.
* {forward}`TauCeti.linearIndependent_iff_injective_synthesisMap`: synthesis is injective exactly
  for a linearly independent family.
* {forward}`TauCeti.bijective_synthesisMap`: synthesis is bijective for a linearly independent
  spanning family.
* {forward}`TauCeti.bilinearComp_synthesisMap_eq_sum`: a bilinear form read through synthesis,
  expanded in coordinates.
* {forward}`TauCeti.frameOperator`, {forward}`TauCeti.gramOperator`: the frame and Gram operators.
* {forward}`TauCeti.gramOperator_eq_toEuclideanLin_gram`: the Gram operator is the Gram matrix
  acting on coefficient space.
* {forward}`Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator`: $`A \cdot A^{H}` represents
  the frame operator of the columns of $`A`.
* {forward}`TauCeti.frameOperator_eq_id_iff_sum_mul_conj`: a family of coordinate vectors is a
  Parseval frame exactly when its coordinates satisfy
  $`\sum_j v(j)(x) \cdot \operatorname{conj}(v(j)(y)) = \delta_{x y}`.
* {forward}`ContinuousLinearMap.frameOperator_comp`, {forward}`LinearMap.frameOperator_comp`:
  applying a map $`G` to the family transports its frame operator to $`G S G^\dagger`.
* {forward}`TauCeti.overlapOperator`: the overlap operator
  $`a \mapsto (\langle u_i, \sum_j a_j v_j\rangle)_i` of two families, with matrix
  $`(\langle u_i, v_j\rangle)_{ij}` ({forward}`TauCeti.overlapOperator_eq_toEuclideanLin`); swapping
  the families gives the adjoint ({forward}`TauCeti.adjoint_overlapOperator`), and it is
  $`S_u^\dagger S_v` ({forward}`TauCeti.adjoint_synthesisMap_comp_synthesisMap`).
* {forward}`TauCeti.isPositive_frameOperator`, {forward}`TauCeti.isPositive_gramOperator`: both are
  positive.
* {forward}`OrthonormalBasis.frameOperator_eq_id`: an orthonormal basis has the identity as frame
  operator.
* {forward}`TauCeti.exists_orthonormalBasis_of_frameOperator_eq_id`: a unit-norm Parseval frame is
  an orthonormal basis with the same vectors.
* {forward}`OrthonormalBasis.synthesisMap_eq_repr_symm`: the synthesis map of an orthonormal basis
  is the inverse of its coordinate map.
* {forward}`TauCeti.norm_analysisMap_sq`:
  $`\|\operatorname{analysis}(x)\|^2 = \sum_i \|\langle v_i, x\rangle\|^2`.
* {forward}`TauCeti.norm_analysisMap_of_frameOperator_eq_id`,
  {forward}`TauCeti.norm_synthesisMap_le_of_frameOperator_eq_id`: for a Parseval frame, analysis is
  an isometry and synthesis a contraction.
* {forward}`TauCeti.frameOperator_sqrt_smul_eq_id`: a weighted decomposition of the identity gives a
  Parseval frame.
* {forward}`TauCeti.norm_sum_mul_smul_le_sqrt`, {forward}`TauCeti.norm_sum_mul_smul_le_sqrt_mul`:
  the resulting bounds on weighted combinations.
* {forward}`TauCeti.eigenvalues_frameOperator_eq_eigenvalues_gramOperator`: the two sorted spectra
  agree through the smaller dimension.
* {forward}`TauCeti.le_eigenvalues_gramOperator`: a lower frame bound $`a` bounds the Gram
  eigenvalues below $`\operatorname{finrank}(\mathbb{k}, E)` from below by $`a`.
* {forward}`TauCeti.mul_norm_sq_le_sum_norm_inner_sq_of_le_eigenvalues_gramOperator`: conversely,
  such a Gram-spectrum bound gives the lower frame bound when the family has at least
  $`\operatorname{finrank}(\mathbb{k}, E)` members.

## References

* O. Christensen, _An Introduction to Frames and Riesz Bases_, second edition, Birkhäuser, 2016,
  Chapter 1 (frames in finite-dimensional inner product spaces, the frame operator and the
  Gram matrix).
-/

public section

open Module (finrank)
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-! ### Analysis and synthesis -/

variable (𝕜) in
/-- The analysis map $`x \mapsto (\langle v_i, x\rangle)_i` of a finite family {lean}`v`, from the
ambient space to coefficient space. -/
noncomputable def analysisMap (v : ι → E) : E →ₗ[𝕜] EuclideanSpace 𝕜 ι where
  toFun x := WithLp.toLp 2 fun i ↦ ⟪v i, x⟫_𝕜
  map_add' x y := by ext i; simp [inner_add_right]
  map_smul' c x := by ext i; simp [inner_smul_right]

variable (𝕜) in
/-- The synthesis map $`a \mapsto \sum_i a_i v_i` of a finite family {lean}`v`, from coefficient
space to the ambient space. -/
noncomputable def synthesisMap (v : ι → E) : EuclideanSpace 𝕜 ι →ₗ[𝕜] E :=
  Fintype.linearCombination 𝕜 v ∘ₗ (WithLp.linearEquiv 2 𝕜 (ι → 𝕜)).toLinearMap

/-- The range of synthesis is the span of the finite family. -/
theorem range_synthesisMap (v : ι → E) :
    LinearMap.range (synthesisMap 𝕜 v) = Submodule.span 𝕜 (Set.range v) := by
  rw [synthesisMap, LinearEquiv.range_comp, Fintype.range_linearCombination]

omit [Fintype ι] in
@[simp]
theorem analysisMap_apply (v : ι → E) (x : E) (i : ι) : analysisMap 𝕜 v x i = ⟪v i, x⟫_𝕜 :=
  (rfl)

@[simp]
theorem synthesisMap_apply (v : ι → E) (a : EuclideanSpace 𝕜 ι) :
    synthesisMap 𝕜 v a = ∑ i, a i • v i := by
  simp [synthesisMap, Fintype.linearCombination_apply]

/-- A finite family is linearly independent exactly when its synthesis map is injective. -/
theorem linearIndependent_iff_injective_synthesisMap (v : ι → E) :
    LinearIndependent 𝕜 v ↔ Function.Injective (synthesisMap 𝕜 v) := by
  rw [linearIndependent_iff_injective_fintypeLinearCombination, synthesisMap, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, EquivLike.injective_comp]

theorem synthesisMap_single [DecidableEq ι] (v : ι → E) (i : ι) (c : 𝕜) :
    synthesisMap 𝕜 v (EuclideanSpace.single i c) = c • v i := by
  simp

/-- The synthesis map of a linearly independent family spanning the space is bijective. -/
theorem bijective_synthesisMap {v : ι → E} (hv : LinearIndependent 𝕜 v)
    (hsp : ⊤ ≤ Submodule.span 𝕜 (Set.range v)) : Function.Bijective (synthesisMap 𝕜 v) :=
  ⟨(linearIndependent_iff_injective_synthesisMap v).mp hv,
    LinearMap.range_eq_top.mp ((range_synthesisMap v).trans (top_unique hsp))⟩

/-- A bilinear form read through the synthesis map of a family is the sum of its values on pairs
of members of the family times the elementary bilinear forms. -/
theorem bilinearComp_synthesisMap_eq_sum (Q : E →L[𝕜] E →L[𝕜] 𝕜) (v : ι → E) :
    Q.bilinearComp (synthesisMap 𝕜 v).toContinuousLinearMap
        (synthesisMap 𝕜 v).toContinuousLinearMap =
      ∑ i, ∑ j, Q (v i) (v j) •
        (EuclideanSpace.proj i : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜).smulRight
          (EuclideanSpace.proj j : EuclideanSpace 𝕜 ι →L[𝕜] 𝕜) := by
  ext u w
  simp only [LinearMap.coe_toContinuousLinearMap', synthesisMap_apply,
    ContinuousLinearMap.bilinearComp_apply, map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Finset.mul_sum,
    ContinuousLinearMap.smulRight_apply, PiLp.proj_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The synthesis map is adjoint to the analysis map:
$`\langle \sum_i a_i v_i, x\rangle = \langle a, (\langle v_i, x\rangle)_i\rangle`. -/
theorem inner_synthesisMap_left (v : ι → E) (a : EuclideanSpace 𝕜 ι) (x : E) :
    ⟪synthesisMap 𝕜 v a, x⟫_𝕜 = ⟪a, analysisMap 𝕜 v x⟫_𝕜 := by
  simp [sum_inner, inner_smul_left, PiLp.inner_apply, mul_comm]

/-- $`\|\operatorname{analysis}(x)\|^2 = \sum_i \|\langle v_i, x\rangle\|^2`. -/
theorem norm_analysisMap_sq (v : ι → E) (x : E) :
    ‖analysisMap 𝕜 v x‖ ^ 2 = ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

/-! ### The frame and Gram operators -/

variable (𝕜) in
/-- The frame operator $`x \mapsto \sum_i \langle v_i, x\rangle v_i` of a finite family: synthesis
after analysis. -/
noncomputable def frameOperator (v : ι → E) : E →ₗ[𝕜] E :=
  synthesisMap 𝕜 v ∘ₗ analysisMap 𝕜 v

variable (𝕜) in
/-- The Gram operator of a finite family on coefficient space: analysis after synthesis. Its matrix
is the Gram matrix {lean}`Matrix.gram 𝕜 v` ({forward}`TauCeti.gramOperator_eq_toEuclideanLin_gram`).
-/
noncomputable def gramOperator (v : ι → E) : EuclideanSpace 𝕜 ι →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  analysisMap 𝕜 v ∘ₗ synthesisMap 𝕜 v

theorem frameOperator_def (v : ι → E) :
    frameOperator 𝕜 v = synthesisMap 𝕜 v ∘ₗ analysisMap 𝕜 v :=
  (rfl)

theorem gramOperator_def (v : ι → E) :
    gramOperator 𝕜 v = analysisMap 𝕜 v ∘ₗ synthesisMap 𝕜 v :=
  (rfl)

@[simp]
theorem frameOperator_apply (v : ι → E) (x : E) :
    frameOperator 𝕜 v x = ∑ i, ⟪v i, x⟫_𝕜 • v i := by
  simp [frameOperator_def]

/-- The frame operator of the concatenation is the sum of the two frame operators. -/
@[simp] theorem frameOperator_sum_elim {κ : Type*} [Fintype κ] (u : ι → E) (v : κ → E) :
    frameOperator 𝕜 (Sum.elim u v) = frameOperator 𝕜 u + frameOperator 𝕜 v := by
  ext x
  simp [Fintype.sum_sum_type]

/-- Indexing each vector by a second, independent index repeats its contribution to the
frame operator once per element of that index type. -/
@[simp] theorem frameOperator_comp_snd (u : ι → E) (κ : Type*) [Fintype κ] :
    frameOperator 𝕜 (u ∘ (Prod.snd : κ × ι → ι)) = Fintype.card κ • frameOperator 𝕜 u := by
  ext x
  simp [Fintype.sum_prod_type, Finset.smul_sum, smul_comm (Fintype.card κ)]

@[simp]
theorem gramOperator_apply (v : ι → E) (a : EuclideanSpace 𝕜 ι) (i : ι) :
    gramOperator 𝕜 v a i = ∑ j, ⟪v i, v j⟫_𝕜 * a j := by
  simp [gramOperator_def, mul_comm]

/-- The Gram operator is the Gram matrix {lean}`Matrix.gram 𝕜 v` acting on coefficient space. -/
theorem gramOperator_eq_toEuclideanLin_gram [DecidableEq ι] (v : ι → E) :
    gramOperator 𝕜 v = Matrix.toEuclideanLin (Matrix.gram 𝕜 v) := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.gram_apply]

open scoped Matrix in
/-- The frame operator of the columns of {lean}`A` is represented by {lean}`A * Aᴴ` in the standard
orthonormal basis. -/
theorem _root_.Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n 𝕜) :
    (A * Aᴴ).toEuclideanLin = frameOperator 𝕜 (fun j ↦ WithLp.toLp 2 (A.col j)) := by
  ext x i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, frameOperator_apply, PiLp.inner_apply, RCLike.inner_apply',
    RCLike.star_def, WithLp.ofLp_sum, WithLp.ofLp_smul, PiLp.toLp_apply, Finset.sum_apply,
    Pi.smul_apply, Matrix.col_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_comm (A i _)]

open scoped ComplexConjugate in
/-- A finite family in {lean}`EuclideanSpace 𝕜 m` is a Parseval frame exactly when its coordinates
satisfy $`\sum_j v(j)(x) \cdot \operatorname{conj}(v(j)(y)) = \delta_{x y}`. -/
theorem frameOperator_eq_id_iff_sum_mul_conj {m : Type*} [Fintype m] [DecidableEq m]
    {v : ι → EuclideanSpace 𝕜 m} :
    frameOperator 𝕜 v = LinearMap.id ↔
      ∀ x y, ∑ j, v j x * conj (v j y) = if x = y then 1 else 0 := by
  let A : Matrix m ι 𝕜 := Matrix.of fun x j ↦ v j x
  -- Write `v` as the columns of `A`, to use the matrix form of the frame operator.
  have hv : v = fun j ↦ WithLp.toLp 2 (A.col j) := by
    funext j
    ext x
    simp only [A, Matrix.col_apply, Matrix.of_apply]
  rw [hv, ← Matrix.toEuclideanLin_mul_conjTranspose_eq_frameOperator, ← Matrix.toLpLin_one,
    (Matrix.toEuclideanLin (𝕜 := 𝕜)).injective.eq_iff, ← Matrix.ext_iff]
  simp [A, Matrix.mul_apply, Matrix.one_apply]

/-- The sesquilinear form of the frame operator is the inner product of analysis
coefficients. -/
theorem inner_frameOperator_left (v : ι → E) (x y : E) :
    ⟪frameOperator 𝕜 v x, y⟫_𝕜 = ⟪analysisMap 𝕜 v x, analysisMap 𝕜 v y⟫_𝕜 := by
  rw [frameOperator_def, LinearMap.comp_apply, inner_synthesisMap_left]

/-- The sesquilinear form of the Gram operator is the inner product of the synthesized
vectors. -/
theorem inner_gramOperator_right (v : ι → E) (a b : EuclideanSpace 𝕜 ι) :
    ⟪a, gramOperator 𝕜 v b⟫_𝕜 = ⟪synthesisMap 𝕜 v a, synthesisMap 𝕜 v b⟫_𝕜 :=
  (inner_synthesisMap_left v a _).symm

/-- The quadratic form of the frame operator is $`x \mapsto \sum_i \|\langle v_i, x\rangle\|^2`. -/
theorem re_inner_frameOperator_apply_self (v : ι → E) (x : E) :
    RCLike.re ⟪frameOperator 𝕜 v x, x⟫_𝕜 = ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [inner_frameOperator_left, inner_self_eq_norm_sq, norm_analysisMap_sq]

/-- The frame operator is symmetric. -/
theorem isSymmetric_frameOperator (v : ι → E) : (frameOperator 𝕜 v).IsSymmetric := fun x y ↦ by
  rw [inner_frameOperator_left, ← inner_conj_symm x, inner_frameOperator_left, inner_conj_symm]

/-- The frame operator is positive. -/
theorem isPositive_frameOperator (v : ι → E) : (frameOperator 𝕜 v).IsPositive :=
  ⟨isSymmetric_frameOperator v, fun x ↦ by
    rw [re_inner_frameOperator_apply_self]
    positivity⟩

/-- The Gram operator is positive. -/
theorem isPositive_gramOperator (v : ι → E) : (gramOperator 𝕜 v).IsPositive := by
  classical
  rw [gramOperator_eq_toEuclideanLin_gram, Matrix.isPositive_toEuclideanLin_iff]
  exact Matrix.posSemidef_gram 𝕜 v

/-- The Gram operator is symmetric. -/
theorem isSymmetric_gramOperator (v : ι → E) : (gramOperator 𝕜 v).IsSymmetric :=
  (isPositive_gramOperator v).isSymmetric

/-! ### Transport of frame operators along maps -/

section Transport

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- Applying a bounded map {lean}`G` between Hilbert spaces to the vectors of a family transports
its frame operator to $`G S G^\dagger`. The family need not be tight or span the source.

This is the frame expansion in the source's comparison-operator expansion lemma in
[grh/src/New/OneLift/LiftVolumeHeight.lean][LiftVolumeHeight] of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at
[72fead102f663d5c7a407964a13dc0cf9d977207][grhlean-72fead1].

[LiftVolumeHeight]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/OneLift/LiftVolumeHeight.lean
[grhlean-72fead1]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207
-/
theorem _root_.ContinuousLinearMap.frameOperator_comp [CompleteSpace E] [CompleteSpace F]
    (G : E →L[𝕜] F) (v : ι → E) :
    frameOperator 𝕜 (G ∘ v) =
      G.toLinearMap ∘ₗ frameOperator 𝕜 v ∘ₗ (ContinuousLinearMap.adjoint G).toLinearMap := by
  ext x
  simp [frameOperator_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Applying a linear map {lean}`G` between finite-dimensional spaces to the vectors of a family
transports its frame operator to $`G S G^\dagger`. -/
theorem _root_.LinearMap.frameOperator_comp [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (G : E →ₗ[𝕜] F) (v : ι → E) :
    frameOperator 𝕜 (G ∘ v) = G ∘ₗ frameOperator 𝕜 v ∘ₗ G.adjoint := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have := FiniteDimensional.completeSpace 𝕜 F
  rw [LinearMap.adjoint_eq_toCLM_adjoint]
  simpa using G.toContinuousLinearMap.frameOperator_comp v

end Transport

/-! ### The overlap operator of two families -/

section Overlap

variable {κ : Type*} [Fintype κ]

variable (𝕜) in
omit [Fintype ι] in
/-- The overlap operator of finite families $`u : \iota \to E` and $`v : \kappa \to E`: analysis by
{lean}`u` after synthesis by {lean}`v`, with matrix $`(\langle u_i, v_j\rangle)_{ij}`
({forward}`TauCeti.overlapOperator_eq_toEuclideanLin`). On the diagonal it is the Gram operator
({forward}`TauCeti.overlapOperator_self`). -/
noncomputable def overlapOperator (u : ι → E) (v : κ → E) :
    EuclideanSpace 𝕜 κ →ₗ[𝕜] EuclideanSpace 𝕜 ι :=
  analysisMap 𝕜 u ∘ₗ synthesisMap 𝕜 v

omit [Fintype ι] in
theorem overlapOperator_def (u : ι → E) (v : κ → E) :
    overlapOperator 𝕜 u v = analysisMap 𝕜 u ∘ₗ synthesisMap 𝕜 v :=
  (rfl)

omit [Fintype ι] in
/-- The {lean}`i`-th coordinate of the overlap operator applied to {lean}`a` is
$`\sum_j \langle u_i, v_j\rangle a_j`, the matrix $`(\langle u_i, v_j\rangle)_{ij}` acting on the
coefficients {lean}`a`. -/
@[simp]
theorem overlapOperator_apply (u : ι → E) (v : κ → E) (a : EuclideanSpace 𝕜 κ) (i : ι) :
    overlapOperator 𝕜 u v a i = ∑ j, ⟪u i, v j⟫_𝕜 * a j := by
  simp [overlapOperator_def, mul_comm]

omit [Fintype ι] in
/-- The overlap operator sends the {lean}`j`-th coordinate vector, scaled by {lean}`c`, to {lean}`c`
times the coefficients $`(\langle u_i, v_j\rangle)_i` of $`v_j`. -/
@[simp]
theorem overlapOperator_single [DecidableEq κ] (u : ι → E) (v : κ → E) (j : κ) (c : 𝕜) :
    overlapOperator 𝕜 u v (EuclideanSpace.single j c) = c • analysisMap 𝕜 u (v j) := by
  rw [overlapOperator_def, LinearMap.comp_apply, synthesisMap_single, map_smul]

omit [Fintype ι] in
/-- The overlap operator is the matrix $`(\langle u_i, v_j\rangle)_{ij}` acting on coefficient
space. -/
theorem overlapOperator_eq_toEuclideanLin [DecidableEq κ] (u : ι → E) (v : κ → E) :
    overlapOperator 𝕜 u v = Matrix.toEuclideanLin (Matrix.of fun i j ↦ ⟪u i, v j⟫_𝕜) := by
  ext a i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The overlap operator of a family with itself is its Gram operator. -/
@[simp]
theorem overlapOperator_self (v : ι → E) : overlapOperator 𝕜 v v = gramOperator 𝕜 v := by
  rw [overlapOperator_def, gramOperator_def]

/-- The overlap operators in the two orders are adjoint to each other:
$`\langle O_{v,u}(b), a\rangle = \langle b, O_{u,v}(a)\rangle`. -/
theorem inner_overlapOperator_left (u : ι → E) (v : κ → E) (b : EuclideanSpace 𝕜 ι)
    (a : EuclideanSpace 𝕜 κ) :
    ⟪overlapOperator 𝕜 v u b, a⟫_𝕜 = ⟪b, overlapOperator 𝕜 u v a⟫_𝕜 := by
  rw [overlapOperator_def, overlapOperator_def, LinearMap.comp_apply, LinearMap.comp_apply,
    ← inner_synthesisMap_left u b, ← inner_conj_symm (synthesisMap 𝕜 u b),
    inner_synthesisMap_left v a, inner_conj_symm]

/-- Swapping the two families gives the adjoint overlap operator. -/
@[simp]
theorem adjoint_overlapOperator (u : ι → E) (v : κ → E) :
    LinearMap.adjoint (overlapOperator 𝕜 u v) = overlapOperator 𝕜 v u :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (inner_overlapOperator_left u v)).symm

end Overlap

/-! ### Parseval frames -/

/-- A finite Parseval frame of unit vectors is an orthonormal basis with the same vectors. -/
theorem exists_orthonormalBasis_of_frameOperator_eq_id {v : ι → E} (hv : ∀ i, ‖v i‖ = 1)
    (hframe : frameOperator 𝕜 v = LinearMap.id) : ∃ b : OrthonormalBasis ι 𝕜 E, ⇑b = v := by
  classical
  have hon : Orthonormal 𝕜 v := by
    refine ⟨hv, fun i j hij ↦ ?_⟩
    -- The diagonal term accounts for the whole Parseval sum at `v j`.
    have hsq := (re_inner_frameOperator_apply_self (𝕜 := 𝕜) v (v j)).symm
    rw [hframe, LinearMap.id_apply, inner_self_eq_norm_sq, hv j, one_pow] at hsq
    have hdiag : ‖⟪v j, v j⟫_𝕜‖ ^ 2 = 1 := by
      rw [inner_self_eq_one_of_norm_eq_one (hv j), norm_one, one_pow]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), hdiag, add_eq_right] at hsq
    exact norm_eq_zero.mp ((Finset.sum_sq_eq_zero_iff _ _).mp hsq i
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
  have hspan : ⊤ ≤ Submodule.span 𝕜 (Set.range v) := by
    rw [← range_synthesisMap]
    calc
      ⊤ = LinearMap.range (frameOperator 𝕜 v) := by simp [hframe]
      _ ≤ _ := by
        rw [frameOperator_def]
        exact LinearMap.range_comp_le_range _ _
  exact ⟨OrthonormalBasis.mk hon hspan, OrthonormalBasis.coe_mk _ _⟩

/-- A family whose frame operator is the identity, a _Parseval frame_, has an isometric analysis
map: $`\|(\langle v_i, x\rangle)_i\| = \|x\|`. -/
theorem norm_analysisMap_of_frameOperator_eq_id {v : ι → E}
    (hv : frameOperator 𝕜 v = LinearMap.id) (x : E) : ‖analysisMap 𝕜 v x‖ = ‖x‖ := by
  have h := re_inner_frameOperator_apply_self (𝕜 := 𝕜) v x
  rw [hv, LinearMap.id_apply, inner_self_eq_norm_sq, ← norm_analysisMap_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h.symm

/-- The synthesis map of a Parseval frame is a contraction: $`\|\sum_i a_i v_i\| \le \|a\|`. -/
theorem norm_synthesisMap_le_of_frameOperator_eq_id {v : ι → E}
    (hv : frameOperator 𝕜 v = LinearMap.id) (a : EuclideanSpace 𝕜 ι) :
    ‖synthesisMap 𝕜 v a‖ ≤ ‖a‖ := by
  set y := synthesisMap 𝕜 v a
  have h : ‖y‖ ^ 2 ≤ ‖a‖ * ‖y‖ :=
    calc ‖y‖ ^ 2 = RCLike.re ⟪y, y⟫_𝕜 := (inner_self_eq_norm_sq y).symm
      _ = RCLike.re ⟪a, analysisMap 𝕜 v y⟫_𝕜 := by rw [inner_synthesisMap_left]
      _ ≤ ‖a‖ * ‖analysisMap 𝕜 v y‖ := (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ = ‖a‖ * ‖y‖ := by rw [norm_analysisMap_of_frameOperator_eq_id hv]
  nlinarith [norm_nonneg y, norm_nonneg a]

/-- A decomposition $`\sum_i c_i \langle u_i, x\rangle u_i = x` of every vector, with nonnegative
weights $`c_i`, makes the rescaled family $`\sqrt{c}_i \cdot u_i` a Parseval frame. -/
theorem frameOperator_sqrt_smul_eq_id {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) :
    frameOperator 𝕜 (fun i ↦ (√(c i) : 𝕜) • u i) = LinearMap.id := by
  ext x
  rw [frameOperator_apply, LinearMap.id_apply]
  conv_rhs => rw [← h x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_ofReal, smul_smul, smul_smul, mul_right_comm,
    ← RCLike.ofReal_mul, Real.mul_self_sqrt (hc i)]

/-- *Synthesis bound for a weighted Parseval decomposition.* If
$`\sum_i c_i \langle u_i, x\rangle u_i = x` for every $`x`, with nonnegative weights $`c_i`, then
$`\|\sum_i c_i b_i u_i\| \le (\sum_i c_i \|b_i\|^2)^{1/2}` for all coefficients $`b_i`. -/
theorem norm_sum_mul_smul_le_sqrt {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) (b : ι → 𝕜) :
    ‖∑ i, ((c i : 𝕜) * b i) • u i‖ ≤ √(∑ i, c i * ‖b i‖ ^ 2) := by
  have hS := norm_synthesisMap_le_of_frameOperator_eq_id (frameOperator_sqrt_smul_eq_id hc h)
    (WithLp.toLp 2 fun i ↦ (√(c i) : 𝕜) * b i)
  convert hS using 2
  · rw [synthesisMap_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.toLp_apply, smul_smul, mul_right_comm, ← RCLike.ofReal_mul,
      Real.mul_self_sqrt (hc i)]
  · rw [EuclideanSpace.norm_eq]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [PiLp.toLp_apply, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (hc i)]

/-- If $`\sum_i c_i \langle u_i, x\rangle u_i = x` for every $`x`, with nonnegative weights $`c_i`,
then combinations with coefficients of norm at most {lean}`B` satisfy
$`\|\sum_i c_i b_i u_i\| \le \sqrt{\sum_i c_i} \, B`. -/
theorem norm_sum_mul_smul_le_sqrt_mul {u : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ x, ∑ i, (c i : 𝕜) • ⟪u i, x⟫_𝕜 • u i = x) {b : ι → 𝕜} {B : ℝ}
    (hb : ∀ i, ‖b i‖ ≤ B) : ‖∑ i, ((c i : 𝕜) * b i) • u i‖ ≤ √(∑ i, c i) * B := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb i₀)
  refine (norm_sum_mul_smul_le_sqrt hc h b).trans ?_
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Finset.sum_nonneg fun i _ ↦ hc i), Finset.sum_mul]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hb i) 2) (hc i))

/-! ### Adjoints in finite dimension -/

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

/-- The adjoint of the analysis map is the synthesis map. -/
@[simp]
theorem adjoint_analysisMap (v : ι → E) :
    LinearMap.adjoint (analysisMap 𝕜 v) = synthesisMap 𝕜 v :=
  ((LinearMap.eq_adjoint_iff _ _).mpr (inner_synthesisMap_left v)).symm

/-- The adjoint of the synthesis map is the analysis map. -/
@[simp]
theorem adjoint_synthesisMap (v : ι → E) :
    LinearMap.adjoint (synthesisMap 𝕜 v) = analysisMap 𝕜 v := by
  rw [← adjoint_analysisMap, LinearMap.adjoint_adjoint]

/-- The frame operator is the source Gram operator $`A^\dagger A` of the analysis map $`A`. -/
theorem frameOperator_eq_adjoint_comp_self (v : ι → E) :
    frameOperator 𝕜 v = LinearMap.adjoint (analysisMap 𝕜 v) ∘ₗ analysisMap 𝕜 v := by
  rw [adjoint_analysisMap, frameOperator_def]

/-- The Gram operator is the target Gram operator $`A A^\dagger` of the analysis map $`A`. -/
theorem gramOperator_eq_self_comp_adjoint (v : ι → E) :
    gramOperator 𝕜 v = analysisMap 𝕜 v ∘ₗ LinearMap.adjoint (analysisMap 𝕜 v) := by
  rw [adjoint_analysisMap, gramOperator_def]

/-- In a finite-dimensional space the overlap operator is $`S_u^\dagger S_v` for the synthesis maps
$`S_u` and $`S_v`; for orthonormal families these are the coordinate isometries
{name (scope := "TauCeti.Analysis.InnerProductSpace.Orthonormal.Family")}`Orthonormal.synthesisMapIsometry`.
-/
theorem adjoint_synthesisMap_comp_synthesisMap {κ : Type*} [Fintype κ] (u : ι → E) (v : κ → E) :
    LinearMap.adjoint (synthesisMap 𝕜 u) ∘ₗ synthesisMap 𝕜 v = overlapOperator 𝕜 u v := by
  rw [adjoint_synthesisMap, overlapOperator_def]

/-! ### Frame bounds and the Gram spectrum -/

/-- The sorted eigenvalues of the frame operator and of the Gram operator agree at every index
below both {lean}`finrank 𝕜 E` and the size of the family. -/
theorem eigenvalues_frameOperator_eq_eigenvalues_gramOperator (v : ι → E) {d m : ℕ}
    (hd : finrank 𝕜 E = d) (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) {i : ℕ} (hid : i < d)
    (him : i < m) :
    (isSymmetric_frameOperator v).eigenvalues hd ⟨i, hid⟩ =
      (isSymmetric_gramOperator v).eigenvalues hm ⟨i, him⟩ := by
  rw [LinearMap.IsSymmetric.eigenvalues_congr (frameOperator_eq_adjoint_comp_self v) _
      (analysisMap 𝕜 v).isSymmetric_adjoint_comp_self hd,
    LinearMap.IsSymmetric.eigenvalues_congr (gramOperator_eq_self_comp_adjoint v) _
      (analysisMap 𝕜 v).isSymmetric_self_comp_adjoint hm]
  exact (analysisMap 𝕜 v).eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint hd hm
    hid him

/-- *Gram spectrum from a lower frame bound.* If $`a \|x\|^2 \le \sum_i \|\langle v_i, x\rangle\|^2`
for every $`x`, then every sorted eigenvalue of the Gram operator whose index is below
{lean}`finrank 𝕜 E` is at least {lean}`a`. -/
theorem le_eigenvalues_gramOperator (v : ι → E) {a : ℝ}
    (h : ∀ x, a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2) {m : ℕ}
    (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) (i : Fin m) (hi : (i : ℕ) < finrank 𝕜 E) :
    a ≤ (isSymmetric_gramOperator v).eigenvalues hm i := by
  have hS := isSymmetric_frameOperator (𝕜 := 𝕜) v
  rw [← eigenvalues_frameOperator_eq_eigenvalues_gramOperator v rfl hm hi i.isLt]
  -- Evaluate the frame form at the unit eigenvector belonging to the `i`-th eigenvalue.
  set e := hS.eigenvectorBasis rfl ⟨i, hi⟩
  have he : RCLike.re ⟪frameOperator 𝕜 v e, e⟫_𝕜 = hS.eigenvalues rfl ⟨i, hi⟩ := by
    rw [hS.apply_eigenvectorBasis, inner_smul_left, RCLike.conj_ofReal,
      inner_self_eq_norm_sq_to_K, (hS.eigenvectorBasis rfl).orthonormal.1]
    simp
  have hfe := h e
  rwa [(hS.eigenvectorBasis rfl).orthonormal.1 ⟨i, hi⟩, one_pow, mul_one,
    ← re_inner_frameOperator_apply_self, he] at hfe

/-- *Lower frame bound from the Gram spectrum.* If the family has at least {lean}`finrank 𝕜 E`
members and the sorted Gram eigenvalues below index {lean}`finrank 𝕜 E` are at least {lean}`a`, then
$`a \|x\|^2 \le \sum_i \|\langle v_i, x\rangle\|^2` for every {lean}`x`. -/
theorem mul_norm_sq_le_sum_norm_inner_sq_of_le_eigenvalues_gramOperator (v : ι → E) {a : ℝ} {m : ℕ}
    (hm : finrank 𝕜 (EuclideanSpace 𝕜 ι) = m) (hdm : finrank 𝕜 E ≤ m)
    (h : ∀ i : Fin m, (i : ℕ) < finrank 𝕜 E → a ≤ (isSymmetric_gramOperator v).eigenvalues hm i)
    (x : E) :
    a * ‖x‖ ^ 2 ≤ ∑ i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have hS := isSymmetric_frameOperator (𝕜 := 𝕜) v
  rw [← re_inner_frameOperator_apply_self]
  refine hS.le_re_inner_apply_self_of_mem_spanIndices rfl (s := Set.univ) (fun k _ ↦ ?_)
    ((hS.eigenvectorBasis rfl).mem_spanIndices_iff.mpr fun i hi ↦ (hi (Set.mem_univ i)).elim)
  rw [eigenvalues_frameOperator_eq_eigenvalues_gramOperator v rfl hm k.isLt
    (k.isLt.trans_le hdm)]
  exact h ⟨k, k.isLt.trans_le hdm⟩ k.isLt

end FiniteDimensional

end TauCeti

/-! ### Orthonormal bases -/

namespace OrthonormalBasis

open TauCeti

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]

/-- The analysis map of an orthonormal basis is its coordinate map {lean}`b.repr`. -/
@[simp]
theorem analysisMap_eq_repr (b : OrthonormalBasis ι 𝕜 E) :
    analysisMap 𝕜 b = b.repr.toLinearMap := by
  ext x i
  simp [OrthonormalBasis.repr_apply_apply]

/-- The synthesis map of an orthonormal basis is the inverse {lean}`b.repr.symm` of its coordinate
map. -/
@[simp]
theorem synthesisMap_eq_repr_symm (b : OrthonormalBasis ι 𝕜 E) :
    synthesisMap 𝕜 b = b.repr.symm.toLinearMap := by
  ext a
  simp [← b.sum_repr_symm]

/-- The frame operator of an orthonormal basis is the identity. -/
@[simp]
theorem frameOperator_eq_id (b : OrthonormalBasis ι 𝕜 E) :
    frameOperator 𝕜 b = LinearMap.id := by
  ext x
  simpa using b.sum_repr' x

end OrthonormalBasis
