/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Semicontinuity.Basic
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.Matrix.Compression
public import TauCeti.Analysis.CStarAlgebra.Trace.Domain
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Topology.Instances.Matrix
import scripts.DocRoles

set_option doc.verso true

/-!
# Matrix amplification of traces

For a trace $`\tau : B \to \mathbb{R}\ge0\infty` on a C⋆-algebra $`B` ({name}`TauCeti.IsTrace`) and
a finite type $`n`, the *matrix amplification* $`\tau_n(x) = \Sigma_i \tau(x_{ii})` on $`M_n(B)` =
{name}`CStarMatrix` with both index types $`n` and entries in $`B` ({forward}`TauCeti.matrixTrace`)
is again a trace ({forward}`TauCeti.IsTrace.isTrace_matrixTrace`, Thomsen \[WTK\], Lemma 3.1). The
diagonal entries of a positive matrix are positive, which gives additivity and homogeneity on
$`M_n(B)_+`; for the trace identity, the diagonal entries of $`x^{\star}x` and $`xx^{\star}` are
$`\Sigma_k x_{ki}^{\star}x_{ki}` and $`\Sigma_k x_{ik}x_{ik}^{\star}`, and summing over $`i` both
give $`\Sigma_{i,k} \tau(x_{ki}^{\star}x_{ki})` by the trace identity of $`\tau`.

The same computation identifies the square-integrable elements:
$`\mathfrak{n}_{\tau_n} = M_n(\mathfrak{n}_{\tau})`
({forward}`TauCeti.IsTrace.mem_sqIntegrable_matrixTrace_iff`, Thomsen \[WTK\], Lemma 3.1 (e)). The
amplification is faithful when $`\tau` is ({forward}`TauCeti.IsFaithful.matrixTrace`): a positive
matrix $`R^{\star}R` whose diagonal entries $`\Sigma_k R_{ki}^{\star}R_{ki}` vanish has $`R = 0`. It
is lower semicontinuous when $`\tau` is ({forward}`LowerSemicontinuousOn.matrixTrace`), and densely
defined when $`\tau` is ({forward}`TauCeti.IsTrace.isDenselyDefined_matrixTrace`): write a positive
matrix as $`R^{\star}R` and approximate $`R` entrywise by matrices over $`\mathfrak{n}_{\tau}`,
which lie in $`\mathfrak{n}_{\tau_n}`; their products $`S^{\star}S` lie in
$`\mathfrak{m}_{\tau_n}^+` and converge to $`R^{\star}R`. It is additive over the diagonal blocks of
a block matrix ({forward}`TauCeti.matrixTrace_fromBlocks`).

For a unitary $`u \in M_n(\mathbb{C})`, conjugation $`x \mapsto u x u^{\star}` of $`M_n(B)` is the
compression {name}`CStarMatrix.compress` applied to $`u` and $`u` (for nonunital $`B` the scalar
matrices are not elements of $`M_n(B)`), and $`\tau_n(u x u^{\star}) = \tau_n(x)` for
$`x \in M_n(B)_+` ({forward}`TauCeti.IsTrace.matrixTrace_compress_self`): writing $`x = R^{\star}R`
and $`z = R u^{\star}`, we have $`z^{\star}z = u x u^{\star}` and $`zz^{\star} = RR^{\star}`, so the
trace identity of $`\tau_n` gives
$`\tau_n(u x u^{\star}) = \tau_n(RR^{\star}) = \tau_n(R^{\star}R)`.

## Main definitions

* {forward}`TauCeti.matrixTrace`: the amplification $`\tau_n(x) = \Sigma_i \tau(x_{ii})`.

## Main results

* {forward}`TauCeti.IsTrace.isTrace_matrixTrace`: $`\tau_n` is a trace.
* {forward}`TauCeti.IsTrace.mem_sqIntegrable_matrixTrace_iff`:
  $`\mathfrak{n}_{\tau_n} = M_n(\mathfrak{n}_{\tau})`.
* {forward}`TauCeti.IsTrace.matrixTrace_compress_self`: $`\tau_n(u x u^{\star}) = \tau_n(x)` for
  unitary scalar $`u`.
* {forward}`TauCeti.IsFaithful.matrixTrace`: $`\tau_n` is faithful when $`\tau` is.
* {forward}`LowerSemicontinuousOn.matrixTrace`: $`\tau_n` is lower semicontinuous when $`\tau` is.
* {forward}`TauCeti.IsTrace.isDenselyDefined_matrixTrace`: $`\tau_n` is densely defined when $`\tau`
  is.
* {forward}`TauCeti.matrixTrace_fromBlocks`:
  $`\tau_{n \oplus m}([[x, b], [c, y]]) = \tau_n(x) + \tau_m(y)`.

## References

* Klaus Thomsen, _On weights, traces and K-theory_, arXiv:2211.03172, version of 15 March 2024:
  Lemma 3.1.
-/

public section

open scoped ENNReal NNReal

namespace TauCeti

variable {B : Type*} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {τ : B → ℝ≥0∞} {n m : Type*} [Fintype n] [Fintype m]

variable (τ n) in
/-- The *matrix amplification* $`\tau_n(x) = \Sigma_i \tau(x_{ii})` of a map
$`\tau : B \to \mathbb{R}\ge0\infty` to $`M_n(B)` = {name}`CStarMatrix` with both index types $`n`
and entries in $`B`. -/
noncomputable def matrixTrace (x : CStarMatrix n n B) : ℝ≥0∞ :=
  ∑ i, τ (x i i)

omit [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] in
/-- The value of the matrix amplification. -/
theorem matrixTrace_apply (x : CStarMatrix n n B) : matrixTrace τ n x = ∑ i, τ (x i i) :=
  (rfl)

namespace IsTrace

/-- $`\tau_n(x^{\star}x) = \Sigma_{i,k} \tau(x_{ki}^{\star}x_{ki})`. -/
theorem matrixTrace_star_mul_self (hτ : IsTrace τ) (x : CStarMatrix n n B) :
    matrixTrace τ n (star x * x) = ∑ i, ∑ k, τ (star (x k i) * x k i) := by
  simp only [matrixTrace_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    hτ.map_sum_of_nonneg _ fun k _ ↦ star_mul_self_nonneg _

/-- $`\tau_n(xx^{\star}) = \Sigma_{i,k} \tau(x_{ik}x_{ik}^{\star})`. -/
theorem matrixTrace_mul_star_self (hτ : IsTrace τ) (x : CStarMatrix n n B) :
    matrixTrace τ n (x * star x) = ∑ i, ∑ k, τ (x i k * star (x i k)) := by
  simp only [matrixTrace_apply, CStarMatrix.mul_apply, CStarMatrix.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦
    hτ.map_sum_of_nonneg _ fun k _ ↦ mul_star_self_nonneg _

/-- *The matrix amplification of a trace is a trace* (Thomsen \[WTK\], Lemma 3.1). -/
theorem isTrace_matrixTrace (hτ : IsTrace τ) : IsTrace (matrixTrace τ n) where
  map_add_of_nonneg x y hx hy := by
    simp only [matrixTrace_apply, CStarMatrix.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hτ.map_add_of_nonneg
      (CStarMatrix.diag_nonneg_of_nonneg hx i) (CStarMatrix.diag_nonneg_of_nonneg hy i)
  map_nnreal_smul_of_nonneg c x hx := by
    simp only [matrixTrace_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      hτ.map_nnreal_smul_of_nonneg c (CStarMatrix.diag_nonneg_of_nonneg hx i)
  map_star_mul_self x := by
    rw [hτ.matrixTrace_star_mul_self, hτ.matrixTrace_mul_star_self, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      hτ.map_star_mul_self _

/-- *$`\mathfrak{n}_{\tau_n} = M_n(\mathfrak{n}_{\tau})`*: a matrix is square-integrable for the
amplification exactly when all its entries are square-integrable for {lean}`τ` (Thomsen \[WTK\],
Lemma 3.1 (e)). -/
theorem mem_sqIntegrable_matrixTrace_iff (hτ : IsTrace τ) {x : CStarMatrix n n B} :
    x ∈ sqIntegrable (matrixTrace τ n) ↔ ∀ i j, x i j ∈ sqIntegrable τ := by
  simp only [mem_sqIntegrable, hτ.matrixTrace_star_mul_self, ENNReal.sum_lt_top,
    Finset.mem_univ, forall_const]
  exact forall_comm

/-- *Invariance under scalar unitaries*: for a trace {lean}`τ`, a unitary $`u \in M_n(\mathbb{C})`
and $`x \in M_n(B)_+`, $`\tau_n(u x u^{\star}) = \tau_n(x)`. -/
theorem matrixTrace_compress_self [DecidableEq n] (hτ : IsTrace τ) {u : CStarMatrix n n ℂ}
    (hu : u ∈ unitary (CStarMatrix n n ℂ)) {x : CStarMatrix n n B} (hx : 0 ≤ x) :
    matrixTrace τ n (CStarMatrix.compress u u x) = matrixTrace τ n x := by
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  rw [← CStarMatrix.star_compress_one_mul_self, hτ.isTrace_matrixTrace.map_star_mul_self,
    CStarMatrix.compress_one_mul_star_self (Unitary.star_mul_self_of_mem hu),
    hτ.isTrace_matrixTrace.map_star_mul_self]

/-- *The matrix amplification of a densely defined trace is densely defined.* -/
theorem isDenselyDefined_matrixTrace (hτ : IsTrace τ) (hd : IsDenselyDefined τ) :
    IsDenselyDefined (matrixTrace τ n) := by
  refine isDenselyDefined_iff.2 fun x hx ↦ ?_
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Set.mem_ofPred.1 hx)
  -- Matrices over `𝔫_τ` are dense in `Matrix n n B`, and `CStarMatrix.ofMatrixL` carries them
  -- into `M_n(B)`.
  have hS : Dense (CStarMatrix.ofMatrixL.symm ⁻¹' (sqIntegrable τ).matrix :
      Set (CStarMatrix n n B)) :=
    (hτ.dense_sqIntegrable_of_isDenselyDefined hd).matrix.preimage
      CStarMatrix.ofMatrixL.symm.toHomeomorph.isOpenMap
  have hcont : Continuous fun S : CStarMatrix n n B ↦ star S * S :=
    continuous_star.mul continuous_id
  -- `CStarMatrix.ofMatrixL` keeps the entries, so the entries of each `S` in the preimage lie
  -- in `𝔫_τ`.
  refine map_mem_closure (f := fun S : CStarMatrix n n B ↦ star S * S) hcont (hS R) fun S hSmem ↦
    star_mul_self_mem_finitePart_iff.2 (hτ.mem_sqIntegrable_matrixTrace_iff.2 ?_)
  simpa only [CStarMatrix.ofMatrixL_symm_apply, CStarMatrix.ofMatrix_symm_apply] using
    Set.mem_matrix.1 hSmem

end IsTrace

/-- The amplification of a map that is lower semicontinuous on $`B_+` is lower semicontinuous on
$`M_n(B)_+`. -/
theorem _root_.LowerSemicontinuousOn.matrixTrace (hlsc : LowerSemicontinuousOn τ {x | 0 ≤ x}) :
    LowerSemicontinuousOn (matrixTrace τ n) {x | 0 ≤ x} := by
  -- Mathlib's `CStarMatrix.ofMatrixL` is built from `continuous_id` in both directions, so
  -- `ofMatrixL.symm x i j` is definitionally `x i j`; the ascription below records this step.
  have hentry (i : n) : Continuous fun x : CStarMatrix n n B ↦ x i i :=
    CStarMatrix.ofMatrixL.symm.continuous.matrix_elem i i
  exact lowerSemicontinuousOn_sum fun i _ ↦ hlsc.comp (hentry i).continuousOn
    fun _ hx ↦ CStarMatrix.diag_nonneg_of_nonneg hx i

/-- *The amplification of a faithful trace is faithful.* -/
theorem IsFaithful.matrixTrace (hτ : IsFaithful τ) : IsFaithful (matrixTrace τ n) := by
  refine isFaithful_iff.2 fun x hx h0 ↦ ?_
  obtain ⟨R, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
  -- Each diagonal entry `Σₖ Rₖᵢ⋆Rₖᵢ` has trace `0`, hence vanishes, hence so does each `Rₖᵢ`.
  have hdiag (i : n) : (star R * R) i i = 0 := by
    refine hτ.eq_zero (CStarMatrix.diag_nonneg_of_nonneg hx i) ?_
    rw [matrixTrace_apply] at h0
    exact (Finset.sum_eq_zero_iff.1 h0) i (Finset.mem_univ i)
  have hR : R = 0 := by
    ext k i
    have h := hdiag i
    rw [CStarMatrix.mul_apply] at h
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ?_).1 h k (Finset.mem_univ k)
    · simpa [CStarMatrix.star_apply] using this
    · simp [CStarMatrix.star_apply]
  rw [hR, mul_zero]

omit [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] in
/-- *Block additivity*: $`\tau_{n \oplus m}([[x, b], [c, y]]) = \tau_n(x) + \tau_m(y)`; in
particular $`\tau_{n \oplus m}(\operatorname{diag}(x, y)) = \tau_n(x) + \tau_m(y)`. -/
theorem matrixTrace_fromBlocks (x : CStarMatrix n n B) (b : CStarMatrix n m B)
    (c : CStarMatrix m n B) (y : CStarMatrix m m B) :
    matrixTrace τ (n ⊕ m)
        (CStarMatrix.ofMatrix (Matrix.fromBlocks (CStarMatrix.ofMatrix.symm x)
          (CStarMatrix.ofMatrix.symm b) (CStarMatrix.ofMatrix.symm c)
          (CStarMatrix.ofMatrix.symm y))) =
      matrixTrace τ n x + matrixTrace τ m y := by
  simp [matrixTrace_apply, Fintype.sum_sum_type, CStarMatrix.ofMatrix_apply,
    CStarMatrix.ofMatrix_symm_apply]

end TauCeti
