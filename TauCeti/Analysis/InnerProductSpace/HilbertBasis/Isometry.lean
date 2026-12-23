/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Linear isometries out of a Hilbert basis

A Hilbert basis $`b` of $`E` and an orthonormal family $`v` in a complete space $`F`, indexed by the
same type, determine a linear isometry from $`E` to $`F` sending $`b(i)` to $`v(i)`: identify $`E`
with $`\mathcal{l}^2` through $`b` and sum the coordinates against $`v`. It is the only continuous
linear map with these values on the basis, and its range is the closed linear span of $`v`.

Taking for $`v` a second Hilbert basis $`c` reindexed along an injection $`f` of the index types
gives the isometries $`b(i) \mapsto c(f(i))`, such as the unilateral shift $`b n \mapsto b (n + 1)`
of a Hilbert basis indexed by $`\mathbb{N}`. The range of such an isometry is the orthogonal
complement of the vectors $`c(j)` with $`j` outside the range of $`f`.

A family $`v`, orthonormal or not, has dense span when Parseval's identity holds in $`v` for the
vectors of some Hilbert basis of $`F`; for orthonormal $`v` the isometry $`b i \mapsto v i` is then
onto.

## Main declarations

* {forward}`HilbertBasis.linearIsometryOfOrthonormal`: the linear isometry $`b i \mapsto v i`.
* {forward}`HilbertBasis.hasSum_linearIsometryOfOrthonormal`: its value is
  $`\sum_i \langle b(i), x\rangle \cdot v(i)`.
* {forward}`HilbertBasis.eq_linearIsometryOfOrthonormal`: uniqueness among continuous linear maps.
* {forward}`HilbertBasis.range_linearIsometryOfOrthonormal`: its range is the closed span of $`v`.
* {forward}`HilbertBasis.range_linearIsometryOfOrthonormal_comp`: the range of
  $`b(i) \mapsto c(f(i))` is the orthogonal complement of the basis vectors $`c(j)` with
  {forward_lean}`j ∉ Set.range f`.
* {forward}`HilbertBasis.top_le_topologicalClosure_span_of_hasSum`: a family $`v` has dense span
  when Parseval's identity
  $`\sum_k \langle c(i), v(k)\rangle \langle v(k), c(j)\rangle = \langle c(i), c(j)\rangle` holds
  for a Hilbert basis $`c`.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace HilbertBasis

variable {ι 𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  (b : HilbertBasis ι 𝕜 E) {v : ι → F} (hv : Orthonormal 𝕜 v)

/-- The linear isometry sending each vector $`b(i)` of a Hilbert basis to the vector $`v(i)` of an
orthonormal family in a complete space: $`x \mapsto \sum_i \langle b(i), x\rangle \cdot v(i)`. -/
protected def linearIsometryOfOrthonormal : E →ₗᵢ[𝕜] F :=
  hv.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry

/-- The isometry $`b i \mapsto v i` takes the $`\mathcal{l}^2` coordinates of {lean}`x` in {lean}`b`
and sums them against {lean}`v`. -/
theorem linearIsometryOfOrthonormal_apply (x : E) :
    b.linearIsometryOfOrthonormal hv x = hv.orthogonalFamily.linearIsometry (b.repr x) := by
  rw [HilbertBasis.linearIsometryOfOrthonormal]
  rfl

/-- The isometry $`b i \mapsto v i` is the sum $`\sum_i \langle b(i), x\rangle \cdot v(i)`. -/
theorem hasSum_linearIsometryOfOrthonormal (x : E) :
    HasSum (fun i ↦ ⟪b i, x⟫_𝕜 • v i) (b.linearIsometryOfOrthonormal hv x) := by
  simpa [linearIsometryOfOrthonormal_apply, b.repr_apply_apply] using
    hv.orthogonalFamily.hasSum_linearIsometry (b.repr x)

/-- The isometry $`b i \mapsto v i` sends {lean}`b i` to {lean}`v i`. -/
@[simp]
theorem linearIsometryOfOrthonormal_apply_self (i : ι) :
    b.linearIsometryOfOrthonormal hv (b i) = v i := by
  classical
  simp [linearIsometryOfOrthonormal_apply, b.repr_self]

/-- A continuous linear map sending each $`b(i)` to $`v(i)` is the isometry $`b i \mapsto v i`. -/
theorem eq_linearIsometryOfOrthonormal {T : E →L[𝕜] F} (hT : ∀ i, T (b i) = v i) :
    T = (b.linearIsometryOfOrthonormal hv).toContinuousLinearMap :=
  b.ext_continuousLinearMap fun i ↦ by simp [hT]

/-- The range of the isometry $`b i \mapsto v i` is the closed linear span of {lean}`v`. -/
theorem range_linearIsometryOfOrthonormal :
    LinearMap.range (b.linearIsometryOfOrthonormal hv).toLinearMap =
      (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  have hrange : LinearMap.range (b.linearIsometryOfOrthonormal hv).toLinearMap =
      LinearMap.range hv.orthogonalFamily.linearIsometry.toLinearMap :=
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 b.repr.surjective)
  rw [hrange, hv.orthogonalFamily.range_linearIsometry]
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

/-- For Hilbert bases {lean}`b` of {lean}`E` and {lean}`c` of {lean}`F` and an injection {lean}`f`
of their index types, the range of the isometry $`b(i) \mapsto c(f(i))` is the orthogonal complement
of the basis vectors $`c(j)` with $`j` outside the range of {lean}`f`. -/
theorem range_linearIsometryOfOrthonormal_comp {κ : Type*} (c : HilbertBasis κ 𝕜 F) {f : ι → κ}
    (hf : Function.Injective f) :
    LinearMap.range (b.linearIsometryOfOrthonormal (c.orthonormal.comp f hf)).toLinearMap =
      (Submodule.span 𝕜 (c '' (Set.range f)ᶜ))ᗮ := by
  rw [range_linearIsometryOfOrthonormal, orthogonal_span_image, compl_compl, Set.range_comp]

omit [CompleteSpace F] in
/-- *Completeness from Parseval's identity.* A family {lean}`v` in {lean}`F` has dense span as soon
as Parseval's identity
$`\sum_k \langle c(i), v(k)\rangle \langle v(k), c(j)\rangle = \langle c(i), c(j)\rangle` holds for
the vectors of a Hilbert basis {lean}`c` of {lean}`F`. -/
theorem top_le_topologicalClosure_span_of_hasSum {κ : Type*} (c : HilbertBasis κ 𝕜 F) (v : ι → F)
    (h : ∀ i j, HasSum (fun k ↦ ⟪c i, v k⟫_𝕜 * ⟪v k, c j⟫_𝕜) ⟪c i, c j⟫_𝕜) :
    ⊤ ≤ (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  classical
  have := c.completeSpace
  -- the columns `k ↦ ⟪v k, c i⟫` of the matrix of `v` are orthonormal in `ℓ²(ι, 𝕜)`
  have hmem (i : κ) : Memℓp (fun k ↦ ⟪v k, c i⟫_𝕜) 2 := by
    refine memℓp_gen ((RCLike.summable_ofReal 𝕜).1 ((h i i).summable.congr fun k ↦ ?_))
    rw [← inner_conj_symm (c i) (v k), RCLike.conj_mul]
    norm_num
  let u (i : κ) : lp (fun _ : ι ↦ 𝕜) 2 := ⟨_, hmem i⟩
  have hu : Orthonormal 𝕜 u := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_eq_tsum, ← orthonormal_iff_ite.1 c.orthonormal, ← (h i j).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp [u, inner_conj_symm, mul_comm]
  -- the isometry `c i ↦ u i` sends `x` to the family of its inner products with `v`
  have hL (x : F) (k : ι) : c.linearIsometryOfOrthonormal hu x k = ⟪v k, x⟫_𝕜 := by
    have h1 := (c.hasSum_linearIsometryOfOrthonormal hu x).mapL (lp.evalCLM 𝕜 (fun _ : ι ↦ 𝕜) 2 k)
    have h2 := (c.hasSum_repr x).mapL (innerSL 𝕜 (v k))
    refine h1.unique (h2.congr_fun fun i ↦ ?_)
    simp [u, c.repr_apply_apply, lp.evalCLM, mul_comm]
  refine (Submodule.topologicalClosure_eq_top_iff.2 <| (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_).ge
  refine (c.linearIsometryOfOrthonormal hu).injective ?_
  rw [map_zero]
  exact lp.ext <| funext fun k ↦ by
    rw [hL, Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k))
      hx, FunLike.coe_zero, Pi.zero_apply]

end HilbertBasis
