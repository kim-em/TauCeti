/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.HilbertBasis
public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Kernel
public import TauCeti.Analysis.InnerProductSpace.Variational.EigenExpansion
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import scripts.DocRoles

set_option doc.verso true

/-!
# Energy spaces of completed tensor products in an eigenbasis

Let $`J : V \to H` be a continuous linear map between real inner product spaces, and suppose $`H`
has a Hilbert basis $`b` of images $`b(i) = J(u(i))` of vectors $`u(i) : V` that are variational
eigenvectors of the inner product of $`V`,

$`\langle u(i), v\rangle_V = k(i) \langle J(u(i)), J(v)\rangle_H` for every $`v : V`.

The model is the inclusion $`J : H^1(M) \to L^2(M)` of a closed Riemannian manifold, with $`u(i)`
eigenfunctions of the Laplacian $`\Delta^+ = -\operatorname{div} \operatorname{grad}` with
eigenvalues $`\mu i` and $`k i = \mu i + 1`. By
{name}`IsCoercive.mem_range_iff_summable_mul_inner_sq`, the range of $`J` is then the set of
$`h : H` whose coordinates satisfy $`\sum k(i) \langle b(i), h\rangle^2 < \infty`.

This file shows that the amplification
$`J \otimes 1 : V \mathbin{\hat{\otimes}} W \to H \mathbin{\hat{\otimes}} W` to completed Hilbert
tensor products ({name}`ContinuousLinearMap.rTensorCompletion`) has the same description in the
product basis $`b i \otimes c j` of $`H \mathbin{\hat{\otimes}} W`, for any Hilbert basis $`c` of
$`W`: the pure tensors $`u i \otimes y` are again variational eigenvectors,
$`\langle u(i) \otimes y, w\rangle = k(i) \langle b(i) \otimes y, (J \otimes 1)(w)\rangle`
({forward}`ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_rTensorCompletion`), so

$`h \in \operatorname{range}(J \otimes 1) \iff \sum k(i) \langle b(i) \otimes c(j), h\rangle^2 < \infty`

({forward}`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`), and for injective $`J`
the norm of $`V \mathbin{\hat{\otimes}} W` is
$`\|w\|^2 = \sum k(i) \langle b(i) \otimes c(j), (J \otimes 1)(w)\rangle^2`
({forward}`ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion`). The same holds for
$`1 \otimes J`, in the product basis $`c j \otimes b i` of $`W \mathbin{\hat{\otimes}} H`, with the
weights $`k(i)` on the index $`i` of the second factor
({forward}`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`,
{forward}`ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion`).

For $`J : H^1(M) \to L^2(M)` this describes $`H^1(M) \mathbin{\hat{\otimes}} L^2(N)` inside
$`L^2(M) \mathbin{\hat{\otimes}} L^2(N) = L^2(M \times N)`, the functions with one derivative in the
$`M`-direction. Intersecting with $`L^2(M) \mathbin{\hat{\otimes}} H^1(N)` gives $`H^1(M \times N)`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Sobolev")}`TauCeti.Manifold.SobolevH1.mem_range_toLp_prod_iff`),
with $`\|w\|^2_{H^1} + \|w\|^2_{L^2} = \|x\|^2 + \|y\|^2` for its two representatives $`x` and $`y`
({name (scope := "TauCeti.Geometry.Manifold.Riemannian.Prod.Sobolev")}`TauCeti.Manifold.SobolevH1.norm_sq_add_norm_toLp_sq_eq_norm_sq_add_norm_sq`).

## Main results

* {forward}`ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_rTensorCompletion`,
  {forward}`ContinuousLinearMap.inner_coe_tmul_eq_mul_inner_lTensorCompletion`: pure tensors of a
  variational eigenvector and any vector are variational eigenvectors of the amplification.
* {forward}`ContinuousLinearMap.mem_range_rTensorCompletion_iff_summable`,
  {forward}`ContinuousLinearMap.mem_range_lTensorCompletion_iff_summable`: the range of the
  amplification in the product basis.
* {forward}`ContinuousLinearMap.hasSum_mul_inner_sq_rTensorCompletion`,
  {forward}`ContinuousLinearMap.hasSum_mul_inner_sq_lTensorCompletion`: for injective $`J`, the norm
  of the completed tensor product in the product basis.

## References

* M. Reed and B. Simon, _Methods of Modern Mathematical Physics I: Functional Analysis_, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces and their orthonormal bases).
* L. C. Evans, _Partial Differential Equations_, 2nd ed., §6.5.1, Theorem 1 (eigenfunction
  expansions in the energy space).
-/

public section

noncomputable section

open UniformSpace TensorProduct TauCeti
open scoped InnerProductSpace

namespace ContinuousLinearMap

variable {V H W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {J : V →L[ℝ] H} {ι κ : Type*} {b : HilbertBasis ι ℝ H} {u : ι → V} {k : ι → ℝ}

section rTensor

/-! ### Amplification on the left factor -/

/-- *Pure tensors of variational eigenvectors.* If
$`\langle u, v\rangle = k \langle J(u), J(v)\rangle` for every $`v : V`, then
$`\langle u \otimes y, w\rangle = k \langle J(u) \otimes y, (J \otimes 1)(w)\rangle` for every
$`y : W` and every {lean}`w` in the completed tensor product $`V \mathbin{\hat{\otimes}} W`. -/
theorem inner_coe_tmul_eq_mul_inner_rTensorCompletion {u : V} {k : ℝ}
    (hu : ∀ v, ⟪u, v⟫_ℝ = k * ⟪J u, J v⟫_ℝ) (y : W) (w : Completion (V ⊗[ℝ] W)) :
    ⟪((u ⊗ₜ[ℝ] y : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)), w⟫_ℝ =
      k * ⟪((J u ⊗ₜ[ℝ] y : H ⊗[ℝ] W) : Completion (H ⊗[ℝ] W)), J.rTensorCompletion W w⟫_ℝ := by
  -- Both sides are continuous linear in `w`, and they agree on pure tensors.
  have h : innerSL ℝ ((u ⊗ₜ[ℝ] y : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)) =
      k • (innerSL ℝ ((J u ⊗ₜ[ℝ] y : H ⊗[ℝ] W) : Completion (H ⊗[ℝ] W))).comp
        (J.rTensorCompletion W) :=
    completion_ext fun x z ↦ by
      simp only [innerSL_apply_apply, Completion.inner_coe, inner_tmul, smul_apply, comp_apply,
        rTensorCompletion_tmul, smul_eq_mul, hu x]
      ring
  simpa using congr($h w)

variable (c : HilbertBasis κ ℝ W) (hJu : ∀ i, J (u i) = b i)
  (hu : ∀ i v, ⟪u i, v⟫_ℝ = k i * ⟪J (u i), J v⟫_ℝ)
include hJu hu

omit hJu in
/-- The pure tensors $`u i \otimes c j` are variational eigenvectors of $`J \otimes 1`. -/
private theorem inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion (p : ι × κ)
    (w : Completion (V ⊗[ℝ] W)) :
    innerSL ℝ ((u p.1 ⊗ₜ[ℝ] c p.2 : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)) w =
      k p.1 * ⟪J.rTensorCompletion W ((u p.1 ⊗ₜ[ℝ] c p.2 : V ⊗[ℝ] W) : Completion (V ⊗[ℝ] W)),
        J.rTensorCompletion W w⟫_ℝ := by
  rw [innerSL_apply_apply, inner_coe_tmul_eq_mul_inner_rTensorCompletion (hu p.1),
    rTensorCompletion_tmul]

/-- *The range of an amplification in the product basis.* If the images $`b(i) = J(u(i))` of
variational eigenvectors $`\langle u(i), v\rangle = k(i) \langle J(u(i)), J(v)\rangle` form a
Hilbert basis of {lean}`H`, then for every Hilbert basis {lean}`c` of {lean}`W`, a vector {lean}`h`
of $`H \mathbin{\hat{\otimes}} W` lies in the range of $`J \otimes 1` if and only if its coordinates
in the basis $`b i \otimes c j` satisfy $`\sum k(i) \langle b(i) \otimes c(j), h\rangle^2 < \infty`.
-/
theorem mem_range_rTensorCompletion_iff_summable {h : Completion (H ⊗[ℝ] W)} :
    h ∈ Set.range (J.rTensorCompletion W) ↔
      Summable fun p : ι × κ ↦ k p.1 * ⟪b.tensorProduct c p, h⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (fun p ↦ by rw [rTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion c hu)

/-- *The norm of $`V \mathbin{\hat{\otimes}} W` in the product basis.* If {lean}`J` is injective and
the images $`b(i) = J(u(i))` of variational eigenvectors
$`\langle u(i), v\rangle = k(i) \langle J(u(i)), J(v)\rangle` form a Hilbert basis of {lean}`H`,
then $`\|w\|^2 = \sum k(i) \langle b(i) \otimes c(j), (J \otimes 1)(w)\rangle^2` for every
$`w : V \mathbin{\hat{\otimes}} W` and every Hilbert basis {lean}`c` of {lean}`W`. -/
theorem hasSum_mul_inner_sq_rTensorCompletion [CompleteSpace V] [CompleteSpace H]
    (hJ : Function.Injective J) (w : Completion (V ⊗[ℝ] W)) :
    HasSum (fun p : ι × κ ↦ k p.1 * ⟪b.tensorProduct c p, J.rTensorCompletion W w⟫_ℝ ^ 2)
      (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (rTensorCompletion_injective hJ)
    (fun p ↦ by rw [rTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_rTensorCompletion c hu) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

end rTensor

section lTensor

/-! ### Amplification on the right factor -/

/-- *Pure tensors of variational eigenvectors.* If
$`\langle u, v\rangle = k \langle J(u), J(v)\rangle` for every $`v : V`, then
$`\langle x \otimes u, w\rangle = k \langle x \otimes J(u), (1 \otimes J)(w)\rangle` for every
$`x : W` and every {lean}`w` in the completed tensor product $`W \mathbin{\hat{\otimes}} V`. -/
theorem inner_coe_tmul_eq_mul_inner_lTensorCompletion {u : V} {k : ℝ}
    (hu : ∀ v, ⟪u, v⟫_ℝ = k * ⟪J u, J v⟫_ℝ) (x : W) (w : Completion (W ⊗[ℝ] V)) :
    ⟪((x ⊗ₜ[ℝ] u : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)), w⟫_ℝ =
      k * ⟪((x ⊗ₜ[ℝ] J u : W ⊗[ℝ] H) : Completion (W ⊗[ℝ] H)), J.lTensorCompletion W w⟫_ℝ := by
  -- Both sides are continuous linear in `w`, and they agree on pure tensors.
  have h : innerSL ℝ ((x ⊗ₜ[ℝ] u : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)) =
      k • (innerSL ℝ ((x ⊗ₜ[ℝ] J u : W ⊗[ℝ] H) : Completion (W ⊗[ℝ] H))).comp
        (J.lTensorCompletion W) :=
    completion_ext fun y z ↦ by
      simp only [innerSL_apply_apply, Completion.inner_coe, inner_tmul, smul_apply, comp_apply,
        lTensorCompletion_tmul, smul_eq_mul, hu z]
      ring
  simpa using congr($h w)

variable (c : HilbertBasis κ ℝ W) (hJu : ∀ i, J (u i) = b i)
  (hu : ∀ i v, ⟪u i, v⟫_ℝ = k i * ⟪J (u i), J v⟫_ℝ)
include hJu hu

omit hJu in
/-- The pure tensors $`c j \otimes u i` are variational eigenvectors of $`1 \otimes J`. -/
private theorem inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion (p : κ × ι)
    (w : Completion (W ⊗[ℝ] V)) :
    innerSL ℝ ((c p.1 ⊗ₜ[ℝ] u p.2 : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)) w =
      k p.2 * ⟪J.lTensorCompletion W ((c p.1 ⊗ₜ[ℝ] u p.2 : W ⊗[ℝ] V) : Completion (W ⊗[ℝ] V)),
        J.lTensorCompletion W w⟫_ℝ := by
  rw [innerSL_apply_apply, inner_coe_tmul_eq_mul_inner_lTensorCompletion (hu p.2),
    lTensorCompletion_tmul]

/-- *The range of an amplification in the product basis.* If the images $`b(i) = J(u(i))` of
variational eigenvectors $`\langle u(i), v\rangle = k(i) \langle J(u(i)), J(v)\rangle` form a
Hilbert basis of {lean}`H`, then for every Hilbert basis {lean}`c` of {lean}`W`, a vector {lean}`h`
of $`W \mathbin{\hat{\otimes}} H` lies in the range of $`1 \otimes J` if and only if its coordinates
in the basis $`c j \otimes b i` satisfy $`\sum k(i) \langle c(j) \otimes b(i), h\rangle^2 < \infty`.
-/
theorem mem_range_lTensorCompletion_iff_summable {h : Completion (W ⊗[ℝ] H)} :
    h ∈ Set.range (J.lTensorCompletion W) ↔
      Summable fun p : κ × ι ↦ k p.2 * ⟪c.tensorProduct b p, h⟫_ℝ ^ 2 :=
  isCoercive_innerSL.mem_range_iff_summable_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (fun p ↦ by rw [lTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion c hu)

/-- *The norm of $`W \mathbin{\hat{\otimes}} V` in the product basis.* If {lean}`J` is injective and
the images $`b(i) = J(u(i))` of variational eigenvectors
$`\langle u(i), v\rangle = k(i) \langle J(u(i)), J(v)\rangle` form a Hilbert basis of {lean}`H`,
then $`\|w\|^2 = \sum k(i) \langle c(j) \otimes b(i), (1 \otimes J)(w)\rangle^2` for every
$`w : W \mathbin{\hat{\otimes}} V` and every Hilbert basis {lean}`c` of {lean}`W`. -/
theorem hasSum_mul_inner_sq_lTensorCompletion [CompleteSpace V] [CompleteSpace H]
    (hJ : Function.Injective J) (w : Completion (W ⊗[ℝ] V)) :
    HasSum (fun p : κ × ι ↦ k p.2 * ⟪c.tensorProduct b p, J.lTensorCompletion W w⟫_ℝ ^ 2)
      (‖w‖ ^ 2) := by
  have h := isCoercive_innerSL.hasSum_mul_inner_sq (fun v w ↦ real_inner_comm w v)
    (lTensorCompletion_injective hJ)
    (fun p ↦ by rw [lTensorCompletion_tmul, hJu, HilbertBasis.tensorProduct_apply'])
    (inner_coe_tmul_eq_mul_inner_tensorProduct_lTensorCompletion c hu) w
  rwa [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h

end lTensor

end ContinuousLinearMap
