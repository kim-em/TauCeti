/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.AlgebraTower
import scripts.DocRoles

set_option doc.verso true

/-!
# Dimensions of Euclidean spaces

The first lemma derives positive ambient dimension from two distinct points, in particular from
a nonzero vector. Distinct points thus supply the dimension hypothesis needed for Newtonian-kernel
monotonicity and Poisson-kernel positivity.

The theorem {forward}`TauCeti.finrank_real_euclideanSpace_complex` and the instance
{forward}`TauCeti.factFinrankEuclideanSpaceComplex` record the real dimension of $`\mathbb{C}^{k+1}`
as $`(2k + 1) + 1`. This is the form of the hypothesis
$`\operatorname{Fact}(\operatorname{finrank}_{\mathbb{R}}(E) = n + 1)` under which Mathlib puts a
manifold structure on the unit sphere of $`E`
({name (scope := "Mathlib.Geometry.Manifold.Instances.Sphere")}`EuclideanSpace.instChartedSpaceSphere`),
so instance search finds the sphere of $`\mathbb{C}^{k+1}`, and its quotients, to be manifolds of
dimension $`2k + 1`; the instance {forward}`TauCeti.factFinrankEuclideanSpaceComplexOneAdd` does the
same for the index type {forward_lean}`Fin (1 + k)` of the block decomposition
$`\mathbb{C}^{1+k} = \mathbb{C} \oplus \mathbb{C}^k`. Likewise,
{forward}`TauCeti.instFactCardEqFinrankEuclideanSpace` records
$`\operatorname{card}(\iota) = \operatorname{finrank}_{\Bbbk}(\operatorname{EuclideanSpace}(\Bbbk, \iota))`
as a {name}`Fact` for rank-indexed APIs such as
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.OrientedFrame")}`TauCeti.OrthonormalFrameBundle.orientedFrames`.

The theorem {forward}`TauCeti.finrank_real_euclideanSpace_complex_fin` records the real dimension of
$`\mathbb{C}^g` as $`2 \cdot g`, including the zero-dimensional case; this is the form used by
even-dimensional ball-volume formulas.

The real coordinates of $`\mathbb{C}^i` ({forward}`TauCeti.complexEuclideanRealCoords`) identify it
$`\mathbb{R}`-linearly with $`\mathbb{R}^{2i}`, the real parts of the coordinates first and then
their imaginary parts. They carry the closed disks in which characteristic maps of CW complexes are
defined onto complex Euclidean disks. The real inner product of $`\mathbb{C}^i`, the one for which
its unit sphere is a manifold, is the real part of its complex inner product
({forward}`EuclideanSpace.real_inner_eq_re_inner`). Reindexing the coordinates of a real Euclidean
vector along an equivalence keeps the sum of their squares, the squared norm
({forward}`EuclideanSpace.sum_sq_apply_equiv`). The self pairing $`\operatorname{star}(x) \cdot_v x`
of a vector of $`\mathbb{k}^i` is its squared norm
({forward}`EuclideanSpace.star_dotProduct_self_eq_norm_sq`).
-/

public section

open scoped InnerProductSpace

/-- On {lean}`EuclideanSpace ℂ ι`, the real inner product, the sum of the real inner products of the
coordinates, is the real part of the complex inner product. -/
theorem EuclideanSpace.real_inner_eq_re_inner {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℂ ι) : ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]

/-- Reindexing the coordinates of a real Euclidean vector {lean}`v` along an equivalence {lean}`e`
keeps the sum of their squares, $`\|v\|^2`. -/
theorem EuclideanSpace.sum_sq_apply_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (v : EuclideanSpace ℝ ι) : ∑ k, v (e k) ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, e.sum_comp (fun i ↦ v i ^ 2)]

/-- The self pairing {lean}`star x ⬝ᵥ x` of a vector of Euclidean space is its squared norm. -/
theorem EuclideanSpace.star_dotProduct_self_eq_norm_sq {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]
    (x : EuclideanSpace 𝕜 ι) :
    star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x = ((‖x‖ ^ 2 : ℝ) : 𝕜) := by
  rw [dotProduct_comm, ← inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
  norm_cast

namespace TauCeti

/-- Two distinct points of {lean}`EuclideanSpace 𝕜 (Fin n)` force the dimension to be positive. -/
theorem pos_of_ne_euclideanSpace {𝕜 : Type*} {n : ℕ} {x y : EuclideanSpace 𝕜 (Fin n)}
    (hxy : x ≠ y) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hxy (Subsingleton.elim x y))

/-- The real dimension of $`\mathbb{C}^{k+1}` is $`2k + 2`, written as $`(2k + 1) + 1`, so that its
unit sphere is $`S^{2k+1}`. -/
theorem finrank_real_euclideanSpace_complex (k : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = 2 * k + 1 + 1 := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]; ring

/-- The real dimension of $`\mathbb{C}^g`, including the zero-dimensional case, is $`2 \cdot g`. -/
theorem finrank_real_euclideanSpace_complex_fin (g : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin g)) = 2 * g := by
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin]

/-- The real dimension of $`\mathbb{C}^{k+1}` is $`2k + 2`, written as $`(2k + 1) + 1` so that its
unit sphere, and quotients of the sphere, are found to be manifolds of dimension $`2k + 1`. -/
instance factFinrankEuclideanSpaceComplex (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin (k + 1))) = 2 * k + 1 + 1) :=
  ⟨finrank_real_euclideanSpace_complex k⟩

/-- The real dimension of $`\mathbb{C}^{1+k}`, indexed by {lean}`Fin (1 + k)` as in the block
decomposition $`\mathbb{C}^{1+k} = \mathbb{C} \oplus \mathbb{C}^k`, is $`2k + 2`, written as
$`(2k + 1) + 1` so that its unit sphere is found to be a manifold of dimension $`2k + 1`. -/
instance factFinrankEuclideanSpaceComplexOneAdd (k : ℕ) :
    Fact (Module.finrank ℝ (EuclideanSpace ℂ (Fin (1 + k))) = 2 * k + 1 + 1) :=
  ⟨by rw [add_comm 1 k]; exact finrank_real_euclideanSpace_complex k⟩

/-- The cardinality of {lean}`ι` equals the dimension of {lean}`EuclideanSpace 𝕜 ι`, recorded as a
{name}`Fact` for rank-indexed APIs such as
{name (scope := "TauCeti.Topology.VectorBundle.Orientation.OrientedFrame")}`TauCeti.OrthonormalFrameBundle.orientedFrames`.
-/
instance instFactCardEqFinrankEuclideanSpace (𝕜 ι : Type*) [RCLike 𝕜] [Fintype ι] :
    Fact (Fintype.card ι = Module.finrank 𝕜 (EuclideanSpace 𝕜 ι)) :=
  ⟨(finrank_euclideanSpace (𝕜 := 𝕜) (ι := ι)).symm⟩

/-- The real coordinates of $`\mathbb{C}^i`, as a continuous $`\mathbb{R}`-linear isomorphism onto
$`\mathbb{R}^m` for $`m = 2i`: coordinate $`j + i \cdot a` of the image of $`v` is the real part of
$`v_j` for $`a = 0` and its imaginary part for $`a = 1`
({forward}`complexEuclideanRealCoords_apply`). It is the coordinate isomorphism of the
$`\mathbb{R}`-basis $`\{e_j, I \cdot e_j\}` of $`\mathbb{C}^i`. -/
noncomputable def complexEuclideanRealCoords {i m : ℕ} (hm : 2 * i = m) :
    EuclideanSpace ℂ (Fin i) ≃L[ℝ] (Fin m → ℝ) :=
  ((Complex.basisOneI.smulTower (EuclideanSpace.basisFun (Fin i) ℂ).toBasis).reindex
    (finProdFinEquiv.trans (finCongr hm))).equivFun.toContinuousLinearEquiv

/-- The coordinates of {lean}`complexEuclideanRealCoords hm v` are the real and imaginary parts of
the coordinates of {lean}`v`, read through {lean}`Complex.basisOneI.repr`. -/
@[simp]
theorem complexEuclideanRealCoords_apply {i m : ℕ} (hm : 2 * i = m) (v : EuclideanSpace ℂ (Fin i))
    (a : Fin 2) (j : Fin i) :
    complexEuclideanRealCoords hm v (Fin.cast hm (finProdFinEquiv (a, j))) =
      Complex.basisOneI.repr (v j) a := by
  simp [complexEuclideanRealCoords, Module.Basis.smulTower_repr]

end TauCeti

end
