/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
import scripts.DocRoles

set_option doc.verso true

/-!
# Inner products pulled back along linear isometries

A normed space $`E` that embeds linearly and isometrically in an inner product space $`F`, by
$`\iota`, a $`\Bbbk`-linear isometry from $`E` to $`F`, carries the inner product
$`\langle x, y \rangle = \langle \iota(x), \iota(y) \rangle`, whose norm is the given norm of $`E`
({forward}`InnerProductSpace.ofLinearIsometry`). Unlike Mathlib's {name}`InnerProductSpace.induced`,
which replaces the norm of $`E` by the one induced from $`F`, this keeps the normed structure of
$`E`, so everything already stated about $`E` as a normed space is unchanged.

The typical embedding is the second factor of a Euclidean product: a linear isometry equivalence
$`e` from $`F` to $`\operatorname{WithLp}(2, \mathbb{R} \times E)` over $`\mathbb{R}` restricts to
$`y \mapsto e^{-1} (0, y)` ({forward}`LinearIsometryEquiv.symmInr`), and $`E` is finite-dimensional
when $`F` is ({forward}`LinearIsometryEquiv.finiteDimensional_snd`), of dimension one less
({forward}`LinearIsometryEquiv.finrank_snd`). This is how the tangential model $`E` of a boundary
chart of a domain in an inner product space $`F` inherits an inner product, and with it the
Euclidean structure the model-space theory of Lipschitz domains needs.

## Main declarations

* {forward}`InnerProductSpace.ofLinearIsometry`: the pulled-back inner product, with
  {forward}`InnerProductSpace.inner_ofLinearIsometry`.
* {forward}`LinearIsometryEquiv.symmInr`: the inclusion of the second factor of
  {forward_lean}`WithLp 2 (ℝ × E)` in $`F`.
* {forward}`LinearIsometryEquiv.finiteDimensional_snd`: the second factor $`E` is finite-dimensional
  when $`F` is.
* {forward}`LinearIsometryEquiv.finrank_snd`: the second factor $`E` has dimension
  $`\operatorname{finrank}(\mathbb{R}, F) - 1`.
-/

public section

noncomputable section

namespace InnerProductSpace

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The inner product $`\langle x, y \rangle = \langle \iota(x), \iota(y) \rangle` that a linear
isometry {lean}`ι : E →ₗᵢ[𝕜] F` into an inner product space induces on {lean}`E`. Its norm is the
given norm of {lean}`E`.

See note \[reducible non-instances\]. -/
abbrev ofLinearIsometry (ι : E →ₗᵢ[𝕜] F) : InnerProductSpace 𝕜 E where
  inner x y := inner 𝕜 (ι x) (ι y)
  norm_sq_eq_re_inner x := by
    rw [← ι.norm_map x]
    exact norm_sq_eq_re_inner (ι x)
  conj_inner_symm x y := inner_conj_symm (ι x) (ι y)
  add_left x y z := by rw [map_add, inner_add_left]
  smul_left x y r := by rw [map_smul, inner_smul_left]

theorem inner_ofLinearIsometry (ι : E →ₗᵢ[𝕜] F) (x y : E) :
    letI := ofLinearIsometry ι
    inner 𝕜 x y = inner 𝕜 (ι x) (ι y) :=
  rfl

end InnerProductSpace

namespace LinearIsometryEquiv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The inclusion of the second factor of {lean}`WithLp 2 (ℝ × E)` in {lean}`F`: the linear isometry
$`y \mapsto e^{-1} (0, y)`. -/
def symmInr (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) : E →ₗᵢ[ℝ] F where
  toLinearMap := e.symm.toLinearEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.toLinearMap.comp (LinearMap.inr ℝ ℝ E))
  norm_map' y := by simp

@[simp]
theorem symmInr_apply (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) (y : E) :
    e.symmInr y = e.symm (WithLp.toLp 2 (0, y)) :=
  (rfl)

/-- The second factor {lean}`E` of {lean}`WithLp 2 (ℝ × E)` is finite-dimensional when {lean}`F` is,
since it embeds in {lean}`F` by {name}`LinearIsometryEquiv.symmInr`. -/
theorem finiteDimensional_snd [FiniteDimensional ℝ F] (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) :
    FiniteDimensional ℝ E :=
  Module.Finite.of_injective e.symmInr.toLinearMap e.symmInr.injective

/-- The second factor {lean}`E` of {lean}`WithLp 2 (ℝ × E)` has dimension one less than {lean}`F`,
when {lean}`F` is finite-dimensional. -/
theorem finrank_snd [FiniteDimensional ℝ F] (e : F ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E)) :
    Module.finrank ℝ E = Module.finrank ℝ F - 1 := by
  have _ : FiniteDimensional ℝ E := e.finiteDimensional_snd
  rw [e.toLinearEquiv.finrank_eq, (WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq,
    Module.finrank_prod, Module.finrank_self]
  omega

end LinearIsometryEquiv
