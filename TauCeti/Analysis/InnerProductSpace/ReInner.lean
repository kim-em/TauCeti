/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import scripts.DocRoles

set_option doc.verso true

/-!
# The real part of a complex inner product as a real-bilinear map

On a complex inner product space, the real part $`\operatorname{Re} \langle x, y \rangle` of the
inner product is the real inner product of the underlying real inner product space
({name}`InnerProductSpace.rclikeToReal`). This file packages it as a continuous real-bilinear map
{forward}`TauCeti.reInnerCLM`, so the calculus of bounded bilinear maps applies to
$`\operatorname{Re} \langle f, g \rangle` without installing the real inner product structure as an
instance. It also records {forward}`TauCeti.re_inner_smul_eq_real_inner_lsmul`, which rewrites
$`\operatorname{Re} \langle c \cdot x, y \rangle` as a real inner product against the real-linear
map $`x \mapsto c \cdot x`, and {forward}`TauCeti.re_inner_real_smul_right`, which pulls a real
scalar out of $`\operatorname{Re} \langle x, t \cdot y \rangle`.
-/

public section

open Complex
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real part $`\operatorname{Re} \langle x, y \rangle` of a complex inner product, as a
continuous real-bilinear map. -/
noncomputable def reInnerCLM : E →L[ℝ] E →L[ℝ] ℝ :=
  letI := InnerProductSpace.rclikeToReal ℂ E
  innerSL ℝ

@[simp]
theorem reInnerCLM_apply (x y : E) : reInnerCLM x y = re ⟪x, y⟫_ℂ :=
  (rfl)

/-- For the real inner product {name}`InnerProductSpace.complexToReal`,
$`\operatorname{Re} \langle c \cdot x, y \rangle` is the real inner product of {lean}`y` with the
real-linear map {lean}`(ContinuousLinearMap.lsmul ℝ ℂ c : E →L[ℝ] E)` applied to {lean}`x`. -/
theorem re_inner_smul_eq_real_inner_lsmul (c : ℂ) (x y : E) :
    letI := InnerProductSpace.complexToReal (G := E)
    re ⟪c • x, y⟫_ℂ = ⟪y, ContinuousLinearMap.lsmul ℝ ℂ c x⟫_ℝ := by
  rw [ContinuousLinearMap.lsmul_apply, real_inner_eq_re_inner ℂ, ← RCLike.re_to_complex,
    inner_re_symm]

/-- A real scalar on the right of a complex inner product comes out of its real part:
$`\operatorname{Re} \langle x, t \cdot y \rangle = t \cdot \operatorname{Re} \langle x, y \rangle`.
-/
theorem re_inner_real_smul_right (x y : E) (t : ℝ) : re ⟪x, t • y⟫_ℂ = t * re ⟪x, y⟫_ℂ := by
  rw [inner_smul_right_eq_smul, Complex.smul_re, smul_eq_mul]

end TauCeti
