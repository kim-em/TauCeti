/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Positive.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Kernels of positive operator compressions

For an orthogonal projection $`p` and a positive operator $`q`, the zero eigenspace of
$`p \cdot q \cdot p` on the range of $`p` is $`\ker q \sqcap \operatorname{range} p`
({forward}`LinearMap.IsSymmetricProjection.ker_mul_mul_inf_range`). When $`q` is also an orthogonal
projection, the unit eigenspace is $`\operatorname{range} q \sqcap \operatorname{range} p`
({forward}`LinearMap.IsSymmetricProjection.ker_sub_mul_mul_inf_range`). These are the two
intersections involving the range of $`p` in Halmos's generic-position condition. The bounded forms
are {forward}`IsStarProjection.ker_mul_mul_inf_range` and
{forward}`IsStarProjection.ker_sub_mul_mul_inf_range`.

## References

* P. R. Halmos, _Two Subspaces_, Trans. Amer. Math. Soc. *144* (1969), pp. 381–389,
  Theorem 2 and its proof.
-/

public section

namespace LinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {p q : E →ₗ[𝕜] E}

/-- On the range of an orthogonal projection, a positive operator and its compression have the
same kernel. -/
theorem IsSymmetricProjection.ker_mul_mul_inf_range
    (hp : p.IsSymmetricProjection) (hq : q.IsPositive) :
    (p * q * p).ker ⊓ p.range = q.ker ⊓ p.range := by
  rw [hp.isSymmetric.ker_mul_mul_of_isPositive hq]
  ext x
  simp only [Submodule.mem_inf, mem_ker, _root_.mul_apply_eq_comp]
  exact and_congr_left fun hx ↦ by rw [(IsIdempotentElem.mem_range_iff hp.isIdempotentElem).mp hx]

/-- For orthogonal projections {lean}`p` and {lean}`q`, the unit eigenspace of the compression of
{lean}`q` to the range of {lean}`p` is the intersection of the two ranges. -/
theorem IsSymmetricProjection.ker_sub_mul_mul_inf_range
    (hp : p.IsSymmetricProjection) (hq : q.IsSymmetricProjection) :
    (p - p * q * p).ker ⊓ p.range = q.range ⊓ p.range := by
  have hcompress : p * (1 - q) * p = p - p * q * p := by
    rw [mul_one_sub_mul, hp.isIdempotentElem.eq]
  have hcomplement : (1 - q).IsSymmetricProjection :=
    ⟨hq.isIdempotentElem.one_sub, LinearMap.IsSymmetric.one.sub hq.isSymmetric⟩
  rw [← hcompress, hp.ker_mul_mul_inf_range hcomplement.isPositive,
    ← LinearMap.IsIdempotentElem.range_eq_ker_one_sub hq.isIdempotentElem]

end LinearMap

namespace IsStarProjection

open ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {p q : E →L[𝕜] E}

/-- On the range of a bounded orthogonal projection, a positive operator and its compression have
the same kernel. -/
theorem ker_mul_mul_inf_range (hp : IsStarProjection p) (hq : q.IsPositive) :
    (p * q * p).ker ⊓ p.range = q.ker ⊓ p.range := by
  simpa only [toLinearMap_mul] using
    hp.isSymmetricProjection.ker_mul_mul_inf_range hq.toLinearMap

/-- The unit eigenspace of the compression of a bounded orthogonal projection {lean}`q` to the range
of a bounded orthogonal projection {lean}`p` is the intersection of their ranges. -/
theorem ker_sub_mul_mul_inf_range (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (p - p * q * p).ker ⊓ p.range = q.range ⊓ p.range := by
  simpa only [toLinearMap_sub, toLinearMap_mul] using
    hp.isSymmetricProjection.ker_sub_mul_mul_inf_range hq.isSymmetricProjection

end IsStarProjection
