/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# The graph inner product

Let $`f` (a {name}`LinearPMap` from $`E` to $`F` over $`\Bbbk`) be a partial linear map between
inner product spaces. Its graph space
{name (scope := "TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace")}`LinearPMap.graphSpace` of
$`f` ({module}`TauCeti.Analysis.Normed.Operator.LinearPMap.GraphSpace`) is a subspace of the Hilbert
direct sum {forward_lean}`WithLp 2 (E × F)`, so it carries the _graph inner product_

$`\langle (x, f(x)), (y, f(y)) \rangle = \langle x, y \rangle + \langle f(x), f(y) \rangle`

({forward}`LinearPMap.inner_toGraphSpace`), whose norm is the graph norm
{name}`LinearPMap.norm_toGraphSpace_sq`. When $`f` is closed and $`E`, $`F` are Hilbert spaces, the
graph space is a Hilbert space ({name}`LinearPMap.IsClosed.completeSpace_graphSpace`).

## Main declarations

* {forward}`LinearPMap.inner_toGraphSpace`: the graph inner product.
* {forward}`LinearPMap.inner_graphSpace`: the inner product of the graph space in coordinates.
* {forward}`LinearPMap.inner_graphFst_add_inner_graphSnd`: the same through the two projections
  {name}`LinearPMap.graphFst` and {name}`LinearPMap.graphSnd`.

## References

* K. Schmüdgen, _Unbounded Self-adjoint Operators on Hilbert Space_, Graduate Texts in
  Mathematics 265, Springer (2012), §1.1 (the graph scalar product of a closed operator).
-/

public section

open scoped InnerProductSpace

namespace LinearPMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] (f : E →ₗ.[𝕜] F)

/-- *The graph inner product.* -/
theorem inner_toGraphSpace (x y : f.domain) :
    ⟪f.toGraphSpace x, f.toGraphSpace y⟫_𝕜 = ⟪(x : E), (y : E)⟫_𝕜 + ⟪f x, f y⟫_𝕜 := by
  simp [Submodule.coe_inner, WithLp.prod_inner_apply]

/-- The inner product of two vectors of the graph space is the sum of the inner products of their
coordinates. -/
theorem inner_graphSpace (z w : f.graphSpace) :
    ⟪z, w⟫_𝕜 = ⟪(z : WithLp 2 (E × F)).fst, (w : WithLp 2 (E × F)).fst⟫_𝕜 +
      ⟪(z : WithLp 2 (E × F)).snd, (w : WithLp 2 (E × F)).snd⟫_𝕜 := by
  simp [Submodule.coe_inner, WithLp.prod_inner_apply]

/-- The graph inner product through the two projections of the graph space:
$`\langle f_{\mathrm{fst}}(z), f_{\mathrm{fst}}(w) \rangle + \langle f_{\mathrm{snd}}(z), f_{\mathrm{snd}}(w) \rangle = \langle z, w \rangle`.
-/
theorem inner_graphFst_add_inner_graphSnd (z w : f.graphSpace) :
    ⟪f.graphFst z, f.graphFst w⟫_𝕜 + ⟪f.graphSnd z, f.graphSnd w⟫_𝕜 = ⟪z, w⟫_𝕜 := by
  rw [graphFst_apply, graphFst_apply, graphSnd_apply, graphSnd_apply, inner_graphSpace]

end LinearPMap
