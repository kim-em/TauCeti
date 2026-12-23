/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Equiv.Prod
public import TauCeti.Analysis.Normed.Lp.ProdLp
import scripts.DocRoles

set_option doc.verso true

/-!
# The $`L^p` product of two continuous linear equivalences

Two continuous linear equivalences $`f`, a continuous $`\Bbbk`-linear equivalence from $`\alpha` to
$`\alpha'` and $`g`, a continuous $`\Bbbk`-linear equivalence from $`\beta` to $`\beta'` act
componentwise on {forward_lean}`WithLp p (α × β)`, giving a continuous $`\Bbbk`-linear
equivalence {forward}`ContinuousLinearEquiv.withLpProdCongr` (applied to $`p`, $`f` and $`g`)
from {forward_lean}`WithLp p (α × β)` to {forward_lean}`WithLp p (α' × β')`. This is the continuous
counterpart of Mathlib's {name}`LinearIsometryEquiv.withLpProdCongr`, for maps that need not
preserve norms, and the invertible case of {name}`ContinuousLinearMap.withLpProdMap`.

For instance, {forward}`ContinuousLinearEquiv.withLpProdCongr` at $`p = 2`, applied to the real
equivalences {name (scope := "Mathlib.Analysis.InnerProductSpace.PiL2")}`EuclideanSpace.equiv`
for index types $`\iota_s` and $`\iota_u`, reads a pair of Euclidean vectors as a pair of vectors
with the sup norm, without changing the underlying coordinates.

## Main declarations

* {forward}`ContinuousLinearEquiv.withLpProdCongr`: the componentwise action of two continuous
  linear equivalences on an $`L^p` product.
* {forward}`ContinuousLinearEquiv.withLpProdCongr_apply`,
  {forward}`ContinuousLinearEquiv.withLpProdCongr_symm`,
  {forward}`ContinuousLinearEquiv.coe_withLpProdCongr`: its value, its inverse, and its underlying
  continuous linear map.
-/

public section

open scoped ENNReal

namespace ContinuousLinearEquiv

variable (p : ℝ≥0∞) {𝕜 α β α' β' : Type*} [Semiring 𝕜]
  [TopologicalSpace α] [AddCommGroup α] [Module 𝕜 α]
  [TopologicalSpace β] [AddCommGroup β] [Module 𝕜 β]
  [TopologicalSpace α'] [AddCommGroup α'] [Module 𝕜 α']
  [TopologicalSpace β'] [AddCommGroup β'] [Module 𝕜 β']

/-- The $`L^p` product of two continuous linear equivalences, acting componentwise on
{lean}`WithLp p (α × β)`. -/
noncomputable def withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    WithLp p (α × β) ≃L[𝕜] WithLp p (α' × β') :=
  (WithLp.prodContinuousLinearEquiv p 𝕜 α β).trans
    ((f.prodCongr g).trans (WithLp.prodContinuousLinearEquiv p 𝕜 α' β').symm)

variable {p}

@[simp]
theorem withLpProdCongr_apply (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    f.withLpProdCongr p g x = WithLp.toLp p (f x.fst, g x.snd) :=
  (rfl)

theorem withLpProdCongr_toLp (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : α) (y : β) :
    f.withLpProdCongr p g (WithLp.toLp p (x, y)) = WithLp.toLp p (f x, g y) :=
  (rfl)

theorem fst_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    (f.withLpProdCongr p g x).fst = f x.fst := by
  simp

theorem snd_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') (x : WithLp p (α × β)) :
    (f.withLpProdCongr p g x).snd = g x.snd := by
  simp

/-- The inverse of the $`L^p` product of two equivalences is the product of their inverses. -/
@[simp]
theorem withLpProdCongr_symm (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    (f.withLpProdCongr p g).symm = f.symm.withLpProdCongr p g.symm :=
  ContinuousLinearEquiv.ext (funext fun _ ↦ (rfl))

/-- The underlying continuous linear map of {lean}`f.withLpProdCongr p g` is the block sum of
{lean}`f` and {lean}`g`. -/
@[simp]
theorem coe_withLpProdCongr (f : α ≃L[𝕜] α') (g : β ≃L[𝕜] β') :
    (f.withLpProdCongr p g : WithLp p (α × β) →L[𝕜] WithLp p (α' × β')) =
      (f : α →L[𝕜] α').withLpProdMap p (g : β →L[𝕜] β') :=
  ContinuousLinearMap.ext fun _ ↦ by simp

end ContinuousLinearEquiv
