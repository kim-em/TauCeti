/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import scripts.DocRoles

set_option doc.verso true

/-!
# $`\mathbb{k}^{n+n'}` as the $`L^2` product of $`\mathbb{k}^n` and $`\mathbb{k}^{n'}`

Mathlib's {name}`EuclideanSpace.finAddEquivProd` identifies $`\mathbb{k}^{n+n'}` with
$`\mathbb{k}^n \times \mathbb{k}^{n'}` as a continuous linear equivalence onto the product with the
sup norm. This file upgrades it to the linear isometry
{forward}`EuclideanSpace.finAddLinearIsometryEquivProd` onto the $`L^2` product
$`\operatorname{WithLp}(2, \mathbb{k}^n \times \mathbb{k}^{n'})`, assembled from
{name}`LinearIsometryEquiv.piLpCongrLeft` and {name}`PiLp.sumPiLpEquivProdLpPiLp`.

## Main results

* {forward}`EuclideanSpace.finAddLinearIsometryEquivProd`: the linear isometry
  $`\mathbb{k}^{n+n'} \simeq \operatorname{WithLp}(2, \mathbb{k}^n \times \mathbb{k}^{n'})`.
* {forward}`EuclideanSpace.ofLp_finAddLinearIsometryEquivProd`: it is
  {name}`EuclideanSpace.finAddEquivProd` followed by {name}`WithLp.ofLp`.
* {forward}`EuclideanSpace.norm_sq_eq_add_norm_sq_finAddEquivProd`: the square of the norm of a
  point of $`\mathbb{k}^{n+n'}` is the sum of the squares of the norms of its blocks.
-/

public section

open WithLp

namespace EuclideanSpace

variable {𝕜 : Type*} [RCLike 𝕜] {n n' : ℕ}

/-- The identification $`\mathbb{k}^{n+n'} \simeq \mathbb{k}^n \times \mathbb{k}^{n'}` of
{name}`EuclideanSpace.finAddEquivProd`, as a linear isometry onto the $`L^2` product
$`\operatorname{WithLp}(2, \mathbb{k}^n \times \mathbb{k}^{n'})`. These are the coordinates in which
the product charts
{name (scope := "TauCeti.Geometry.Manifold.Instances.EuclideanProd")}`TauCeti.prodEuclideanChartedSpace`
read the two factors. -/
noncomputable def finAddLinearIsometryEquivProd :
    EuclideanSpace 𝕜 (Fin (n + n')) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 finSumFinEquiv.symm).trans
    (PiLp.sumPiLpEquivProdLpPiLp 2 _)

/-- {name}`EuclideanSpace.finAddLinearIsometryEquivProd` is {name}`EuclideanSpace.finAddEquivProd`
followed by the identification of $`\operatorname{WithLp}(2, \mathbb{k}^n \times \mathbb{k}^{n'})`
with $`\mathbb{k}^n \times \mathbb{k}^{n'}`. -/
@[simp]
theorem ofLp_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    ofLp (finAddLinearIsometryEquivProd z) = finAddEquivProd z :=
  (rfl)

/-- The first coordinate of {name}`EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem fst_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).fst = (finAddEquivProd z).1 :=
  (rfl)

/-- The second coordinate of {name}`EuclideanSpace.finAddLinearIsometryEquivProd`. -/
@[simp]
theorem snd_finAddLinearIsometryEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    (finAddLinearIsometryEquivProd z).snd = (finAddEquivProd z).2 :=
  (rfl)

/-- The square of the norm of a point of $`\mathbb{k}^{n+n'}` is the sum of the squares of the norms
of its two blocks. -/
theorem norm_sq_eq_add_norm_sq_finAddEquivProd (z : EuclideanSpace 𝕜 (Fin (n + n'))) :
    ‖z‖ ^ 2 = ‖(finAddEquivProd z).1‖ ^ 2 + ‖(finAddEquivProd z).2‖ ^ 2 := by
  rw [← finAddLinearIsometryEquivProd.norm_map z, WithLp.prod_norm_sq_eq_of_L2,
    fst_finAddLinearIsometryEquivProd, snd_finAddLinearIsometryEquivProd]

/-- {name}`EuclideanSpace.finAddEquivProd` inverts
{name}`EuclideanSpace.finAddLinearIsometryEquivProd` on pairs: the point of $`\mathbb{k}^{n+n'}`
with coordinates $`(x, y)` in $`\operatorname{WithLp}(2, \mathbb{k}^n \times \mathbb{k}^{n'})` has
coordinates $`(x, y)` in $`\mathbb{k}^n \times \mathbb{k}^{n'}`. -/
theorem finAddEquivProd_finAddLinearIsometryEquivProd_symm_toLp
    (q : EuclideanSpace 𝕜 (Fin n) × EuclideanSpace 𝕜 (Fin n')) :
    finAddEquivProd (finAddLinearIsometryEquivProd.symm (toLp 2 q)) = q := by
  rw [← ofLp_finAddLinearIsometryEquivProd, LinearIsometryEquiv.apply_symm_apply, ofLp_toLp]

end EuclideanSpace
