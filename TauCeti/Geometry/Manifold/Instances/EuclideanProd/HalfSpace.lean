/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner
public import TauCeti.Geometry.Manifold.Diffeomorph.Prod
public import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import TauCeti.Geometry.Manifold.Instances.EuclideanProd
import scripts.DocRoles

set_option doc.verso true

/-!
# Products with a half-space factor, charted on a half-space

Let $`M` be a manifold modelled on $`\mathbb{R}^p` and $`N` a manifold with boundary modelled on the
half-space $`H^{q+1}` ($`\mathcal{R}\partial (q + 1)`). Mathlib charts $`M \times N` on the product
model $`\mathbb{R}^p \times H^{q+1}`. This file charts it on the single half-space $`H^{p+q+1}`, so
that $`M \times N` is again a manifold with boundary in the sense of $`\mathcal{R}\partial`. Its
boundary is $`M \times \partial N`. For instance, the cylinder $`M \times [0, 1]` over a
boundaryless $`M` is charted on $`H^{p+1}` with boundary $`M \times \{0, 1\}`. The symmetric
construction charts $`M \times N` on $`H^{p+q+1}` when $`M` is modelled on $`H^{p+1}` and $`N` on
$`\mathbb{R}^q`, with boundary $`\partial M \times N`.

The change of model is the linear rearrangement of coordinates
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`, a homeomorphism
$`\mathbb{R}^p \times H^{q+1} \simeq_t H^{p+q+1}`, which keeps the normal coordinate of the
half-space factor in coordinate zero. It is a diffeomorphism from the product manifold
({forward}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph`), hence out of the product
model charted over itself
({forward}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph`). The charts of
$`M \times N` on $`H^{p+q+1}` are the product charts followed by it, a change of model in the sense
of {name}`Homeomorph.chartedSpaceComp`. The identity of $`M \times N` is then a diffeomorphism
between the two charted spaces, so both have the same boundary
({name}`Diffeomorph.preimage_boundary`), with no {name}`IsManifold` assumption. The boundary on
$`H^{p+q+1}` is therefore the boundary of the product, $`M \times \partial N` by
{name}`ModelWithCorners.boundary_of_boundaryless_left`.

## Main definitions

* {forward_lean}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q r`: the rearrangement
  $`\mathbb{R}^p \times H^{q+1} \simeq H^{p+q+1}` as a $`C^r` diffeomorphism from the product
  manifold.
* {forward_lean}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r`: the same out
  of the product model {name}`ModelProd` charted over itself.
* {forward}`TauCeti.prodHalfSpaceChartedSpace`: the charts of $`M \times N` on $`H^{p+q+1}`.
* {forward}`TauCeti.prodHalfSpaceDiffeomorph` at smoothness $`r`: the identity of $`M \times N` as a
  $`C^r` diffeomorphism from these charts to the product charts.
* {forward}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceDiffeomorph`,
  {forward}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph`,
  {forward}`TauCeti.halfSpaceProdChartedSpace` and {forward}`TauCeti.halfSpaceProdDiffeomorph`: the
  same for a half-space factor on the left.

## Main results

* {forward}`TauCeti.isManifold_prodHalfSpaceChartedSpace`: $`M \times N` is a $`C^r` manifold
  modelled on $`\mathcal{R}\partial (p + q + 1)` when $`M` and $`N` are $`C^r` manifolds.
* {forward}`TauCeti.prodHalfSpaceChartedSpace_chartAt`: its chart at $`x` is the product chart at
  $`x` followed by {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`.
* {forward}`TauCeti.boundary_prodHalfSpaceChartedSpace`: its boundary is $`M \times \partial N`.
* {forward}`TauCeti.isManifold_halfSpaceProdChartedSpace` and
  {forward}`TauCeti.boundary_halfSpaceProdChartedSpace`: the same for a half-space factor on the
  left, with boundary $`\partial M \times N`.
-/

public section

open Set
open scoped Manifold ContDiff

namespace TauCeti

/-- The linear rearrangement $`\mathbb{R}^p \times H^{q+1} \simeq H^{p+q+1}` as a $`C^r`
diffeomorphism from the product manifold: the inverse collar of $`H^{q+1}`, reassociation,
the inverse of {name}`EuclideanSpace.finAddEquivProd` and the collar of $`H^{p+q+1}`. -/
noncomputable def euclideanSpaceProdEuclideanHalfSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (EuclideanSpace ℝ (Fin p) × EuclideanHalfSpace (q + 1)) ≃ₘ^r⟮(𝓡 p).prod (𝓡∂ (q + 1)),
      𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  ((((Diffeomorph.refl (𝓡 p) (EuclideanSpace ℝ (Fin p)) r).prodCongrOfModels
      (EuclideanHalfSpace.collarDiffeomorph (k := r) q).symm).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ 1) _ _ _ r).symm).trans
      ((euclideanSpaceProdDiffeomorph (𝕜 := ℝ) (n := p) (m := q) r).prodCongrOfModels
        (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) r))).trans
    (EuclideanHalfSpace.collarDiffeomorph (k := r) (p + q))

/-- {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph` is the homeomorphism
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`; in particular it keeps the normal
coordinate of the half-space factor in coordinate zero
({name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero`). -/
@[simp]
theorem coe_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q r) =
      euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q := by
  funext z
  -- Compare the boundary coordinates and the normal coordinate.
  refine EuclideanHalfSpace.ext_of_boundaryProj ?_ ?_
  · rw [euclideanHalfSpaceBoundaryProj_euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply]
    ext i
    simp [euclideanSpaceProdEuclideanHalfSpaceDiffeomorph, Diffeomorph.coe_trans,
      euclideanHalfSpaceBoundaryProj_apply, EuclideanHalfSpace.coe_collarDiffeomorph_apply,
      EuclideanHalfSpace.collarAmbientEquiv_apply_succ]
  · rw [euclideanSpaceProdEuclideanHalfSpaceHomeomorph_apply_zero]
    simp [euclideanSpaceProdEuclideanHalfSpaceDiffeomorph, Diffeomorph.coe_trans,
      EuclideanHalfSpace.collarDiffeomorph_symm_apply_snd_apply_zero]

/-- The underlying homeomorphism of {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph`
is {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp]
theorem toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q r).toHomeomorph =
      euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q :=
  Homeomorph.ext fun z ↦ congrFun (coe_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q r) z

/-- The inverse of {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph` is the inverse of
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph_symm (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q r).symm =
      (euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q).symm := by
  rw [← Diffeomorph.coe_toHomeomorph_symm,
    toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph]

/-- *The product of a Euclidean space and a half-space is a half-space*, smoothly:
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceDiffeomorph` as a $`C^r` diffeomorphism out of
the product model {name}`ModelProd` charted over itself, the chart structure of charts of manifolds
modelled on {lean}`(𝓡 p).prod (𝓡∂ (q + 1))`. Its underlying homeomorphism does not depend on
{lean}`r`. -/
noncomputable def euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ModelProd (EuclideanSpace ℝ (Fin p)) (EuclideanHalfSpace (q + 1))
      ≃ₘ^r⟮(𝓡 p).prod (𝓡∂ (q + 1)), 𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  (euclideanSpaceProdEuclideanHalfSpaceDiffeomorph p q ⊤).toModelProd le_top

/-- {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph` is the homeomorphism
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r) =
      euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q := by
  rw [euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph, Diffeomorph.coe_toModelProd,
    coe_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph]

/-- The underlying homeomorphism of
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph` is
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp]
theorem toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).toHomeomorph =
      euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q :=
  Homeomorph.ext fun z ↦ congrFun (coe_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r) z

/-- The inverse of {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph` is the
inverse of {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph_symm (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).symm =
      (euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q).symm := by
  rw [euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph, Diffeomorph.coe_toModelProd_symm,
    coe_euclideanSpaceProdEuclideanHalfSpaceDiffeomorph_symm]

/-- The linear rearrangement $`H^{p+1} \times \mathbb{R}^q \simeq H^{p+q+1}` as a $`C^r`
diffeomorphism from the product manifold: the inverse collar of $`H^{p+1}`, moving the normal factor
$`H^1` past $`\mathbb{R}^q`, the inverse of {name}`EuclideanSpace.finAddEquivProd` and the collar of
$`H^{p+q+1}`.
-/
noncomputable def euclideanHalfSpaceProdEuclideanSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (EuclideanHalfSpace (p + 1) × EuclideanSpace ℝ (Fin q)) ≃ₘ^r⟮(𝓡∂ (p + 1)).prod (𝓡 q),
      𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  (((((EuclideanHalfSpace.collarDiffeomorph (k := r) p).symm.prodCongrOfModels
      (Diffeomorph.refl (𝓡 q) (EuclideanSpace ℝ (Fin q)) r)).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡∂ 1) (𝓡 q) _ _ _ r)).trans
      ((Diffeomorph.refl (𝓡 p) (EuclideanSpace ℝ (Fin p)) r).prodCongrOfModels
        (Diffeomorph.prodComm (𝓡∂ 1) (𝓡 q) _ _ r))).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ 1) _ _ _ r).symm).trans
    (((euclideanSpaceProdDiffeomorph (𝕜 := ℝ) (n := p) (m := q) r).prodCongrOfModels
        (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) r)).trans
      (EuclideanHalfSpace.collarDiffeomorph (k := r) (p + q)))

/-- {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceDiffeomorph` is the homeomorphism
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`; in particular it keeps the normal
coordinate of the half-space factor in coordinate zero
({name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero`). -/
@[simp]
theorem coe_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanHalfSpaceProdEuclideanSpaceDiffeomorph p q r) =
      euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q := by
  funext z
  -- Compare the boundary coordinates and the normal coordinate.
  refine EuclideanHalfSpace.ext_of_boundaryProj ?_ ?_
  · rw [euclideanHalfSpaceBoundaryProj_euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply]
    ext i
    simp [euclideanHalfSpaceProdEuclideanSpaceDiffeomorph, Diffeomorph.coe_trans,
      euclideanHalfSpaceBoundaryProj_apply, EuclideanHalfSpace.coe_collarDiffeomorph_apply,
      EuclideanHalfSpace.collarAmbientEquiv_apply_succ]
  · rw [euclideanHalfSpaceProdEuclideanSpaceHomeomorph_apply_zero]
    simp [euclideanHalfSpaceProdEuclideanSpaceDiffeomorph, Diffeomorph.coe_trans,
      EuclideanHalfSpace.collarDiffeomorph_symm_apply_snd_apply_zero]

/-- The underlying homeomorphism of {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceDiffeomorph`
is {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp]
theorem toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (euclideanHalfSpaceProdEuclideanSpaceDiffeomorph p q r).toHomeomorph =
      euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q :=
  Homeomorph.ext fun z ↦ congrFun (coe_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph p q r) z

/-- The inverse of {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceDiffeomorph` is the inverse of
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph_symm (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanHalfSpaceProdEuclideanSpaceDiffeomorph p q r).symm =
      (euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q).symm := by
  rw [← Diffeomorph.coe_toHomeomorph_symm,
    toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph]

/-- *The product of a half-space and a Euclidean space is a half-space*, smoothly:
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceDiffeomorph` as a $`C^r` diffeomorphism out of
the product model {name}`ModelProd` charted over itself, the chart structure of charts of manifolds
modelled on {lean}`(𝓡∂ (p + 1)).prod (𝓡 q)`. Its underlying homeomorphism does not depend on
{lean}`r`. -/
noncomputable def euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ModelProd (EuclideanHalfSpace (p + 1)) (EuclideanSpace ℝ (Fin q))
      ≃ₘ^r⟮(𝓡∂ (p + 1)).prod (𝓡 q), 𝓡∂ (p + q + 1)⟯ EuclideanHalfSpace (p + q + 1) :=
  (euclideanHalfSpaceProdEuclideanSpaceDiffeomorph p q ⊤).toModelProd le_top

/-- {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph` is the homeomorphism
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r) =
      euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q := by
  rw [euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph, Diffeomorph.coe_toModelProd,
    coe_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph]

/-- The underlying homeomorphism of
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph` is
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp]
theorem toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph (p q : ℕ) (r : ℕ∞ω) :
    (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).toHomeomorph =
      euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q :=
  Homeomorph.ext fun z ↦ congrFun (coe_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r) z

/-- The inverse of {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph` is the
inverse of {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp]
theorem coe_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph_symm (p q : ℕ) (r : ℕ∞ω) :
    ⇑(euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).symm =
      (euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q).symm := by
  rw [euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph, Diffeomorph.coe_toModelProd_symm,
    coe_euclideanHalfSpaceProdEuclideanSpaceDiffeomorph_symm]

section EuclideanSpaceProd

variable {p q : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin p)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]

/-- The product $`M \times N` of a space charted on $`\mathbb{R}^p` and a space charted on
$`H^{q+1}`, charted on $`H^{p+q+1}`: the product of charts of {lean}`M` and {lean}`N`, followed by
the rearrangement {name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph`. -/
@[instance_reducible]
noncomputable def prodHalfSpaceChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1)) (M × N) :=
  (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q ∞).toHomeomorph.chartedSpaceComp (M × N)

/-- The charts {name}`TauCeti.prodHalfSpaceChartedSpace` are the product charts followed by the
diffeomorphism of models {lean}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r`,
for every {lean}`r`. -/
theorem prodHalfSpaceChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N) =
      (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).toHomeomorph.chartedSpaceComp
        (M × N) := by
  rw [prodHalfSpaceChartedSpace, toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph,
    toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph]

/-- The chart of {name}`TauCeti.prodHalfSpaceChartedSpace` at {lean}`x` is the product of the charts
of the factors at {lean}`x.1` and {lean}`x.2`, followed by
{name}`TauCeti.euclideanSpaceProdEuclideanHalfSpaceHomeomorph`. -/
@[simp, mfld_simps]
theorem prodHalfSpaceChartedSpace_chartAt (x : M × N) :
    @chartAt _ _ _ _ (prodHalfSpaceChartedSpace (p := p) (q := q)) x =
      ((chartAt (EuclideanSpace ℝ (Fin p)) x.1).prod (chartAt (EuclideanHalfSpace (q + 1)) x.2)) ≫ₕ
        (euclideanSpaceProdEuclideanHalfSpaceHomeomorph p q).toOpenPartialHomeomorph := by
  rw [prodHalfSpaceChartedSpace, Homeomorph.chartAt_chartedSpaceComp, prodChartedSpace_chartAt,
    toHomeomorph_euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph]

/-- When {lean}`M` and {lean}`N` are $`C^r` manifolds modelled on $`\mathbb{R}^p` and $`H^{q+1}`,
{name}`TauCeti.prodHalfSpaceChartedSpace` makes $`M \times N` a $`C^r` manifold modelled on
$`H^{p+q+1}`. -/
theorem isManifold_prodHalfSpaceChartedSpace (r : ℕ∞ω) [IsManifold (𝓡 p) r M]
    [IsManifold (𝓡∂ (q + 1)) r N] :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    IsManifold (𝓡∂ (p + q + 1)) r (M × N) :=
  (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of $`M \times N` as a $`C^r` diffeomorphism between
{name}`TauCeti.prodHalfSpaceChartedSpace` (modelled on $`H^{p+q+1}`) and the product charted space
(modelled on $`\mathbb{R}^p \times H^{q+1}`). -/
noncomputable def prodHalfSpaceDiffeomorph (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓡∂ (p + q + 1), (𝓡 p).prod (𝓡∂ (q + 1))⟯ (M × N) :=
  (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).chartedSpaceCompDiffeomorph (M × N)

/-- The underlying map of {name}`TauCeti.prodHalfSpaceDiffeomorph` is the identity. -/
@[simp]
theorem coe_prodHalfSpaceDiffeomorph (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(prodHalfSpaceDiffeomorph (p := p) (q := q) (M := M) (N := N) r) = id :=
  (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph
    (M × N)

/-- The inverse of {name}`TauCeti.prodHalfSpaceDiffeomorph` is the identity. -/
@[simp]
theorem coe_prodHalfSpaceDiffeomorph_symm (r : ℕ∞ω) :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(prodHalfSpaceDiffeomorph (p := p) (q := q) (M := M) (N := N) r).symm = id :=
  (euclideanSpaceProdEuclideanHalfSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph_symm
    (M × N)

/-- For {name}`TauCeti.prodHalfSpaceChartedSpace`, the boundary of $`M \times N` is
$`M \times \partial N`. -/
theorem boundary_prodHalfSpaceChartedSpace :
    letI := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
    (𝓡∂ (p + q + 1)).boundary (M × N) = univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  let := prodHalfSpaceChartedSpace (p := p) (q := q) (M := M) (N := N)
  -- The identity of `M × N` is a diffeomorphism to the product charts, so it keeps the boundary.
  rw [← (prodHalfSpaceDiffeomorph (p := p) (q := q) (M := M) (N := N) 1).preimage_boundary
    one_ne_zero,
    coe_prodHalfSpaceDiffeomorph, preimage_id]
  exact ModelWithCorners.boundary_of_boundaryless_left (I := 𝓡 p) (J := 𝓡∂ (q + 1))

end EuclideanSpaceProd

section ProdEuclideanSpace

variable {p q : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin q)) N]

/-- The product $`M \times N` of a space charted on $`H^{p+1}` and a space charted on
$`\mathbb{R}^q`, charted on $`H^{p+q+1}`: the product of charts of {lean}`M` and {lean}`N`, followed
by the rearrangement {name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph`. -/
@[instance_reducible]
noncomputable def halfSpaceProdChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1)) (M × N) :=
  (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q ∞).toHomeomorph.chartedSpaceComp (M × N)

/-- The charts {name}`TauCeti.halfSpaceProdChartedSpace` are the product charts followed by the
diffeomorphism of models {lean}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r`,
for every {lean}`r`. -/
theorem halfSpaceProdChartedSpace_eq_chartedSpaceComp (r : ℕ∞ω) :
    halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N) =
      (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).toHomeomorph.chartedSpaceComp
        (M × N) := by
  rw [halfSpaceProdChartedSpace, toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph,
    toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph]

/-- The chart of {name}`TauCeti.halfSpaceProdChartedSpace` at {lean}`x` is the product of the charts
of the factors at {lean}`x.1` and {lean}`x.2`, followed by
{name}`TauCeti.euclideanHalfSpaceProdEuclideanSpaceHomeomorph`. -/
@[simp, mfld_simps]
theorem halfSpaceProdChartedSpace_chartAt (x : M × N) :
    @chartAt _ _ _ _ (halfSpaceProdChartedSpace (p := p) (q := q)) x =
      ((chartAt (EuclideanHalfSpace (p + 1)) x.1).prod (chartAt (EuclideanSpace ℝ (Fin q)) x.2)) ≫ₕ
        (euclideanHalfSpaceProdEuclideanSpaceHomeomorph p q).toOpenPartialHomeomorph := by
  rw [halfSpaceProdChartedSpace, Homeomorph.chartAt_chartedSpaceComp, prodChartedSpace_chartAt,
    toHomeomorph_euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph]

/-- When {lean}`M` and {lean}`N` are $`C^r` manifolds modelled on $`H^{p+1}` and $`\mathbb{R}^q`,
{name}`TauCeti.halfSpaceProdChartedSpace` makes $`M \times N` a $`C^r` manifold modelled on
$`H^{p+q+1}`. -/
theorem isManifold_halfSpaceProdChartedSpace (r : ℕ∞ω) [IsManifold (𝓡∂ (p + 1)) r M]
    [IsManifold (𝓡 q) r N] :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    IsManifold (𝓡∂ (p + q + 1)) r (M × N) :=
  (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).isManifold_chartedSpaceComp (M × N)

/-- The identity map of $`M \times N` as a $`C^r` diffeomorphism between
{name}`TauCeti.halfSpaceProdChartedSpace` (modelled on $`H^{p+q+1}`) and the product charted space
(modelled on $`H^{p+1} \times \mathbb{R}^q`). -/
noncomputable def halfSpaceProdDiffeomorph (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    (M × N) ≃ₘ^r⟮𝓡∂ (p + q + 1), (𝓡∂ (p + 1)).prod (𝓡 q)⟯ (M × N) :=
  (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).chartedSpaceCompDiffeomorph (M × N)

/-- The underlying map of {name}`TauCeti.halfSpaceProdDiffeomorph` is the identity. -/
@[simp]
theorem coe_halfSpaceProdDiffeomorph (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(halfSpaceProdDiffeomorph (p := p) (q := q) (M := M) (N := N) r) = id :=
  (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph
    (M × N)

/-- The inverse of {name}`TauCeti.halfSpaceProdDiffeomorph` is the identity. -/
@[simp]
theorem coe_halfSpaceProdDiffeomorph_symm (r : ℕ∞ω) :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(halfSpaceProdDiffeomorph (p := p) (q := q) (M := M) (N := N) r).symm = id :=
  (euclideanHalfSpaceProdEuclideanSpaceModelDiffeomorph p q r).coe_chartedSpaceCompDiffeomorph_symm
    (M × N)

/-- For {name}`TauCeti.halfSpaceProdChartedSpace`, the boundary of $`M \times N` is
$`\partial M \times N`. -/
theorem boundary_halfSpaceProdChartedSpace :
    letI := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
    (𝓡∂ (p + q + 1)).boundary (M × N) = (𝓡∂ (p + 1)).boundary M ×ˢ univ := by
  let := halfSpaceProdChartedSpace (p := p) (q := q) (M := M) (N := N)
  -- The identity of `M × N` is a diffeomorphism to the product charts, so it keeps the boundary.
  rw [← (halfSpaceProdDiffeomorph (p := p) (q := q) (M := M) (N := N) 1).preimage_boundary
    one_ne_zero,
    coe_halfSpaceProdDiffeomorph, preimage_id]
  exact ModelWithCorners.boundary_of_boundaryless_right (I := 𝓡∂ (p + 1)) (J := 𝓡 q)

end ProdEuclideanSpace

end TauCeti
