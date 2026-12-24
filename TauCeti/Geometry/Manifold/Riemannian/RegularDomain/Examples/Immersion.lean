/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Immersion
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Ball
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.Exterior
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Examples.ProjectionSublevel
import scripts.DocRoles

set_option doc.verso true

/-!
# Balls, exteriors and cylinders: the boundary as an immersed hypersurface

For a regular domain $`D` of a flat inner product space $`E` with the pulled-back metric, the
inclusion $`j \circ \iota : \partial D \to E` of its boundary has second fundamental form
$`B = \mathrm{II} \cdot dj(\nu_{\mathrm{in}})`
({name}`TauCeti.immersionSecondFundamentalFormAt_scalarRegularSublevel`), for the Levi-Civita
connection of $`E`. For the examples of RegularDomain/Examples, writing $`x` for a boundary point,
$`h` for the induced metric of $`\partial D` and $`U = dj(d\iota(u))`, $`W = dj(d\iota(w))`:

* the ball $`\{\|x\|^2 \le c\}`: $`B(u, w) = -(h(u, w) / c) x`
  ({forward}`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel`), so that for the unit sphere
  $`B = -h \cdot x` ({forward}`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel_one`). Paired
  with the inward unit normal,
  $`\langle B(u, w), dj(\nu_{\mathrm{in}}) \rangle = h(u, w) / \sqrt{c} = \mathrm{II}(u, w)`
  ({forward}`TauCeti.inner_immersionSecondFundamentalFormAt_normSqSublevel`);
* the exterior $`\{\|x\|^2 \ge c\}`: the same $`B(u, w) = -(h(u, w) / c) x`
  ({forward}`TauCeti.immersionSecondFundamentalFormAt_normSqGe`), since $`B` does not depend on the
  side, while
  $`\langle B(u, w), dj(\nu_{\mathrm{in}}) \rangle = -h(u, w) / \sqrt{c} = \mathrm{II}(u, w)`
  ({forward}`TauCeti.inner_immersionSecondFundamentalFormAt_normSqGe`): the sign of $`\mathrm{II}`
  follows the side;
* the projected-norm sublevel $`\{\|P x\|^2 \le c\}`: $`B(u, w) = -(\langle P U, W \rangle / c) P x`
  ({forward}`TauCeti.immersionSecondFundamentalFormAt_starProjectionSublevel`); for the solid
  cylinder $`\{x_0^2 + x_1^2 \le 1\}` of $`\mathbb{R}^3` this is
  $`B(u, w) = -\langle P U, W \rangle P x`
  ({forward}`TauCeti.immersionSecondFundamentalFormAt_solidCylinder`), which vanishes when $`U` is
  in the axis direction $`K^\perp`
  ({forward}`TauCeti.immersionSecondFundamentalFormAt_starProjectionSublevel_eq_zero_of_mem_orthogonal`).

The pairings $`\langle B, dj(\nu_{\mathrm{in}}) \rangle` are instances of
{name}`TauCeti.inner_immersionSecondFundamentalFormAt_scalarRegularSublevel`.

The sets are written $`\{x : E \mid \|x\|^{(2 : \mathbb{N})} \le c\}`: with an unannotated exponent,
a numeral whose type is still pending inside a binder type blocks the instance search for the
tangent bundle.
-/

public section

open Bundle CovariantDerivative Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {c : ℝ}

/-- $`(\sqrt{c})^{-1} (\sqrt{c})^{-1} = c^{-1}` for $`0 \le c`. -/
private theorem inv_sqrt_mul_inv_sqrt (hc : 0 ≤ c) : (√c)⁻¹ * (√c)⁻¹ = c⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt hc]

omit [FiniteDimensional ℝ E] in
/-- $`((\sqrt{c})^{-1} b) \cdot -((\sqrt{c})^{-1} \cdot x) = -(c^{-1} b) \cdot x` for $`0 \le c`,
stated in {lean}`E` for use on tangent vectors. -/
private theorem inv_sqrt_mul_smul_neg_inv_sqrt_smul (hc : 0 ≤ c) (b : ℝ) (x : E) :
    ((√c)⁻¹ * b) • -((√c)⁻¹ • x) = -(c⁻¹ * b) • x := by
  rw [smul_neg, smul_smul, ← neg_smul, ← inv_sqrt_mul_inv_sqrt hc]
  congr 2
  ring

omit [FiniteDimensional ℝ E] in
/-- $`(-(\sqrt{c})^{-1} b) \cdot ((\sqrt{c})^{-1} \cdot x) = -(c^{-1} b) \cdot x` for $`0 \le c`,
stated in {lean}`E` for use on tangent vectors. -/
private theorem neg_inv_sqrt_mul_smul_inv_sqrt_smul (hc : 0 ≤ c) (b : ℝ) (x : E) :
    (-(√c)⁻¹ * b) • ((√c)⁻¹ • x) = -(c⁻¹ * b) • x := by
  rw [smul_smul, ← inv_sqrt_mul_inv_sqrt hc]
  congr 1
  ring

section Sphere

variable (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-! ## The ball -/

/-- *The second fundamental form of the sphere of radius $`\sqrt{c}` in {lean}`E`.* For the closed
ball $`D = \{\|x\|^2 \le c\}` with the pulled-back metric, the inclusion
$`j \circ \iota : \partial D \to E` has second fundamental form $`B_q(u, w) = -(h_q(u, w) / c) x` at
a boundary point $`x = q`, where $`h` is the induced metric of $`\partial D`. -/
theorem immersionSecondFundamentalFormAt_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace hc hn
    haveI := isManifold_normSqSublevel hc hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})) q u w =
      -(c⁻¹ * boundaryInducedForm q u w) • ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}) : E) := by
  let := normSqSublevelChartedSpace hc hn
  have := isManifold_normSqSublevel hc hn ENat.LEInfty.out
  let := normSqSublevelRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqSublevel hc hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel (contDiff_norm_sq ℝ).contMDiff
      (isRegularValue_norm_sq hc.ne') hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel (contDiff_norm_sq ℝ).contMDiff
      (isRegularValue_norm_sq hc.ne') hn q,
    mfderiv_inwardUnitNormal_normSqSublevel hc hn q,
    boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact inv_sqrt_mul_smul_neg_inv_sqrt_smul hc.le _ _

/-- *The second fundamental form of the unit sphere in {lean}`E`:* $`B_q(u, w) = -h_q(u, w) x` at a
point $`x = q` of the boundary of the closed unit ball. -/
theorem immersionSecondFundamentalFormAt_normSqSublevel_one
    (q : letI := normSqSublevelChartedSpace (E := E) one_pos hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace (E := E) one_pos hn
    haveI := isManifold_normSqSublevel (E := E) one_pos hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle (E := E) one_pos hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel (E := E) one_pos hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1})) q u w =
      -boundaryInducedForm q u w • ((q : {x : E | ‖x‖ ^ (2 : ℕ) ≤ 1}) : E) := by
  rw [immersionSecondFundamentalFormAt_normSqSublevel one_pos hn q u w, inv_one, one_mul]

/-- *$`\langle B, \nu_{\mathrm{in}} \rangle = h / \sqrt{c} = \mathrm{II}` on the sphere of radius
$`\sqrt{c}`.* At a point $`x = q` of the boundary of the closed ball $`\{\|x\|^2 \le c\}`, the
second fundamental form of the inclusion of the sphere into {lean}`E`, paired with the inward unit
normal $`dj(\nu_{\mathrm{in}}) = -x / \sqrt{c}`, is $`h_q(u, w) / \sqrt{c}`, which is the second
fundamental form $`\mathrm{II}` of the boundary. -/
theorem inner_immersionSecondFundamentalFormAt_normSqSublevel
    (q : letI := normSqSublevelChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqSublevelChartedSpace hc hn
    haveI := isManifold_normSqSublevel hc hn ENat.LEInfty.out
    letI := normSqSublevelRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqSublevel hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | ‖x‖ ^ (2 : ℕ) ≤ c}
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} →
            {x : E | ‖x‖ ^ (2 : ℕ) ≤ c})) q u w,
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ‖x‖ ^ (2 : ℕ) ≤ c} → E) q
          (inwardUnitNormal q)⟫ = (√c)⁻¹ * boundaryInducedForm q u w := by
  let := normSqSublevelChartedSpace hc hn
  have := isManifold_normSqSublevel hc hn ENat.LEInfty.out
  let := normSqSublevelRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqSublevel hc hn
  rw [inner_immersionSecondFundamentalFormAt_scalarRegularSublevel
      (contDiff_norm_sq ℝ).contMDiff (isRegularValue_norm_sq hc.ne') hn q u w,
    boundarySecondFundamentalForm_normSqSublevel_eq_inv_sqrt_smul_boundaryInducedForm hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

/-! ### The exterior of a ball -/

/-- *The second fundamental form of the boundary sphere of the closed exterior.* For the closed
exterior $`D = \{\|x\|^2 \ge c\}` with the pulled-back metric, the inclusion
$`j \circ \iota : \partial D \to E` has second fundamental form $`B_q(u, w) = -(h_q(u, w) / c) x` at
a boundary point $`x = q`: the same as for the ball
({name}`TauCeti.immersionSecondFundamentalFormAt_normSqSublevel`), since $`B` does not depend on the
side. -/
theorem immersionSecondFundamentalFormAt_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace hc hn
    haveI := isManifold_normSqGe hc hn
    letI := normSqGeRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqGe hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} →
            {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})) q u w =
      -(c⁻¹ * boundaryInducedForm q u w) • ((q : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}) : E) := by
  let := normSqGeChartedSpace hc hn
  have := isManifold_normSqGe hc hn
  let := normSqGeRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqGe hc hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel
      (contMDiff_neg_norm_sq_model_space (E := E) (k := ∞))
      (isRegularValue_neg_norm_sq (E := E) (neg_ne_zero.2 hc.ne')) hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel
      (contMDiff_neg_norm_sq_model_space (E := E) (k := ∞))
      (isRegularValue_neg_norm_sq (E := E) (neg_ne_zero.2 hc.ne')) hn q,
    mfderiv_inwardUnitNormal_normSqGe hc hn q, boundarySecondFundamentalForm_normSqGe hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact neg_inv_sqrt_mul_smul_inv_sqrt_smul hc.le _ _

/-- *$`\langle B, \nu_{\mathrm{in}} \rangle = -h / \sqrt{c} = \mathrm{II}` on the boundary of the
exterior of a ball.* At a point $`x = q` of the sphere of radius $`\sqrt{c}`, the second fundamental
form of its inclusion into {lean}`E`, paired with the inward unit normal
$`dj(\nu_{\mathrm{in}}) = x / \sqrt{c}` of the exterior, is $`-h_q(u, w) / \sqrt{c}`, which is the
second fundamental form $`\mathrm{II}` of the boundary of the exterior: the sign of $`\mathrm{II}`
follows the side, while $`B` does not. -/
theorem inner_immersionSecondFundamentalFormAt_normSqGe
    (q : letI := normSqGeChartedSpace hc hn
      (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := normSqGeChartedSpace hc hn
    haveI := isManifold_normSqGe hc hn
    letI := normSqGeRiemannianBundle hc hn
    haveI := isContMDiffRiemannianBundle_normSqGe hc hn
    haveI := isManifold_boundary (n := n) (k := 2) {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c}
    ⟪immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} →
            {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c})) q u w,
        mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | -‖x‖ ^ (2 : ℕ) ≤ -c} → E) q
          (inwardUnitNormal q)⟫ = -(√c)⁻¹ * boundaryInducedForm q u w := by
  let := normSqGeChartedSpace hc hn
  have := isManifold_normSqGe hc hn
  let := normSqGeRiemannianBundle hc hn
  have := isContMDiffRiemannianBundle_normSqGe hc hn
  rw [inner_immersionSecondFundamentalFormAt_scalarRegularSublevel
      (contMDiff_neg_norm_sq_model_space (E := E) (k := ∞))
      (isRegularValue_neg_norm_sq (E := E) (neg_ne_zero.2 hc.ne')) hn q u w,
    boundarySecondFundamentalForm_normSqGe hc hn q,
    LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]

end Sphere

/-! ### Projected-norm sublevels and the solid cylinder -/

variable (K : Submodule ℝ E) (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- *The second fundamental form of the boundary of $`\{\|P x\|^2 \le c\}` in {lean}`E`.* For the
projection $`P` onto a subspace {lean}`K` and the regular domain $`D = \{\|P x\|^2 \le c\}` with the
pulled-back metric, the inclusion $`j \circ \iota : \partial D \to E` has second fundamental form
$`B_q(u, w) = -(\langle P U, W \rangle / c) P x` at a boundary point $`x = q`, where
$`U = dj(d\iota(u))` and $`W = dj(d\iota(w))`. -/
theorem immersionSecondFundamentalFormAt_starProjectionSublevel
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    haveI := isManifold_boundary (n := n) (k := 2)
      {x : E | ⟪K.starProjection x, x⟫ ≤ c}
    immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
            {x : E | ⟪K.starProjection x, x⟫ ≤ c})) q u w =
      -(c⁻¹ * ⟪K.starProjection (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E),
          (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q w) : E)⟫) •
        K.starProjection ((q : {x : E | ⟪K.starProjection x, x⟫ ≤ c}) : E) := by
  let := quadricSublevelChartedSpace K.starProjection hc.ne' hn
  have := isManifold_quadricSublevel K.starProjection hc.ne' hn
  let := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
  have := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
  rw [immersionSecondFundamentalFormAt_scalarRegularSublevel
      K.starProjection.contMDiff_inner_apply_self
      (K.starProjection.isRegularValue_inner_apply_self hc.ne') hn q u w,
    ← mfderiv_inwardUnitNormal_scalarRegularSublevel K.starProjection.contMDiff_inner_apply_self
      (K.starProjection.isRegularValue_inner_apply_self hc.ne') hn q,
    mfderiv_inwardUnitNormal_starProjectionSublevel K hc hn q,
    boundarySecondFundamentalForm_starProjectionSublevel_apply K hc hn q u w, div_eq_inv_mul]
  exact inv_sqrt_mul_smul_neg_inv_sqrt_smul hc.le _ _

/-- *$`B` vanishes along {lean}`Kᗮ`.* At a boundary point {lean}`q` of $`\{\|P x\|^2 \le c\}`, if
$`U = dj(d\iota(u))` lies in {lean}`Kᗮ`, then $`B_q(u, w) = 0` for every {lean}`w`. -/
theorem immersionSecondFundamentalFormAt_starProjectionSublevel_eq_zero_of_mem_orthogonal
    (q : letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace K.starProjection hc.ne' hn
    haveI := isManifold_quadricSublevel K.starProjection hc.ne' hn
    letI := quadricSublevelRiemannianBundle K.starProjection hc.ne' hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel K.starProjection hc.ne' hn
    haveI := isManifold_boundary (n := n) (k := 2)
      {x : E | ⟪K.starProjection x, x⟫ ≤ c}
    (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E)
            (Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
                {x : E | ⟪K.starProjection x, x⟫ ≤ c}) q u) : E) ∈ Kᗮ →
      immersionSecondFundamentalFormAt (leviCivitaConnection 𝓘(ℝ, E) E)
        ((Subtype.val : {x : E | ⟪K.starProjection x, x⟫ ≤ c} → E) ∘
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪K.starProjection x, x⟫ ≤ c} →
            {x : E | ⟪K.starProjection x, x⟫ ≤ c})) q u w = 0 := by
  intro hu
  rw [immersionSecondFundamentalFormAt_starProjectionSublevel K hc hn q u w,
    K.starProjection_apply_eq_zero_iff.2 hu]
  have h (x y : E) : -(c⁻¹ * ⟪(0 : E), x⟫) • y = 0 := by simp
  exact h _ _

/-- *The second fundamental form of the unit cylinder in $`\mathbb{R}^3`.* For the solid cylinder
$`\{x_0^2 + x_1^2 \le 1\}` with the flat metric, the inclusion $`j \circ \iota` of its boundary into
$`\mathbb{R}^3` has second fundamental form $`B_q(u, w) = -\langle P U, W \rangle P x` at a boundary
point $`x = q`, where $`P` forgets the last coordinate, $`U = dj(d\iota(u))` and
$`W = dj(d\iota(w))`. -/
theorem immersionSecondFundamentalFormAt_solidCylinder
    (q : letI := solidCylinderChartedSpace; (𝓡∂ (2 + 1)).boundary solidCylinder)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q) :
    letI := solidCylinderChartedSpace
    haveI := isManifold_solidCylinder
    letI := solidCylinderRiemannianBundle
    haveI := isContMDiffRiemannianBundle_solidCylinder
    haveI := isManifold_boundary (n := 2) (k := 2) solidCylinder
    immersionSecondFundamentalFormAt
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))
        ((Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) ∘
          (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder)) q u w =
      -⟪cylinderPlane.starProjection (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
              (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q u) :
              EuclideanSpace ℝ (Fin 3)),
          (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (Subtype.val : solidCylinder → EuclideanSpace ℝ (Fin 3)) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1))
              (Subtype.val : (𝓡∂ (2 + 1)).boundary solidCylinder → solidCylinder) q w) :
              EuclideanSpace ℝ (Fin 3))⟫ •
        cylinderPlane.starProjection ((q : solidCylinder) : EuclideanSpace ℝ (Fin 3)) := by
  rw [immersionSecondFundamentalFormAt_starProjectionSublevel cylinderPlane one_pos
    finrank_euclideanSpace_fin q u w, inv_one, one_mul]

end TauCeti
