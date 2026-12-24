/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.RegularValue.NormSq
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.InwardUnitNormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import scripts.DocRoles

set_option doc.verso true

/-!
# Quadric sublevels and the ellipse

Let $`E` be a real inner product space of dimension $`n + 1` with its flat metric, $`A` a continuous
linear endomorphism of $`E` and $`c \ne 0`. Then $`c` is a regular value of the quadratic form
$`x \mapsto \langle A x, x \rangle` ({name}`ContinuousLinearMap.isRegularValue_inner_apply_self`),
so the quadric sublevel $`D = \{\langle A x, x \rangle \le c\}` is a manifold with boundary; we give
it the metric pulled back along the inclusion $`j : D \to E`. At a boundary point $`x`, $`A x \ne 0`
({forward}`TauCeti.apply_ne_zero_of_mem_boundary_quadricSublevel`). Write $`U = dj\, d\iota\, u`,
$`W = dj\, d\iota\, w` for the inclusion $`\iota : \partial D \to D`, so that
$`h(u, w) = \langle U, W \rangle` ({forward}`TauCeti.boundaryInducedForm_quadricSublevel_apply`). If
$`A` is symmetric, the quadratic form has gradient $`2 A x`
({name (scope := "TauCeti.Analysis.InnerProductSpace.Calculus")}`LinearMap.IsSymmetric.hasGradientAt_inner_apply_self`)
and Hessian $`2 \langle A v, w \rangle`
({name}`LinearMap.IsSymmetric.hessian_inner_apply_self_model_space`), and:

* $`dj(\nu_{\mathrm{in}}) = -A x / |A x|`
  ({forward}`TauCeti.mfderiv_inwardUnitNormal_quadricSublevel`), so a tangent vector $`V` of $`D` is
  tangent to the boundary iff $`dj V \bot A x`
  ({forward}`TauCeti.mem_boundaryTangentSpace_quadricSublevel_iff`), and the vectors $`U` are
  exactly those orthogonal to $`A x`
  ({forward}`TauCeti.inner_mfderiv_boundary_quadricSublevel_eq_zero`,
  {forward}`TauCeti.exists_mfderiv_boundary_quadricSublevel_eq_iff`);
* $`\mathrm{II}_q(u, w) = \langle A U, W \rangle / |A x|`
  ({forward}`TauCeti.boundarySecondFundamentalForm_quadricSublevel_apply`).

*The ellipse*: for $`a, b > 0` the solid ellipse
$`\{x_0^2/a^2 + x_1^2/b^2 \le 1\} \subseteq \mathbb{R}^2` ({forward}`TauCeti.solidEllipse`,
{forward}`TauCeti.mem_solidEllipse_iff`) is the quadric sublevel of
$`A = \operatorname{diag}(a^{-2}, b^{-2})` ({forward}`TauCeti.inner_ellipseOperator_apply_self`). At
its vertex $`(a, 0)` the tangent line is the $`x_1`-axis, $`|A x| = 1/a` and
$`\mathrm{II} = (a / b^2)\, h`
({forward}`TauCeti.boundarySecondFundamentalForm_solidEllipse_vertex`): the curvature of the ellipse
at its vertex is $`a/b^2`.

The sets are written $`\{x \in E \mid \langle A x, x \rangle \le c\}`.
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## The quadric sublevel $`\{\langle A x, x \rangle \le c\}` -/

section Sublevel

variable [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {n : ℕ}
  {c : ℝ} (hc : c ≠ 0) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas of the quadric sublevel $`\{\langle A x, x \rangle \le c\}`:
{name}`TauCeti.scalarRegularSublevelChartedSpace` for $`x \mapsto \langle A x, x \rangle` at its
regular value {lean}`c`.
-/
abbrev quadricSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ⟪A x, x⟫ ≤ c} :=
  scalarRegularSublevelChartedSpace (A.contMDiff_inner_apply_self.of_le ENat.LEInfty.out)
    (A.isRegularValue_inner_apply_self hc) hn

/-- The quadric sublevel $`\{\langle A x, x \rangle \le c\}` is a smooth manifold with boundary. -/
theorem isManifold_quadricSublevel :
    letI := quadricSublevelChartedSpace A hc hn
    IsManifold (𝓡∂ (n + 1)) ∞ {x : E | ⟪A x, x⟫ ≤ c} :=
  isManifold_scalarRegularSublevel (A.isRegularValue_inner_apply_self hc) hn ENat.LEInfty.out
    A.contMDiff_inner_apply_self

/-- The flat metric of {lean}`E` pulled back to the quadric sublevel
$`\{\langle A x, x \rangle \le c\}` along its inclusion: {name}`TauCeti.scalarRegularSublevelMetric`
for $`x \mapsto \langle A x, x \rangle` at {lean}`c`. -/
abbrev quadricSublevelMetric :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    ContMDiffRiemannianMetric (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  scalarRegularSublevelMetric A.contMDiff_inner_apply_self
    (A.isRegularValue_inner_apply_self hc) hn

/-- The Riemannian structure of the quadric sublevel given by
{name}`TauCeti.quadricSublevelMetric`. -/
abbrev quadricSublevelRiemannianBundle :
    letI := quadricSublevelChartedSpace A hc hn
    RiemannianBundle (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := quadricSublevelChartedSpace A hc hn
  haveI := isManifold_quadricSublevel A hc hn
  ⟨(quadricSublevelMetric A hc hn).toRiemannianMetric⟩

/-- The metric {name}`TauCeti.quadricSublevelMetric` of the quadric sublevel is smooth. -/
theorem isContMDiffRiemannianBundle_quadricSublevel :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : {x : E | ⟪A x, x⟫ ≤ c} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
  letI := quadricSublevelChartedSpace A hc hn
  haveI := isManifold_quadricSublevel A hc hn
  isContMDiffRiemannianBundle_scalarRegularSublevel A.contMDiff_inner_apply_self
    (A.isRegularValue_inner_apply_self hc) hn

/-- A boundary point $`x` of the quadric sublevel lies on the quadric:
$`\langle A x, x \rangle = c`. -/
theorem inner_apply_self_eq_of_mem_boundary_quadricSublevel
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) :
    ⟪A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E), ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = c :=
  (Set.ext_iff.1 (boundary_scalarRegularSublevel (A.isRegularValue_inner_apply_self hc) hn
    le_rfl (A.contMDiff_inner_apply_self.of_le ENat.LEInfty.out)) q).1 q.property

/-- At a boundary point $`x` of the quadric sublevel, $`A x \ne 0`, since
$`\langle A x, x \rangle = c \ne 0`. -/
theorem apply_ne_zero_of_mem_boundary_quadricSublevel
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) :
    A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E) ≠ 0 := by
  intro h
  have h' := inner_apply_self_eq_of_mem_boundary_quadricSublevel A hc hn q
  rw [h, inner_zero_left] at h'
  exact hc h'.symm

/-- *The induced metric of the boundary of the quadric sublevel* is the inner product of {lean}`E`:
$`h_q(u, w) = \langle U, W \rangle`, where $`U = dj\, d\iota\, u`, $`W = dj\, d\iota\, w` for the
inclusions $`j : D \to E` and $`\iota : \partial D \to D`. -/
theorem boundaryInducedForm_quadricSublevel_apply
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    boundaryInducedForm q u w =
      ⟪(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q w) : E)⟫ := by
  let := quadricSublevelChartedSpace A hc hn
  have := isManifold_quadricSublevel A hc hn
  let := quadricSublevelRiemannianBundle A hc hn
  rw [boundaryInducedForm_scalarRegularSublevel_apply A.contMDiff_inner_apply_self
      (A.isRegularValue_inner_apply_self hc) hn q u w,
    TauCeti.Manifold.inner_tangentSpace_vectorSpace, NormedSpace.fromTangentSpace_apply,
    NormedSpace.fromTangentSpace_apply]

/-! The normal and the second fundamental form, for a symmetric $`A`. -/

section Symmetric

variable {A}
include hA

/-- *The inward unit normal of the quadric sublevel.* The differential of the inclusion $`j` maps
the inward unit normal at a boundary point $`x` to $`-A x / \|A x\|`. -/
theorem mfderiv_inwardUnitNormal_quadricSublevel
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
        (inwardUnitNormal q) =
      -(‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖⁻¹ • A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)) := by
  rw [mfderiv_inwardUnitNormal_scalarRegularSublevel A.contMDiff_inner_apply_self
    (A.isRegularValue_inner_apply_self hc) hn q,
    hA.norm_mgradient_inner_apply_self_model_space]
  congr 1
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) _).injective
  rw [map_smul, hA.fromTangentSpace_mgradient_inner_apply_self_model_space, smul_smul]
  refine Eq.trans ?_ (NormedSpace.fromTangentSpace_apply _ _).symm
  have : ‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (apply_ne_zero_of_mem_boundary_quadricSublevel A hc hn q)
  congr 1
  field_simp

/-- *Tangency to the boundary of the quadric sublevel.* A tangent vector {lean}`V` of the quadric
sublevel at a boundary point $`x` is tangent to the boundary exactly when its image
$`\operatorname{dj}(V)` in {lean}`E` under the inclusion $`j : D \to E` is orthogonal to $`A x`. -/
theorem mem_boundaryTangentSpace_quadricSublevel_iff
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (V : letI := quadricSublevelChartedSpace A hc hn
      TangentSpace (𝓡∂ (n + 1)) (q : {x : E | ⟪A x, x⟫ ≤ c})) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    V ∈ boundaryTangentSpace q ↔
      ⟪(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q V : E),
        A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = 0 := by
  let := quadricSublevelChartedSpace A hc hn
  have := isManifold_quadricSublevel A hc hn
  let := quadricSublevelRiemannianBundle A hc hn
  rw [mem_boundaryTangentSpace_iff_inner_inwardUnitNormal_eq_zero,
    ← (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel A.contMDiff_inner_apply_self
      (A.isRegularValue_inner_apply_self hc) hn).inner_mfderiv,
    mfderiv_inwardUnitNormal_quadricSublevel hA hc hn q]
  -- Stated over `E`, so that it applies to the vector `dj V : TangentSpace 𝓘(ℝ, E) x`.
  have aux (X y : E) (r : ℝ) (hr : r ≠ 0) : ⟪X, -(r • y)⟫ = 0 ↔ ⟪X, y⟫ = 0 := by
    rw [inner_neg_right, inner_smul_right, neg_eq_zero, mul_eq_zero, or_iff_right hr]
  exact aux _ _ _
    (inv_ne_zero (norm_ne_zero_iff.2 (apply_ne_zero_of_mem_boundary_quadricSublevel A hc hn q)))

/-- *Tangent vectors of the boundary of the quadric sublevel* are orthogonal to $`A x`: read in
{lean}`E` through the inclusions $`\iota : \partial D \to D` and $`j : D \to E`,
$`\langle dj\, d\iota\, u, A x \rangle = 0`. -/
theorem inner_mfderiv_boundary_quadricSublevel_eq_zero
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    ⟪(mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
              {x : E | ⟪A x, x⟫ ≤ c}) q u) : E),
        A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = 0 :=
  letI := quadricSublevelChartedSpace A hc hn
  haveI := isManifold_quadricSublevel A hc hn
  letI := quadricSublevelRiemannianBundle A hc hn
  (mem_boundaryTangentSpace_quadricSublevel_iff hA hc hn q _).1
    (mfderiv_subtypeVal_mem_boundaryTangentSpace q u)

/-- *The tangent space of the boundary of the quadric sublevel.* Read in {lean}`E` through the
inclusions $`\iota : \partial D \to D` and $`j : D \to E`, the tangent vectors of the boundary at
$`x` are exactly the vectors orthogonal to $`A x`. -/
theorem exists_mfderiv_boundary_quadricSublevel_eq_iff
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c}) (U : E) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    (∃ u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q,
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q u) : E) = U) ↔
      ⟪U, A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)⟫ = 0 := by
  let := quadricSublevelChartedSpace A hc hn
  have := isManifold_quadricSublevel A hc hn
  let := quadricSublevelRiemannianBundle A hc hn
  constructor
  · rintro ⟨u, rfl⟩
    exact inner_mfderiv_boundary_quadricSublevel_eq_zero hA hc hn q u
  · intro hU
    obtain ⟨V, rfl⟩ := (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel
      A.contMDiff_inner_apply_self (A.isRegularValue_inner_apply_self hc) hn).mfderiv_surjective
      q U
    have hV := (mem_boundaryTangentSpace_quadricSublevel_iff hA hc hn q V).2 hU
    rw [boundaryTangentSpace_def, LinearMap.mem_range] at hV
    obtain ⟨u, hu⟩ := hV
    exact ⟨u, congrArg _ hu⟩

/-- *The second fundamental form of the quadric.* At a boundary point $`x` of the quadric sublevel,
$`\mathrm{II}_q(u, w) = \langle A U, W \rangle / \|A x\|`, where $`U = dj\, d\iota\, u`,
$`W = dj\, d\iota\, w` for the inclusions $`j : D \to E` and $`\iota : \partial D \to D`. -/
theorem boundarySecondFundamentalForm_quadricSublevel_apply
    (q : letI := quadricSublevelChartedSpace A hc hn
      (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := quadricSublevelChartedSpace A hc hn
    haveI := isManifold_quadricSublevel A hc hn
    letI := quadricSublevelRiemannianBundle A hc hn
    haveI := isContMDiffRiemannianBundle_quadricSublevel A hc hn
    boundarySecondFundamentalForm q u w =
      ⟪A (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q u) : E),
        (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (Subtype.val : {x : E | ⟪A x, x⟫ ≤ c} → E) q
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
              (Subtype.val : (𝓡∂ (n + 1)).boundary {x : E | ⟪A x, x⟫ ≤ c} →
                {x : E | ⟪A x, x⟫ ≤ c}) q w) : E)⟫ /
        ‖A ((q : {x : E | ⟪A x, x⟫ ≤ c}) : E)‖ := by
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply A.contMDiff_inner_apply_self
    (A.isRegularValue_inner_apply_self hc) hn q u w,
    hA.hessian_inner_apply_self_model_space,
    hA.norm_mgradient_inner_apply_self_model_space, mul_div_mul_left _ _ two_ne_zero,
    NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply]

end Symmetric

end Sublevel

/-! ### The ellipse -/

section Ellipse

/-- The symmetric operator $`\operatorname{diag}(a^{-2}, b^{-2})` on $`\mathbb{R}^2`,
$`x \mapsto (x_0 / a^2, x_1 / b^2)`, whose quadric $`\langle A x, x \rangle = x_0^2/a^2 + x_1^2/b^2`
({forward}`TauCeti.inner_ellipseOperator_apply_self`) defines the ellipse with semi-axes {lean}`a`
and {lean}`b`. -/
def ellipseOperator (a b : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (a⁻¹ ^ 2) • (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1) +
    (b⁻¹ ^ 2) • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single 1 1)

/-- The coordinates of $`\operatorname{diag}(a^{-2}, b^{-2})\, x`. -/
@[simp]
theorem ellipseOperator_apply (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ellipseOperator a b x = !₂[a⁻¹ ^ 2 * x 0, b⁻¹ ^ 2 * x 1] := by
  ext i
  fin_cases i <;> simp [ellipseOperator]

/-- $`\langle \operatorname{diag}(a^{-2}, b^{-2})\, v, w \rangle = v_0 w_0 / a^2 + v_1 w_1 / b^2`.
-/
theorem inner_ellipseOperator_apply (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipseOperator a b v, w⟫ = a⁻¹ ^ 2 * v 0 * w 0 + b⁻¹ ^ 2 * v 1 * w 1 := by
  rw [ellipseOperator_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- The quadric of $`\operatorname{diag}(a^{-2}, b^{-2})` is $`x_0^2/a^2 + x_1^2/b^2`. -/
theorem inner_ellipseOperator_apply_self (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪ellipseOperator a b x, x⟫ = x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 := by
  rw [inner_ellipseOperator_apply]
  field_simp

/-- $`\operatorname{diag}(a^{-2}, b^{-2})` is symmetric. -/
theorem isSymmetric_ellipseOperator (a b : ℝ) :
    ((ellipseOperator a b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsSymmetric := by
  intro v w
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_ellipseOperator_apply, real_inner_comm, inner_ellipseOperator_apply]
  ring

/-- The solid ellipse $`\{x_0^2/a^2 + x_1^2/b^2 \le 1\} \subseteq \mathbb{R}^2` with semi-axes
{lean}`a` and {lean}`b`, as the quadric sublevel $`\{\langle A x, x \rangle \le 1\}` of
$`A = \operatorname{diag}(a^{-2}, b^{-2})`. -/
abbrev solidEllipse (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ⟪ellipseOperator a b x, x⟫ ≤ 1}

variable {a b : ℝ}

/-- A point of $`\mathbb{R}^2` lies in the solid ellipse iff $`x_0^2/a^2 + x_1^2/b^2 \le 1`. -/
theorem mem_solidEllipse_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ solidEllipse a b ↔ x 0 ^ 2 / a ^ 2 + x 1 ^ 2 / b ^ 2 ≤ 1 := by
  rw [Set.mem_ofPred_eq, inner_ellipseOperator_apply_self]

variable (a b) in
/-- The half-space atlas of the solid ellipse, {name}`TauCeti.quadricSublevelChartedSpace`. -/
abbrev solidEllipseChartedSpace :
    ChartedSpace (EuclideanHalfSpace (1 + 1)) (solidEllipse a b) :=
  quadricSublevelChartedSpace (ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The solid ellipse is a smooth manifold with boundary. -/
theorem isManifold_solidEllipse :
    letI := solidEllipseChartedSpace a b
    IsManifold (𝓡∂ (1 + 1)) ∞ (solidEllipse a b) :=
  isManifold_quadricSublevel (ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The flat metric of $`\mathbb{R}^2` restricted to the solid ellipse,
{name}`TauCeti.quadricSublevelRiemannianBundle`. -/
abbrev solidEllipseRiemannianBundle :
    letI := solidEllipseChartedSpace a b
    RiemannianBundle (fun x : solidEllipse a b ↦ TangentSpace (𝓡∂ (1 + 1)) x) :=
  quadricSublevelRiemannianBundle (ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

variable (a b) in
/-- The metric {name}`TauCeti.solidEllipseRiemannianBundle` of the solid ellipse is smooth. -/
theorem isContMDiffRiemannianBundle_solidEllipse :
    letI := solidEllipseChartedSpace a b
    haveI := isManifold_solidEllipse a b
    letI := solidEllipseRiemannianBundle a b
    IsContMDiffRiemannianBundle (𝓡∂ (1 + 1)) ∞ (EuclideanSpace ℝ (Fin (1 + 1)))
      (fun x : solidEllipse a b ↦ TangentSpace (𝓡∂ (1 + 1)) x) :=
  isContMDiffRiemannianBundle_quadricSublevel (ellipseOperator a b) one_ne_zero
    finrank_euclideanSpace_fin

/-- At a point {lean}`x` with $`\operatorname{diag}(a^{-2}, b^{-2})\, x = (a^{-1}, 0)`, for vectors
{lean}`U`, {lean}`W` orthogonal to it (on the $`x_1`-axis),
$`\langle \operatorname{diag}(a^{-2}, b^{-2})\, U, W \rangle / a^{-1} = (a / b^2) \langle U, W \rangle`.
-/
private theorem inner_ellipseOperator_div_of_vertex (ha : 0 < a) {x U W : EuclideanSpace ℝ (Fin 2)}
    (hx : ellipseOperator a b x = !₂[a⁻¹, 0]) (hU : ⟪U, ellipseOperator a b x⟫ = 0)
    (hW : ⟪W, ellipseOperator a b x⟫ = 0) :
    ⟪ellipseOperator a b U, W⟫ / a⁻¹ = a / b ^ 2 * ⟪U, W⟫ := by
  rw [hx, EuclideanSpace.inner_eq_star_dotProduct] at hU hW
  have hU0 : U 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two, ha.ne'] using hU
  have hW0 : W 0 = 0 := by simpa [dotProduct, Fin.sum_univ_two, ha.ne'] using hW
  rw [inner_ellipseOperator_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, hU0, hW0, star_trivial]
  field_simp
  ring

/-- *The curvature of the ellipse at its vertex.* For $`a > 0`, at the vertex $`(a, 0)` of the solid
ellipse $`\{x_0^2/a^2 + x_1^2/b^2 \le 1\} \subseteq \mathbb{R}^2`, the quadric sublevel of
$`\operatorname{diag}(a^{-2}, b^{-2})`, the second fundamental form of the boundary is
$`\mathrm{II} = (a / b^2)\, h`. For $`a < 0` the vertex formula fails: $`\|A x\| = 1/|a|` and
$`\mathrm{II} = (|a| / b^2)\, h`. -/
theorem boundarySecondFundamentalForm_solidEllipse_vertex (ha : 0 < a)
    (q : letI := solidEllipseChartedSpace a b
      (𝓡∂ (1 + 1)).boundary (solidEllipse a b))
    (hq : ((q : solidEllipse a b) : EuclideanSpace ℝ (Fin 2)) = !₂[a, 0]) :
    letI := solidEllipseChartedSpace a b
    haveI := isManifold_solidEllipse a b
    letI := solidEllipseRiemannianBundle a b
    haveI := isContMDiffRiemannianBundle_solidEllipse a b
    boundarySecondFundamentalForm q = (a / b ^ 2) • boundaryInducedForm q := by
  have hA := isSymmetric_ellipseOperator a b
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1 := finrank_euclideanSpace_fin
  let := quadricSublevelChartedSpace (ellipseOperator a b) one_ne_zero hn
  have := isManifold_quadricSublevel (ellipseOperator a b) one_ne_zero hn
  let := quadricSublevelRiemannianBundle (ellipseOperator a b) one_ne_zero hn
  have := isContMDiffRiemannianBundle_quadricSublevel (ellipseOperator a b) one_ne_zero hn
  have hAq : ellipseOperator a b ((q : solidEllipse a b) :
      EuclideanSpace ℝ (Fin 2)) = !₂[a⁻¹, 0] := by
    rw [hq]
    ext i
    fin_cases i
    · simp [sq, ha.ne']
    · simp
  have hnorm : ‖ellipseOperator a b ((q : solidEllipse a b) :
      EuclideanSpace ℝ (Fin 2))‖ = a⁻¹ := by
    rw [hAq]
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, ha.le]
  ext u w
  rw [boundarySecondFundamentalForm_quadricSublevel_apply hA one_ne_zero hn q u w, hnorm,
    LinearMap.smul_apply, LinearMap.smul_apply,
    boundaryInducedForm_quadricSublevel_apply (ellipseOperator a b) one_ne_zero hn q u w,
    smul_eq_mul]
  exact inner_ellipseOperator_div_of_vertex ha hAq
    (inner_mfderiv_boundary_quadricSublevel_eq_zero hA one_ne_zero hn q u)
    (inner_mfderiv_boundary_quadricSublevel_eq_zero hA one_ne_zero hn q w)

end Ellipse

end TauCeti
