/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.TangentSpace
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Boundary.OutwardUnitNormal
public import TauCeti.Geometry.Manifold.Riemannian.InwardUnitNormal
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Geometry.Manifold.MFDeriv.Slice
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Dual
import scripts.DocRoles

set_option doc.verso true

/-!
# The second fundamental form of the boundary

Let $`M` be a Riemannian manifold with boundary modelled on the half-space
$`\mathcal{R}\partial (n + 1)`, with a $`C^1` metric on a $`C^2` manifold, and let
$`q \in \partial M`. The second fundamental form of the boundary at $`q` is the symmetric bilinear
form on the tangent space $`T_q\partial M` of the boundary manifold

$`\mathrm{II}_q(u, w) = -\operatorname{Hess} x^0(d\iota(u), d\iota(w)) / |dx^0_q|`,

where $`\iota : \partial M \to M` is the inclusion, $`x^0` is the normal coordinate of the preferred
half-space chart at $`q` (positive inside, zero on $`\partial M`), and $`\operatorname{Hess}` is the
Riemannian Hessian {name}`TauCeti.Manifold.hessian` of $`M` at the boundary point $`q`. It is
written with $`\varphi = -x^0`, whose unit gradient at $`q` is the outward unit normal
$`\nu_{\mathrm{out}}(q)` ({name}`TauCeti.outwardUnitNormal`):
$`\mathrm{II}_q(u, w) = \operatorname{Hess} \varphi(d\iota(u), d\iota(w)) / |\operatorname{grad} \varphi(q)|`.
The same formula holds with the normal coordinate of every preferred chart whose source contains
$`q`.

With this sign the closed unit ball has $`\mathrm{II} = h`, the induced metric. The boundary is
convex when $`\mathrm{II}` is positive semidefinite, and strictly convex when $`\mathrm{II}` is
positive definite.

## Main declarations

* {forward}`TauCeti.boundaryInducedForm`: the induced metric
  $`h_q(u, w) = \langle d\iota(u), d\iota(w) \rangle` on the tangent space $`T_q\partial M` of the
  boundary manifold, as a bilinear form; it is symmetric and nondegenerate, and positive on nonzero
  vectors ({forward}`TauCeti.boundaryInducedForm_self_pos`).
* {forward}`TauCeti.boundarySecondFundamentalForm`: the second fundamental form $`\mathrm{II}_q` as
  a bilinear form on the tangent space of the boundary manifold at $`q`.
* {forward}`TauCeti.boundarySecondFundamentalForm_isSymm`: it is symmetric.
* {forward}`TauCeti.boundarySecondFundamentalForm_apply_eq_neg_inner_outwardUnitNormal`: for every
  vector field $`W` differentiable at $`q` and tangent to $`\partial M` along $`\partial M` near
  $`q`, with $`W(q) = d\iota(w)`,
  $`\mathrm{II}_q(u, w) = -\langle \nabla_{d\iota(u)} W, \nu_{\mathrm{out}}(q) \rangle = \langle \nabla_{d\iota(u)} W, \nu_{\mathrm{in}}(q) \rangle`.
* {forward}`TauCeti.boundarySecondFundamentalForm_apply_of_mem_chart_source`: the Hessian formula in
  every preferred chart whose source contains $`q`. In particular $`\mathrm{II}_q` does not depend
  on the chart used to define it.
* {forward}`TauCeti.IsBoundaryDefiningFunctionOn.boundarySecondFundamentalForm_apply`: for every
  boundary defining function $`\rho` on a neighbourhood of $`q`,
  $`\mathrm{II}_q(u, w) = -\operatorname{Hess} \rho(d\iota(u), d\iota(w)) / |d\rho_q|`.
* {forward}`TauCeti.boundarySecondFundamentalForm_apply_eq_inner_of_eq_outwardUnitNormal`: for every
  vector field $`N` differentiable at $`q` and equal to $`\nu_{\mathrm{out}}` along $`\partial M`
  near $`q`, $`\mathrm{II}_q(u, w) = \langle \nabla_{d\iota(u)} N, d\iota(w) \rangle`.
* {forward}`TauCeti.inner_leviCivitaConnection_of_eq_inwardUnitNormal`: for every vector field $`N`
  differentiable at $`q` and equal to $`\nu_{\mathrm{in}}` along $`\partial M` near $`q`,
  $`\langle \nabla_{d\iota(u)} N, d\iota(w) \rangle = -\mathrm{II}_q(u, w)`; the inward normal
  reverses the sign of $`\mathrm{II}`.
* {forward}`TauCeti.boundarySecondFundamentalForm_eq_zero_of_dim_one`: in dimension one the tangent
  space of the boundary is zero, so $`\mathrm{II}_q = 0`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), §3.1 (the second fundamental form of the
  boundary and Lemma 3.1.12).
* J. M. Lee, _Introduction to Riemannian Manifolds_, 2nd ed., Springer GTM 176 (2018), Chapter 8.
-/

public section

noncomputable section

open Bundle Filter
open scoped Manifold ContDiff InnerProductSpace Topology

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The *second fundamental form of the boundary* at $`q \in \partial M`: the bilinear form
$`\mathrm{II}_q(u, w) = -\operatorname{Hess} x^0(d\iota(u), d\iota(w)) / |dx^0_q|` on the tangent
space of the boundary manifold at {lean}`q`, where $`\iota : \partial M \to M` is the inclusion and
$`x^0` is the normal coordinate of the preferred chart at {lean}`q`. It is written with
$`\varphi = -x^0`, as
$`\operatorname{Hess} \varphi(d\iota(u), d\iota(w)) / |\operatorname{grad} \varphi(q)|`. The unit
sphere bounding the closed unit ball has $`\mathrm{II} = h`. -/
def boundarySecondFundamentalForm (q : (𝓡∂ (n + 1)).boundary M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :=
  ‖Manifold.mgradient (𝓡∂ (n + 1))
      (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q‖⁻¹ •
    LinearMap.BilinForm.comp
      ((𝓡∂ (n + 1)).hessianForm
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q).toLinearMap₁₂
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q).toLinearMap
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q).toLinearMap

/-- The defining formula of {name}`TauCeti.boundarySecondFundamentalForm`. -/
theorem boundarySecondFundamentalForm_apply (q : (𝓡∂ (n + 1)).boundary M)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    boundarySecondFundamentalForm q u w =
      ‖Manifold.mgradient (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q‖⁻¹ *
      Manifold.hessian (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) (q : M) y).val 0) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w) := by
  simp [boundarySecondFundamentalForm]

/-- The second fundamental form of the boundary is symmetric. -/
theorem boundarySecondFundamentalForm_isSymm (q : (𝓡∂ (n + 1)).boundary M) :
    (boundarySecondFundamentalForm q).IsSymm := by
  refine ⟨fun u w ↦ ?_⟩
  rw [boundarySecondFundamentalForm_apply, boundarySecondFundamentalForm_apply,
    Manifold.hessian_symm _ (contMDiffAt_neg_chartAt_normal (mem_chart_source _ _))]

omit [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
/-- The vector $`d\iota(u)` at $`q \in \partial M` extends to a vector field $`V` on {lean}`M`, and
every function on {lean}`M` vanishing on the boundary near {lean}`q` has zero derivative along
$`V(q) = d\iota(u)`. -/
private theorem exists_extension_mvfderiv_eq_zero (q : (𝓡∂ (n + 1)).boundary M)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    ∃ V : (y : M) → TangentSpace (𝓡∂ (n + 1)) y,
      V q = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u ∧
      ∀ g : M → ℝ, (∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, g p = 0) →
        mvfderiv (𝓡∂ (n + 1)) g q (V q) = 0 := by
  refine ⟨FiberBundle.extend (EuclideanSpace ℝ (Fin (n + 1))) _,
    FiberBundle.extend_apply_self _ _, fun g hg ↦ ?_⟩
  rw [FiberBundle.extend_apply_self]
  exact mvfderiv_mfderiv_apply_eq_zero_of_comp_eventuallyEq_zero hg u

/-- Let {lean}`f` be $`C^2` at $`q \in \partial M` and let {lean}`W` be a vector field
differentiable at {lean}`q`, with $`W(q) = d\iota(w)`, such that $`\operatorname{df}(W)` vanishes at
the boundary points near {lean}`q`. Then
$`\operatorname{Hess} f(d\iota(u), d\iota(w)) = -df_q(\nabla_{d\iota(u)} W)`. -/
private theorem hessian_eq_neg_mvfderiv_of_eventually_mvfderiv_eq_zero {f : M → ℝ}
    {q : (𝓡∂ (n + 1)).boundary M} (hf : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 f q)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)
    {W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hW : MDiffAt (T% W) (q : M))
    (hWq : W q = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w)
    (hfW : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, mvfderiv (𝓡∂ (n + 1)) f p (W p) = 0) :
    Manifold.hessian (𝓡∂ (n + 1)) f q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w) =
      -mvfderiv (𝓡∂ (n + 1)) f q (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M W q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)) := by
  obtain ⟨V, hV, hV0⟩ := exists_extension_mvfderiv_eq_zero q u
  have hH := Manifold.hessian_apply_eq_mvfderiv_sub (q : M) hf V W hW
  -- The function `y ↦ df_y (W y)` vanishes on the boundary near `q`, so its derivative along the
  -- boundary vanishes at `q`.
  rw [hV0 (fun y ↦ mvfderiv (𝓡∂ (n + 1)) f y (W y)) hfW, zero_sub, hV, hWq] at hH
  exact hH

/-- The Hessian formula of {name}`TauCeti.boundarySecondFundamentalForm`, written in a preferred
chart whose source contains {lean}`q`, is
$`-\langle \nabla_{d\iota(u)} W, \nu_{\mathrm{out}}(q) \rangle` for every vector field {lean}`W`
differentiable at {lean}`q`, tangent to the boundary at the boundary points near {lean}`q`, with
$`W(q) = d\iota(w)`. -/
private theorem inv_norm_mul_hessian_eq_neg_inner_outwardUnitNormal {α : M}
    {q : (𝓡∂ (n + 1)).boundary M} (hq : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)
    {W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hW : MDiffAt (T% W) (q : M))
    (hWq : W q = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w)
    (hWt : ∀ᶠ p in 𝓝 q, W p ∈ boundaryTangentSpace p) :
    ‖Manifold.mgradient (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) q‖⁻¹ *
      Manifold.hessian (𝓡∂ (n + 1)) (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w) =
      -⟪CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M W q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u), outwardUnitNormal q⟫_ℝ := by
  -- The derivative of the normal coordinate vanishes on vectors tangent to the boundary.
  have hφW : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q,
      mvfderiv (𝓡∂ (n + 1)) (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) p
        (W p) = 0 := by
    filter_upwards [hWt, ((chartAt (EuclideanHalfSpace (n + 1)) α).open_source.preimage
      continuous_subtypeVal).mem_nhds hq] with p hp hps
    rw [mvfderiv_neg_chartAt_normal_apply hps,
      (mem_boundaryTangentSpace_iff_tangentCoordChange (by rwa [extChartAt_source]) _).mp hp,
      neg_zero]
  rw [hessian_eq_neg_mvfderiv_of_eventually_mvfderiv_eq_zero
      (contMDiffAt_neg_chartAt_normal hq) u w hW hWq hφW,
    outwardUnitNormal_eq_normalize_mgradient (IsManifold.chart_mem_maximalAtlas _) hq,
    real_inner_comm, Manifold.inner_normalize_mgradient, mul_neg]

/-- *The second fundamental form through the connection.* Let {lean}`W` be a vector field on
{lean}`M`, differentiable at $`q \in \partial M`, tangent to the boundary at the boundary points
near {lean}`q`, with $`W(q) = d\iota(w)`. Then
$`\mathrm{II}_q(u, w) = -\langle \nabla_{d\iota(u)} W, \nu_{\mathrm{out}}(q) \rangle`, that is
$`\langle \nabla_{d\iota(u)} W, \nu_{\mathrm{in}}(q) \rangle` for the inward unit normal
$`\nu_{\mathrm{in}} = -\nu_{\mathrm{out}}`. -/
theorem boundarySecondFundamentalForm_apply_eq_neg_inner_outwardUnitNormal
    (q : (𝓡∂ (n + 1)).boundary M) (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)
    {W : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hW : MDiffAt (T% W) (q : M))
    (hWq : W q = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w)
    (hWt : ∀ᶠ p in 𝓝 q, W p ∈ boundaryTangentSpace p) :
    boundarySecondFundamentalForm q u w =
      -⟪CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M W q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u), outwardUnitNormal q⟫_ℝ := by
  rw [boundarySecondFundamentalForm_apply]
  exact inv_norm_mul_hessian_eq_neg_inner_outwardUnitNormal (mem_chart_source _ _) u w hW hWq hWt

/-- *The second fundamental form in a chart.* For every preferred chart whose source contains
{lean}`q`, with normal coordinate $`x^0`,
$`\mathrm{II}_q(u, w) = -\operatorname{Hess} x^0(d\iota(u), d\iota(w)) / |dx^0_q| = \operatorname{Hess} \varphi(d\iota(u), d\iota(w)) / |\operatorname{grad} \varphi(q)|`
for $`\varphi = -x^0`. -/
theorem boundarySecondFundamentalForm_apply_of_mem_chart_source {α : M}
    {q : (𝓡∂ (n + 1)).boundary M} (hq : (q : M) ∈ (chartAt (EuclideanHalfSpace (n + 1)) α).source)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    boundarySecondFundamentalForm q u w =
      ‖Manifold.mgradient (𝓡∂ (n + 1))
        (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) q‖⁻¹ *
      Manifold.hessian (𝓡∂ (n + 1)) (fun y ↦ -(chartAt (EuclideanHalfSpace (n + 1)) α y).val 0) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w) := by
  obtain ⟨W, hW, hWq, hWt⟩ := exists_mdifferentiableAt_extension_mem_boundaryTangentSpace q w
  rw [boundarySecondFundamentalForm_apply_eq_neg_inner_outwardUnitNormal q u w hW hWq hWt,
    inv_norm_mul_hessian_eq_neg_inner_outwardUnitNormal hq u w hW hWq hWt]


/-- *The second fundamental form through a boundary defining function.* For a boundary defining
function {lean}`ρ` on an open set containing $`q \in \partial M`,
$`\mathrm{II}_q(u, w) = -\operatorname{Hess} \rho(d\iota(u), d\iota(w)) / |d\rho_q|`. -/
theorem IsBoundaryDefiningFunctionOn.boundarySecondFundamentalForm_apply {ρ : M → ℝ} {U : Set M}
    (hρ : IsBoundaryDefiningFunctionOn n ρ U) {q : (𝓡∂ (n + 1)).boundary M} (hqU : (q : M) ∈ U)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    boundarySecondFundamentalForm q u w =
      -Manifold.hessian (𝓡∂ (n + 1)) ρ q
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
            (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w) /
        ‖mvfderiv (𝓡∂ (n + 1)) ρ q‖ := by
  obtain ⟨W, hW, hWq, hWt⟩ := exists_mdifferentiableAt_extension_mem_boundaryTangentSpace q w
  have hρq : ContMDiffAt (𝓡∂ (n + 1)) 𝓘(ℝ) 2 ρ q :=
    ((hρ.contMDiffOn (q : M) hqU).contMDiffAt (hρ.isOpen.mem_nhds hqU)).of_le
      (by simp)
  -- The derivative of `ρ` vanishes on vectors tangent to the boundary.
  have hρW : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, mvfderiv (𝓡∂ (n + 1)) ρ p (W p) = 0 := by
    filter_upwards [hWt, (hρ.isOpen.preimage continuous_subtypeVal).mem_nhds hqU] with p hp hpU
    exact (hρ.mvfderiv_eq_zero_iff hpU (W p)).mpr hp
  rw [boundarySecondFundamentalForm_apply_eq_neg_inner_outwardUnitNormal q u w hW hWq hWt,
    hessian_eq_neg_mvfderiv_of_eventually_mvfderiv_eq_zero hρq u w hW hWq hρW,
    ← Manifold.inner_mgradient, hρ.mgradient_eq_norm_smul_inwardUnitNormal hqU,
    inwardUnitNormal_def, real_inner_smul_left, inner_neg_left, real_inner_comm,
    eq_div_iff (hρ.norm_mvfderiv_pos hqU q.property).ne']
  -- `-⟨ν, ∇W⟩ * |dρ_q| = -(-(|dρ_q| * -⟨ν, ∇W⟩))`
  ring


/-- *The second fundamental form through an extension of the outward normal.* Let {lean}`N` be a
vector field on {lean}`M`, differentiable at $`q \in \partial M`, equal to the outward unit normal
at the boundary points near {lean}`q`. Then
$`\mathrm{II}_q(u, w) = \langle \nabla_{d\iota(u)} N, d\iota(w) \rangle`; with the inward normal
$`\nu_{\mathrm{in}} = -N` this is
$`-\langle \nabla_{d\iota(u)} \nu_{\mathrm{in}}, d\iota(w) \rangle`. -/
theorem boundarySecondFundamentalForm_apply_eq_inner_of_eq_outwardUnitNormal
    (q : (𝓡∂ (n + 1)).boundary M) (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)
    {N : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hN : MDiffAt (T% N) (q : M))
    (hNν : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, N p = outwardUnitNormal p) :
    boundarySecondFundamentalForm q u w =
      ⟪CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u),
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w⟫_ℝ := by
  obtain ⟨W, hW, hWq, hWt⟩ := exists_mdifferentiableAt_extension_mem_boundaryTangentSpace q w
  obtain ⟨V, hV, hV0⟩ := exists_extension_mvfderiv_eq_zero q u
  -- Metric compatibility: `d⟨N, W⟩(V) = ⟨∇_V N, W⟩ + ⟨N, ∇_V W⟩` at `q`.
  have hc :=
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡∂ (n + 1)) (M := M)
      ).mvfderiv_inner_eq (x := (q : M)) V hN hW
  -- The function `⟨N, W⟩` vanishes on the boundary near `q`.
  have hgι : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, ⟪N p, W p⟫_ℝ = 0 := by
    filter_upwards [hWt, hNν] with p hp hpN
    rw [hpN]
    exact inner_outwardUnitNormal_of_mem_boundaryTangentSpace hp
  rw [hV0 (fun y ↦ ⟪N y, W y⟫_ℝ) hgι] at hc
  simp only [hV] at hc
  rw [boundarySecondFundamentalForm_apply_eq_neg_inner_outwardUnitNormal q u w hW hWq hWt,
    ← hWq, ← hNν.self_of_nhds, real_inner_comm (N q)]
  linarith

/-- *The inward normal reverses the sign of the second fundamental form.* For every vector field
{lean}`N` on {lean}`M`, differentiable at $`q \in \partial M` and equal to the inward unit normal at
the boundary points near {lean}`q`,
$`\langle \nabla_{d\iota(u)} N, d\iota(w) \rangle = -\mathrm{II}_q(u, w)`. -/
theorem inner_leviCivitaConnection_of_eq_inwardUnitNormal
    (q : (𝓡∂ (n + 1)).boundary M) (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q)
    {N : (y : M) → TangentSpace (𝓡∂ (n + 1)) y} (hN : MDiffAt (T% N) (q : M))
    (hNν : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q, N p = inwardUnitNormal p) :
    ⟪CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u),
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
        (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w⟫_ℝ =
      -boundarySecondFundamentalForm q u w := by
  -- `-N` extends the outward unit normal.
  have hN' : MDiffAt (T% ((-1 : ℝ) • N)) (q : M) :=
    mdifferentiableAt_const.smul_section hN
  have hNν' : ∀ᶠ p : (𝓡∂ (n + 1)).boundary M in 𝓝 q,
      ((-1 : ℝ) • N) (p : M) = outwardUnitNormal p := by
    filter_upwards [hNν] with p hp
    rw [Pi.smul_apply, hp, neg_one_smul, neg_inwardUnitNormal]
  rw [boundarySecondFundamentalForm_apply_eq_inner_of_eq_outwardUnitNormal q u w hN' hNν',
    (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).isCovariantDerivativeOn.smul_const
      (s := Set.univ) (-1 : ℝ) hN, neg_one_smul, neg_apply, inner_neg_left, neg_neg]

/-! ### The induced metric -/

section InducedForm

omit [IsManifold (𝓡∂ (n + 1)) 2 M]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The *induced metric* $`h_q(u, w) = \langle d\iota(u), d\iota(w) \rangle` on the tangent space of
the boundary at $`q \in \partial M`, as a bilinear form, where $`\iota : \partial M \to M` is the
inclusion. -/
def boundaryInducedForm (q : (𝓡∂ (n + 1)).boundary M) :
    LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :=
  (innerₗ (TangentSpace (𝓡∂ (n + 1)) (q : M))).compl₁₂
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q).toLinearMap
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
      (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q).toLinearMap

/-- The defining formula of {name}`TauCeti.boundaryInducedForm`. -/
theorem boundaryInducedForm_apply (q : (𝓡∂ (n + 1)).boundary M)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    boundaryInducedForm q u w =
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q u,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary M → M) q w⟫_ℝ :=
  (rfl)

/-- The induced metric is symmetric. -/
theorem boundaryInducedForm_isSymm (q : (𝓡∂ (n + 1)).boundary M) :
    (boundaryInducedForm q).IsSymm :=
  ⟨fun u w ↦ by rw [boundaryInducedForm_apply, real_inner_comm, ← boundaryInducedForm_apply]⟩

/-- The induced metric is nondegenerate: the differential of the inclusion is injective. -/
theorem boundaryInducedForm_nondegenerate (q : (𝓡∂ (n + 1)).boundary M) :
    (boundaryInducedForm q).Nondegenerate :=
  nondegenerate_inner_comp (injective_mfderiv_subtypeVal_boundary q)

/-- The induced metric is nonnegative on the diagonal: $`h_q(u, u) \ge 0`. -/
theorem boundaryInducedForm_self_nonneg (q : (𝓡∂ (n + 1)).boundary M)
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    0 ≤ boundaryInducedForm q u u := by
  rw [boundaryInducedForm_apply]
  exact real_inner_self_nonneg

/-- The induced metric is positive on nonzero vectors: $`h_q(u, u) > 0` for $`u \ne 0`, since the
differential of the inclusion is injective. -/
theorem boundaryInducedForm_self_pos (q : (𝓡∂ (n + 1)).boundary M)
    {u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q} (hu : u ≠ 0) :
    0 < boundaryInducedForm q u u := by
  rw [boundaryInducedForm_apply]
  exact real_inner_self_pos.2 fun h ↦
    hu ((map_eq_zero_iff _ (injective_mfderiv_subtypeVal_boundary q)).1 h)

/-- The induced metric is the inner product of $`T_q\partial M \subseteq T_qM`, transported along
{name}`TauCeti.boundaryTangentEquiv`. -/
theorem boundaryInducedForm_eq_inner_boundaryTangentEquiv (q : (𝓡∂ (n + 1)).boundary M)
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    boundaryInducedForm q u w = ⟪boundaryTangentEquiv q u, boundaryTangentEquiv q w⟫_ℝ := by
  rw [Submodule.coe_inner, coe_boundaryTangentEquiv_apply, coe_boundaryTangentEquiv_apply,
    boundaryInducedForm_apply]

end InducedForm

/-! ### Dimension one -/

section DimOne

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (0 + 1)) M]
  [IsManifold (𝓡∂ (0 + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (0 + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (0 + 1)) 1 (EuclideanSpace ℝ (Fin (0 + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (0 + 1)) x)]

/-- On a one-dimensional Riemannian manifold with boundary, the second fundamental form of the
boundary is the zero form: the tangent space of the boundary is zero. -/
@[simp]
theorem boundarySecondFundamentalForm_eq_zero_of_dim_one (q : (𝓡∂ (0 + 1)).boundary M) :
    boundarySecondFundamentalForm q = 0 := by
  ext u w
  rw [Subsingleton.elim w 0]
  exact map_zero (boundarySecondFundamentalForm q u)

end DimOne

end TauCeti
