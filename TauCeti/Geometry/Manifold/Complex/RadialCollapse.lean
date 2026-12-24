/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Diffeomorph.Extend
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.Manifold.Surface
import TauCeti.Analysis.InnerProductSpace.Radial.Rescale
import TauCeti.Topology.Algebra.Module.Determinant
import scripts.DocRoles

set_option doc.verso true

/-!
# Collapsing a coordinate disc of a Riemann surface

Let $`N` be a Riemann surface, $`x_0 \in N`, and read $`N` near $`x_0` in the chart at $`x_0`, with
centre $`c`, the image of $`x_0`. For radii $`0 < \delta < R` such that the closed disc of radius
$`\delta` about $`c` lies in the chart, this file constructs a smooth family $`\rho t`,
$`t \in [0, 1]`, of self-maps of $`N` ({forward}`TauCeti.exists_contMDiff_family_collapse_disc`)
such that, writing $`D` and $`U` for the discs of radii $`\delta` and $`R` about $`x_0` in the
chart:

* $`\rho 0` is the identity, and every $`\rho t` maps $`U` into itself and fixes every point outside
  a compact subset of $`U`; so $`\rho` is an isotopy from the identity, supported in $`U`;
* $`\rho 1` is constant on $`D`, with value $`x_0`;
* $`\rho 1` has nonnegative Jacobian: it pulls every two-form taming the complex structure back to a
  form which is nonnegative on positively oriented pairs, although it is not injective.

The family is constructed in the chart. There $`\rho 1` is taken to be the radial collapse
$`\zeta \mapsto c + b (|\zeta - c|) (\zeta - c)` of {name}`TauCeti.exists_collapse_closedBall`, for
a smooth nondecreasing profile $`b` vanishing on $`[0, \delta]` and equal to $`1` beyond some radius
smaller than $`R`, and $`\rho t` the straight-line interpolation
$`\zeta \mapsto \zeta + t (\rho 1 \zeta - \zeta)` of
{name}`TauCeti.exists_family_collapse_closedBall`, which stays in every disc about $`c` by
convexity. The family is transplanted from the chart to $`N` by {name}`TauCeti.chartExtend`, which
keeps the joint smoothness in $`(t, x)`.

On the Riemann sphere $`\operatorname{OnePoint}(\mathbb{C})` at $`x_0 = \infty` the chart is
$`z \mapsto 1 / z` onto all of $`\mathbb{C}`, so every pair of radii $`0 < \delta < R` is allowed.
There $`\rho 1` collapses a small round cap about $`\infty` to $`\infty` without leaving a larger
cap and without reversing orientation anywhere, and $`t \mapsto \rho t` is the radial interpolation
joining it to the identity. These are the maps by which the strip reparametrization
{name (scope := "TauCeti.Geometry.Manifold.Diffeomorph.StripReparam")}`TauCeti.stripReparam`
straightens the diffeomorphism of $`S^2 \times S^2` built from two families of holomorphic spheres
near the two cap spheres, in Gromov's recognition of the standard symplectic $`\mathbb{R}^4` among
symplectic four-manifolds standard at infinity: the family is the input of
{name (scope := "TauCeti.Geometry.Diffeomorphism.Diffeotopy.StripReparam")}`TauCeti.Diffeotopy.stripReparam`,
and the sign of the Jacobian is the hypothesis on $`\rho` of
{name (scope := "TauCeti.Geometry.Symplectic.Manifold.StripReparam")}`TauCeti.SmoothTwoForm.eval₂_mpullback_prod_stripReparam_pos_of_mem_right`.

The Jacobian is controlled through the chart. Holomorphic maps between Riemann surfaces have real
derivatives commuting with multiplication by $`i`, hence of nonnegative determinant
({name}`MDifferentiableAt.det_mfderiv_nonneg`, in
{module}`TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure`). Near a point $`w` of the chart,
$`\rho 1` reads as a plane map $`\varphi` of nonnegative Jacobian between the chart and its inverse,
so its derivative at $`w` has nonnegative determinant
({name}`TauCeti.det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp`, in the same file); away
from the chart it is the identity near $`w` ({forward}`TauCeti.det_mfderiv_chartExtend_nonneg`). A
real-linear map of nonnegative determinant between tangent planes of a Riemann surface keeps
nonnegative every two-form taming the complex structure on the images of positively oriented pairs
({name}`TauCeti.SmoothTwoForm.Tames.eval₂_map_nonneg_of_det_nonneg`, in
{module}`TauCeti.Geometry.Symplectic.Manifold.Surface`).

## Main results

* {forward}`TauCeti.det_mfderiv_chartExtend_nonneg`: the extension through a chart of a compactly
  supported plane map of nonnegative Jacobian has nonnegative Jacobian.
* {forward}`TauCeti.exists_contMDiff_family_collapse_disc`: the radial collapse of a coordinate disc
  and its radial interpolation with the identity.

## References

* D. McDuff and D. Salamon, _J-holomorphic Curves and Symplectic Topology_, second edition, American
  Mathematical Society Colloquium Publications *52* (2012), proof of Theorem 9.4.7 (ii) (the radial
  cutoff $`\rho(\zeta) = b(|\zeta|) \zeta` in a disc coordinate centred at $`\infty`, and the
  isotopy through radial interpolations).
-/

public section

open Set Metric Filter Function
open scoped Manifold ContDiff Topology TauCeti.ComplexManifold

namespace TauCeti

variable {N : Type*} [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) ∞ N]

open SmoothAlmostComplexStructure

/-! ### Orientation of derivatives on a Riemann surface -/

/-- *Extensions through a chart keep nonnegative Jacobians.* Let {lean}`g` be a map of the plane
fixing every point outside a compact subset {lean}`K` of the target of the chart at {lean}`x₀` and
mapping {lean}`K` into itself, differentiable with nonnegative Jacobian determinant at the points of
{lean}`K`. Then its extension {name}`TauCeti.chartExtend` through the chart,
$`\kappa^{-1} \circ g \circ \kappa` on the chart and the identity elsewhere, has nonnegative
Jacobian at every point of the Riemann surface. -/
theorem det_mfderiv_chartExtend_nonneg [T2Space N] {g : ℂ → ℂ} {x₀ : N} {K : Set ℂ}
    (hK : IsCompact K) (hKt : K ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).target) (hgK : MapsTo g K K)
    (hg' : ∀ ζ ∉ K, g ζ = ζ) (hg : ∀ ζ ∈ K, DifferentiableAt ℝ g ζ)
    (hdet : ∀ ζ ∈ K, 0 ≤ (fderiv ℝ g ζ).det) (w : N) :
    0 ≤ (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartExtend 𝓘(ℝ, ℂ) g x₀) w : ℂ →L[ℝ] ℂ).det := by
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  by_cases hw : w ∈ κ.symm '' K
  · -- Near the moving points, the extension reads in the chart as `g`.
    obtain ⟨ζ, hζ, rfl⟩ := hw
    have hs : κ.symm ζ ∈ κ.source := κ.map_target (hKt hζ)
    refine det_mfderiv_nonneg_of_eventuallyEq_extChartAt_symm_comp (φ := g) hs ?_ ?_ ?_ ?_
    · rw [κ.right_inv (hKt hζ)]
      exact hKt (hgK hζ)
    · filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hs] with x hx
      rw [chartExtend_of_mem hx, comp_apply, comp_apply]
    · rw [κ.right_inv (hKt hζ)]
      exact hg ζ hζ
    · rw [κ.right_inv (hKt hζ)]
      exact hdet ζ hζ
  · -- Away from them, the extension is the identity near `w`.
    have hL : IsClosed (κ.symm '' K) :=
      (hK.image_of_continuousOn ((continuousOn_extChartAt_symm x₀).mono hKt)).isClosed
    have hid : chartExtend 𝓘(ℝ, ℂ) g x₀ =ᶠ[𝓝 w] id := by
      filter_upwards [hL.isOpen_compl.mem_nhds hw] with x hx
      exact chartExtend_eq_self hg' hx
    rw [((hasMFDerivAt_id w).congr_of_eventuallyEq_abuse hid).mfderiv]
    exact le_of_le_of_eq zero_le_one ContinuousLinearMap.det_id.symm

/-! ### The radial collapse of a coordinate disc -/

/-- *The radial collapse of a coordinate disc and its isotopy to the identity.* Let {lean}`x₀` be a
point of a Riemann surface {lean}`N`, with image $`c` under the chart $`\kappa` at {lean}`x₀`, and
let $`0 < \delta < R` be radii such that the closed disc of radius {lean}`δ` about $`c` lies in the
chart target. Write $`U` for the part of the chart source sent into the open disc of radius
{lean}`R` about $`c`, and $`D` for the part sent into the closed disc of radius {lean}`δ`. There is
a family $`\rho t`, $`t \in [0, 1]`, of self-maps of {lean}`N`, jointly smooth in $`t` and the
point, and a compact subset $`K \subseteq U`, such that

* every $`\rho t` fixes every point outside $`K` and maps $`U` into itself, and $`\rho 0` is the
  identity;
* $`\rho 1` sends every point of $`D` to {lean}`x₀`;
* $`\rho 1` has nonnegative Jacobian: for every two-form $`\sigma` taming the complex structure of
  {lean}`N`, its derivative sends pairs $`(v, v')` with $`\sigma_w(v, v') > 0` to pairs on which
  $`\sigma` is nonnegative.

The family is constructed in the chart, where $`\rho 1` is taken to be a radial rescaling about $`c`
and $`\rho t` the straight-line interpolation between the identity and $`\rho 1`. -/
theorem exists_contMDiff_family_collapse_disc [T2Space N] (x₀ : N) {δ R : ℝ} (hδ : 0 < δ)
    (hδR : δ < R)
    (hδt : closedBall (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) δ ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).target) :
    ∃ (ρ : unitInterval → N → N) (K : Set N),
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : unitInterval × N ↦ ρ q.1 q.2) ∧
      IsCompact K ∧
      K ⊆ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
        extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R ∧
      (∀ t, ∀ x ∉ K, ρ t x = x) ∧
      (∀ t, MapsTo (ρ t)
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R)
        ((extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' ball (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) R)) ∧
      ρ 0 = id ∧
      (∀ x ∈ (extChartAt 𝓘(ℝ, ℂ) x₀).source ∩
          extChartAt 𝓘(ℝ, ℂ) x₀ ⁻¹' closedBall (extChartAt 𝓘(ℝ, ℂ) x₀ x₀) δ, ρ 1 x = x₀) ∧
      ∀ σ : SmoothTwoForm 𝓘(ℝ, ℂ) N, σ.Tames (ofComplexManifold ℂ N) →
        ∀ (w : N) (v v' : TangentSpace 𝓘(ℝ, ℂ) w), 0 < σ.eval₂ w v v' →
          0 ≤ σ.eval₂ (ρ 1 w) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ 1) w v)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ 1) w v') := by
  set κ := extChartAt 𝓘(ℝ, ℂ) x₀
  set c := κ x₀
  -- Some open disc of radius `min R (ε + δ)` lies in the chart target, and the moving points lie
  -- in the closed disc of an intermediate radius `R'`.
  obtain ⟨ε, hε, hεt⟩ := (isCompact_closedBall c δ).exists_cthickening_subset_open
    (isOpen_extChartAt_target x₀) hδt
  rw [cthickening_closedBall hε.le hδ.le] at hεt
  have hR : ball c (min R (ε + δ)) ⊆ κ.target :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_right _ _))).trans hεt
  obtain ⟨R', hδR', hR'R⟩ := exists_between (lt_min hδR (lt_add_of_pos_left δ hε))
  obtain ⟨Φ, hΦ, hΦ0, hΦK, hΦU, hΦB, hΦD, hΦdet⟩ := exists_family_collapse_closedBall c hδ hδR'
  have hΦt : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      (fun q : unitInterval × ℂ ↦ Φ q.1 q.2) :=
    hΦ.comp_contMDiff ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd)
  have hΦK' (t : ℝ) : ∀ ζ ∉ closedBall c R', Φ t ζ = ζ := fun ζ hζ ↦
    hΦK t ζ fun h ↦ hζ (ball_subset_closedBall h)
  have hKt : closedBall c R' ⊆ κ.target := (closedBall_subset_ball hR'R).trans hR
  have hKt' : closedBall c R' ⊆ interior κ.target := by
    rwa [(isOpen_extChartAt_target x₀).interior_eq]
  have hΦ1 : ContDiff ℝ ∞ (Φ 1) := hΦ.comp (contDiff_const.prodMk contDiff_id)
  let ρ : unitInterval → N → N := fun t ↦ chartExtend 𝓘(ℝ, ℂ) (Φ t) x₀
  refine ⟨ρ, κ.symm '' closedBall c R', contMDiff_chartExtend hΦt (isCompact_closedBall c R') hKt'
    (fun t : unitInterval ↦ hΦB t t.property R') (fun t ↦ hΦK' t),
    (isCompact_closedBall c R').image_of_continuousOn
      ((continuousOn_extChartAt_symm x₀).mono hKt), ?_,
    fun t x hx ↦ chartExtend_eq_self (hΦK' t) hx, fun t : unitInterval ↦ ?_,
    by simp only [ρ, Set.Icc.coe_zero, hΦ0, chartExtend_id], fun x hx ↦ ?_, fun σ hσ w v v' h ↦
      hσ.eval₂_map_nonneg_of_det_nonneg (det_mfderiv_chartExtend_nonneg (isCompact_closedBall c R')
        hKt (hΦB 1 ⟨zero_le_one, le_rfl⟩ R') (hΦK' 1) (fun ζ _ ↦ hΦ1.differentiable (by simp) ζ)
        (fun ζ _ ↦ hΦdet ζ) w) h⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨κ.map_target (hKt hζ), ?_⟩
    rw [mem_preimage, κ.right_inv (hKt hζ)]
    exact ball_subset_ball (min_le_left _ _) (closedBall_subset_ball hR'R hζ)
  · -- On `U`, `ρ t` reads in the chart as `Φ t`, which maps the disc of radius `min R (ε + δ)` into
    -- itself and fixes the points outside it.
    rintro x ⟨hx, hxB⟩
    have hΦx : Φ t (κ x) ∈ ball c R ∩ κ.target := by
      by_cases hxR : κ x ∈ ball c (min R (ε + δ))
      · exact ⟨ball_subset_ball (min_le_left _ _) (hΦU t t.property _ hxR),
          hR (hΦU t t.property _ hxR)⟩
      · rw [hΦK' t _ fun h ↦ hxR (closedBall_subset_ball hR'R h)]
        exact ⟨hxB, κ.map_source hx⟩
    simp only [ρ]
    rw [chartExtend_of_mem hx]
    exact ⟨κ.map_target hΦx.2, by rw [mem_preimage, κ.right_inv hΦx.2]; exact hΦx.1⟩
  · simp only [ρ]
    rw [chartExtend_of_mem hx.1, Set.Icc.coe_one, hΦD _ hx.2,
      κ.left_inv (mem_extChartAt_source x₀)]

end TauCeti
