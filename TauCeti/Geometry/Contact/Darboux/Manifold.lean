/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Distribution
public import TauCeti.Geometry.Contact.Standard
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Contact.Darboux.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Contact Darboux charts on manifolds

Let $`M` be a smooth manifold with finite-dimensional real model space $`E`. *The contact Darboux
theorem* states that a contact structure is locally standard: around every point of $`M` there is a
chart onto an open subset of $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` carrying the
contact structure to the kernel of the standard contact form
$`\alpha_{\mathrm{std}} = dz - \sum_i p_i \, dq_i` ({name}`TauCeti.innerProductContactForm`).

For forms, let $`\alpha` be a one-form, smooth on an open set $`U`, which is a contact form at an
interior point $`x_0 \in U` ({name}`TauCeti.IsContactFormAt`). Then
{forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_isInteriorPoint` gives $`n` with
$`\dim E = 2n + 1`, a smooth partial diffeomorphism $`\operatorname{chart}` from $`M` to
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}`, with $`x_0` in the source of
$`\operatorname{chart}`, which is contained in $`U` and $`\operatorname{chart}(x_0) = 0`, and a
function $`g`, positive on the source of $`\operatorname{chart}`, such that for every $`x` in the
source of $`\operatorname{chart}` and $`v : T_x M`,

$`\alpha_{\mathrm{std}}(\operatorname{chart}(x))(d\operatorname{chart}_x(v)) = g(x) \cdot \alpha(x)(v)`.

So $`\operatorname{chart}` pulls $`\alpha_{\mathrm{std}}` back to the positive multiple $`g \alpha`
of $`\alpha`. In particular it carries $`\ker \alpha` onto $`\ker \alpha_{\mathrm{std}}` and
preserves the coorientations defined by $`\alpha` and $`\alpha_{\mathrm{std}}`. Applied to the
contact form $`-\alpha`, the same theorem gives a chart reversing the coorientation. Only the
contact condition at $`x_0` and the smoothness of $`\alpha` near $`x_0` are assumed. When $`M` has
dimension $`2n + 1`, the chart lands in $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for
this prescribed $`n`
({forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`). On
boundaryless manifolds every point is interior
({forward}`TauCeti.IsContactFormAt.exists_darbouxChart` and
{forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_finrank_eq`). The global versions for
smooth contact forms are
{forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_isInteriorPoint` and, on
boundaryless manifolds, {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart`, with the
variants
{forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`
and {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq` prescribing the
dimension.

A contact structure need not be the kernel of any global one-form, and need not be cooriented. For a
smooth contact distribution $`\xi` ({name}`TauCeti.IsContactDistribution`), the local defining forms
of $`\xi` ({name}`TauCeti.IsContactDistribution.exists_isContactFormAt`) give contact charts
({forward}`TauCeti.IsContactDistribution.exists_darbouxChart_of_isInteriorPoint` and
{forward}`TauCeti.IsContactDistribution.exists_darbouxChart`): around every interior point there is
a smooth partial diffeomorphism to $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` whose
differential carries $`\xi_x` onto the standard contact hyperplane $`\ker \alpha_{\mathrm{std}}` at
$`\operatorname{chart}(x)`, for every $`x` in its source.

The proof reads $`\alpha` in the preferred extended chart at $`x_0`. There it is a smooth one-form
on the interior of the chart target which is a contact form at the chart image of $`x_0`
({name}`TauCeti.isContactFormAt_inChartAt_iff`), so the contact Darboux theorem on normed spaces
({name}`TauCeti.exists_diffeomorph_eventually_innerProductContactForm_apply_fderiv_eq_mul`) gives a
diffeomorphism $`\Phi` onto $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` pulling
$`\alpha_{\mathrm{std}}` back to a positive multiple of the coordinate expression of $`\alpha` near
that point. The chart is $`\Phi` composed with the extended chart, restricted to the inverse image
of a neighbourhood on which this identity holds.

## Main results

* {forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_isInteriorPoint`: Darboux charts for a
  locally defined one-form which is a contact form at an interior point.
* {forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`: the same,
  with the dimension $`n` of the model $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}`
  prescribed by $`\dim M = 2n + 1`.
* {forward}`TauCeti.IsContactFormAt.exists_darbouxChart`,
  {forward}`TauCeti.IsContactFormAt.exists_darbouxChart_of_finrank_eq`: the same on boundaryless
  manifolds.
* {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_isInteriorPoint`,
  {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart`: Darboux charts for smooth contact
  forms.
* {forward}`TauCeti.IsContactDistribution.exists_darbouxChart_of_isInteriorPoint`,
  {forward}`TauCeti.IsContactDistribution.exists_darbouxChart`: contact charts for smooth contact
  distributions, with no contact form or coorientation chosen.
* {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`,
  {forward}`TauCeti.SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq`,
  {forward}`TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint`,
  {forward}`TauCeti.IsContactDistribution.exists_darbouxChart_of_finrank_eq`: the same, with the
  dimension $`n` of the model prescribed by $`\dim M = 2n + 1`.

## References

* H. Geiges, _An Introduction to Contact Topology_, Cambridge University Press, 2008,
  Theorem 2.5.1.
* D. McDuff, D. Salamon, _Introduction to Symplectic Topology_, 3rd ed., Oxford, 2017,
  Theorem 3.5.14.
-/

public section

noncomputable section

open Set Filter Bundle Module
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- *The contact Darboux theorem* for a locally defined one-form. Let {lean}`α` be a one-form on
{lean}`M` which is smooth on an open set {lean}`U` and is a contact form at an interior point
$`x_0 \in U`. Then there are $`n` with $`\dim E = 2n + 1`, a smooth partial diffeomorphism
$`\operatorname{chart}` from {lean}`M` to $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with
$`x_0` in the source of $`\operatorname{chart}`, which is contained in $`U` and
$`\operatorname{chart}(x_0) = 0`, and a function $`g`, positive on the source of
$`\operatorname{chart}`, such that $`\operatorname{chart}` pulls the standard contact form
$`dz - \Sigma_i p_i dq_i` back to $`g \alpha` on the source of $`\operatorname{chart}`. -/
theorem IsContactFormAt.exists_darbouxChart_of_isInteriorPoint {α : RoughForm I M ℝ 1}
    {U : Set M} {x₀ : M} (hc : IsContactFormAt α x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α x ![v] := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  set e := extChartAt I x₀
  -- The chart coordinates of the interior points of the chart target lying over `U`.
  set W : Set E := interior e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W :=
    ((continuousOn_extChartAt_symm x₀).mono interior_subset).isOpen_inter_preimage
      isOpen_interior hU
  have hy₀W : e x₀ ∈ W :=
    ⟨I.isInteriorPoint_iff.1 hx₀, by rw [mem_preimage, extChartAt_to_inv]; exact hx₀U⟩
  -- On `W`, the coordinate expression of `α` is smooth.
  have hη : ContDiffOn ℝ ∞ (α.inChartAt x₀) W := α.contDiffOn_inChartAt_of_contMDiffOn hU hα x₀
  -- The contact Darboux theorem on the model space, around the chart image of `x₀`.
  obtain ⟨n, Φ, g, hΦ₀, hev⟩ :=
    exists_diffeomorph_eventually_innerProductContactForm_apply_fderiv_eq_mul (r := ⊤) le_top hW
      hy₀W (hη.of_le (by simp)) ((isContactFormAt_inChartAt_iff hx₀).2 hc)
  obtain ⟨V₁, hV₁, hV₁o, hy₀V₁⟩ := eventually_nhds_iff.1 hev
  -- The chart: `Φ` after the extended chart, restricted to the inverse image of `V₁ ∩ W`.
  obtain ⟨chart, hsrc, hcoe, hmvf⟩ := exists_partialDiffeomorph_comp_extChartAt I ∞ x₀
    (hV₁o.inter hW) (fun _ hy ↦ hy.2.1) (by simp) Φ
  -- The dimension count, from the derivative of `Φ` at the chart image of `x₀`.
  have hdim : finrank ℝ E = 2 * n + 1 := by
    have L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ :=
      (Φ.mfderivToContinuousLinearEquiv (by simp) (e x₀)).toLinearEquiv
    rw [L.finrank_eq, finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self]
    ring
  refine ⟨n, chart, fun x ↦ g (e x), hdim, hsrc ▸ ⟨mem_extChartAt_source x₀, hy₀V₁, hy₀W⟩,
    fun x hx ↦ ?_, by rw [hcoe, hΦ₀], fun x hx ↦ ?_⟩
  · rw [hsrc] at hx
    have hU' := hx.2.2.2
    rwa [mem_preimage, e.left_inv hx.1] at hU'
  · have hxS := hsrc ▸ hx
    obtain ⟨hg, hΦ⟩ := hV₁ _ hxS.2.1
    refine ⟨hg, fun v ↦ ?_⟩
    have hvec : (fun i ↦ mvfderiv I e x (![v] i)) = ![mvfderiv I e x v] := by
      ext i
      fin_cases i
      rfl
    rw [hmvf x hx v, hcoe, hΦ, RoughForm.apply_eq_inChartAt_mvfderiv α hxS.1, hvec]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A partial diffeomorphism from a manifold of dimension $`2n + 1` to
$`\mathbb{R}^m \times \mathbb{R}^m \times \mathbb{R}` with nonempty source forces $`m = n`: its
differential at a point of the source is a linear isomorphism between the two model spaces. -/
private theorem eq_of_finrank_eq_of_mem_source {m n : ℕ}
    (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) M
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) ∞)
    {x : M} (hx : x ∈ chart.source) (hn : finrank ℝ E = 2 * n + 1) : m = n := by
  have hL : finrank ℝ E =
      finrank ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) × ℝ) :=
    ((chart.isLocalDiffeomorphAt _ _ _ hx).mfderivToContinuousLinearEquiv
      (by simp)).toLinearEquiv.finrank_eq
  rw [finrank_prod, finrank_prod, finrank_euclideanSpace_fin, finrank_self] at hL
  omega

/-- *The contact Darboux theorem at an interior point, in dimension $`2n + 1`.* On a manifold of
dimension $`2n + 1`, the contact Darboux chart of a local contact form at an interior point lands
in $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this {lean}`n`. -/
theorem IsContactFormAt.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint
    {α : RoughForm I M ℝ 1} {U : Set M} {x₀ : M} (hc : IsContactFormAt α x₀) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U)
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α x ![v] := by
  obtain ⟨m, chart, g, -, hx₀', h⟩ := hc.exists_darbouxChart_of_isInteriorPoint hU hx₀U hα hx₀
  obtain rfl := eq_of_finrank_eq_of_mem_source chart hx₀' hn
  exact ⟨chart, g, hx₀', h⟩

/-- *The contact Darboux theorem at an interior point.* Around any interior point {lean}`x₀` of a
manifold with a smooth contact form {lean}`α`, there are $`n` with $`\dim E = 2n + 1`, a smooth
partial diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with $`x_0` in the source of
$`\operatorname{chart}` and $`\operatorname{chart}(x_0) = 0`, and a function $`g`, positive on the
source of $`\operatorname{chart}`, such that $`\operatorname{chart}` pulls the standard contact form
$`dz - \Sigma_i p_i dq_i` back to $`g \alpha` on the source of $`\operatorname{chart}`. -/
theorem SmoothForm.IsContactForm.exists_darbouxChart_of_isInteriorPoint
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α.val x ![v] := by
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨n, chart, g, hdim, hx₀', -, h0, hchart⟩ :=
    (isContactForm_iff_forall_isContactFormAt.1 hα x₀).exists_darbouxChart_of_isInteriorPoint
      isOpen_univ (mem_univ x₀) α.contMDiff.contMDiffOn hx₀
  exact ⟨n, chart, g, hdim, hx₀', h0, hchart⟩

/-- *The contact Darboux theorem for contact structures at an interior point.* Around any interior
point {lean}`x₀` of a manifold with a smooth contact distribution {lean}`D`, there are $`n` with
$`\dim E = 2n + 1` and a smooth partial diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with $`x_0` in the source of
$`\operatorname{chart}` and $`\operatorname{chart}(x_0) = 0` whose differential at each $`x` in the
source of $`\operatorname{chart}` carries $`D(x)` onto the kernel of the standard contact form
$`dz - \Sigma_i p_i dq_i` at $`\operatorname{chart}(x)`: $`D(x)` is the inverse image of that
kernel. No contact form or coorientation of {lean}`D` is chosen.
-/
theorem IsContactDistribution.exists_darbouxChart_of_isInteriorPoint
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {x₀ : M}
    (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap := by
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U, hU, hx₀U, α, hα, hαD⟩ := hD.exists_isContactFormAt (by simp) x₀
  obtain ⟨n, chart, g, hdim, hx₀', hsU, h0, hchart⟩ :=
    (hαD x₀ hx₀U).2.exists_darbouxChart_of_isInteriorPoint hU hx₀U hα hx₀
  refine ⟨n, chart, hdim, hx₀', h0, fun x hx ↦ ?_⟩
  ext v
  rw [← (hαD x (hsU hx)).1, Submodule.mem_comap, SmoothForm.mem_kerDistribution,
    ContinuousLinearMap.coe_coe, mfderiv_apply_eq_fromTangentSpace_symm_mvfderiv_apply,
    NormedSpace.fromTangentSpace_symm_apply,
    RoughForm.mem_ker,
    (hchart x hx).2 v, mul_eq_zero, or_iff_right (hchart x hx).1.ne']

/-- *The contact Darboux theorem at an interior point, in dimension $`2n + 1`.* On a manifold of
dimension $`2n + 1` with a smooth contact form, the contact Darboux chart at an interior point lands
in $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this {lean}`n`. -/
theorem SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint
    {α : SmoothForm I M ℝ 1} (hα : α.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1)
    {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α.val x ![v] := by
  obtain ⟨m, chart, g, -, hx₀', h⟩ := hα.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain rfl := eq_of_finrank_eq_of_mem_source chart hx₀' hn
  exact ⟨chart, g, hx₀', h⟩

/-- *The contact Darboux theorem for contact structures at an interior point, in dimension
$`2n + 1`.* On a manifold of dimension $`2n + 1` with a smooth contact distribution, the contact
chart at an interior point lands in $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this
{lean}`n`. -/
theorem IsContactDistribution.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) {x₀ : M} (hx₀ : I.IsInteriorPoint x₀) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap := by
  obtain ⟨m, chart, -, hx₀', h⟩ := hD.exists_darbouxChart_of_isInteriorPoint hx₀
  obtain rfl := eq_of_finrank_eq_of_mem_source chart hx₀' hn
  exact ⟨chart, hx₀', h⟩

section Boundaryless

variable [BoundarylessManifold I M]

/-- *The contact Darboux theorem* for a locally defined one-form on a boundaryless manifold. Let
{lean}`α` be a one-form, smooth on an open set {lean}`U`, which is a contact form at $`x_0 \in U`.
Then there are $`n` with $`\dim E = 2n + 1`, a smooth partial diffeomorphism $`\operatorname{chart}`
from {lean}`M` to $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with $`x_0` in the source of
$`\operatorname{chart}`, which is contained in $`U` and $`\operatorname{chart}(x_0) = 0`, and a
function $`g`, positive on the source of $`\operatorname{chart}`, such that $`\operatorname{chart}`
pulls the standard contact form $`dz - \Sigma_i p_i dq_i` back to $`g \alpha` on the source of
$`\operatorname{chart}`. -/
theorem IsContactFormAt.exists_darbouxChart {α : RoughForm I M ℝ 1} {U : Set M} {x₀ : M}
    (hc : IsContactFormAt α x₀) (hU : IsOpen U) (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α x ![v] :=
  hc.exists_darbouxChart_of_isInteriorPoint hU hx₀U hα BoundarylessManifold.isInteriorPoint

/-- *The contact Darboux theorem in dimension $`2n + 1`.* On a boundaryless manifold of dimension
$`2n + 1`, the contact Darboux chart of a local contact form lands in
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this {lean}`n`. -/
theorem IsContactFormAt.exists_darbouxChart_of_finrank_eq {α : RoughForm I M ℝ 1} {U : Set M}
    {x₀ : M} (hc : IsContactFormAt α x₀) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (hU : IsOpen U)
    (hx₀U : x₀ ∈ U)
    (hα : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y (α y)) U) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      x₀ ∈ chart.source ∧ chart.source ⊆ U ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α x ![v] :=
  hc.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint hn hU hx₀U hα
    BoundarylessManifold.isInteriorPoint

/-- *The contact Darboux theorem.* Around every point {lean}`x₀` of a boundaryless manifold with a
smooth contact form {lean}`α`, there are $`n` with $`\dim E = 2n + 1`, a smooth partial
diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with $`x_0` in the source of
$`\operatorname{chart}` and $`\operatorname{chart}(x_0) = 0`, and a function $`g`, positive on the
source of $`\operatorname{chart}`, such that $`\operatorname{chart}` pulls the standard contact form
$`dz - \Sigma_i p_i dq_i` back to $`g \alpha` on the source of $`\operatorname{chart}`. -/
theorem SmoothForm.IsContactForm.exists_darbouxChart {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α.val x ![v] :=
  hα.exists_darbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- *The contact Darboux theorem for contact structures.* Around every point {lean}`x₀` of a
boundaryless manifold with a smooth contact distribution {lean}`D`, there are $`n` with
$`\dim E = 2n + 1` and a smooth partial diffeomorphism $`\operatorname{chart}` from {lean}`M` to
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` with $`x_0` in the source of
$`\operatorname{chart}` and $`\operatorname{chart}(x_0) = 0` whose differential at each $`x` in the
source of $`\operatorname{chart}` carries $`D(x)` onto the kernel of the standard contact form
$`dz - \Sigma_i p_i dq_i` at $`\operatorname{chart}(x)`. -/
theorem IsContactDistribution.exists_darbouxChart
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) (x₀ : M) :
    ∃ (n : ℕ) (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      finrank ℝ E = 2 * n + 1 ∧ x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap :=
  hD.exists_darbouxChart_of_isInteriorPoint BoundarylessManifold.isInteriorPoint

/-- *The contact Darboux theorem in dimension $`2n + 1`.* On a boundaryless manifold of dimension
$`2n + 1` with a smooth contact form, the contact Darboux chart lands in
$`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this {lean}`n`. -/
theorem SmoothForm.IsContactForm.exists_darbouxChart_of_finrank_eq {α : SmoothForm I M ℝ 1}
    (hα : α.IsContactForm) {n : ℕ} (hn : finrank ℝ E = 2 * n + 1) (x₀ : M) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞) (g : M → ℝ),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, 0 < g x ∧ ∀ v : TangentSpace I x,
        (innerProductContactForm (EuclideanSpace ℝ (Fin n))).val (chart x)
          ![mvfderiv I chart x v] = g x * α.val x ![v] :=
  hα.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint hn BoundarylessManifold.isInteriorPoint

/-- *The contact Darboux theorem for contact structures in dimension $`2n + 1`.* On a
boundaryless manifold of dimension $`2n + 1` with a smooth contact distribution, the contact chart
lands in $`\mathbb{R}^n \times \mathbb{R}^n \times \mathbb{R}` for this {lean}`n`. -/
theorem IsContactDistribution.exists_darbouxChart_of_finrank_eq
    {D : Π x : M, Submodule ℝ (TangentSpace I x)} (hD : IsContactDistribution I ∞ D) {n : ℕ}
    (hn : finrank ℝ E = 2 * n + 1) (x₀ : M) :
    ∃ (chart : PartialDiffeomorph I
        𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) M
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ∞),
      x₀ ∈ chart.source ∧ chart x₀ = 0 ∧
      ∀ x ∈ chart.source, D x =
        ((innerProductContactForm (EuclideanSpace ℝ (Fin n))).kerDistribution (chart x)).comap
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) chart
            x).toLinearMap :=
  hD.exists_darbouxChart_of_finrank_eq_of_isInteriorPoint hn BoundarylessManifold.isInteriorPoint

end Boundaryless

end TauCeti
