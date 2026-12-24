/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.BoundaryPart
public import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
public import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.BoundaryPart.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import scripts.DocRoles

set_option doc.verso true

/-!
# Sobolev localization in Lipschitz boundary charts

{forward (full := TauCeti.W1p.lipschitzChartLocalizeL)}`W1p.lipschitzChartLocalizeL` cuts off a
Sobolev function, extends it by zero past the artificial chart boundary, and transports it to the
whole epigraph of the chart graph. Its norm is at most $`2 M`, for every $`1 \le p \le \infty`. This
is the common localization step for chart trace and reflection extension operators. The support need
only lie in the original chart cylinder.

Chart localization respects vanishing on a boundary part $`\Gamma`, in the sense of the spaces
$`W^{1,p}_{\Gamma}` ({name}`TauCeti.w1pVanishingOnSubmodule`), in both directions. Only the part of
$`\Gamma` inside the chart cylinder matters, so $`\Gamma` is compared there with a set $`\Gamma'` of
chart coordinates. If the points of $`\Gamma'` in the cylinder are images of points of $`\Gamma`,
then $`u \in W^{1,p}_{\Gamma}(\Omega)` localizes into $`W^{1,p}_{\Gamma'}` of the epigraph
({forward}`TauCeti.W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule`). Conversely, if the
images of the points of $`\Gamma` in the cylinder lie in $`\Gamma'` and the localization of $`u`
lies in $`W^{1,p}_{\Gamma'}` of the epigraph, then $`\psi u \in W^{1,p}_{\Gamma}(\Omega)`
({forward}`TauCeti.W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartLocalizeL_mem`): a
second cutoff, equal to one near $`\operatorname{tsupport}(\psi)` and supported in the cylinder,
carries the localization back to $`\Omega`, because $`\Omega` and the chart epigraph agree inside
the cylinder. With the frontiers of $`\Omega` and of the epigraph as boundary parts, these give the
same statements for zero boundary values
({forward}`TauCeti.W1p.lipschitzChartLocalizeL_mem_w1p0Submodule`). For a part $`\Gamma` of the
frontier presented by a boundary-part chart
({name (scope := "TauCeti.Analysis.Sobolev.LipschitzDomain.AdmissibleBoundaryPart")}`Set.IsBoundaryPartChart`),
$`\Gamma'` is the part of the graph over the base region, and the two statements reduce membership
of $`\psi u` in $`W^{1,p}_{\Gamma}(\Omega)` to a statement about the region above a Lipschitz graph.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §§5.4–5.5.
* J. Nečas, _Direct Methods in the Theory of Elliptic Equations_, Chapter 2.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
  {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
  {ψ : WithLp 2 (ℝ × E) → ℝ} {M : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Cut off a Sobolev function inside a Lipschitz boundary chart, extend by zero along the
artificial chart boundary, and express it in the rigid chart coordinates. The resulting
function is defined on the whole epigraph of the chart graph. -/
def W1p.lipschitzChartLocalizeL
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (ψ : WithLp 2 (ℝ × E) → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) :
    W1p volume Ω p →L[ℝ] W1p volume (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) p :=
  let V := chartEpigraph e h.lipschitzWith.continuous
  (W1p.compAffineIsometryEquivL e.symm
    (coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous)).comp <|
    (W1p.localizeL (inf_le_right : Ω ⊓ V ≤ V) ψ hψ hM
      (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1)
      (fun _ hx => ⟨chartEpigraph_inter_tsupport_subset h hs hx, hx.1⟩)).comp
      (W1p.restrictL inf_le_left)

/-- Chart localization is restriction, localization on the chart epigraph, and rigid transport. -/
theorem W1p.lipschitzChartLocalizeL_apply
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    let V := chartEpigraph e h.lipschitzWith.continuous
    W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u =
      W1p.compAffineIsometryEquivL e.symm
        (coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous)
        (W1p.localizeL (inf_le_right : Ω ⊓ V ≤ V) ψ hψ hM
          (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1)
          (fun _ hx => ⟨chartEpigraph_inter_tsupport_subset h hs hx, hx.1⟩)
          (W1p.restrictL inf_le_left u)) := (rfl)

/-- In chart coordinates, localization is the cutoff product, set to zero outside the original
domain. This formula characterizes the localized Sobolev function by its value. -/
theorem W1p.value_lipschitzChartLocalizeL_ae
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    W1p.value (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u) =ᵐ[
      volume.restrict (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩)] fun z =>
        (Ω : Set _).indicator (fun x => ψ x • W1p.value u x) (e.symm z) := by
  let V := chartEpigraph e h.lipschitzWith.continuous
  have hsub : (V : Set _) ∩ tsupport ψ ⊆ (Ω ⊓ V : Opens _) :=
    fun _ hx => ⟨chartEpigraph_inter_tsupport_subset h hs hx, hx.1⟩
  let v := W1p.localizeL (inf_le_right : Ω ⊓ V ≤ V) ψ hψ hM
    (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1) hsub
    (W1p.restrictL (p := p) inf_le_left u)
  have hv := (ae_restrict_iff' V.isOpen.measurableSet).1
    (W1p.value_localizeL_ae (μ := volume) inf_le_right hψ hM
      (fun x hx => hψM x hx.1) (fun x hx => hgM x hx.1) hsub
      (W1p.restrictL (p := p) inf_le_left u))
  have hu := (ae_restrict_iff' (Ω ⊓ V).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (p := p) (inf_le_left : Ω ⊓ V ≤ Ω) u)
  have hcoord : ((normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Opens _) : Set _) =
      e.symm ⁻¹' V := coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous
  rw [W1p.lipschitzChartLocalizeL_apply]
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae e.symm hcoord v,
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hv),
    ae_restrict_of_ae (e.symm.measurePreserving.quasiMeasurePreserving.ae hu),
    ae_restrict_mem (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩).isOpen.measurableSet]
    with z hz hvz huz hzG
  have hzV : e.symm z ∈ V := hcoord.subset hzG
  rw [hz, hvz hzV]
  by_cases hzΩ : e.symm z ∈ Ω
  · have hzU : e.symm z ∈ (Ω ⊓ V : Opens (WithLp 2 (ℝ × E))) := ⟨hzΩ, hzV⟩
    rw [indicator_of_mem hzU, indicator_of_mem hzΩ, huz hzU]
  · have hzU : e.symm z ∉ (Ω ⊓ V : Opens (WithLp 2 (ℝ × E))) := fun hx => hzΩ hx.1
    rw [indicator_of_notMem hzU, indicator_of_notMem hzΩ]

/-- Chart localization multiplies the Sobolev norm by at most $`2 M`, independently of the
Lipschitz constant of the graph. -/
theorem W1p.norm_lipschitzChartLocalizeL_le
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) (u : W1p volume Ω p) :
    ‖W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u‖ ≤ 2 * M * ‖u‖ := by
  rw [W1p.lipschitzChartLocalizeL_apply]
  exact (W1p.norm_compAffineIsometryEquivL_le _ _ _).trans
    ((W1p.norm_localizeL_le _ _ _ _ _ _ _).trans
      (mul_le_mul_of_nonneg_left (W1p.norm_restrictL_le inf_le_left u) (by positivity)))

/-- *Chart localization preserves vanishing on a boundary part.* Let {lean}`Γ` be a set and
{lean}`Γ'` a set of chart coordinates whose part inside the chart cylinder corresponds to points of
{lean}`Γ`. Then chart localization maps $`W^{1,p}_{\Gamma}(\Omega)` into $`W^{1,p}_{\Gamma'}` of the
epigraph, for every $`1 \le p \le \infty`. -/
theorem W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {Γ Γ' : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ' ∩ normalCylinder a b ⊆ e.symm ⁻¹' Γ) {u : W1p volume Ω p}
    (hu : u ∈ w1pVanishingOnSubmodule volume Ω p Γ) :
    W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u ∈
      w1pVanishingOnSubmodule volume (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) p Γ' := by
  have hΓ' : Γ' = e.symm ⁻¹' (e ⁻¹' Γ') := by
    ext z
    simp
  rw [W1p.lipschitzChartLocalizeL_apply, hΓ']
  refine W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule e.symm _ <|
    W1p.localizeL_mem_w1pVanishingOnSubmodule _ hψ hM _ _ _ (fun x hx => ?_) <|
      W1p.restrictL_mem_w1pVanishingOnSubmodule_of_mem_w1pVanishingOnSubmodule inf_le_left hu
  -- Near `tsupport ψ`, inside the chart cylinder, `e ⁻¹' Γ'` lies in `Γ`.
  refine closure_mono (fun y hy => ?_)
    (((isOpen_normalCylinder a b).preimage e.continuous).inter_closure ⟨hs hx.2, hx.1⟩)
  simpa using hΓ ⟨hy.2, hy.1⟩

/-- Chart localization preserves zero boundary values. -/
theorem W1p.lipschitzChartLocalizeL_mem_w1p0Submodule
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {u : W1p volume Ω p}
    (hu : u ∈ w1p0Submodule volume Ω p) :
    W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u ∈
      w1p0Submodule volume (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) p := by
  rw [← w1pVanishingOnSubmodule_frontier] at hu ⊢
  refine W1p.lipschitzChartLocalizeL_mem_w1pVanishingOnSubmodule h hψ hM hψM hgM hs
    (fun z hz => ?_) hu
  -- Inside the chart cylinder the frontier of the epigraph is the graph, the image of the
  -- frontier of `Ω`.
  simp only [coe_normalEpigraph, ContinuousMap.coe_mk] at hz
  rw [frontier_setOf_lt_fst h.lipschitzWith.continuous] at hz
  obtain ⟨x, hx, rfl⟩ :=
    (h.toIsLipschitzChart.image_frontier_inter_normalCylinder.superset hz).1
  simpa using hx

/-- A cutoff {lean}`χ`, equal to one on {lean}`tsupport ψ` and supported in the chart cylinder,
carries the chart localization of {lean}`u` back to $`\psi u` on {lean}`Ω`: inside the cylinder
{lean}`Ω` and the chart epigraph agree. -/
private theorem localizeL_restrictL_compAffineIsometryEquivL_lipschitzChartLocalizeL
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {χ : WithLp 2 (ℝ × E) → ℝ} {N : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hN : 0 ≤ N) (hχN : ∀ x, |χ x| ≤ N) (hgN : ∀ x, ‖∇ χ x‖ ≤ N)
    (hχ1 : ∀ x ∈ tsupport ψ, χ x = 1) (hχs : tsupport χ ⊆ e ⁻¹' normalCylinder a b)
    (hVG : (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω p) :
    W1p.localizeL (inf_le_right : chartEpigraph e h.lipschitzWith.continuous ⊓ Ω ≤ Ω) χ hχ hN
      (fun x _ => hχN x) (fun x _ => hgN x)
      (fun _ hx => ⟨inter_tsupport_subset_chartEpigraph h hχs hx, hx.1⟩)
      (W1p.restrictL inf_le_left (W1p.compAffineIsometryEquivL e hVG
        (W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u))) =
      W1p.contDiffSMul ψ hψ hM hψM hgM u := by
  let V := chartEpigraph e h.lipschitzWith.continuous
  let G := normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩
  let w := W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u
  let w' := W1p.compAffineIsometryEquivL e hVG w
  refine W1p.ext_value (Lp.ext ?_)
  have hwG := (ae_restrict_iff' G.isOpen.measurableSet).1
    (W1p.value_lipschitzChartLocalizeL_ae h hψ hM hψM hgM hs u)
  have hwV : ∀ᵐ x ∂(volume : Measure (WithLp 2 (ℝ × E))), x ∈ V →
      W1p.value w (e x) = (Ω : Set _).indicator (fun y => ψ y • W1p.value u y) x := by
    filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae hwG] with x hx hxV
    simpa using hx (hVG.subset hxV)
  have hw'V := (ae_restrict_iff' V.isOpen.measurableSet).1
    (W1p.value_compAffineIsometryEquivL_ae e hVG w)
  have hres := (ae_restrict_iff' (V ⊓ Ω).isOpen.measurableSet).1
    (W1p.value_restrictL_ae (inf_le_left : V ⊓ Ω ≤ V) w')
  filter_upwards [W1p.value_contDiffSMul_ae hψ hM hψM hgM u,
    W1p.value_localizeL_ae (inf_le_right : V ⊓ Ω ≤ Ω) hχ hN (fun x _ => hχN x)
      (fun x _ => hgN x) (fun _ hx => ⟨inter_tsupport_subset_chartEpigraph h hχs hx, hx.1⟩)
      (W1p.restrictL inf_le_left w'),
    ae_restrict_of_ae hwV, ae_restrict_of_ae hw'V, ae_restrict_of_ae hres,
    ae_restrict_mem Ω.isOpen.measurableSet] with x hx hloc hwx hw'x hresx hxΩ
  rw [hx, hloc]
  by_cases hxV : x ∈ V
  · have hxVΩ : x ∈ ((V ⊓ Ω : Opens _) : Set (WithLp 2 (ℝ × E))) := ⟨hxV, hxΩ⟩
    rw [indicator_of_mem hxVΩ, hresx hxVΩ, hw'x hxV, hwx hxV, indicator_of_mem hxΩ]
    by_cases hxψ : x ∈ tsupport ψ
    · rw [hχ1 x hxψ, one_smul]
    · simp [image_eq_zero_of_notMem_tsupport hxψ]
  · have hxψ : x ∉ tsupport ψ := fun hxψ =>
      hxV (inter_tsupport_subset_chartEpigraph h hs ⟨hxΩ, hxψ⟩)
    have hxVΩ : x ∉ ((V ⊓ Ω : Opens _) : Set (WithLp 2 (ℝ × E))) := fun hx => hxV hx.1
    rw [indicator_of_notMem hxVΩ, image_eq_zero_of_notMem_tsupport hxψ, zero_smul]

/-- *Undoing chart localization on a boundary part.* Let {lean}`Γ` be a set and {lean}`Γ'` a set of
chart coordinates containing the coordinates of the points of {lean}`Γ` inside the chart cylinder.
If the chart localization of $`u \in W^{1,p}(\Omega)` lies in $`W^{1,p}_{\Gamma'}` of the epigraph,
then the cutoff product $`\psi u` lies in $`W^{1,p}_{\Gamma}(\Omega)`, for every
$`1 \le p \le \infty`. -/
theorem W1p.contDiffSMul_mem_w1pVanishingOnSubmodule_of_lipschitzChartLocalizeL_mem
    (h : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hψ : ContDiff ℝ ∞ ψ) (hM : 0 ≤ M)
    (hψM : ∀ x ∈ Ω, |ψ x| ≤ M) (hgM : ∀ x ∈ Ω, ‖∇ ψ x‖ ≤ M)
    (hs : tsupport ψ ⊆ e ⁻¹' normalCylinder a b) {Γ Γ' : Set (WithLp 2 (ℝ × E))}
    (hΓ : Γ ∩ e ⁻¹' normalCylinder a b ⊆ e ⁻¹' Γ') {u : W1p volume Ω p}
    (hu : W1p.lipschitzChartLocalizeL h ψ hψ hM hψM hgM hs u ∈
      w1pVanishingOnSubmodule volume (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩) p Γ') :
    W1p.contDiffSMul ψ hψ hM hψM hgM u ∈ w1pVanishingOnSubmodule volume Ω p Γ := by
  -- Return to the original coordinates, on the chart epigraph `e⁻¹' G`.
  have hVG : (chartEpigraph e h.lipschitzWith.continuous : Set (WithLp 2 (ℝ × E))) =
      e ⁻¹' (normalEpigraph ⟨φ, h.lipschitzWith.continuous⟩ : Set (WithLp 2 (ℝ × E))) :=
    Set.ext fun x => by simp [coe_normalEpigraph_eq_preimage e h.lipschitzWith.continuous]
  -- A cutoff `χ`, equal to one near `tsupport ψ` and supported in the chart cylinder.
  have hC := (isOpen_normalCylinder (E := E) a b).preimage e.continuous
  have hK : IsCompact (tsupport ψ) :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ψ)
      ((e.antilipschitzWith.isBounded_preimage (isBounded_normalCylinder a b)).subset hs)
  obtain ⟨χ, N, hχ, -, hχ1, -, hχs, hN, hχN, hgN⟩ := hK.exists_contDiff_cutoff_with_bounds hC hs
  -- Inside the cylinder `Ω` and the chart epigraph agree, and `e ⁻¹' Γ'` contains `Γ`, so `χ`
  -- carries the localization, which vanishes on `e ⁻¹' Γ'`, to `ψ u` in `W^{1,p}_Γ(Ω)`.
  rw [← localizeL_restrictL_compAffineIsometryEquivL_lipschitzChartLocalizeL h hψ hM hψM hgM hs
    hχ hN hχN hgN (fun x hx => interior_subset (hχ1 hx)) hχs hVG]
  exact W1p.localizeL_mem_w1pVanishingOnSubmodule _ hχ hN _ _ _
    (fun x hx => closure_mono (fun y (hy : y ∈ e ⁻¹' normalCylinder a b ∩ Γ) => hΓ ⟨hy.2, hy.1⟩)
      (hC.inter_closure ⟨hχs hx.2, hx.1⟩))
    (W1p.restrictL_mem_w1pVanishingOnSubmodule_of_mem_w1pVanishingOnSubmodule inf_le_left
      (W1p.compAffineIsometryEquivL_mem_w1pVanishingOnSubmodule e hVG hu))

end TauCeti
