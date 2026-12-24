/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Annulus
public import TauCeti.Geometry.Manifold.Morse.Cell.Comparison
import Mathlib.Topology.Homotopy.Affine
import TauCeti.AlgebraicTopology.Disk.Reattachment
import TauCeti.Topology.Homotopy.Homotopic.Rel
import TauCeti.Topology.MetricSpace.Pseudo.Lemmas
import TauCeti.Topology.UnitInterval.Basic
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the width of Morse attaching maps and cell attachments

For one normalized Morse chart, the attaching maps at widths
$`0 \le \varepsilon_0 \le \varepsilon_1` are homotopic after including the lower sublevel
$`\{f \le c - \varepsilon_1\}` in $`\{f \le c - \varepsilon_0\}`. The homotopy is the actual
negative-coordinate annulus between the two spheres. Only the larger negative-coordinate disc needs
to lie in the chart.

If $`r` retracts $`\{f \le c - \varepsilon_0\}` onto $`\{f \le c - \varepsilon_1\}`, postcomposing
this annulus with $`r` compares the larger attaching map with $`r` composed with the smaller one.
For a smooth function on a boundaryless manifold, a compact critical-free band supplies such a
retraction and a homotopy fixing the lower sublevel. These comparisons let one change the width
before comparing two different charts; they never require a chart to contain the other chart's
larger disc.

## The handle-to-cell comparison at an admissible width

Let $`f` be a smooth function and let $`\psi i` be finitely many charts with pairwise disjoint
sources, in which $`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`. Write
$`M_a = \{f \le a\}`. The width $`\varepsilon > 0` is _admissible_ when the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` is compact with its critical points in the charts, and
the target of each chart contains the closed negative-coordinate disc of radius
$`\sqrt{\varepsilon}`, so that the characteristic maps
$`w \mapsto \psi i^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of the cells are defined. The comparison
map $`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}` from the cell
attachment ({name}`TauCeti.morseCellAttachment`, {name}`TauCeti.morseCellComparison`) is then a
homotopy equivalence relative to the lower sublevel $`M_{c-\varepsilon}`
({forward}`TauCeti.exists_morseCellAttachment_homotopyEquiv`).

Milnor's cell attachment theorem {name}`TauCeti.exists_morseCellAttachment_deformation` gives more,
a strong deformation retraction of $`M_{c+\varepsilon}` onto the image of $`\Phi`, but it needs the
closed ball of radius $`\sqrt{2\varepsilon}` in each target: its modified function lowers $`f` on
ellipsoids reaching the negative coordinates of norm $`\sqrt{2\varepsilon}`. Such a ball need not
fit in any normal-form chart: if a critical point on the level has positive index, the image of the
ball contains points where $`f = c - 2\varepsilon`, which do not exist when $`f > c - 2\varepsilon`
everywhere. Admissibility is preserved under shrinking $`\varepsilon`, so the proof applies Milnor's
theorem at a smaller width $`\varepsilon d^2`, $`0 < d < 1`, for which the balls fit, and compares
the two attachments.

* Retractions $`R` of $`M_{c+\varepsilon}` onto $`M_{c+\varepsilon d^2}` and $`r` of
  $`M_{c-\varepsilon d^2}` onto $`M_{c-\varepsilon}` across the two critical-free bands come from
  {name}`TauCeti.exists_sublevelDeformation`.
* The width-change map
  $`W : M_{c-\varepsilon d^2} \cup_{\alpha'} \bigsqcup_i D^{k i} \to M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}`
  is $`r` on the lower sublevel. On the $`i`-th cell it scales the ball $`\|x\| \le 1/2` onto the
  cell at width $`\varepsilon` and sends the annulus $`1/2 \le \|x\| \le 1` to $`r` of the
  negative-coordinate annulus between the radii $`\sqrt{\varepsilon}` and $`d\sqrt{\varepsilon}`,
  glued by {name}`TauCeti.TopCat.discGlue`.
* The homotopy inverse is $`g_0 = W \circ g \circ R`, for the left inverse $`g` of the comparison
  map at width $`\varepsilon d^2`. It is the identity on $`M_{c-\varepsilon}`. On a cell,
  $`g_0 \circ \Phi` traverses the annulus out and back; shrinking this excursion onto the boundary
  sphere and then unscaling the inner ball gives $`g_0 \circ \Phi \simeq id`. A homotopy from $`r`
  to the identity, applied to the annuli, followed by a straight-line homotopy of radial profiles,
  gives $`\Phi \circ W \simeq \Phi'`, whence
  $`\Phi \circ g_0 \simeq \Phi' \circ g \circ R \simeq R \simeq id`.

The homotopy inverse is what Milnor's comparison of the cells attached by two families of charts
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.exists_homotopicRel_morseCellReattachment_comp`)
needs, so that comparison holds at every admissible width.

## Main results

* {forward}`TauCeti.exists_morseAttachingMap_change_width`: a retraction across a compact
  critical-free band compares the attaching maps of one chart at two widths.
* {forward}`TauCeti.exists_morseCellAttachment_homotopyEquiv`: at an admissible width, the
  comparison map has a homotopy inverse which is the identity on the lower sublevel, with both
  composites homotopic to the identities relative to the lower sublevel.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2, Remark 3.3 and Lemma 3.6.
-/

noncomputable section

universe u

open Set Metric Topology unitInterval
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

variable {M : Type u} [TopologicalSpace M] {n k : ℕ} {f : M → ℝ} {c ε₀ ε₁ : ℝ}
  (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
  (h₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε₁)
  (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
  (hchart : ∀ y ∈ ψ.source,
    f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)

/-- The attaching maps of a single chart at ordered widths are homotopic in the
higher of their two lower sublevels. The homotopy runs radially from the smaller
sphere to the larger sphere. No regularity or compactness of the band is needed. -/
public theorem homotopic_morseAttachingMap_comp_sublevelInclusion :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      TauCeti.closedBall_sqrt_inter_subset_of_le hε hdisc₁
    (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom.Homotopic
      ((TauCeti.sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c)).comp
        (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom) := by
  dsimp only
  by_cases h₁ : ε₁ = 0
  · have hzero : ε₀ = 0 := le_antisymm (h₁ ▸ hε) h₀
    refine ⟨(ContinuousMap.Homotopy.refl _).cast rfl ?_⟩
    ext θ
    simp only [ContinuousMap.comp_apply, TauCeti.coe_sublevelInclusion_apply]
    rw [ψ.coe_morseAttachingMap_apply, ψ.coe_morseAttachingMap_apply, hzero, h₁]
  have h₁pos : 0 < ε₁ := lt_of_le_of_ne (h₀.trans hε) (Ne.symm h₁)
  let d : I := ⟨√ε₀ / √ε₁, div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    (div_le_one (Real.sqrt_pos.mpr h₁pos)).mpr (Real.sqrt_le_sqrt hε)⟩
  have hd : ε₁ * (d : ℝ) ^ 2 = ε₀ := by
    dsimp only [d]
    rw [div_pow, Real.sq_sqrt h₀, Real.sq_sqrt h₁pos.le]
    field_simp
  let γ := ψ.morseAnnulusMap hk (h₀.trans hε) hdisc₁ hchart d
  let H : C(I × TopCat.diskBoundary.{u} k, {x : M | f x ≤ c - ε₀}) :=
    (ContinuousMap.inclusion (by rw [hd])).comp γ
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro θ
    apply Subtype.ext
    simp only [H, ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
      ContinuousMap.inclusion_apply_coe, γ, coe_morseAnnulusMap_zero,
      morseCellMap_smul hk d.property.1, hd]
    exact (ψ.coe_morseAttachingMap_apply _ _ hk h₀ θ).symm
  · intro θ
    apply Subtype.ext
    simp only [H, ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
      ContinuousMap.inclusion_apply_coe, γ, coe_morseAnnulusMap_one,
      TauCeti.coe_sublevelInclusion_apply]

/-- Retracting the annulus compares the attaching maps at different widths in
the lower sublevel. This holds for every continuous retraction of the intervening
band, not just one obtained from a particular metric or flow. -/
public theorem homotopic_morseAttachingMap_comp_retraction
    (r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}))
    (hr : ∀ x, r (TauCeti.sublevelInclusion f (c - ε₁) (c - ε₀)
      (sub_le_sub_left hε c) x) = x) :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      TauCeti.closedBall_sqrt_inter_subset_of_le hε hdisc₁
    (r.comp (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom).Homotopic
      (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom := by
  have H := (ContinuousMap.Homotopic.refl r).comp
    (ψ.homotopic_morseAttachingMap_comp_sublevelInclusion hk h₀ hε hdisc₁ hchart)
  convert H using 1
  ext θ
  simp only [ContinuousMap.comp_apply, hr]

end OpenPartialHomeomorph

namespace TauCeti

section SingleChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M] [T2Space M]
  {f : M → ℝ} {c ε₀ ε₁ : ℝ} {n k : ℕ}

/-- A compact critical-free band gives an actual strong deformation retraction
which compares a chart's attaching maps at two ordered widths. The homotopy of
attaching maps is in $`\{f \le c - \varepsilon_1\}`, and the sublevel deformation fixes that entire
sublevel pointwise. Width zero and index zero are allowed. -/
public theorem exists_morseAttachingMap_change_width (hf : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
    (h₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε₁)
    (hdisc₁ : closedBall 0 √ε₁ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
    (hchart : ∀ y ∈ ψ.source,
      f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε₁) (c - ε₀)))
    (hreg : ∀ x, c - ε₁ ≤ f x → f x ≤ c - ε₀ → mfderiv Iₘ 𝓘(ℝ) f x ≠ 0) :
    let hdisc₀ : closedBall 0 √ε₀ ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target :=
      closedBall_sqrt_inter_subset_of_le hε hdisc₁
    let j := sublevelInclusion f (c - ε₁) (c - ε₀) (sub_le_sub_left hε c)
    ∃ r : C({x : M | f x ≤ c - ε₀}, {x : M | f x ≤ c - ε₁}),
      (∀ x, r (j x) = x) ∧
      Nonempty ((j.comp r).HomotopyRel (ContinuousMap.id _) {x | f x.val ≤ c - ε₁}) ∧
      (r.comp (ψ.morseAttachingMap hk h₀ hdisc₀ hchart).hom).Homotopic
        (ψ.morseAttachingMap hk (h₀.trans hε) hdisc₁ hchart).hom := by
  obtain ⟨r, hr, hR⟩ := exists_sublevelDeformation hf (sub_le_sub_left hε c) hcompact hreg
  exact ⟨r, hr, hR, ψ.homotopic_morseAttachingMap_comp_retraction hk h₀ hε hdisc₁ hchart r hr⟩

end SingleChart

open Function CategoryTheory

/-! ## Radial maps on the model disc

Once the homotopy from $`r` to the identity has undone the retraction on the outer annulus, the
profile describes $`\Phi \circ W` in cell coordinates. For the opposite composite $`g_0 \circ \Phi`,
the parameter {forward}`TauCeti.stageParam` contracts a trip along the annulus and back before
applying $`r`.
-/

section RadialMaps

/-- On the seam $`\|x\| = 1/2`, the two pieces of {name}`TauCeti.profileMap` agree. -/
private theorem profileOuter_zero {m : ℕ} {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (p : PUnit.{u + 1})
    (θ : TopCat.diskBoundary.{u} m) :
    (⟨fun q : PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m) ↦
        TopCat.annulusPoint hd₀ hd₁ (σ q.2.1) q.2.2, by fun_prop⟩ :
      C(PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m), TopCat.disk.{u} m)) (p, 0, θ) =
      ((TopCat.ballScale m (by norm_num : (0 : ℝ) < 2⁻¹)).comp ContinuousMap.snd)
        (p, ⟨(2⁻¹ : ℝ) • θ.down.val, TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, ContinuousMap.snd_apply, symm_zero,
    TopCat.ballScale_smul_diskBoundary]
  refine ULift.ext (Subtype.ext ?_)
  rw [TopCat.coe_annulusPoint, Icc.coe_one, mul_one, add_sub_cancel, one_smul,
    TopCat.coe_diskBoundaryInclusion_apply_down]

/-- The radial profile on a cell after deforming $`\Phi \circ W` to undo the retraction $`r`.
It scales the ball $`\|x\| \le 1/2` by $`2` onto the disc and sends the point of the outer annulus
with coordinates $`(s, \theta)` to $`(d + (1 - d)(1 - s)) \theta`. -/
private def profileMap (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    C(TopCat.disk.{u} m, TopCat.disk.{u} m) :=
  (TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹)
    ((TopCat.ballScale m (by norm_num : (0 : ℝ) < 2⁻¹)).comp ContinuousMap.snd)
    ⟨fun q : PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} m) ↦
        TopCat.annulusPoint hd₀ hd₁ (σ q.2.1) q.2.2, by fun_prop⟩
    (profileOuter_zero hd₀ hd₁)).comp
    ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))

private theorem profileMap_of_norm_le (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {x : TopCat.disk.{u} m} (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    profileMap m hd₀ hd₁ x =
      TopCat.ballScale m (by norm_num : (0 : ℝ) < 2⁻¹) ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩ :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

private theorem profileMap_of_le_norm (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    {x : TopCat.disk.{u} m} (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    profileMap m hd₀ hd₁ x =
      TopCat.annulusPoint hd₀ hd₁ (σ (TopCat.annulusParam 2⁻¹ x))
        (TopCat.annulusDir (by norm_num) ⟨x, hx⟩) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

/-- The straight-line homotopy ({name}`ContinuousMap.Homotopy.affine`) from
{name}`TauCeti.profileMap` to the scaling $`x \mapsto d x` of the disc, which stays in the disc by
convexity. -/
private def profileHomotopy (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    C(I × TopCat.disk.{u} m, TopCat.disk.{u} m) :=
  ⟨fun q ↦ ULift.up ⟨ContinuousMap.Homotopy.affine
      ⟨fun x : TopCat.disk.{u} m ↦ (profileMap m hd₀ hd₁ x).down.val, by fun_prop⟩
      ⟨fun x : TopCat.disk.{u} m ↦ d • x.down.val, by fun_prop⟩ q,
    (convex_closedBall 0 1).lineMap_mem (profileMap m hd₀ hd₁ q.2).down.property
      ((convex_closedBall 0 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one)
        q.2.down.property ⟨hd₀, hd₁⟩) q.1.property⟩, by fun_prop⟩

private theorem coe_profileHomotopy_down (m : ℕ) {d : ℝ} (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1)
    (q : I × TopCat.disk.{u} m) :
    ((profileHomotopy m hd₀ hd₁ q).down : EuclideanSpace ℝ (Fin m)) =
      (1 - (q.1 : ℝ)) • (profileMap m hd₀ hd₁ q.2).down.val + ((q.1 : ℝ) * d) • q.2.down.val := by
  rw [mul_smul]
  exact AffineMap.lineMap_apply_module _ _ _

/-- The radial parameter of the annulus point before applying $`r` in the first stage of
$`g_0 \circ \Phi \simeq id`. For $`0 < d < 1` and radius $`\rho = d/2 + (1 - d/2) s`, time $`t`
interpolates linearly from the initial parameter to $`1`. The initial parameter is $`2 - 2\rho/d`
for $`d/2 \le \rho \le d` and $`(\rho - d)/(1 - d)` for $`d \le \rho \le 1`. -/
private def stageParam (d : ℝ) : C(I × I, I) :=
  ⟨fun q ↦ projIcc 0 1 zero_le_one ((1 - q.1) * max (2 - 2 * (d / 2 + (1 - d / 2) * q.2) / d)
      ((d / 2 + (1 - d / 2) * q.2 - d) / (1 - d)) + q.1),
    continuous_projIcc.comp (by fun_prop)⟩

private theorem stageParam_zero_right (d : ℝ) (t : I) : stageParam d (t, 0) = 1 := by
  apply projIcc_of_right_le zero_le_one
  rw [Icc.coe_zero, mul_zero, add_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have h : 1 ≤ 2 - d / d := by linarith [div_self_le_one d]
  linarith [mul_le_mul_of_nonneg_left (h.trans (le_max_left _ ((d / 2 - d) / (1 - d))))
    (sub_nonneg.mpr t.property.2)]

private theorem stageParam_one_right {d : ℝ} (hd : d ≠ 1) (t : I) :
    stageParam d (t, 1) = 1 := by
  apply projIcc_of_right_le zero_le_one
  rw [Icc.coe_one, mul_one, add_sub_cancel, div_self (sub_ne_zero.mpr hd.symm)]
  linarith [mul_le_mul_of_nonneg_left (le_max_right (2 - 2 * 1 / d) 1)
    (sub_nonneg.mpr t.property.2)]

private theorem stageParam_one_left (d : ℝ) (s : I) : stageParam d (1, s) = 1 := by
  simp [stageParam]

variable (d : I)

/-- The initial parameter in terms of the radius, before selecting a branch of the maximum. -/
private theorem stageParam_zero_annulusParam {m : ℕ} {w : TopCat.disk.{u} m}
    (hw : (d : ℝ) / 2 ≤ ‖w.down.val‖) :
    stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) =
      projIcc 0 1 zero_le_one
        (max (2 - 2 * ‖w.down.val‖ / d) ((‖w.down.val‖ - d) / (1 - d))) := by
  have hρ := TopCat.add_one_sub_mul_annulusParam ((half_le_self d.property.1).trans d.property.2) hw
  simp only [stageParam, ContinuousMap.coe_mk, Icc.coe_zero, sub_zero, one_mul, add_zero, hρ]

variable (hd₀ : 0 < (d : ℝ))

include hd₀

/-- At time $`0`, the radial parameter of the first stage at the point {lean}`w` of norm
$`d/2 \le \rho \le d` is $`2 - 2\rho/d`. -/
private theorem coe_stageParam_zero_of_le {m : ℕ} {w : TopCat.disk.{u} m}
    (hw : (d : ℝ) / 2 ≤ ‖w.down.val‖) (hw' : ‖w.down.val‖ ≤ d) :
    (stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) : ℝ) =
      2 - 2 * ‖w.down.val‖ / d := by
  have h₀ : 0 ≤ 2 - 2 * ‖w.down.val‖ / d := by
    rw [sub_nonneg, div_le_iff₀ hd₀]
    exact mul_le_mul_of_nonneg_left hw' zero_le_two
  have h₁ : (‖w.down.val‖ - d) / (1 - d) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hw') (sub_nonneg.mpr d.property.2)
  rw [stageParam_zero_annulusParam d hw, max_eq_left (h₁.trans h₀), projIcc_of_mem]
  refine ⟨h₀, ?_⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hd₀]
  linarith

/-- Outside the smaller disc the initial radial profile preserves the radius. -/
private theorem stageParam_radius_of_ge {m : ℕ} {w : TopCat.disk.{u} m}
    (hw : (d : ℝ) ≤ ‖w.down.val‖) :
    (d : ℝ) + (1 - d) * stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) =
      ‖w.down.val‖ := by
  have h₀ : 2 - 2 * ‖w.down.val‖ / d ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hd₀]
    exact mul_le_mul_of_nonneg_left hw zero_le_two
  rw [stageParam_zero_annulusParam d ((half_le_self hd₀.le).trans hw),
    max_eq_right (h₀.trans (div_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr d.property.2)))]
  simpa only [TopCat.annulusParam_def] using TopCat.add_one_sub_mul_annulusParam d.property.2 hw

end RadialMaps

/-! ## The map from the smaller attachment to the larger one -/

section WidthChange

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
  (d : I)

include hε hdisc in
private theorem negativeDisc_mul_sq_subset (i : ι) :
    closedBall 0 √(ε * (d : ℝ) ^ 2) ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      (φ i).target :=
  closedBall_sqrt_inter_subset_of_le (mul_coe_pow_mem_Icc d hε 2).2 (hdisc i)

/-- The annulus point with radial parameter $`0` is the attaching point at width $`\varepsilon d^2`.
-/
private theorem morseAnnulusMap_zero (i : ι) (θ : TopCat.diskBoundary.{u} (k i)) :
    (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (0, θ) =
      (φ i).morseAttachingMap (hk i) (mul_coe_pow_mem_Icc d hε 2).1
        (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ := by
  refine Subtype.ext ?_
  rw [(φ i).coe_morseAnnulusMap_zero, OpenPartialHomeomorph.morseCellMap_smul _ d.property.1]
  exact ((φ i).coe_morseAttachingMap_apply _ _ _ _ θ).symm

/-- The point of the negative-coordinate annulus with radial parameter {lean}`s` is the point of the
cell at width {lean}`ε` with coordinates $`(d + (1 - d) s) \theta`. -/
private theorem coe_morseAnnulusMap_eq (i : ι) (s : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (s, θ) : M) =
      (φ i).morseCellMap (hk i) ε (((d : ℝ) + (1 - d) * s) • (θ.down : EuclideanSpace ℝ _)) := by
  rw [(φ i).coe_morseAnnulusMap_apply, TopCat.coe_annulusPoint]

include hε hdisc hf in
/-- A point {lean}`w` of the {lean}`i`-th cell with $`d \le \|w\|` lies in the lower sublevel
$`M_{c-\varepsilon d^2}`. -/
private theorem apply_morseCellMap_le_sub_mul_sq (i : ι) {w : TopCat.disk.{u} (k i)}
    (hw : (d : ℝ) ≤ ‖w.down.val‖) :
    f ((φ i).morseCellMap (hk i) ε w.down) ≤ c - ε * (d : ℝ) ^ 2 := by
  rw [(φ i).apply_morseCellMap_eq_sub_mul_norm_sq (hdisc i) (hf i) (hk i) hε
    (mem_closedBall_zero_iff.1 w.down.property)]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.property.1 hw 2) hε) c

variable (r : C({x | f x ≤ c - ε * (d : ℝ) ^ 2}, {x | f x ≤ c - ε}))

/-- The inner piece of the disc map of {forward}`TauCeti.widthChangeMap`: the point $`x` of the ball
of radius $`1/2` goes to the point $`2x` of the {lean}`i`-th cell of the attachment at width
{lean}`ε`. -/
private def widthChangeInner (i : ι) :
    C(PUnit.{u + 1} × closedBall (0 : EuclideanSpace ℝ (Fin (k i))) 2⁻¹,
      morseCellAttachment φ k hk hε hdisc hf) :=
  ((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
    (TopCat.ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd

/-- The outer piece of the disc map of {forward}`TauCeti.widthChangeMap`: the point with annulus
coordinates $`(s, \theta)` goes to the retraction {lean}`r` of the point of the negative-coordinate
annulus of radius $`d + (1 - d)(1 - s)`, in the lower sublevel of the attachment at width {lean}`ε`.
-/
private def widthChangeOuter (i : ι) :
    C(PUnit.{u + 1} × (I × TopCat.diskBoundary.{u} (k i)),
      morseCellAttachment φ k hk hε hdisc hf) :=
  (morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
    (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
      ⟨fun q ↦ (σ q.2.1, q.2.2), by fun_prop⟩))

variable (hr : ∀ x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}, f x ≤ c - ε → (r x : M) = x)

section Seam

include hr

/-- The retraction {lean}`r` fixes the outer sphere of the annulus, the boundary of the cell
at width {lean}`ε`. -/
private theorem retraction_morseAnnulusMap_one (i : ι) (θ : TopCat.diskBoundary.{u} (k i)) :
    r ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (1, θ)) =
      (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ := by
  have h := (φ i).coe_morseAnnulusMap_one (hk i) hε (hdisc i) (hf i) d θ
  exact Subtype.ext
    ((hr _ (h ▸ ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ).property)).trans h)

/-- On the seam $`\|x\| = 1/2` the two pieces of the disc map of {forward}`TauCeti.widthChangeMap`
agree: both are the boundary point {lean}`θ` of the {lean}`i`-th cell, which {lean}`r` fixes. -/
private theorem widthChangeOuter_zero (i : ι) (p : PUnit.{u + 1})
    (θ : TopCat.diskBoundary.{u} (k i)) :
    widthChangeOuter φ k hk hε hdisc hf d r i (p, 0, θ) =
      widthChangeInner φ k hk hε hdisc hf i
        (p, ⟨(2 : ℝ)⁻¹ • θ.down.val,
          TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  rw [widthChangeOuter, widthChangeInner]
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero]
  rw [retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  exact (morseCellAttachmentIncl_morseAttachingMap φ k hk hdisc hf hε i θ).trans
    (congrArg _ (TopCat.ballScale_smul_diskBoundary _ θ).symm)

end Seam

/-- The disc map of {forward}`TauCeti.widthChangeMap` on the {lean}`i`-th cell: the point $`x` goes
to the point $`2x` of the {lean}`i`-th cell of the attachment at width {lean}`ε` when
$`\|x\| \le 1/2`, and otherwise to the retraction {lean}`r` of the point of the negative-coordinate
annulus of radius $`d + (1 - d)(2 - 2\|x\|)` in the direction of $`x`. -/
private def widthChangeCellMap (i : ι) :
    C(TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  (TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹) (widthChangeInner φ k hk hε hdisc hf i)
    (widthChangeOuter φ k hk hε hdisc hf d r i)
    (widthChangeOuter_zero φ k hk hε hdisc hf d r hr i)).comp
    ((ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _))

private theorem widthChangeCellMap_of_norm_le (i : ι) {x : TopCat.disk.{u} (k i)}
    (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i x =
      morseCellAttachmentCell φ k hk hε hdisc hf i
        (TopCat.ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹)
          ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

private theorem widthChangeCellMap_of_le_norm (i : ι) {x : TopCat.disk.{u} (k i)}
    (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i x =
      morseCellAttachmentIncl φ k hk hε hdisc hf
        (r ((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d
          (σ (TopCat.annulusParam 2⁻¹ x), TopCat.annulusDir (by norm_num) ⟨x, hx⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

/-- On the boundary sphere, the disc map of {forward}`TauCeti.widthChangeMap` is {lean}`r` composed
with the attaching map at width $`\varepsilon d^2`. -/
private theorem widthChangeCellMap_diskBoundaryInclusion (i : ι)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    widthChangeCellMap φ k hk hε hdisc hf d r hr i (TopCat.diskBoundaryInclusion (k i) θ) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r
        ((φ i).morseAttachingMap (hk i) (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ)) := by
  have hθ := TopCat.le_norm_diskBoundaryInclusion (by norm_num : (2⁻¹ : ℝ) ≤ 1) θ
  rw [widthChangeCellMap_of_le_norm φ k hk hε hdisc hf d r hr i hθ,
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, symm_one, morseAnnulusMap_zero]

/-- *The width-change map*
$`M_{c-\varepsilon d^2} \cup_{\alpha'} \bigsqcup_i D^{k i} \to M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}`
from the attachment at width $`\varepsilon d^2` to the attachment at width {lean}`ε` of the same
charts. It is the retraction {lean}`r` on the lower sublevel $`M_{c-\varepsilon d^2}`, and
{name}`TauCeti.widthChangeCellMap` on the $`i`-th cell. -/
private def widthChangeMap :
    morseCellAttachment φ k hk (mul_coe_pow_mem_Icc d hε 2).1
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf ⟶
      morseCellAttachment φ k hk hε hdisc hf :=
  morseCellAttachmentDesc φ k hk (mul_coe_pow_mem_Icc d hε 2).1
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
    (TopCat.ofHom r ≫ morseCellAttachmentIncl φ k hk hε hdisc hf)
    (fun i ↦ TopCat.ofHom (widthChangeCellMap φ k hk hε hdisc hf d r hr i)) fun i ↦ by
      ext θ
      exact (widthChangeCellMap_diskBoundaryInclusion φ k hk hε hdisc hf d r hr i θ).symm

@[simp]
private theorem widthChangeMap_morseCellAttachmentIncl (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    widthChangeMap φ k hk hε hdisc hf d r hr
        (morseCellAttachmentIncl φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r x) :=
  ConcreteCategory.congr_hom (morseCellAttachmentIncl_desc φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_coe_pow_mem_Icc d hε 2).1 _ _ _) x

@[simp]
private theorem widthChangeMap_morseCellAttachmentCell (i : ι) (x : TopCat.disk.{u} (k i)) :
    widthChangeMap φ k hk hε hdisc hf d r hr
        (morseCellAttachmentCell φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x) =
      widthChangeCellMap φ k hk hε hdisc hf d r hr i x :=
  ConcreteCategory.congr_hom (morseCellAttachmentCell_desc φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_coe_pow_mem_Icc d hε 2).1 _ _ _ i) x

/-! ## The candidate inverse and its values on the cells -/

variable (R : C({x | f x ≤ c + ε}, {x | f x ≤ c + ε * (d : ℝ) ^ 2}))
  (hR : ∀ x : {x | f x ≤ c + ε}, f x ≤ c + ε * (d : ℝ) ^ 2 → (R x : M) = x)
  (g : C({x | f x ≤ c + ε * (d : ℝ) ^ 2}, morseCellAttachment φ k hk (mul_coe_pow_mem_Icc d hε 2).1
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))
  (hg : LeftInverse g (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf))

/-- The candidate homotopy inverse
$`g_0 = W \circ g \circ R : M_{c+\varepsilon} \to M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}`
of the comparison map at width {lean}`ε`, from a retraction {lean}`R` of $`M_{c+\varepsilon}` onto
$`M_{c+\varepsilon d^2}`, a left inverse {lean}`g` of the comparison map at width
$`\varepsilon d^2`, and the width-change map $`W`. -/
private def widthChangeInverse :
    C({x | f x ≤ c + ε}, morseCellAttachment φ k hk hε hdisc hf) :=
  (widthChangeMap φ k hk hε hdisc hf d r hr).hom.comp (g.comp R)

section InverseValues

include hR hg

/-- $`g_0` is the identity on the lower sublevel. -/
private theorem widthChangeInverse_sublevelInclusion (x : {x | f x ≤ c - ε}) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  have h := mul_coe_pow_mem_Icc d hε 2
  have hx₁ := x.property.trans (sub_le_sub_left h.2 c)
  have hx₂ := (x.property.trans (sub_le_self _ hε)).trans (le_add_of_nonneg_right h.1)
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    apply_eq_mk_of_coe_apply_eq hR _ hx₂ (coe_sublevelInclusion_apply _ _ _),
    apply_eq_morseCellAttachmentIncl_of_leftInverse hg ⟨x, hx₂⟩ hx₁]
  refine (widthChangeMap_morseCellAttachmentIncl φ k hk hε hdisc hf d r hr _).trans ?_
  congr 1
  exact Subtype.ext (hr _ x.property)

/-- On the image of a point {lean}`w` of the {lean}`i`-th cell with $`\|w\| \le d`, $`g_0` is the
width-change disc map at $`d^{-1} w`. -/
private theorem widthChangeInverse_morseCellAttachmentCell_of_norm_le (hd : 0 < (d : ℝ))
    (i : ι) {w : TopCat.disk.{u} (k i)}
    (hw : ‖w.down.val‖ ≤ d) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentCell φ k hk hε hdisc hf i w)) =
      widthChangeCellMap φ k hk hε hdisc hf d r hr i
        (TopCat.ballScale (k i) hd ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) := by
  set y := TopCat.ballScale (k i) hd ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩
  have hcoe : (φ i).morseCellMap (hk i) ε w.down =
      (φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) y.down := by
    rw [TopCat.coe_ballScale_down, ← OpenPartialHomeomorph.morseCellMap_smul _ hd.le,
      smul_inv_smul₀ hd.ne']
  have hle : f ((φ i).morseCellMap (hk i) (ε * (d : ℝ) ^ 2) y.down) ≤ c + ε * (d : ℝ) ^ 2 := by
    rw [← hcoe]
    exact ((φ i).apply_morseCellMap_le (hdisc i) (hf i) (hk i)
      (mem_closedBall_zero_iff.1 w.down.property)).trans
        (le_add_of_nonneg_right (mul_coe_pow_mem_Icc d hε 2).1)
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    apply_eq_mk_of_coe_apply_eq hR _ hle
      (by rw [coe_morseCellComparison_morseCellAttachmentCell, hcoe]),
    apply_eq_morseCellAttachmentCell_of_leftInverse hg i y ⟨_, hle⟩ rfl]
  exact widthChangeMap_morseCellAttachmentCell φ k hk hε hdisc hf d r hr i y

/-- On the image of a point {lean}`w` of the {lean}`i`-th cell with $`d \le \|w\|`, $`g_0` is the
retraction {lean}`r` of that point, which lies in the lower sublevel $`M_{c-\varepsilon d^2}`. -/
private theorem widthChangeInverse_morseCellAttachmentCell_of_le_norm
    (i : ι) {w : TopCat.disk.{u} (k i)}
    (hw : (d : ℝ) ≤ ‖w.down.val‖) :
    widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentCell φ k hk hε hdisc hf i w)) =
      morseCellAttachmentIncl φ k hk hε hdisc hf
        (r ⟨_, apply_morseCellMap_le_sub_mul_sq φ k hk hε hdisc hf d i hw⟩) := by
  have hlo := apply_morseCellMap_le_sub_mul_sq φ k hk hε hdisc hf d i hw
  have hle : f ((φ i).morseCellMap (hk i) ε w.down) ≤ c + ε * (d : ℝ) ^ 2 :=
    hlo.trans ((sub_le_self _ (mul_coe_pow_mem_Icc d hε 2).1).trans
      (le_add_of_nonneg_right (mul_coe_pow_mem_Icc d hε 2).1))
  rw [widthChangeInverse, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    apply_eq_mk_of_coe_apply_eq hR _ hle (coe_morseCellComparison_morseCellAttachmentCell ..),
    apply_eq_morseCellAttachmentIncl_of_leftInverse hg ⟨_, hle⟩ hlo]
  exact widthChangeMap_morseCellAttachmentIncl φ k hk hε hdisc hf d r hr _

end InverseValues

/-! ## The left inverse up to homotopy

First shrink the annular excursion, then expand the inner ball back to the full disc.
-/

section LeftHomotopy

variable (hd₀ : 0 < (d : ℝ))

include hr in
/-- On the seam $`\|w\| = d/2`, the two pieces of the first stage agree. -/
private theorem stageOneOuter_zero (i : ι) (t : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
      (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
        ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦ (stageParam d (q.1, q.2.1), q.2.2),
          by fun_prop⟩))) (t, 0, θ) =
      (((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
        (TopCat.ballScale (k i) (half_pos hd₀))).comp ContinuousMap.snd)
        (t, ⟨((d : ℝ) / 2) • θ.down.val,
          TopCat.smul_diskBoundary_mem_closedBall (half_pos hd₀).le θ⟩) := by
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [stageParam_zero_right, retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  exact (morseCellAttachmentIncl_morseAttachingMap φ k hk hdisc hf hε i θ).trans
    (congrArg _ (TopCat.ballScale_smul_diskBoundary _ θ).symm)

/-- The first stage of the homotopy $`g_0 \circ \Phi \simeq id` on the {lean}`i`-th cell. The ball
$`\|w\| \le d/2` is scaled onto the cell, and the annulus $`d/2 \le \|w\| \le 1` goes to the
retraction {lean}`r` of the negative-coordinate annulus of the cell, at the radial parameter
{name}`TauCeti.stageParam`. -/
private def stageOneMap (i : ι) :
    C(I × TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  TopCat.discGlue (half_pos hd₀) (((morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
      (TopCat.ballScale (k i) (half_pos hd₀))).comp ContinuousMap.snd)
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp (r.comp
      (((φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d).comp
        ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦ (stageParam d (q.1, q.2.1), q.2.2),
          by fun_prop⟩)))
    (stageOneOuter_zero φ k hk hε hdisc hf d r hr hd₀ i)

private theorem stageOneMap_of_norm_le (i : ι) (t : I) {w : TopCat.disk.{u} (k i)}
    (hw : ‖w.down.val‖ ≤ (d : ℝ) / 2) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (t, w) =
      morseCellAttachmentCell φ k hk hε hdisc hf i
        (TopCat.ballScale (k i) (half_pos hd₀) ⟨w.down.val, mem_closedBall_zero_iff.2 hw⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hw

private theorem stageOneMap_of_le_norm (i : ι) (t : I) {w : TopCat.disk.{u} (k i)}
    (hw : (d : ℝ) / 2 ≤ ‖w.down.val‖) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (t, w) =
      morseCellAttachmentIncl φ k hk hε hdisc hf (r ((φ i).morseAnnulusMap (hk i) hε (hdisc i)
        (hf i) d (stageParam d (t, TopCat.annulusParam ((d : ℝ) / 2) w),
          TopCat.annulusDir (half_pos hd₀) ⟨w, hw⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hw

/-- On the boundary sphere the first stage is the attaching map at every time. -/
private theorem stageOneMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) := by
  have hθ := TopCat.le_norm_diskBoundaryInclusion
    ((half_le_self hd₀.le).trans d.property.2 : (d : ℝ) / 2 ≤ 1) θ
  have houter : (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (stageParam d (t, 1), θ) =
      (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (1, θ) := by
    by_cases hd : (d : ℝ) = 1
    · -- The annulus has collapsed to a single sphere.
      apply Subtype.ext
      rw [coe_morseAnnulusMap_eq, coe_morseAnnulusMap_eq]
      simp [hd]
    · rw [stageParam_one_right hd]
  rw [stageOneMap_of_le_norm φ k hk hε hdisc hf d r hr hd₀ i t hθ,
    TopCat.annulusParam_of_norm_eq_one ((half_lt_self hd₀).trans_le d.property.2)
      (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, houter,
    retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr]
  rfl

/-- The second stage of the homotopy $`g_0 \circ \Phi \simeq id` on the {lean}`i`-th cell: the clamp
map followed by the characteristic map of the cell. -/
private def stageTwoMap (i : ι) :
    C(I × TopCat.disk.{u} (k i), morseCellAttachment φ k hk hε hdisc hf) :=
  (morseCellAttachmentCell φ k hk hε hdisc hf i).hom.comp
    (TopCat.clampMap (k i) (half_pos hd₀) ((half_le_self hd₀.le).trans d.property.2))

private theorem stageTwoMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageTwoMap φ k hk hε hdisc hf d hd₀ i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) := by
  rw [stageTwoMap, ContinuousMap.comp_apply, TopCat.clampMap_diskBoundaryInclusion]
  exact (morseCellAttachmentIncl_morseAttachingMap φ k hk hdisc hf hε i θ).symm

include hR hg in
/-- At time $`0` the first stage is $`g_0 \circ \Phi` on the {lean}`i`-th cell. -/
private theorem stageOneMap_zero (i : ι) (w : TopCat.disk.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (0, w) =
      widthChangeInverse φ k hk hε hdisc hf d r hr R g
        (morseCellComparison φ k hk hε hdisc hf
          (morseCellAttachmentCell φ k hk hε hdisc hf i w)) := by
  rcases le_total ‖w.down.val‖ ((d : ℝ) / 2) with hw | hw
  · -- On the inner ball both maps scale `w` onto the cell, by `(d/2)⁻¹` and by `2 d⁻¹`.
    have hwd : ‖w.down.val‖ ≤ d := hw.trans (half_le_self hd₀.le)
    have hy : ‖(TopCat.ballScale (k i) hd₀ ⟨w.down.val, mem_closedBall_zero_iff.2 hwd⟩).down.val‖ ≤
        2⁻¹ := by
      rwa [TopCat.norm_ballScale_down, div_le_iff₀ hd₀, inv_mul_eq_div]
    rw [stageOneMap_of_norm_le (hw := hw),
      widthChangeInverse_morseCellAttachmentCell_of_norm_le (hR := hR) (hd := hd₀) (hg := hg)
        (hw := hwd), widthChangeCellMap_of_norm_le (hx := hy)]
    refine congrArg _ (ULift.ext (Subtype.ext ?_))
    simp only [TopCat.coe_ballScale_down, smul_smul, inv_div, inv_inv]
    rw [div_eq_mul_inv]
  rw [stageOneMap_of_le_norm (hw := hw)]
  rcases le_total ‖w.down.val‖ d with hwd | hwd
  · -- On the annulus `d/2 ≤ ‖w‖ ≤ d` both maps go to the retraction of the annulus point of radius
    -- `d + (1 - d)(2 - 2‖w‖/d)` in the direction of `w`.
    set y := TopCat.ballScale (k i) hd₀ ⟨w.down.val, mem_closedBall_zero_iff.2 hwd⟩
    have hyn : ‖y.down.val‖ = ‖w.down.val‖ / d := TopCat.norm_ballScale_down hd₀ _
    have hy : 2⁻¹ ≤ ‖y.down.val‖ := by
      rwa [hyn, le_div_iff₀ hd₀, inv_mul_eq_div]
    rw [widthChangeInverse_morseCellAttachmentCell_of_norm_le (hR := hR) (hd := hd₀) (hg := hg)
        (hw := hwd), widthChangeCellMap_of_le_norm (hx := hy)]
    have hparam : stageParam d (0, TopCat.annulusParam ((d : ℝ) / 2) w) =
        σ (TopCat.annulusParam 2⁻¹ y) := by
      apply Subtype.ext
      rw [coe_stageParam_zero_of_le d hd₀ hw hwd]
      simpa only [TopCat.reattachmentTime_def, one_div, hyn, mul_div_assoc] using
        (TopCat.coe_reattachmentTime_of_le_norm (w := y) (by rwa [one_div])).symm
    rw [hparam, TopCat.annulusDir_ballScale hd₀ (half_pos hd₀)
      (by norm_num : (0 : ℝ) < 2⁻¹) hwd hw hy]
  · -- On the annulus `d ≤ ‖w‖` the first stage reaches the radius `‖w‖`, so both maps go to the
    -- retraction of the point `w` of the cell.
    rw [widthChangeInverse_morseCellAttachmentCell_of_le_norm (hR := hR) (hg := hg) (hw := hwd)]
    congr 2
    refine Subtype.ext ?_
    have hhalf := (half_le_self hd₀.le).trans d.property.2
    rw [coe_morseAnnulusMap_eq, stageParam_radius_of_ge d hd₀ hwd,
      ← TopCat.add_one_sub_mul_annulusParam hhalf hw,
      TopCat.add_one_sub_mul_annulusParam_smul_annulusDir (half_pos hd₀) hhalf ⟨w, hw⟩]

/-- The first stage ends where the second begins. -/
private theorem stageOneMap_one (i : ι) (w : TopCat.disk.{u} (k i)) :
    stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (1, w) =
      stageTwoMap φ k hk hε hdisc hf d hd₀ i (0, w) := by
  rcases le_total ‖w.down.val‖ ((d : ℝ) / 2) with hw | hw
  · rw [stageOneMap_of_norm_le (hw := hw), stageTwoMap, ContinuousMap.comp_apply,
      TopCat.clampMap_zero]
    refine congrArg _ (ULift.ext (Subtype.ext ?_))
    rw [TopCat.coe_ballScale_down, TopCat.coe_diskRadialPush_one_of_norm_le _ hw]
  · rw [stageOneMap_of_le_norm (hw := hw), stageParam_one_left,
      retraction_morseAnnulusMap_one φ k hk hε hdisc hf d r hr,
      morseCellAttachmentIncl_morseAttachingMap, stageTwoMap, ContinuousMap.comp_apply,
      TopCat.clampMap_zero, TopCat.diskBoundaryInclusion_annulusDir]

/-- The first stage of the homotopy $`g_0 \circ \Phi \simeq id`, glued from
{name}`TauCeti.stageOneMap` on the cells and the identity on the lower sublevel. -/
private def stageOneHomotopy :
    C(I × morseCellAttachment φ k hk hε hdisc hf, morseCellAttachment φ k hk hε hdisc hf) :=
  morseCellAttachmentProdDesc φ k hk hdisc hf hε
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
    (stageOneMap φ k hk hε hdisc hf d r hr hd₀)
    (stageOneMap_diskBoundaryInclusion φ k hk hε hdisc hf d r hr hd₀)

/-- The second stage of the homotopy $`g_0 \circ \Phi \simeq id`, glued from
{name}`TauCeti.stageTwoMap` on the cells and the identity on the lower sublevel. -/
private def stageTwoHomotopy :
    C(I × morseCellAttachment φ k hk hε hdisc hf, morseCellAttachment φ k hk hε hdisc hf) :=
  morseCellAttachmentProdDesc φ k hk hdisc hf hε
    ((morseCellAttachmentIncl φ k hk hε hdisc hf).hom.comp ContinuousMap.snd)
    (stageTwoMap φ k hk hε hdisc hf d hd₀)
    (stageTwoMap_diskBoundaryInclusion φ k hk hε hdisc hf d hd₀)

private theorem stageOneHomotopy_morseCellAttachmentIncl (t : I) (x : {x | f x ≤ c - ε}) :
    stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀
        (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  rw [stageOneHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

private theorem stageOneHomotopy_morseCellAttachmentCell (t : I) (i : ι)
    (w : TopCat.disk.{u} (k i)) :
    stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀
        (t, morseCellAttachmentCell φ k hk hε hdisc hf i w) =
      stageOneMap φ k hk hε hdisc hf d r hr hd₀ i (t, w) :=
  morseCellAttachmentProdDesc_morseCellAttachmentCell ..

private theorem stageTwoHomotopy_morseCellAttachmentIncl (t : I) (x : {x | f x ≤ c - ε}) :
    stageTwoHomotopy φ k hk hε hdisc hf d hd₀
        (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      morseCellAttachmentIncl φ k hk hε hdisc hf x := by
  rw [stageTwoHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

private theorem stageTwoHomotopy_morseCellAttachmentCell (t : I) (i : ι)
    (w : TopCat.disk.{u} (k i)) :
    stageTwoHomotopy φ k hk hε hdisc hf d hd₀
        (t, morseCellAttachmentCell φ k hk hε hdisc hf i w) =
      stageTwoMap φ k hk hε hdisc hf d hd₀ i (t, w) :=
  morseCellAttachmentProdDesc_morseCellAttachmentCell ..

include hR hg in
/-- The first stage starts at $`g_0 \circ \Phi`. -/
private theorem stageOneHomotopy_zero :
    (stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀).curry 0 =
      (widthChangeInverse φ k hk hε hdisc hf d r hr R g).comp
        (morseCellComparison φ k hk hε hdisc hf).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk hdisc hf hε (fun x ↦ ?_) fun i w ↦ ?_
  · rw [ContinuousMap.curry_apply, stageOneHomotopy_morseCellAttachmentIncl,
      ContinuousMap.comp_apply, morseCellComparison_morseCellAttachmentIncl,
      widthChangeInverse_sublevelInclusion (hR := hR) (hg := hg)]
  · rw [ContinuousMap.curry_apply, stageOneHomotopy_morseCellAttachmentCell,
      ContinuousMap.comp_apply, stageOneMap_zero (hR := hR) (hg := hg)]

/-- The first stage ends where the second begins. -/
private theorem stageOneHomotopy_one :
    (stageOneHomotopy φ k hk hε hdisc hf d r hr hd₀).curry 1 =
      (stageTwoHomotopy φ k hk hε hdisc hf d hd₀).curry 0 := by
  refine morseCellAttachment_continuousMap_ext φ k hk hdisc hf hε (fun x ↦ ?_) fun i w ↦ ?_
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageOneHomotopy_morseCellAttachmentIncl, stageTwoHomotopy_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageOneHomotopy_morseCellAttachmentCell, stageTwoHomotopy_morseCellAttachmentCell]
    exact stageOneMap_one φ k hk hε hdisc hf d r hr hd₀ i w

/-- The second stage ends at the identity. -/
private theorem stageTwoHomotopy_one :
    (stageTwoHomotopy φ k hk hε hdisc hf d hd₀).curry 1 = ContinuousMap.id _ := by
  refine morseCellAttachment_continuousMap_ext φ k hk hdisc hf hε (fun x ↦ ?_) fun i w ↦ ?_
  · rw [ContinuousMap.curry_apply, stageTwoHomotopy_morseCellAttachmentIncl]
    rfl
  · rw [ContinuousMap.curry_apply, stageTwoHomotopy_morseCellAttachmentCell, stageTwoMap,
      ContinuousMap.comp_apply, TopCat.clampMap_one]
    rfl

include hR hg hd₀ in
/-- *$`g_0` is a left homotopy inverse of the comparison map at width {lean}`ε`.* The composite
$`g_0 \circ \Phi` of the comparison map
$`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}` with
$`g_0 = W \circ g \circ R` is homotopic to the identity relative to the lower sublevel, first by the
first stage, which shrinks the annulus $`d/2 \le \|w\| \le 1` of each cell onto the boundary sphere
inside the lower sublevel, then by the second stage, which unscales the inner ball. -/
private theorem homotopicRel_widthChangeInverse_comp_morseCellComparison :
    ((widthChangeInverse φ k hk hε hdisc hf d r hr R g).comp
        (morseCellComparison φ k hk hε hdisc hf).hom).HomotopicRel (ContinuousMap.id _)
      (range (morseCellAttachmentIncl φ k hk hε hdisc hf)) := by
  rw [← image_univ]
  exact ⟨((morseCellAttachmentHomotopyRel φ k hk hdisc hf hε _ univ fun t x _ ↦ by
      rw [stageOneHomotopy_morseCellAttachmentIncl, stageOneHomotopy_morseCellAttachmentIncl]).cast
    (stageOneHomotopy_zero φ k hk hε hdisc hf d r hr R hR g hg hd₀)
    (stageOneHomotopy_one φ k hk hε hdisc hf d r hr hd₀)).trans
    ((morseCellAttachmentHomotopyRel φ k hk hdisc hf hε _ univ fun t x _ ↦ by
      rw [stageTwoHomotopy_morseCellAttachmentIncl, stageTwoHomotopy_morseCellAttachmentIncl]).cast
    rfl (stageTwoHomotopy_one φ k hk hε hdisc hf d hd₀))⟩

end LeftHomotopy

/-! ## The right inverse up to homotopy

First undo the lower retraction on the annuli, then deform the profile by straight lines.
-/

section RightHomotopy

/-- Include the lower sublevel at the smaller width into the original upper sublevel. -/
private abbrev smallLowerInclusion :=
  sublevelInclusion f (c - ε * (d : ℝ) ^ 2) (c + ε)
    ((sub_le_self c (mul_coe_pow_mem_Icc d hε 2).1).trans (le_add_of_nonneg_right hε))

/-- Include the upper sublevel at the smaller width into the original upper sublevel. -/
private abbrev smallUpperInclusion :=
  sublevelInclusion f (c + ε * (d : ℝ) ^ 2) (c + ε)
    (add_le_add_right (mul_coe_pow_mem_Icc d hε 2).2 c)

variable (F : C(I × {x | f x ≤ c - ε * (d : ℝ) ^ 2}, {x | f x ≤ c - ε * (d : ℝ) ^ 2}))
  (hF₀ : ∀ x, (F (0, x) : M) = r x) (hF₁ : ∀ x, F (1, x) = x)
  (hFS : ∀ t (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}), f x ≤ c - ε → (F (t, x) : M) = x)

include hFS in
/-- On the seam $`\|x\| = 1/2`, the two pieces of the first stage of $`\Phi \circ W \simeq \Phi'`
agree. -/
private theorem stageAOuter_zero (i : ι) (t : I) (θ : TopCat.diskBoundary.{u} (k i)) :
    ((smallLowerInclusion (f := f) (c := c) hε d).comp (F.comp
      ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦
        (q.1, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (σ q.2.1, q.2.2)),
        by fun_prop⟩)) (t, 0, θ) =
      ((((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
        (TopCat.ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd)
        (t, ⟨(2⁻¹ : ℝ) • θ.down.val, TopCat.smul_diskBoundary_mem_closedBall (by norm_num) θ⟩) := by
  have h := (φ i).coe_morseAnnulusMap_one (hk i) hε (hdisc i) (hf i) d θ
  refine Subtype.ext ?_
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, symm_zero,
    coe_sublevelInclusion_apply, ContinuousMap.snd_apply, TopCat.ballScale_smul_diskBoundary]
  rw [hFS _ _ (h ▸ ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ).property), h,
    OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion]

/-- The first stage of the homotopy $`\Phi \circ W \simeq \Phi'` on the {lean}`i`-th cell of the
attachment at width $`\varepsilon d^2`: the characteristic map at width {lean}`ε` of $`2x` on the
ball $`\|x\| \le 1/2`, and the homotopy {lean}`F` from $`r` to the identity applied to the
negative-coordinate annulus on its complement. -/
private def stageAMap (i : ι) : C(I × TopCat.disk.{u} (k i), {x | f x ≤ c + ε}) :=
  TopCat.discGlue (by norm_num : (0 : ℝ) < 2⁻¹)
    ((((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
      (TopCat.ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹))).comp ContinuousMap.snd)
    ((smallLowerInclusion (f := f) (c := c) hε d).comp (F.comp
      ⟨fun q : I × (I × TopCat.diskBoundary.{u} (k i)) ↦
        (q.1, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d (σ q.2.1, q.2.2)),
        by fun_prop⟩))
    (stageAOuter_zero φ k hk hε hdisc hf d F hFS i)

private theorem stageAMap_of_norm_le (i : ι) (t : I) {x : TopCat.disk.{u} (k i)}
    (hx : ‖x.down.val‖ ≤ 2⁻¹) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, x) =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)
        (TopCat.ballScale (k i) (by norm_num : (0 : ℝ) < 2⁻¹)
          ⟨x.down.val, mem_closedBall_zero_iff.2 hx⟩) :=
  TopCat.discGlue_apply_of_norm_le _ _ _ _ _ hx

private theorem stageAMap_of_le_norm (i : ι) (t : I) {x : TopCat.disk.{u} (k i)}
    (hx : 2⁻¹ ≤ ‖x.down.val‖) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, x) =
      smallLowerInclusion (f := f) (c := c) hε d
        (F (t, (φ i).morseAnnulusMap (hk i) hε (hdisc i) (hf i) d
          (σ (TopCat.annulusParam 2⁻¹ x), TopCat.annulusDir (by norm_num) ⟨x, hx⟩))) :=
  TopCat.discGlue_apply_of_le_norm _ _ _ _ _ hx

private theorem stageAMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((smallLowerInclusion (f := f) (c := c) hε d).comp F)
        (t, (φ i).morseAttachingMap (hk i) (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ) := by
  have hθ := TopCat.le_norm_diskBoundaryInclusion (by norm_num : (2⁻¹ : ℝ) ≤ 1) θ
  rw [stageAMap_of_le_norm (hx := hθ),
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion, symm_one, morseAnnulusMap_zero]
  rfl

/-- The second stage of the homotopy $`\Phi \circ W \simeq \Phi'` on the {lean}`i`-th cell: the
characteristic map at width {lean}`ε` of the straight-line homotopy from {name}`TauCeti.profileMap`
to $`x \mapsto d x`. -/
private def stageBMap (i : ι) : C(I × TopCat.disk.{u} (k i), {x | f x ≤ c + ε}) :=
  ((φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)).hom.comp
    (profileHomotopy (k i) d.property.1 d.property.2)

private theorem stageBMap_diskBoundaryInclusion (i : ι) (t : I)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    stageBMap φ k hk hε hdisc hf d i (t, TopCat.diskBoundaryInclusion (k i) θ) =
      ((smallLowerInclusion (f := f) (c := c) hε d).comp
        ContinuousMap.snd)
        (t, (φ i).morseAttachingMap (hk i) (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d i) (hf i) θ) := by
  have hθ := TopCat.le_norm_diskBoundaryInclusion (by norm_num : (2⁻¹ : ℝ) ≤ 1) θ
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply]
  simp only [coe_profileHomotopy_down, ContinuousMap.comp_apply, coe_sublevelInclusion_apply,
    ContinuousMap.snd_apply, (φ i).coe_morseAttachingMap_apply]
  rw [profileMap_of_le_norm (hx := hθ),
    TopCat.annulusParam_of_norm_eq_one (by norm_num) (TopCat.norm_diskBoundaryInclusion θ),
    TopCat.annulusDir_diskBoundaryInclusion,
    ← OpenPartialHomeomorph.morseCellMap_smul _ d.property.1]
  -- The point `(1 - t) • (d • θ) + (t * d) • θ` of the cell is `d • θ`.
  congr 1
  simp only [TopCat.coe_annulusPoint, TopCat.coe_diskBoundaryInclusion_apply_down, symm_one,
    Icc.coe_zero]
  module

include hF₀ in
/-- At time $`0` the first stage is $`\Phi \circ W` on the {lean}`i`-th cell. -/
private theorem stageAMap_zero (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (0, x) =
      morseCellComparison φ k hk hε hdisc hf
        (widthChangeCellMap φ k hk hε hdisc hf d r hr i x) := by
  rcases le_total ‖x.down.val‖ 2⁻¹ with hx | hx
  · rw [stageAMap_of_norm_le (hx := hx), widthChangeCellMap_of_norm_le (hx := hx)]
    refine Subtype.ext ?_
    rw [OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
      coe_morseCellComparison_morseCellAttachmentCell]
  · rw [stageAMap_of_le_norm (hx := hx), widthChangeCellMap_of_le_norm (hx := hx)]
    refine Subtype.ext ?_
    rw [coe_sublevelInclusion_apply, hF₀, coe_morseCellComparison_morseCellAttachmentIncl]

include hF₁ in
/-- The first stage ends where the second begins. -/
private theorem stageAMap_one (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageAMap φ k hk hε hdisc hf d F hFS i (1, x) = stageBMap φ k hk hε hdisc hf d i (0, x) := by
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    coe_profileHomotopy_down, Icc.coe_zero, sub_zero, one_smul, zero_mul, zero_smul, add_zero]
  rcases le_total ‖x.down.val‖ 2⁻¹ with hx | hx
  · rw [stageAMap_of_norm_le (hx := hx), profileMap_of_norm_le (hx := hx),
      OpenPartialHomeomorph.coe_morseCharacteristicMap_apply]
  · rw [stageAMap_of_le_norm (hx := hx), profileMap_of_le_norm (hx := hx),
      coe_sublevelInclusion_apply, hF₁, (φ i).coe_morseAnnulusMap_apply]

/-- At time $`1` the second stage is the comparison map at width $`\varepsilon d^2`. -/
private theorem stageBMap_one (i : ι) (x : TopCat.disk.{u} (k i)) :
    stageBMap φ k hk hε hdisc hf d i (1, x) =
      smallUpperInclusion (f := f) (c := c) hε d
        (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
          (morseCellAttachmentCell φ k hk (mul_coe_pow_mem_Icc d hε 2).1
            (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x)) := by
  refine Subtype.ext ?_
  rw [stageBMap, ContinuousMap.comp_apply, OpenPartialHomeomorph.coe_morseCharacteristicMap_apply,
    coe_profileHomotopy_down, Icc.coe_one, sub_self, zero_smul, zero_add, one_mul,
    OpenPartialHomeomorph.morseCellMap_smul _ d.property.1, coe_sublevelInclusion_apply,
    coe_morseCellComparison_morseCellAttachmentCell]

/-- The first stage of the homotopy $`\Phi \circ W \simeq \Phi'`, glued from
{name}`TauCeti.stageAMap` on the cells and the homotopy {lean}`F` on the lower sublevel
$`M_{c-\varepsilon d^2}`.
-/
private def stageAHomotopy :
    C(I × morseCellAttachment φ k hk (mul_coe_pow_mem_Icc d hε 2).1
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf, {x | f x ≤ c + ε}) :=
  morseCellAttachmentProdDesc φ k hk (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
    (mul_coe_pow_mem_Icc d hε 2).1
    ((smallLowerInclusion (f := f) (c := c) hε d).comp F)
    (stageAMap φ k hk hε hdisc hf d F hFS)
    (stageAMap_diskBoundaryInclusion φ k hk hε hdisc hf d F hFS)

/-- The second stage of the homotopy $`\Phi \circ W \simeq \Phi'`, glued from
{name}`TauCeti.stageBMap` on the cells and the inclusion on the lower sublevel
$`M_{c-\varepsilon d^2}`. -/
private def stageBHomotopy :
    C(I × morseCellAttachment φ k hk (mul_coe_pow_mem_Icc d hε 2).1
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf, {x | f x ≤ c + ε}) :=
  morseCellAttachmentProdDesc φ k hk (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
    (mul_coe_pow_mem_Icc d hε 2).1
    ((smallLowerInclusion (f := f) (c := c) hε d).comp
      ContinuousMap.snd)
    (stageBMap φ k hk hε hdisc hf d) (stageBMap_diskBoundaryInclusion φ k hk hε hdisc hf d)

private theorem stageAHomotopy_morseCellAttachmentIncl (t : I)
    (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    stageAHomotopy φ k hk hε hdisc hf d F hFS (t, morseCellAttachmentIncl φ k hk
        (mul_coe_pow_mem_Icc d hε 2).1 (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      smallLowerInclusion (f := f) (c := c) hε d (F (t, x)) := by
  rw [stageAHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

private theorem stageAHomotopy_morseCellAttachmentCell (t : I) (i : ι)
    (x : TopCat.disk.{u} (k i)) :
    stageAHomotopy φ k hk hε hdisc hf d F hFS (t, morseCellAttachmentCell φ k hk
        (mul_coe_pow_mem_Icc d hε 2).1 (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x) =
      stageAMap φ k hk hε hdisc hf d F hFS i (t, x) :=
  morseCellAttachmentProdDesc_morseCellAttachmentCell ..

private theorem stageBHomotopy_morseCellAttachmentIncl (t : I)
    (x : {x | f x ≤ c - ε * (d : ℝ) ^ 2}) :
    stageBHomotopy φ k hk hε hdisc hf d (t, morseCellAttachmentIncl φ k hk
        (mul_coe_pow_mem_Icc d hε 2).1 (negativeDisc_mul_sq_subset φ k hε hdisc d) hf x) =
      smallLowerInclusion (f := f) (c := c) hε d x := by
  rw [stageBHomotopy, morseCellAttachmentProdDesc_morseCellAttachmentIncl]
  rfl

private theorem stageBHomotopy_morseCellAttachmentCell (t : I) (i : ι)
    (x : TopCat.disk.{u} (k i)) :
    stageBHomotopy φ k hk hε hdisc hf d (t, morseCellAttachmentCell φ k hk
        (mul_coe_pow_mem_Icc d hε 2).1 (negativeDisc_mul_sq_subset φ k hε hdisc d) hf i x) =
      stageBMap φ k hk hε hdisc hf d i (t, x) :=
  morseCellAttachmentProdDesc_morseCellAttachmentCell ..

include hF₀ in
/-- The first stage starts at $`\Phi \circ W`. -/
private theorem stageAHomotopy_zero :
    (stageAHomotopy φ k hk hε hdisc hf d F hFS).curry 0 =
      (morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeMap φ k hk hε hdisc hf d r hr).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_coe_pow_mem_Icc d hε 2).1
    (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, stageAHomotopy_morseCellAttachmentIncl,
      ContinuousMap.comp_apply, widthChangeMap_morseCellAttachmentIncl]
    refine Subtype.ext ?_
    rw [coe_sublevelInclusion_apply, hF₀, coe_morseCellComparison_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, stageAHomotopy_morseCellAttachmentCell,
      ContinuousMap.comp_apply, widthChangeMap_morseCellAttachmentCell, stageAMap_zero (hF₀ := hF₀)]

include hF₁ in
/-- The first stage ends where the second begins. -/
private theorem stageAHomotopy_one :
    (stageAHomotopy φ k hk hε hdisc hf d F hFS).curry 1 =
      (stageBHomotopy φ k hk hε hdisc hf d).curry 0 := by
  refine morseCellAttachment_continuousMap_ext φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_coe_pow_mem_Icc d hε 2).1
    (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageAHomotopy_morseCellAttachmentIncl, stageBHomotopy_morseCellAttachmentIncl, hF₁]
  · rw [ContinuousMap.curry_apply, ContinuousMap.curry_apply,
      stageAHomotopy_morseCellAttachmentCell, stageBHomotopy_morseCellAttachmentCell,
      stageAMap_one (hF₁ := hF₁)]

/-- The second stage ends at the comparison map at width $`\varepsilon d^2`. -/
private theorem stageBHomotopy_one :
    (stageBHomotopy φ k hk hε hdisc hf d).curry 1 =
      (smallUpperInclusion (f := f) (c := c) hε d).comp
        (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf).hom := by
  refine morseCellAttachment_continuousMap_ext φ k hk
    (negativeDisc_mul_sq_subset φ k hε hdisc d) hf (mul_coe_pow_mem_Icc d hε 2).1
    (fun x ↦ ?_) fun i x ↦ ?_
  · rw [ContinuousMap.curry_apply, stageBHomotopy_morseCellAttachmentIncl]
    refine Subtype.ext ?_
    rw [ContinuousMap.comp_apply, coe_sublevelInclusion_apply, coe_sublevelInclusion_apply,
      coe_morseCellComparison_morseCellAttachmentIncl]
  · rw [ContinuousMap.curry_apply, stageBHomotopy_morseCellAttachmentCell, stageBMap_one]
    rfl

include hF₀ hF₁ hFS

/-- *The comparison map at width {lean}`ε` after the width-change map is the comparison map at width
$`\varepsilon d^2`, up to homotopy.* The composite $`\Phi \circ W` is homotopic to $`\Phi'`,
followed by the inclusion of $`M_{c+\varepsilon d^2}` into $`M_{c+\varepsilon}`, relative to the
points of the lower sublevel $`M_{c-\varepsilon}`: first by the homotopy {lean}`F` from {lean}`r` to
the identity, applied to the lower sublevel and to the annuli of the cells, then by a straight-line
homotopy of the radial profiles of the cells. -/
private theorem homotopicRel_morseCellComparison_comp_widthChangeMap :
    ((morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeMap φ k hk hε hdisc hf d r hr).hom).HomotopicRel
      ((smallUpperInclusion (f := f) (c := c) hε d).comp
        (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf).hom)
      (morseCellAttachmentIncl φ k hk (mul_coe_pow_mem_Icc d hε 2).1
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf '' {x | f x ≤ c - ε}) :=
  ⟨((morseCellAttachmentHomotopyRel φ k hk
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
      (mul_coe_pow_mem_Icc d hε 2).1 _ _ fun t x hx ↦ by
        rw [stageAHomotopy_morseCellAttachmentIncl, stageAHomotopy_morseCellAttachmentIncl]
        refine Subtype.ext ?_
        rw [coe_sublevelInclusion_apply, coe_sublevelInclusion_apply, hFS t x hx,
          hFS 0 x hx]).cast
    (stageAHomotopy_zero φ k hk hε hdisc hf d r hr F hF₀ hFS)
    (stageAHomotopy_one φ k hk hε hdisc hf d F hF₁ hFS)).trans
    ((morseCellAttachmentHomotopyRel φ k hk
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf
      (mul_coe_pow_mem_Icc d hε 2).1 _ _ fun t x _ ↦ by
        rw [stageBHomotopy_morseCellAttachmentIncl, stageBHomotopy_morseCellAttachmentIncl]).cast
    rfl (stageBHomotopy_one φ k hk hε hdisc hf d))⟩

include hg in
/-- *$`g_0` is a right homotopy inverse of the comparison map at width {lean}`ε`.* Given a homotopy
from $`\Phi' \circ g` to the identity relative to the image of the comparison map $`\Phi'` at width
$`\varepsilon d^2`, and a homotopy from {lean}`R` to the identity relative to
$`M_{c+\varepsilon d^2}`, the composite $`\Phi \circ g_0` is homotopic to the identity of
$`M_{c+\varepsilon}` relative to the lower sublevel $`M_{c-\varepsilon}`:
$`\Phi \circ W \circ g \circ R \simeq \Phi' \circ g \circ R \simeq R \simeq id`. -/
private theorem homotopicRel_morseCellComparison_comp_widthChangeInverse
    (hgΦ : ((morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf).hom.comp g).HomotopicRel
        (ContinuousMap.id _) (range (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
          (negativeDisc_mul_sq_subset φ k hε hdisc d) hf)))
    (hRh : ((smallUpperInclusion (f := f) (c := c) hε d).comp
      R).HomotopicRel (ContinuousMap.id _) {x | f x ≤ c + ε * (d : ℝ) ^ 2}) :
    ((morseCellComparison φ k hk hε hdisc hf).hom.comp
        (widthChangeInverse φ k hk hε hdisc hf d r hr R g)).HomotopicRel (ContinuousMap.id _)
      {x | f x ≤ c - ε} := by
  have h := mul_coe_pow_mem_Icc d hε 2
  have hlo := sub_le_sub_left h.2 c
  have hhi := (sub_le_self c hε).trans (le_add_of_nonneg_right h.1)
  -- Each point `x` of the lower sublevel is fixed by `R` and lies in `M_{c-εd²}`.
  have hRx (x : {x | f x ≤ c + ε}) (hx : f x ≤ c - ε) :
      R x = ⟨x, hx.trans hhi⟩ := by
    apply Subtype.ext
    have h := congrArg Subtype.val (hRh.fst_eq_snd (x := x) (hx.trans hhi))
    rwa [ContinuousMap.comp_apply, coe_sublevelInclusion_apply, ContinuousMap.id_apply] at h
  have h₁ := ContinuousMap.HomotopicRel.precomp
    (homotopicRel_morseCellComparison_comp_widthChangeMap φ k hk hε hdisc hf d r hr F hF₀ hF₁ hFS)
    (g.comp R)
  have h₂ := (hgΦ.precomp R).comp_continuousMap
    (smallUpperInclusion (f := f) (c := c) hε d)
  have hsub₁ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ (g.comp R) ⁻¹'
      (morseCellAttachmentIncl φ k hk (mul_coe_pow_mem_Icc d hε 2).1
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf '' {x | f x ≤ c - ε}) := by
    intro x (hx : f x ≤ c - ε)
    refine ⟨⟨x, hx.trans hlo⟩, hx, ?_⟩
    rw [ContinuousMap.comp_apply, hRx x hx,
      apply_eq_morseCellAttachmentIncl_of_leftInverse hg ⟨x, _⟩ (hx.trans hlo)]
  have hsub₂ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ R ⁻¹'
      range (morseCellComparison φ k hk (mul_coe_pow_mem_Icc d hε 2).1
        (negativeDisc_mul_sq_subset φ k hε hdisc d) hf) := by
    intro x (hx : f x ≤ c - ε)
    refine ⟨morseCellAttachmentIncl φ k hk (mul_coe_pow_mem_Icc d hε 2).1
      (negativeDisc_mul_sq_subset φ k hε hdisc d) hf ⟨x, hx.trans hlo⟩, ?_⟩
    rw [hRx x hx, morseCellComparison_morseCellAttachmentIncl]
    exact Subtype.ext (coe_sublevelInclusion_apply f _ _)
  have hsub₃ : {x : {x | f x ≤ c + ε} | f x ≤ c - ε} ⊆ {x | f x ≤ c + ε * (d : ℝ) ^ 2} :=
    fun x (hx : f x ≤ c - ε) ↦ hx.trans hhi
  exact (h₁.mono hsub₁).trans ((h₂.mono hsub₂).trans (hRh.mono hsub₃))

end RightHomotopy

end WidthChange

/-! ## The comparison at an admissible width -/

section Smooth

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [Iₘ.Boundaryless] [IsManifold Iₘ ∞ M] [T2Space M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

/-- *The handle-to-cell comparison is a homotopy equivalence relative to the lower sublevel, at
every admissible width.* Let {lean}`f` be smooth and let $`\psi i` be finitely many charts with
pairwise disjoint sources, in which $`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`,
and whose targets contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}`. If
the band $`f^{-1}[c - \varepsilon, c + \varepsilon]` is compact and its critical points lie in the
charts, then the comparison map
$`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}` has a homotopy
inverse $`g` which is the identity on the lower sublevel $`M_{c-\varepsilon}`, with $`g \circ \Phi`
and $`\Phi \circ g` homotopic to the identities relative to $`M_{c-\varepsilon}`.

Unlike {name}`TauCeti.exists_morseCellAttachment_deformation`, the charts need not contain the
closed ball of radius $`\sqrt{2\varepsilon}`, which no chart does when a critical point on the level
has positive index and $`f > c - 2\varepsilon` everywhere. In exchange, the conclusion is a homotopy
equivalence relative to $`M_{c-\varepsilon}`, not a strong deformation retraction of
$`M_{c+\varepsilon}` onto the image of $`\Phi`. -/
public theorem exists_morseCellAttachment_homotopyEquiv [Finite ι] (hfs : ContMDiff Iₘ 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph Iₘ 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints Iₘ f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk
        hε.le hdisc hf),
      (∀ x : {x | f x ≤ c - ε}, g (sublevelInclusion f (c - ε) (c + ε) (by linarith) x) =
        morseCellAttachmentIncl (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc hf x) ∧
      (g.comp (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc
        hf).hom).HomotopicRel (ContinuousMap.id _)
          (range (morseCellAttachmentIncl (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc
            hf)) ∧
      ((morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le hdisc hf).hom.comp
        g).HomotopicRel (ContinuousMap.id _) {x | f x ≤ c - ε} := by
  set φ := fun i ↦ (ψ i).toOpenPartialHomeomorph
  have hrad : Filter.Tendsto (fun d : ℝ ↦ √(2 * (ε * d ^ 2))) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun d : ℝ ↦ √(2 * (ε * d ^ 2))) 0 := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0)).tendsto
  obtain ⟨a, ha, hball⟩ := hrad.exists_mem_forall_closedBall_subset (s := Ioo 0 1)
    (Filter.Eventually.frequently (Ioo_mem_nhdsGT zero_lt_one))
    (U := fun i ↦ (ψ i).target) (x := fun _ ↦ 0) fun i ↦ (ψ i).open_target.mem_nhds
      (hdisc i ⟨mem_closedBall_self (Real.sqrt_nonneg _), fun _ _ ↦ rfl⟩)
  let d : I := ⟨a, ha.1.le, ha.2.le⟩
  have hd₀ : 0 < (d : ℝ) := ha.1
  have hεd : 0 < ε * (d : ℝ) ^ 2 := by positivity
  have hle := (mul_coe_pow_mem_Icc d hε.le 2).2
  have hlo := sub_le_sub_left hle c
  have hhi := add_le_add_right hle c
  have hcompact_sub {s t : ℝ} (hs : c - ε ≤ s) (ht : t ≤ c + ε) : IsCompact (f ⁻¹' Icc s t) :=
    hcompact.of_isClosed_subset (isClosed_Icc.preimage hfs.continuous)
      (preimage_mono (Icc_subset_Icc hs ht))
  -- Milnor's cell attachment theorem at the width `εd²`.
  obtain ⟨g, hg, ⟨G⟩⟩ := exists_morseCellAttachment_deformation hfs ψ hψ k hk hεd hball hf
    (hcompact_sub hlo hhi)
    ((inter_subset_inter_right _ (preimage_mono (Icc_subset_Icc hlo hhi))).trans hcrit)
  -- Retractions across the two critical-free bands `f⁻¹[c - ε, c - εd²]` and
  -- `f⁻¹[c + εd², c + ε]`.
  obtain ⟨r, hr, ⟨F⟩⟩ := exists_sublevelDeformation hfs hlo
    (hcompact_sub le_rfl (by linarith))
    fun x ha hb ↦ mfderiv_ne_zero_of_apply_ne hf hcrit ha (hb.trans (by linarith))
      (by intro h; linarith)
  obtain ⟨R, hR, ⟨G'⟩⟩ := exists_sublevelDeformation hfs hhi
    (hcompact_sub (by linarith) le_rfl)
    fun x ha hb ↦ mfderiv_ne_zero_of_apply_ne hf hcrit (by linarith) hb (by intro h; linarith)
  have hr' := coe_apply_of_leftInverse_sublevelInclusion hr
  have hR' := coe_apply_of_leftInverse_sublevelInclusion hR
  refine ⟨widthChangeInverse φ k hk hε.le hdisc hf d r hr' R g,
    widthChangeInverse_sublevelInclusion φ k hk hε.le hdisc hf d r hr' R hR' g hg,
    homotopicRel_widthChangeInverse_comp_morseCellComparison φ k hk hε.le hdisc hf d r hr' R hR'
      g hg hd₀,
    homotopicRel_morseCellComparison_comp_widthChangeInverse φ k hk hε.le hdisc hf d r hr' R
      g hg F.toContinuousMap (fun x ↦ ?_) (fun x ↦ F.apply_one x) (fun t x hx ↦ ?_) ⟨G.symm⟩
      ⟨G'⟩⟩
  · rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, F.apply_zero, ContinuousMap.comp_apply,
      coe_sublevelInclusion_apply]
  · exact congrArg Subtype.val (F.eq_snd t hx)

end Smooth

end TauCeti
