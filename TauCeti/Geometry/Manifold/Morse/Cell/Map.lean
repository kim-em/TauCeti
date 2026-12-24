/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import TauCeti.AlgebraicTopology.Disk
public import TauCeti.AlgebraicTopology.Disk.LinearIsometry
public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Topology.Order.Sublevel
import TauCeti.Analysis.Real.Sqrt
import scripts.DocRoles

set_option doc.verso true

/-!
# Characteristic and attaching maps of Morse cells

Let $`\psi` be a chart of $`M` with values in $`\mathbb{R}^n` in which a function $`f` has the
normal form

$`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2`,

and suppose the target of $`\psi` contains the closed negative-coordinate disc of radius
$`\sqrt{\varepsilon}`, $`\{\lVert y \rVert \le \sqrt{\varepsilon},\ y_j = 0 \text{ for } j \ge k\}`,
for some $`0 < \varepsilon`; the chart need not contain the whole ball of radius
$`\sqrt{\varepsilon}`. When the centre of $`\psi` is the only critical point of $`f` in the compact
region $`f^{-1}[c - \varepsilon, c + \varepsilon]` and $`\varepsilon` is small, Milnor's _Morse
Theory_, Theorem 3.2, shows that passing the level $`c` attaches, up to homotopy, the cell
$`\{\lVert y \rVert^2 \le \varepsilon,\ y_j = 0 \text{ for } j \ge k\}` of the negative coordinates,
read in $`M` through $`\psi`. The constructions here use only the chart hypotheses. This file
parametrizes that cell by the unit disc $`D^k \subseteq \mathbb{R}^k`:

$`\chi(w) = \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`,

where $`(w, 0) \in \mathbb{R}^n` extends $`w` by zero onto the first $`k` coordinates. Then
$`f(\chi(w)) = c - \varepsilon \lVert w \rVert^2`, so $`\chi` maps the disc into the sublevel
$`M_c = \{f \le c\}` and its boundary sphere into the level $`f^{-1}(c - \varepsilon)`; a point of
the disc is sent into the lower sublevel $`M_{c-\varepsilon} = \{f \le c - \varepsilon\}` exactly
when it lies on the boundary sphere. The map $`\chi` is injective on the disc, its image there is
the cell, and it is a closed embedding of the disc into a Hausdorff $`M`.

Bundled as morphisms of topological spaces, $`\chi` is the characteristic map
$`(D^k, \partial D^k) \to (M_{c+\varepsilon}, M_{c-\varepsilon})` of the cell and its restriction to
the boundary sphere is the attaching map $`\partial D^k \to M_{c-\varepsilon}`. These are the maps
out of which the comparison between $`M_{c-\varepsilon}` with cells attached along the attaching
maps and the sublevel $`M_{c+\varepsilon}` is built, as the map induced on the pushout by the
inclusion of $`M_{c-\varepsilon}` and the characteristic maps.

Two normal-form charts of the same index may parametrize the cell differently. Suppose the
characteristic map $`\chi_1` of one is homotopic as a map of pairs to $`\chi_0 \circ g` for the
characteristic map $`\chi_0` of the other and an orthogonal map $`g` (in Milnor's comparison of two
charts, the polar factor of the negative block of the transition). Then the attaching map
$`\alpha_1` is homotopic to $`\alpha_0 \circ g`. If $`\det g = 1`, then $`g` can be removed: it is
joined to the identity in the special orthogonal group, so $`\chi_1` is homotopic to $`\chi_0` as a
map of pairs, and the two attaching maps are homotopic. If the cell has index $`1` and
$`\det g = -1`, then $`g = -1`, and $`\alpha_1` is homotopic to $`\alpha_0` composed with the swap
of the two points of $`\partial D^1 = \{-1, 1\}`. In every index, $`\det g = -1` changes the sign of
the attaching map in reduced homology
({name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Degree")}`TauCeti.reducedSingularHomologyFunctor_map_morseAttachingMap_of_det_eq_neg_one`).

For charts $`\psi p i`, indexed by $`p` in a parameter space $`P` and $`i` in an index type
$`\iota`, whose inverses are jointly continuous in $`p`, the characteristic and attaching maps
assemble into families $`P \times D^{k i} \to M_{c+\varepsilon}` and
$`P \times \partial D^{k i} \to M_{c-\varepsilon}` over $`P`. These are the data of the fiberwise
adjunction space $`(P \times M_{c-\varepsilon}) \cup_\alpha \bigsqcup_i (P \times D^{k i})`
({name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Attachment")}`TauCeti.fiberwiseCellAttachment`)
and of its comparison map to $`P \times M_{c+\varepsilon}`
({name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Attachment")}`TauCeti.fiberwiseCellComparison`).
Restricting the charts along a map $`P' \to P` restricts these families, so the fiberwise
constructions over $`P` restrict to the same constructions over $`P'`
({name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Attachment")}`TauCeti.fiberwiseCellAttachmentMap`).
A family of charts $`\varphi i` not depending on $`p` has jointly continuous inverses
({forward}`TauCeti.continuousOn_symm_const`), and its attaching maps over each $`p` are those of
$`\varphi` ({forward}`TauCeti.morseFamilyAttachingMap_const_apply`).

## Main definitions

* {forward}`OpenPartialHomeomorph.morseCellMap`: the parametrization
  $`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of the cell of a normal-form chart.
* {forward}`OpenPartialHomeomorph.morseCharacteristicMap`: the characteristic map
  $`D^k \longrightarrow M_{c+\varepsilon}` of the cell.
* {forward}`OpenPartialHomeomorph.morseAttachingMap`: the attaching map
  $`\partial D^k \longrightarrow M_{c-\varepsilon}` of the cell.
* {forward}`OpenPartialHomeomorph.morseCharacteristicPairMap`: the characteristic map as a map of
  pairs $`(D^k, \partial D^k) \longrightarrow (M_{c+\varepsilon}, M_{c-\varepsilon})`.
* {forward}`TauCeti.morseFamilyCharacteristicMap`, {forward}`TauCeti.morseFamilyAttachingMap`: the
  characteristic and attaching maps of the cells of a family of charts $`\psi p i`, as families over
  $`P`.

## Main results

* {forward}`TauCeti.closedBall_sqrt_inter_subset_of_le`,
  {forward}`TauCeti.closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul`: the
  negative-coordinate disc hypothesis on a chart passes to smaller widths, and follows from the
  closed ball of radius $`\sqrt{2\varepsilon}` in the target.
* {forward}`OpenPartialHomeomorph.morseCellMap_image_closedBall`: the image of the unit disc is the
  cell $`\{\lVert \psi(x) \rVert^2 \le \varepsilon,\ (\psi(x))_j = 0 \text{ for } j \ge k\}`.
* {forward}`OpenPartialHomeomorph.closedBall_inter_preimage_morseCellMap_sublevel`: a point of the
  disc lands in $`M_{c-\varepsilon}` exactly when it lies on the boundary sphere.
* {forward}`OpenPartialHomeomorph.preimage_morseCharacteristicMap_sublevel`: the characteristic map
  is a map of pairs $`(D^k, \partial D^k) \to (M_{c+\varepsilon}, M_{c-\varepsilon})`.
* {forward}`OpenPartialHomeomorph.isClosedEmbedding_morseCharacteristicMap`: the characteristic map
  is a closed embedding.
* {forward}`OpenPartialHomeomorph.disjoint_range_morseCharacteristicMap`: the cells of two charts
  with disjoint sources are disjoint.
* {forward}`OpenPartialHomeomorph.morseAttachingMap_comp_sublevelInclusion`: the attaching map is
  the restriction of the characteristic map to the boundary sphere.
* {forward}`TauCeti.continuousOn_morseCellMap_family`: for a family of charts whose inverses are
  jointly continuous, the cells depend continuously on the parameter.
* {forward}`TauCeti.sublevel_union_cells_subset_sublevel`: the lower sublevel with the cells
  attached lies in the upper sublevel.
* {forward}`TauCeti.mapsTo_range_diskBoundaryInclusion_of_morseCharacteristicMap_le`,
  {forward}`TauCeti.mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap`: for
  $`0 < \varepsilon`, a self-map $`h` of the disc such that $`\chi \circ h` sends the boundary
  sphere into the lower sublevel, for instance the end of a homotopy of maps of pairs, preserves the
  boundary sphere.
* {forward}`TauCeti.mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap`:
  the same for families over $`P`, in the form of the hypotheses of
  {name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachment`.
* {forward}`TauCeti.homotopic_morseAttachingMap_diskBoundaryMap_comp`: a homotopy of pairs from
  $`\chi_1` to $`\chi_0 \circ g` gives a homotopy from $`\alpha_1` to $`\alpha_0 \circ g`.
* {forward}`TauCeti.exists_homotopy_morseCharacteristicMap_of_det_eq_one`,
  {forward}`TauCeti.homotopic_morseAttachingMap_of_det_eq_one`: an orthogonal change of
  parametrization of determinant $`1` is removed from a homotopy of characteristic maps, and the
  attaching maps are then homotopic.
* {forward}`TauCeti.homotopic_morseAttachingMap_diskBoundaryNeg_comp_of_det_eq_neg_one`: for a cell
  of index $`1`, an orthogonal change of parametrization of determinant $`-1` swaps the two
  attaching points.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory
open LinearIsometry (piLpExtendByZero piLpExtendByZero_castLEEmb_apply
  range_piLpExtendByZero_castLEEmb)

universe u

namespace TauCeti

section NegativeDisc

variable {E : Type*} [SeminormedAddCommGroup E] {x : E} {s t : Set E}

/-- If the part in {lean}`s` of the closed ball of radius $`\sqrt{\varepsilon}_1` lies in {lean}`t`,
so does the part in {lean}`s` of the closed ball of radius $`\sqrt{\varepsilon}_0` for every
$`\varepsilon_0 \le \varepsilon_1`. For {lean}`s` the vanishing locus of the last coordinates, this
moves the negative-coordinate disc hypothesis on the target of a chart to a smaller width. -/
theorem closedBall_sqrt_inter_subset_of_le {ε₀ ε₁ : ℝ} (hε : ε₀ ≤ ε₁)
    (h : closedBall x √ε₁ ∩ s ⊆ t) : closedBall x √ε₀ ∩ s ⊆ t :=
  (inter_subset_inter_left s (closedBall_subset_closedBall (Real.sqrt_le_sqrt hε))).trans h

/-- A set containing the closed ball of radius $`\sqrt{2\varepsilon}` contains the part in any
{lean}`s` of the closed ball of radius $`\sqrt{\varepsilon}`. For {lean}`s` the vanishing locus of
the last coordinates, this gives the negative-coordinate disc of radius $`\sqrt{\varepsilon}` in the
target of a chart containing the closed ball of radius $`\sqrt{2\varepsilon}`. -/
theorem closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul {ε : ℝ}
    (h : closedBall x √(2 * ε) ⊆ t) : closedBall x √ε ∩ s ⊆ t :=
  (inter_subset_left.trans (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε))).trans h

end NegativeDisc

end TauCeti

namespace OpenPartialHomeomorph

open TauCeti

variable {M : Type u} [TopologicalSpace M] {n k : ℕ}
  {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {f : M → ℝ} {c ε : ℝ}
  {w : EuclideanSpace ℝ (Fin k)}

/-- The parametrization $`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of the cell
$`\{\lVert y \rVert^2 \le \varepsilon,\ y_j = 0 \text{ for } j \ge k\}` of a chart {lean}`ψ`, where
$`(w, 0)` extends $`w \in \mathbb{R}^k` by zero onto the first {lean}`k` coordinates of
$`\mathbb{R}^n`. On the unit disc it is the characteristic map of the cell; see
{forward}`OpenPartialHomeomorph.morseCellMap_image_closedBall`.
-/
def morseCellMap (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : M :=
  ψ.symm (√ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w)

/-- {lean}`OpenPartialHomeomorph.morseCellMap ψ hk ε w` is
$`\psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`. -/
theorem morseCellMap_def (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    morseCellMap ψ hk ε w = ψ.symm (√ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w) :=
  (rfl)

/-- The centre of the cell is the centre $`\psi^{-1} 0` of the chart. -/
@[simp]
theorem morseCellMap_zero (hk : k ≤ n) : morseCellMap ψ hk ε 0 = ψ.symm 0 := by
  simp [morseCellMap_def]

/-- Scaling the parameter of a characteristic disc rescales its width quadratically. -/
theorem morseCellMap_smul (hk : k ≤ n) {a : ℝ} (ha : 0 ≤ a)
    (w : EuclideanSpace ℝ (Fin k)) :
    morseCellMap ψ hk ε (a • w) = morseCellMap ψ hk (ε * a ^ 2) w := by
  simp only [morseCellMap_def, map_smul, smul_smul, Real.sqrt_mul' ε (sq_nonneg a),
    Real.sqrt_sq ha]

private theorem norm_smul_piLpExtendByZero (hk : k ≤ n) (w : EuclideanSpace ℝ (Fin k)) :
    ‖√ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w‖ = √ε * ‖w‖ := by
  rw [norm_smul, LinearIsometry.norm_map, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

private theorem norm_smul_piLpExtendByZero_sq (hk : k ≤ n) (hε : 0 ≤ ε)
    (w : EuclideanSpace ℝ (Fin k)) :
    ‖√ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w‖ ^ 2 = ε * ‖w‖ ^ 2 := by
  rw [norm_smul_piLpExtendByZero, mul_pow, Real.sq_sqrt hε]

private theorem smul_piLpExtendByZero_apply_of_le (hk : k ≤ n) (a : ℝ)
    (w : EuclideanSpace ℝ (Fin k)) {j : Fin n} (hj : k ≤ j.val) :
    (a • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w) j = 0 := by
  rw [PiLp.smul_apply, piLpExtendByZero_castLEEmb_apply, dite_eq_right (not_lt.2 hj), smul_zero]

/-- A point $`\sqrt{\varepsilon} \cdot (w, 0)` with {lean}`w` in the unit disc lies in the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}`. -/
private theorem smul_piLpExtendByZero_mem_negativeDisc (hk : k ≤ n) (hw : ‖w‖ ≤ 1) :
    √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} :=
  ⟨mem_closedBall_zero_iff.2 <| by
    rw [norm_smul_piLpExtendByZero]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) hw,
    fun _ hj ↦ smul_piLpExtendByZero_apply_of_le hk _ w hj⟩

variable (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
include hdisc

private theorem smul_piLpExtendByZero_mem_target (hk : k ≤ n) (hw : ‖w‖ ≤ 1) :
    √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w ∈ ψ.target :=
  hdisc (smul_piLpExtendByZero_mem_negativeDisc hk hw)

/-- A point of the unit disc is sent into the source of the chart. -/
theorem morseCellMap_mem_source (hk : k ≤ n) (hw : ‖w‖ ≤ 1) : morseCellMap ψ hk ε w ∈ ψ.source :=
  ψ.map_target (smul_piLpExtendByZero_mem_target hdisc hk hw)

/-- In the chart, a point of the unit disc is sent to $`\sqrt{\varepsilon} \cdot (w, 0)`. -/
theorem apply_morseCellMap (hk : k ≤ n) (hw : ‖w‖ ≤ 1) :
    ψ (morseCellMap ψ hk ε w) = √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w :=
  ψ.right_inv (smul_piLpExtendByZero_mem_target hdisc hk hw)

/-- In the chart, the coordinates of a point of the cell vanish beyond the first {lean}`k`. -/
theorem apply_morseCellMap_apply_eq_zero (hk : k ≤ n) (hw : ‖w‖ ≤ 1) {j : Fin n}
    (hj : k ≤ j.val) : ψ (morseCellMap ψ hk ε w) j = 0 := by
  rw [apply_morseCellMap hdisc hk hw, smul_piLpExtendByZero_apply_of_le hk _ _ hj]

/-- In the chart, the squared norm of the image of a point {lean}`w` of the unit disc is
$`\varepsilon \lVert w \rVert^2`.
-/
theorem norm_apply_morseCellMap_sq (hk : k ≤ n) (hε : 0 ≤ ε) (hw : ‖w‖ ≤ 1) :
    ‖ψ (morseCellMap ψ hk ε w)‖ ^ 2 = ε * ‖w‖ ^ 2 := by
  rw [apply_morseCellMap hdisc hk hw, norm_smul_piLpExtendByZero_sq hk hε]

/-- The parametrization of the cell is continuous on the unit disc. -/
theorem continuousOn_morseCellMap (hk : k ≤ n) : ContinuousOn (morseCellMap ψ hk ε)
    (closedBall 0 1) :=
  ψ.continuousOn_symm.comp (by fun_prop) fun _ hw ↦
    smul_piLpExtendByZero_mem_target hdisc hk (mem_closedBall_zero_iff.1 hw)

/-- The parametrization of the cell is injective on the unit disc. -/
theorem injOn_morseCellMap (hk : k ≤ n) (hε : 0 < ε) : InjOn (morseCellMap ψ hk ε)
    (closedBall 0 1) := by
  intro v hv w hw hvw
  have h := congrArg ψ hvw
  rw [apply_morseCellMap hdisc hk (mem_closedBall_zero_iff.1 hv),
    apply_morseCellMap hdisc hk (mem_closedBall_zero_iff.1 hw)] at h
  exact (LinearIsometry.injective _) (smul_right_injective _ (Real.sqrt_pos.2 hε).ne' h)

/-- The parametrization of the cell is a closed embedding of the unit disc into a Hausdorff
space. -/
theorem isClosedEmbedding_domRestrict_morseCellMap [T2Space M] (hk : k ≤ n) (hε : 0 < ε) :
    IsClosedEmbedding ((closedBall (0 : EuclideanSpace ℝ (Fin k)) 1).domRestrict
      (morseCellMap ψ hk ε)) :=
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)
  ((continuousOn_morseCellMap hdisc hk).domRestrict).isClosedEmbedding
    ((injOn_morseCellMap hdisc hk hε).injective)

/-- The image of the unit disc is the cell
$`\{\lVert \psi(x) \rVert^2 \le \varepsilon,\ (\psi(x))_j = 0 \text{ for } j \ge k\}` of the chart.
-/
theorem morseCellMap_image_closedBall (hk : k ≤ n) (hε : 0 < ε) :
    morseCellMap ψ hk ε '' closedBall 0 1 =
      ψ.source ∩ ψ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k ≤ j.val → y j = 0} := by
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  refine Set.ext fun x ↦ ⟨?_, fun ⟨hx, hxε, hxk⟩ ↦ ?_⟩
  · rintro ⟨w, hw, rfl⟩
    rw [mem_closedBall_zero_iff] at hw
    refine ⟨morseCellMap_mem_source hdisc hk hw, ?_, fun j hj ↦
      apply_morseCellMap_apply_eq_zero hdisc hk hw hj⟩
    rw [norm_apply_morseCellMap_sq hdisc hk hε.le hw]
    exact mul_le_of_le_one_right hε.le (pow_le_one₀ (norm_nonneg _) hw)
  · obtain ⟨v, hv⟩ : ψ x ∈ range (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)) := by
      rw [range_piLpExtendByZero_castLEEmb]
      exact hxk
    refine ⟨(√ε)⁻¹ • v, mem_closedBall_zero_iff.2 ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg hsε.le, inv_mul_le_iff₀ hsε, mul_one,
        ← LinearIsometry.norm_map (piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk)), hv]
      exact Real.le_sqrt_of_sq_le hxε
    · rw [morseCellMap_def, map_smul, smul_inv_smul₀ hsε.ne', hv, ψ.left_inv hx]

variable (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
include hf

/-- Where {lean}`f` has the normal form $`c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2` in the
chart, {lean}`f` takes the value $`c - \varepsilon \lVert w \rVert^2` at the image of a point
{lean}`w` of the unit disc. -/
theorem apply_morseCellMap_eq_sub_mul_norm_sq (hk : k ≤ n) (hε : 0 ≤ ε) (hw : ‖w‖ ≤ 1) :
    f (morseCellMap ψ hk ε w) = c - ε * ‖w‖ ^ 2 := by
  set y := √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) w
  have hy : ∀ j : Fin n, ¬j.val < k → y j = 0 := fun j hj ↦
    smul_piLpExtendByZero_apply_of_le hk _ w (not_lt.1 hj)
  have hv := EuclideanSpace.snd_sumComplEquivProd_eq_zero_iff.2 hy
  have hnorm := EuclideanSpace.norm_fst_sumComplEquivProd_sq_add_norm_snd_sq
    (p := fun j : Fin n ↦ j.val < k) y
  rw [hv, norm_zero, zero_pow two_ne_zero, add_zero, norm_smul_piLpExtendByZero_sq hk hε] at hnorm
  rw [hf _ (morseCellMap_mem_source hdisc hk hw), apply_morseCellMap hdisc hk hw,
    EuclideanSpace.sum_ite_neg_one_mul_sq_eq, hv, hnorm, norm_zero]
  ring

/-- The unit disc is sent into the sublevel $`\{f \le c\}`. For $`\varepsilon < 0` the whole disc is
sent to the centre $`\psi^{-1} 0` of the chart, where $`f = c`. -/
theorem apply_morseCellMap_le (hk : k ≤ n) (hw : ‖w‖ ≤ 1) :
    f (morseCellMap ψ hk ε w) ≤ c := by
  by_cases hε : 0 ≤ ε
  · rw [apply_morseCellMap_eq_sub_mul_norm_sq hdisc hf hk hε hw]
    exact sub_le_self _ (by positivity)
  · have h0 := smul_piLpExtendByZero_mem_target hdisc hk hw
    rw [Real.sqrt_eq_zero_of_nonpos (not_le.1 hε).le, zero_smul] at h0
    rw [morseCellMap_def, Real.sqrt_eq_zero_of_nonpos (not_le.1 hε).le, zero_smul,
      hf _ (ψ.map_target h0), ψ.right_inv h0]
    simp

/-- The boundary sphere of the unit disc is sent into the level $`f^{-1}(c - \varepsilon)`. -/
theorem apply_morseCellMap_of_norm_eq_one (hk : k ≤ n) (hε : 0 ≤ ε) (hw : ‖w‖ = 1) :
    f (morseCellMap ψ hk ε w) = c - ε := by
  rw [apply_morseCellMap_eq_sub_mul_norm_sq hdisc hf hk hε hw.le, hw, one_pow, mul_one]

/-- A point of the unit disc is sent into the lower sublevel $`\{f \le c - \varepsilon\}` exactly
when it lies on the boundary sphere. -/
theorem closedBall_inter_preimage_morseCellMap_sublevel (hk : k ≤ n) (hε : 0 < ε) :
    closedBall 0 1 ∩ morseCellMap ψ hk ε ⁻¹' {x | f x ≤ c - ε} = sphere 0 1 := by
  refine Set.ext fun w ↦ ⟨fun ⟨hw, hwε⟩ ↦ ?_, fun hw ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hw
    rw [mem_preimage, mem_ofPred_eq,
      apply_morseCellMap_eq_sub_mul_norm_sq hdisc hf hk hε.le hw] at hwε
    have : 1 ≤ ‖w‖ ^ 2 := le_of_mul_le_mul_left (by linarith) hε
    exact mem_sphere_zero_iff_norm.2 (le_antisymm hw (one_le_pow_iff_of_nonneg (norm_nonneg _)
      two_ne_zero |>.1 this))
  · rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨mem_closedBall_zero_iff.2 hw.le,
      (apply_morseCellMap_of_norm_eq_one hdisc hf hk hε.le hw).le⟩

/-- The characteristic map $`(D^k, \partial D^k) \to (M_{c+\varepsilon}, M_{c-\varepsilon})` of the
cell of a chart {lean}`ψ` in which $`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2` and
whose target contains the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}`: the map
$`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` from the unit disc into the sublevel
$`\{f \le c + \varepsilon\}`. -/
def morseCharacteristicMap (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
    (hε : 0 ≤ ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
    (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2) :
    TopCat.disk.{u} k ⟶ TopCat.of {x | f x ≤ c + ε} :=
  TopCat.ofHom
    { toFun w := ⟨morseCellMap ψ hk ε w.down, (apply_morseCellMap_le hdisc hf hk
        (mem_closedBall_zero_iff.1 w.down.property)).trans (le_add_of_nonneg_right hε)⟩
      continuous_toFun := ((continuousOn_morseCellMap hdisc hk).comp_continuous
        (continuous_subtypeVal.comp continuous_uliftDown) fun w ↦ w.down.property).subtype_mk _ }

/-- The attaching map $`\partial D^k \to M_{c-\varepsilon}` of the cell of a chart {lean}`ψ` in
which $`f = c - \Sigma_{j < k} y_j^2 + \Sigma_{j \ge k} y_j^2` and whose target contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}`: the restriction of
$`w \mapsto \psi^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` to the unit sphere, which it maps into the
level $`f^{-1}(c - \varepsilon)`. -/
def morseAttachingMap (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hk : k ≤ n)
    (hε : 0 ≤ ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
    (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2) :
    TopCat.diskBoundary.{u} k ⟶ TopCat.of {x | f x ≤ c - ε} :=
  TopCat.ofHom
    { toFun w := ⟨morseCellMap ψ hk ε w.down, (apply_morseCellMap_of_norm_eq_one hdisc hf hk hε
        (mem_sphere_zero_iff_norm.1 w.down.property)).le⟩
      continuous_toFun := ((continuousOn_morseCellMap hdisc hk).comp_continuous
        (continuous_subtypeVal.comp continuous_uliftDown)
        fun w ↦ sphere_subset_closedBall w.down.property).subtype_mk _ }

@[simp]
theorem coe_morseCharacteristicMap_apply (hk : k ≤ n) (hε : 0 ≤ ε) (w : TopCat.disk.{u} k) :
    (morseCharacteristicMap ψ hk hε hdisc hf w : M) = morseCellMap ψ hk ε w.down :=
  (rfl)

@[simp]
theorem coe_morseAttachingMap_apply (hk : k ≤ n) (hε : 0 ≤ ε) (w : TopCat.diskBoundary.{u} k) :
    (morseAttachingMap ψ hk hε hdisc hf w : M) = morseCellMap ψ hk ε w.down :=
  (rfl)

/-- On the boundary sphere, the characteristic map of the cell is its attaching map. This is the
pointwise form of {forward}`OpenPartialHomeomorph.morseAttachingMap_comp_sublevelInclusion`. -/
theorem coe_morseCharacteristicMap_diskBoundaryInclusion (hk : k ≤ n) (hε : 0 ≤ ε)
    (s : TopCat.diskBoundary.{u} k) :
    (morseCharacteristicMap ψ hk hε hdisc hf (TopCat.diskBoundaryInclusion k s) : M) =
      morseAttachingMap ψ hk hε hdisc hf s :=
  congrArg (morseCellMap ψ hk ε) (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down k s)

/-- The attaching map is the restriction of the characteristic map to the boundary sphere: the
square formed with the inclusions $`\partial D^k \subseteq D^k` and
$`M_{c-\varepsilon} \subseteq M_{c+\varepsilon}` commutes. This is the compatibility needed to glue
the inclusion of $`M_{c-\varepsilon}` and the characteristic map into a map out of
$`M_{c-\varepsilon}` with the cell attached. -/
@[reassoc]
theorem morseAttachingMap_comp_sublevelInclusion (hk : k ≤ n) (hε : 0 ≤ ε) :
    morseAttachingMap ψ hk hε hdisc hf ≫
        TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)) =
      TopCat.diskBoundaryInclusion k ≫ morseCharacteristicMap ψ hk hε hdisc hf := by
  ext w
  simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
    coe_sublevelInclusion_apply]
  exact congrArg (morseCellMap ψ hk ε)
    (TauCeti.TopCat.coe_diskBoundaryInclusion_apply_down k w).symm

/-- The characteristic map of the cell as a map of pairs
$`(D^k, \partial D^k) \longrightarrow (M_{c+\varepsilon}, M_{c-\varepsilon})` from the Euclidean
disc pair to the sublevel pair: on the disc it is
{name}`OpenPartialHomeomorph.morseCharacteristicMap` and on the boundary sphere the attaching map
{name}`OpenPartialHomeomorph.morseAttachingMap`. -/
def morseCharacteristicPairMap (hk : k ≤ n) (hε : 0 ≤ ε) :
    diskBoundaryPair.{u} k ⟶ sublevelPair f (a := c - ε) (b := c + ε) (by linarith) :=
  TopPair.ofHom (morseCharacteristicMap ψ hk hε hdisc hf) (morseAttachingMap ψ hk hε hdisc hf)
    (by
      ext w
      exact Subtype.ext (coe_morseCharacteristicMap_diskBoundaryInclusion hdisc hf hk hε w).symm)

/-- On the disc, {name}`OpenPartialHomeomorph.morseCharacteristicPairMap` is the characteristic map.
-/
@[simp]
theorem morseCharacteristicPairMap_fst (hk : k ≤ n) (hε : 0 ≤ ε) :
    TopPair.Hom.fst (morseCharacteristicPairMap hdisc hf hk hε) =
      morseCharacteristicMap ψ hk hε hdisc hf :=
  (rfl)

/-- On the boundary sphere, {name}`OpenPartialHomeomorph.morseCharacteristicPairMap` is the
attaching map. -/
@[simp]
theorem morseCharacteristicPairMap_snd (hk : k ≤ n) (hε : 0 ≤ ε) :
    TopPair.Hom.snd (morseCharacteristicPairMap hdisc hf hk hε) =
      morseAttachingMap ψ hk hε hdisc hf :=
  (rfl)

/-- The characteristic map of the cell is injective. -/
theorem morseCharacteristicMap_injective (hk : k ≤ n) (hε : 0 < ε) :
    Injective (morseCharacteristicMap ψ hk hε.le hdisc hf) := fun v w hvw ↦
  ULift.ext <| Subtype.ext <| injOn_morseCellMap hdisc hk hε v.down.property w.down.property
      congr(($hvw : M))

/-- The characteristic map of the cell is a closed embedding of the unit disc into the sublevel
$`M_{c+\varepsilon}`, when {lean}`M` is Hausdorff. -/
theorem isClosedEmbedding_morseCharacteristicMap [T2Space M] (hk : k ≤ n) (hε : 0 < ε) :
    IsClosedEmbedding (morseCharacteristicMap ψ hk hε.le hdisc hf) :=
  (morseCharacteristicMap ψ hk hε.le hdisc hf).hom.continuous.isClosedEmbedding
    (morseCharacteristicMap_injective hdisc hf hk hε)

/-- A point of the disc is sent by the characteristic map into the lower sublevel
$`M_{c-\varepsilon}` exactly when it lies on the boundary sphere: the characteristic map is a map of
pairs $`(D^k, \partial D^k) \to (M_{c+\varepsilon}, M_{c-\varepsilon})`. -/
theorem preimage_morseCharacteristicMap_sublevel (hk : k ≤ n) (hε : 0 < ε) :
    morseCharacteristicMap ψ hk hε.le hdisc hf ⁻¹' {x | f x ≤ c - ε} =
      range (TopCat.diskBoundaryInclusion.{u} k) := by
  refine Set.ext fun w ↦ ?_
  rw [mem_range_diskBoundaryInclusion_iff, ← mem_sphere_zero_iff_norm,
    ← closedBall_inter_preimage_morseCellMap_sublevel hdisc hf hk hε]
  exact ⟨fun h ↦ ⟨w.down.property, h⟩, fun h ↦ h.2⟩

/-- A point of the disc carried by the characteristic map into the lower sublevel
$`M_{c-\varepsilon}`, viewed inside $`M_{c+\varepsilon}`, lies on the boundary sphere. -/
theorem mem_range_diskBoundaryInclusion_of_morseCharacteristicMap (hk : k ≤ n) (hε : 0 < ε)
    (v : TopCat.disk.{u} k)
    (hv : morseCharacteristicMap ψ hk hε.le hdisc hf v ∈
      range (TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)))) :
    v ∈ range (TopCat.diskBoundaryInclusion.{u} k) := by
  obtain ⟨x, hx⟩ := hv
  rw [← preimage_morseCharacteristicMap_sublevel hdisc hf hk hε, mem_preimage, mem_ofPred_eq, ← hx]
  exact (congrArg f (coe_sublevelInclusion_apply f _ x)).trans_le x.property

/-- The cells of two charts with disjoint sources are disjoint. -/
theorem disjoint_range_morseCharacteristicMap {k' : ℕ}
    {ψ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hψ : Disjoint ψ.source ψ'.source)
    (hdisc' : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k' ≤ j.val → y j = 0} ⊆ ψ'.target)
    (hf' : ∀ y ∈ ψ'.source, f y = c + ∑ j, (if j.val < k' then -1 else 1) * ψ' y j ^ 2)
    (hk : k ≤ n) (hk' : k' ≤ n) (hε : 0 ≤ ε) :
    Disjoint (range (morseCharacteristicMap ψ hk hε hdisc hf))
      (range (morseCharacteristicMap ψ' hk' hε hdisc' hf')) :=
  disjoint_left.2 fun _ ⟨v, hv⟩ ⟨w, hw⟩ ↦ hψ.ne_of_mem
    (morseCellMap_mem_source hdisc hk (mem_closedBall_zero_iff.1 v.down.property))
    (morseCellMap_mem_source hdisc' hk' (mem_closedBall_zero_iff.1 w.down.property))
    congr(($(hv.trans hw.symm) : M))

/-- The image of the characteristic map is the cell
$`\{\lVert \psi(x) \rVert^2 \le \varepsilon,\ (\psi(x))_j = 0 \text{ for } j \ge k\}` of the chart,
viewed in the sublevel $`M_{c+\varepsilon}`. -/
theorem range_morseCharacteristicMap (hk : k ≤ n) (hε : 0 < ε) :
    range (morseCharacteristicMap ψ hk hε.le hdisc hf) =
      {x : ↥{x | f x ≤ c + ε} |
        (x : M) ∈ ψ.source ∩ ψ ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k ≤ j.val → y j = 0}} := by
  rw [← morseCellMap_image_closedBall hdisc hk hε]
  refine Set.ext fun x ↦ ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    exact ⟨w.down, w.down.property, rfl⟩
  · obtain ⟨w, hw, hwx⟩ := hx
    exact ⟨ULift.up ⟨w, hw⟩, Subtype.ext hwx⟩

end OpenPartialHomeomorph

namespace TauCeti

section Family

variable {M : Type u} [TopologicalSpace M] {n k : ℕ} {ε : ℝ} {P : Type*} [TopologicalSpace P]

/-- The cells $`(p, w) \mapsto (\psi p)^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of a family of charts
whose inverses are jointly continuous on the closed negative-coordinate disc of radius
$`\sqrt{\varepsilon}` depend continuously on the parameter and the point of the unit disc. -/
theorem continuousOn_morseCellMap_family
    {ψ : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hk : k ≤ n)
    (hs : ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ q.1).symm q.2)
      (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0}))) :
    ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin k) ↦ (ψ q.1).morseCellMap hk ε q.2)
      (univ ×ˢ closedBall 0 1) :=
  (hs.comp (s := univ ×ˢ closedBall 0 1) (Continuous.continuousOn
      (f := fun q : P × EuclideanSpace ℝ (Fin k) ↦
        (q.1, √ε • piLpExtendByZero 2 ℝ ℝ (Fin.castLEEmb hk) q.2)) (by fun_prop))
    fun q hq ↦ ⟨mem_univ _, OpenPartialHomeomorph.smul_piLpExtendByZero_mem_negativeDisc hk
      (mem_closedBall_zero_iff.1 hq.2)⟩).congr
    fun q _ ↦ OpenPartialHomeomorph.morseCellMap_def hk q.2

end Family

section Sublevel

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type*} {f : M → ℝ} {c ε : ℝ}

/-- The lower sublevel $`\{f \le c - \varepsilon\}` with the cells of normal-form charts attached
lies in the sublevel $`\{f \le c + \varepsilon\}`: on the cell of $`\varphi i`,
$`f = c - \varepsilon \lVert w \rVert^2 \le c`. -/
theorem sublevel_union_cells_subset_sublevel
    (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) {k : ι → ℕ}
    (hk : ∀ i, k i ≤ n) (hε : 0 < ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    {x | f x ≤ c - ε} ∪
        ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆
      {x | f x ≤ c + ε} := by
  rintro x (hx | hx)
  · rw [mem_ofPred_eq] at hx ⊢
    linarith
  obtain ⟨i, hx⟩ := mem_iUnion.1 hx
  rw [← OpenPartialHomeomorph.morseCellMap_image_closedBall (hdisc i) (hk i) hε] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  rw [mem_ofPred_eq, OpenPartialHomeomorph.apply_morseCellMap_eq_sub_mul_norm_sq (f := f)
    (hdisc i) (hf i) (hk i) hε.le (mem_closedBall_zero_iff.1 hw)]
  nlinarith [sq_nonneg ‖w‖]

end Sublevel

section Boundary

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {f : M → ℝ} {c ε : ℝ}
  {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {k : ℕ} (hk : k ≤ n)
  (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ.target)
  (hf : ∀ y ∈ ψ.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ y j ^ 2)
  {h : TopCat.disk.{u} k ⟶ TopCat.disk.{u} k}

/-- *A self-map of the disc whose composite with a characteristic map sends the boundary sphere into
the lower sublevel preserves the boundary sphere.* Let $`\chi` be the characteristic map of the cell
of a normal-form chart, with $`0 < \varepsilon`. If {lean}`h` is a self-map of the disc such that
$`\chi \circ h` sends the boundary sphere into the lower sublevel $`M_{c-\varepsilon}`, then
{lean}`h` sends the boundary sphere into itself, so {lean}`h` is a self-map of the pair
$`(D^k, \partial D^k)`. -/
theorem mapsTo_range_diskBoundaryInclusion_of_morseCharacteristicMap_le
    (hh : ∀ s : TopCat.diskBoundary.{u} k,
      f (ψ.morseCharacteristicMap hk hε.le hdisc hf (h (TopCat.diskBoundaryInclusion k s))) ≤
        c - ε) :
    MapsTo h (range (TopCat.diskBoundaryInclusion k)) (range (TopCat.diskBoundaryInclusion k)) := by
  rintro _ ⟨s, rfl⟩
  rw [← OpenPartialHomeomorph.preimage_morseCharacteristicMap_sublevel hdisc hf hk hε]
  exact hh s

/-- *A homotopy of maps of pairs into $`\chi \circ h` forces {lean}`h` to preserve the boundary
sphere.* Let $`\chi` be the characteristic map of the cell of a normal-form chart, with
$`0 < \varepsilon`, and let {lean}`h` be a self-map of the disc. If {lean}`K` is a homotopy from
some map $`g : D^k \to M_{c+\varepsilon}` to $`\chi \circ h` keeping the boundary sphere in the
lower sublevel $`M_{c-\varepsilon}`, then {lean}`h` sends the boundary sphere into itself. This is
the form of the hypotheses of
{name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.morseCellReattachment`.
-/
theorem mapsTo_range_diskBoundaryInclusion_of_homotopy_morseCharacteristicMap
    {g : TopCat.disk.{u} k ⟶ TopCat.of {x | f x ≤ c + ε}}
    (K : g.hom.Homotopy (h ≫ ψ.morseCharacteristicMap hk hε.le hdisc hf).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} k),
      f (K (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε) :
    MapsTo h (range (TopCat.diskBoundaryInclusion k)) (range (TopCat.diskBoundaryInclusion k)) :=
  mapsTo_range_diskBoundaryInclusion_of_morseCharacteristicMap_le hk hε hdisc hf fun s ↦ by
    simpa [K.apply_one] using hK 1 s

end Boundary

section CellFamily

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type*} {f : M → ℝ} {c ε : ℝ}
  {P : Type*} [TopologicalSpace P]
  (ψ : P → ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ p i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ p i).target)
  (hf : ∀ p i, ∀ y ∈ (ψ p i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ p i y j ^ 2)
  (hs : ∀ i, ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (ψ q.1 i).symm q.2)
    (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))

include hs in
/-- The characteristic maps $`P \times D^{k i} \to M_{c+\varepsilon}`,
$`(p, w) \mapsto (\psi p i)^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`, of the cells of a family of
charts $`\psi p i` in which $`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`, whose
targets contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}` and whose
inverses are jointly continuous in $`p` and the point of that disc. Over each $`p` it is
{name}`OpenPartialHomeomorph.morseCharacteristicMap` of $`\psi p i`. -/
def morseFamilyCharacteristicMap (i : ι) : C(P × TopCat.disk.{u} (k i), {x | f x ≤ c + ε}) where
  toFun q := (ψ q.1 i).morseCharacteristicMap (hk i) hε (hdisc q.1 i) (hf q.1 i) q.2
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.2 <|
    ((continuousOn_morseCellMap_family (ψ := fun p ↦ ψ p i) (hk i) (hs i)).comp_continuous
      (continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_uliftDown.comp
        continuous_snd))) fun q ↦ ⟨mem_univ _, q.2.down.property⟩).congr fun q ↦
      (OpenPartialHomeomorph.coe_morseCharacteristicMap_apply (hdisc q.1 i) (hf q.1 i) (hk i) hε
        q.2).symm

@[simp]
theorem morseFamilyCharacteristicMap_apply (i : ι) (q : P × TopCat.disk.{u} (k i)) :
    morseFamilyCharacteristicMap ψ k hk hε hdisc hf hs i q =
      (ψ q.1 i).morseCharacteristicMap (hk i) hε (hdisc q.1 i) (hf q.1 i) q.2 :=
  (rfl)

include hs in
/-- The attaching maps $`P \times \partial D^{k i} \to M_{c-\varepsilon}` of the cells of a family
of charts: the restrictions of {name}`TauCeti.morseFamilyCharacteristicMap` to the boundary spheres,
which they send into the lower sublevel $`M_{c-\varepsilon}`, viewed inside $`M_{c+\varepsilon}`.
Over each $`p` it is {name}`OpenPartialHomeomorph.morseAttachingMap` of $`\psi p i`. -/
def morseFamilyAttachingMap (i : ι) :
    C(P × TopCat.diskBoundary.{u} (k i), {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) where
  toFun q := ⟨morseFamilyCharacteristicMap ψ k hk hε hdisc hf hs i
      (q.1, TopCat.diskBoundaryInclusion (k i) q.2),
    (congrArg f (OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion
      (hdisc q.1 i) (hf q.1 i) (hk i) hε q.2)).trans_le
        ((ψ q.1 i).morseAttachingMap (hk i) hε (hdisc q.1 i) (hf q.1 i) q.2).property⟩
  continuous_toFun := ((morseFamilyCharacteristicMap ψ k hk hε hdisc hf hs i).continuous.comp
    (continuous_fst.prodMk ((TopCat.diskBoundaryInclusion (k i)).hom.continuous.comp
      continuous_snd))).subtype_mk _

/-- On the boundary spheres, the characteristic maps are the attaching maps. This is the
compatibility
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Attachment")}`TauCeti.fiberwiseCellComparison`
and
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachment`
require. -/
theorem morseFamilyCharacteristicMap_diskBoundaryInclusion (i : ι) (p : P)
    (s : TopCat.diskBoundary.{u} (k i)) :
    morseFamilyCharacteristicMap ψ k hk hε hdisc hf hs i (p, TopCat.diskBoundaryInclusion (k i) s) =
      morseFamilyAttachingMap ψ k hk hε hdisc hf hs i (p, s) :=
  (rfl)

@[simp]
theorem coe_morseFamilyAttachingMap_apply (i : ι) (q : P × TopCat.diskBoundary.{u} (k i)) :
    ((morseFamilyAttachingMap ψ k hk hε hdisc hf hs i q : {x | f x ≤ c + ε}) : M) =
      (ψ q.1 i).morseAttachingMap (hk i) hε (hdisc q.1 i) (hf q.1 i) q.2 :=
  OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion (hdisc q.1 i)
    (hf q.1 i) (hk i) hε q.2

variable {P' : Type*} [TopologicalSpace P'] (g : P' → P)
  (hs' : ∀ i, ContinuousOn (fun q : P' × EuclideanSpace ℝ (Fin n) ↦ (ψ (g q.1) i).symm q.2)
    (univ ×ˢ (closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0})))

/-- The characteristic maps of the charts restricted along a map $`g : P' \to P` of parameter spaces
are the characteristic maps over {lean}`P` restricted along {lean}`g`. -/
theorem morseFamilyCharacteristicMap_comp_apply (i : ι) (p : P') (w : TopCat.disk.{u} (k i)) :
    morseFamilyCharacteristicMap (fun p ↦ ψ (g p)) k hk hε (fun p ↦ hdisc (g p))
        (fun p ↦ hf (g p)) hs' i (p, w) =
      morseFamilyCharacteristicMap ψ k hk hε hdisc hf hs i (g p, w) :=
  (rfl)

/-- The attaching maps of the charts restricted along a map $`g : P' \to P` of parameter spaces are
the attaching maps over {lean}`P` restricted along {lean}`g`. -/
theorem morseFamilyAttachingMap_comp_apply (i : ι) (p : P') (s : TopCat.diskBoundary.{u} (k i)) :
    morseFamilyAttachingMap (fun p ↦ ψ (g p)) k hk hε (fun p ↦ hdisc (g p))
        (fun p ↦ hf (g p)) hs' i (p, s) =
      morseFamilyAttachingMap ψ k hk hε hdisc hf hs i (g p, s) :=
  (rfl)

/-- *A homotopy of families of maps of pairs into $`\chi \circ h` forces {lean}`h` to preserve the
boundary spheres.* Let $`\chi i` be the characteristic maps of the cells of a family of charts, with
$`0 < \varepsilon`, and let {lean}`h` be a family over {lean}`P` of self-maps of the disc
$`D^{k i}`. If {lean}`K` is a homotopy from some family {lean}`g'` to
$`(p, w) \mapsto \chi i (p, h (p, w))` keeping the boundary spheres in the lower sublevel
$`M_{c-\varepsilon}` over a point {lean}`p`, then $`h (p, \cdot)` sends the boundary sphere into
itself. This is the form of the hypotheses of
{name (scope := "TauCeti.Topology.CWComplex.Abstract.FiberwiseCell.Reattachment.Basic")}`TauCeti.fiberwiseCellReattachment`.
-/
theorem mapsTo_range_diskBoundaryInclusion_of_homotopy_morseFamilyCharacteristicMap
    (hε : 0 < ε) {i : ι}
    {h : C(P × TopCat.disk.{u} (k i), TopCat.disk.{u} (k i))}
    {g' : C(P × TopCat.disk.{u} (k i), {x | f x ≤ c + ε})}
    (K : g'.Homotopy ((morseFamilyCharacteristicMap ψ k hk hε.le hdisc hf hs i).comp
      (ContinuousMap.fst.prodMk h)))
    (p : P) (hK : ∀ t (s : TopCat.diskBoundary.{u} (k i)),
      K (t, (p, TopCat.diskBoundaryInclusion (k i) s)) ∈ {y : {x | f x ≤ c + ε} | f y ≤ c - ε}) :
    MapsTo (fun w ↦ h (p, w)) (range (TopCat.diskBoundaryInclusion (k i)))
      (range (TopCat.diskBoundaryInclusion (k i))) := by
  rintro _ ⟨s, rfl⟩
  rw [← OpenPartialHomeomorph.preimage_morseCharacteristicMap_sublevel (hdisc p i) (hf p i)
    (hk i) hε]
  simpa using hK 1 s

end CellFamily

section ConstFamily

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type*} {f : M → ℝ} {c ε : ℝ}
  {P : Type*} [TopologicalSpace P]
  (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- The inverses of a family of charts {lean}`φ i` not depending on a parameter in {lean}`P` are
jointly continuous in the parameter and the point of subsets {lean}`s i` of their targets. For
{lean}`s i` the closed negative-coordinate discs of radius $`\sqrt{\varepsilon}`, this is the joint
continuity hypothesis of {name}`TauCeti.morseFamilyCharacteristicMap` for the constant family
{lean}`fun _ : P ↦ φ`. -/
theorem continuousOn_symm_const {s : ι → Set (EuclideanSpace ℝ (Fin n))}
    (hs : ∀ i, s i ⊆ (φ i).target) (i : ι) :
    ContinuousOn (fun q : P × EuclideanSpace ℝ (Fin n) ↦ (φ i).symm q.2) (univ ×ˢ s i) :=
  ((φ i).continuousOn_symm.mono (hs i)).comp continuousOn_snd fun _ hq ↦ hq.2

/-- Over each {lean}`p`, the attaching maps of the constant family {lean}`fun _ : P ↦ φ` are the
attaching maps of {lean}`φ`, with the lower sublevel $`M_{c-\varepsilon}` viewed inside
$`M_{c+\varepsilon}`. -/
theorem morseFamilyAttachingMap_const_apply (i : ι) (p : P) (s : TopCat.diskBoundary.{u} (k i)) :
    morseFamilyAttachingMap (fun _ : P ↦ φ) k hk hε (fun _ ↦ hdisc) (fun _ ↦ hf)
        (continuousOn_symm_const φ hdisc) i (p, s) =
      sublevelInclusionHomeomorph f (c - ε) (c + ε) (by linarith)
        ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) s) :=
  Subtype.ext (Subtype.ext ((coe_morseFamilyAttachingMap_apply (fun _ : P ↦ φ) k hk hε
    (fun _ ↦ hdisc) (fun _ ↦ hf) (continuousOn_symm_const φ hdisc) i (p, s)).trans
      (coe_coe_sublevelInclusionHomeomorph_apply f _ _).symm))

end ConstFamily

section Orientation

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {f : M → ℝ} {c ε : ℝ}
  {ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {k : ℕ} (hk : k ≤ n)
  (hε : 0 ≤ ε)
  (hdisc₀ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₀.target)
  (hdisc₁ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, k ≤ j.val → y j = 0} ⊆ ψ₁.target)
  (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₀ y j ^ 2)
  (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < k then -1 else 1) * ψ₁ y j ^ 2)
  {g : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)}

/-- *An orientation-preserving change of parametrization of a Morse cell can be removed.* Let
$`\chi_0` and $`\chi_1` be the characteristic maps of the cells of two normal-form charts of the
same index {lean}`k`, and let {lean}`g` be a linear isometry of $`\mathbb{R}^k` with $`\det g = 1`.
A homotopy of maps of pairs from $`\chi_1` to $`\chi_0 \circ g`, keeping the boundary sphere in the
lower sublevel $`M_{c-\varepsilon}`, can be replaced by a homotopy of maps of pairs from $`\chi_1`
to $`\chi_0` with the same property. Then
{name (scope := "TauCeti.Geometry.Manifold.Morse.Cell.Reattachment")}`TauCeti.morseCellReattachment`
applies with the identity of the disc. -/
theorem exists_homotopy_morseCharacteristicMap_of_det_eq_one (hg : LinearMap.det g.toLinearMap = 1)
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} k),
      f (K (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε) :
    ∃ K' : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
        (ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom,
      ∀ t (s : TopCat.diskBoundary.{u} k),
        f (K' (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε := by
  obtain ⟨H, hH⟩ := TauCeti.TopCat.exists_homotopy_diskMap_comp_of_det_eq_one hg
    (ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀) (S := {x | f x ≤ c - ε}) fun s ↦ by
      rw [mem_ofPred_eq, OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion]
      exact (ψ₀.morseAttachingMap hk hε hdisc₀ hf₀ s).property
  refine ⟨K.trans H, fun t s ↦ ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  exacts [hK _ s, hH _ s]

/-- *A homotopy of characteristic maps restricts to the attaching maps.* If the characteristic map
$`\chi_1` of one normal-form chart is homotopic, as a map of pairs into
$`(M_{c+\varepsilon}, M_{c-\varepsilon})`, to $`\chi_0 \circ g` for the characteristic map $`\chi_0`
of another chart of the same index and a linear isometry {lean}`g`, then the attaching map
$`\alpha_1 : \partial D^k \to M_{c-\varepsilon}` is homotopic to $`\alpha_0 \circ g`, where
{lean}`g` acts on the boundary sphere by {name}`LinearIsometryEquiv.diskBoundaryMap`. -/
theorem homotopic_morseAttachingMap_diskBoundaryMap_comp
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} k),
      f (K (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε) :
    (ψ₁.morseAttachingMap hk hε hdisc₁ hf₁).hom.Homotopic
      (g.diskBoundaryMap ≫ ψ₀.morseAttachingMap hk hε hdisc₀ hf₀).hom :=
  ⟨{ toFun p := ⟨K (p.1, TopCat.diskBoundaryInclusion k p.2), hK p.1 p.2⟩
     continuous_toFun := (continuous_subtypeVal.comp (K.continuous.comp
       (continuous_fst.prodMk ((TopCat.diskBoundaryInclusion k).hom.continuous.comp
         continuous_snd)))).subtype_mk _
     map_zero_left s := Subtype.ext ((congrArg Subtype.val (K.apply_zero _)).trans
       (OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion hdisc₁ hf₁ hk hε s))
     map_one_left s := Subtype.ext ((congrArg Subtype.val (K.apply_one _)).trans
       ((congrArg (fun w ↦ (ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀ w : M))
         (LinearIsometryEquiv.diskMap_diskBoundaryInclusion g s)).trans
         (OpenPartialHomeomorph.coe_morseCharacteristicMap_diskBoundaryInclusion hdisc₀ hf₀ hk hε
           _))) }⟩

/-- *Orientation-preserving changes of chart give homotopic attaching maps.* If the characteristic
map $`\chi_1` of one normal-form chart is homotopic, as a map of pairs into
$`(M_{c+\varepsilon}, M_{c-\varepsilon})`, to $`\chi_0 \circ g` for the characteristic map $`\chi_0`
of another chart of the same index and a linear isometry {lean}`g` with $`\det g = 1`, then the two
attaching maps $`\partial D^k \to M_{c-\varepsilon}` are homotopic. -/
theorem homotopic_morseAttachingMap_of_det_eq_one (hg : LinearMap.det g.toLinearMap = 1)
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} k),
      f (K (t, TopCat.diskBoundaryInclusion k s)) ≤ c - ε) :
    (ψ₁.morseAttachingMap hk hε hdisc₁ hf₁).hom.Homotopic
      (ψ₀.morseAttachingMap hk hε hdisc₀ hf₀).hom := by
  have h := (ContinuousMap.Homotopic.refl (ψ₀.morseAttachingMap hk hε hdisc₀ hf₀).hom).comp
    (TopCat.homotopic_diskBoundaryMap_id_of_det_eq_one.{u} hg)
  rw [ContinuousMap.comp_id, ← TopCat.hom_comp] at h
  exact (homotopic_morseAttachingMap_diskBoundaryMap_comp hk hε hdisc₀ hdisc₁ hf₀ hf₁ K hK).trans h

end Orientation

section IndexOne

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {f : M → ℝ} {c ε : ℝ}
  {ψ₀ ψ₁ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hk : 1 ≤ n)
  (hε : 0 ≤ ε)
  (hdisc₀ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, 1 ≤ j.val → y j = 0} ⊆ ψ₀.target)
  (hdisc₁ : closedBall 0 √ε ∩ {y | ∀ j : Fin n, 1 ≤ j.val → y j = 0} ⊆ ψ₁.target)
  (hf₀ : ∀ y ∈ ψ₀.source, f y = c + ∑ j, (if j.val < 1 then -1 else 1) * ψ₀ y j ^ 2)
  (hf₁ : ∀ y ∈ ψ₁.source, f y = c + ∑ j, (if j.val < 1 then -1 else 1) * ψ₁ y j ^ 2)
  {g : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)}

/-- *An orientation-reversing change of chart swaps the attaching points of a cell of index $`1`.*
If the characteristic map $`\chi_1` of one normal-form chart of index $`1` is homotopic, as a map of
pairs into $`(M_{c+\varepsilon}, M_{c-\varepsilon})`, to $`\chi_0 \circ g` for the characteristic
map $`\chi_0` of another and a linear isometry {lean}`g` of $`\mathbb{R}` with $`\det g = -1`, then
the attaching map $`\alpha_1` is homotopic to $`\alpha_0` composed with the antipodal map of
$`\partial D^1 = \{-1, 1\}`, which swaps the two points. -/
theorem homotopic_morseAttachingMap_diskBoundaryNeg_comp_of_det_eq_neg_one
    (hg : LinearMap.det g.toLinearMap = -1)
    (K : (ψ₁.morseCharacteristicMap hk hε hdisc₁ hf₁).hom.Homotopy
      (g.diskMap ≫ ψ₀.morseCharacteristicMap hk hε hdisc₀ hf₀).hom)
    (hK : ∀ t (s : TopCat.diskBoundary.{u} 1),
      f (K (t, TopCat.diskBoundaryInclusion 1 s)) ≤ c - ε) :
    (ψ₁.morseAttachingMap hk hε hdisc₁ hf₁).hom.Homotopic
      (diskBoundaryNeg 1 ≫ ψ₀.morseAttachingMap hk hε hdisc₀ hf₀).hom := by
  simpa only [TopCat.diskBoundaryMap_eq_diskBoundaryNeg_of_det_eq_neg_one hg] using
    homotopic_morseAttachingMap_diskBoundaryMap_comp hk hε hdisc₀ hdisc₁ hf₀ hf₁ K hK

end IndexOne

end TauCeti
