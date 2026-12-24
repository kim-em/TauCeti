/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Attachment
public import TauCeti.Geometry.Manifold.Morse.Cell.Map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.Category.TopCat.Pushout
import scripts.DocRoles

set_option doc.verso true

/-!
# The handle-to-cell comparison across a critical level

Let $`f` be a continuous function on $`M` and let $`\varphi i` be finitely many charts with values
in $`\mathbb{R}^n`, with pairwise disjoint sources, in which $`f` has the normal form

$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`,

and whose targets contain the closed negative-coordinate disc of radius $`\sqrt{\varepsilon}`. Each
chart carries the characteristic map
$`\chi_i : (D^{k i}, \partial D^{k i}) \to (M_{c+\varepsilon}, M_{c-\varepsilon})`,
$`w \mapsto \varphi i^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`, of its cell, and its attaching map
$`\alpha_i : \partial D^{k i} \to M_{c-\varepsilon}`
({name}`OpenPartialHomeomorph.morseCharacteristicMap` and
{name}`OpenPartialHomeomorph.morseAttachingMap`), where $`M_a = \{f \le a\}`.

This file forms the space $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}` obtained by attaching
one disc along each $`\alpha_i`, as a pushout in {name}`TopCat`
({forward}`TauCeti.morseCellAttachment`), and the comparison map

$`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}`

induced on the pushout by the inclusion of the lower sublevel and the characteristic maps
({forward}`TauCeti.morseCellComparison`). When $`M` is Hausdorff, $`f` is continuous,
$`\varepsilon > 0` and the charts have pairwise disjoint sources, $`\Phi` is a closed embedding: it
is injective because the open discs are carried into the disjoint chart sources and off the lower
sublevel, and closed because the lower sublevel is closed and the discs are compact. Its image is
the lower sublevel together with the cells
$`\{\lVert (\varphi i)(x) \rVert^2 \le \varepsilon,\ ((\varphi i)(x))_j = 0 \text{ for } j \ge k i\}`.

Milnor's cell attachment theorem ({name}`TauCeti.exists_sublevel_union_cells_deformation`) strong
deformation retracts $`M_{c+\varepsilon}` onto exactly this image when $`f` is smooth, the charts
are smooth and their targets contain the closed ball of radius $`\sqrt{2\varepsilon}`, and the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` is compact with its critical points in the charts.
Transported along $`\Phi`, this gives a map
$`g : M_{c+\varepsilon} \to M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}` with
$`g \circ \Phi = id` and a homotopy from $`\Phi \circ g` to the identity fixing the image of
$`\Phi`, in particular the whole lower sublevel. So $`\Phi` is a homotopy equivalence relative to
$`M_{c-\varepsilon}`; this is the form of the attachment in which a sublevel of a Morse function is
built from the previous one by attaching cells. The charts may have any indices, including $`0` (a
disc attached along the empty sphere) and $`n`, and several critical points on one level are handled
simultaneously.

## Main definitions

* {forward}`TauCeti.morseCellAttachment`: the space
  $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}`.
* {forward}`TauCeti.morseCellAttachmentIncl`, {forward}`TauCeti.morseCellAttachmentCell`: its
  inclusion of the lower sublevel and the characteristic maps of its cells.
* {forward}`TauCeti.morseCellAttachmentDesc`: the map out of {forward}`TauCeti.morseCellAttachment`
  induced by compatible maps on the lower sublevel and on the discs.
* {forward}`TauCeti.morseCellAttachmentProdDesc`: the map
  $`I \times (M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}) \to Y` induced by compatible maps
  on $`I \times M_{c-\varepsilon}` and on the cylinders $`I \times D^{k i}`.
* {forward}`TauCeti.morseCellAttachmentHomotopyRel`: a map
  $`I \times (M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}) \to Y` constant in time on a set of
  the lower sublevel, as a homotopy relative to that set.
* {forward}`TauCeti.morseCellComparison`: the comparison map
  $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}`.
* {forward}`TauCeti.morseCellAttachmentIso`: when the attaching maps of two chart families agree
  strictly up to homeomorphisms $`h i` of the discs, the homeomorphism between their cell
  attachments which is the identity on the lower sublevel and $`h i` on the cells.

## Main results

* {forward}`TauCeti.isPushout_morseCellAttachment`: the pushout square defining the attachment.
* {forward}`TauCeti.isClosedEmbedding_morseCellComparison`: the comparison map is a closed
  embedding.
* {forward}`TauCeti.range_morseCellComparison`: its image is the lower sublevel together with the
  cells.
* {forward}`TauCeti.morseCellAttachmentIso_hom_comp_morseCellComparison`: when the characteristic
  maps are also strictly related, $`\chi_1 i = \chi_0 i \circ h i`, the strict reattachment
  homeomorphism intertwines the comparison maps.
* {forward}`TauCeti.exists_morseCellAttachment_deformation`: the comparison map is the inclusion of
  a strong deformation retract of $`M_{c+\varepsilon}`.
* {forward}`TauCeti.IsMorse.exists_morseCellAttachment_deformation`: the same for a Morse function
  at any value $`c` with a compact band (the cells are indexed by the critical points on the level),
  with the normalized Morse charts and the width $`\varepsilon` supplied by
  {name}`TauCeti.IsMorse.exists_admissible_morseCharts`.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.2 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory Limits
open scoped ContDiff Manifold

universe u

namespace TauCeti

section Attachment

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

/-- The space $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}` obtained from the lower sublevel
$`M_{c-\varepsilon} = \{f \le c - \varepsilon\}` by attaching one $`k i`-disc along the attaching
map {name}`OpenPartialHomeomorph.morseAttachingMap` of each chart $`\varphi i`, in which
$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2` and whose target contains the closed
negative-coordinate disc of radius $`\sqrt{\varepsilon}`. It is the pushout in {name}`TopCat` of the
coproduct of the attaching maps and of the boundary inclusions $`\partial D^{k i} \to D^{k i}`
({forward}`TauCeti.isPushout_morseCellAttachment`). -/
def morseCellAttachment (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    TopCat.{u} :=
  pushout (Sigma.desc fun i ↦ (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i))
    (Limits.Sigma.map fun i ↦ TopCat.diskBoundaryInclusion.{u} (k i))

/-- The inclusion of the lower sublevel $`M_{c-\varepsilon}` into
{name}`TauCeti.morseCellAttachment`. -/
def morseCellAttachmentIncl (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    TopCat.of {x | f x ≤ c - ε} ⟶ morseCellAttachment φ k hk hε hdisc hf :=
  pushout.inl _ _

/-- The characteristic map $`D^{k i}` → {name}`TauCeti.morseCellAttachment` of the cell attached
along the attaching map of the chart {lean}`φ i`. -/
def morseCellAttachmentCell (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    (i : ι) : TopCat.disk.{u} (k i) ⟶ morseCellAttachment φ k hk hε hdisc hf :=
  Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i ≫ pushout.inr _ _

variable (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n)
  (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
  (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)

/-- {name}`TauCeti.morseCellAttachment` is the pushout of the coproduct of the attaching maps along
the coproduct of the boundary inclusions $`\partial D^{k i} \to D^{k i}`, with the inclusion of the
lower sublevel and the characteristic maps of the cells as its legs. -/
theorem isPushout_morseCellAttachment (hε : 0 ≤ ε) :
    IsPushout (Sigma.desc fun i ↦ (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i))
      (Limits.Sigma.map fun i ↦ TopCat.diskBoundaryInclusion.{u} (k i))
      (morseCellAttachmentIncl φ k hk hε hdisc hf)
      (Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf)) := by
  have h : Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf) =
      (pushout.inr _ _ : _ ⟶ morseCellAttachment φ k hk hε hdisc hf) :=
    Sigma.hom_ext _ _ fun i ↦ by rw [Sigma.ι_comp_desc, morseCellAttachmentCell]
  rw [h]
  exact IsPushout.of_hasPushout _ _

/-- In {name}`TauCeti.morseCellAttachment`, the characteristic map of a cell restricts on the
boundary sphere to the attaching map followed by the inclusion of the lower sublevel. -/
@[reassoc]
theorem morseAttachingMap_comp_morseCellAttachmentIncl (hε : 0 ≤ ε) (i : ι) :
    (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫
        morseCellAttachmentIncl φ k hk hε hdisc hf =
      TopCat.diskBoundaryInclusion (k i) ≫ morseCellAttachmentCell φ k hk hε hdisc hf i := by
  simpa using Sigma.ι (fun i ↦ TopCat.diskBoundary.{u} (k i)) i ≫=
    (isPushout_morseCellAttachment φ k hk hdisc hf hε).w

/-- The pointwise form of {name}`TauCeti.morseAttachingMap_comp_morseCellAttachmentIncl`: the
attaching point of {lean}`θ` is the boundary point {lean}`θ` of the cell. -/
@[simp]
theorem morseCellAttachmentIncl_morseAttachingMap (hε : 0 ≤ ε) (i : ι)
    (θ : TopCat.diskBoundary.{u} (k i)) :
    morseCellAttachmentIncl φ k hk hε hdisc hf
        ((φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) θ) =
      morseCellAttachmentCell φ k hk hε hdisc hf i (TopCat.diskBoundaryInclusion (k i) θ) := by
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    morseAttachingMap_comp_morseCellAttachmentIncl]

/-- A map on the lower sublevel and maps on the discs which agree on the boundary spheres induce a
map out of {name}`TauCeti.morseCellAttachment`. -/
def morseCellAttachmentDesc (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2)
    {Z : TopCat.{u}} (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z)
    (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) :
    morseCellAttachment φ k hk hε hdisc hf ⟶ Z :=
  (isPushout_morseCellAttachment φ k hk hdisc hf hε).desc g (Sigma.desc G)
    (Sigma.hom_ext _ _ fun i ↦ by simpa using h i)

/-- The map out of {name}`TauCeti.morseCellAttachment` restricts to the prescribed map on the lower
sublevel. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_desc (hε : 0 ≤ ε) {Z : TopCat.{u}}
    (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z) (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) :
    morseCellAttachmentIncl φ k hk hε hdisc hf ≫
      morseCellAttachmentDesc φ k hk hε hdisc hf g G h = g :=
  IsPushout.inl_desc _ _ _ _

/-- The map out of {name}`TauCeti.morseCellAttachment` restricts to the prescribed map on each disc.
-/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_desc (hε : 0 ≤ ε) {Z : TopCat.{u}}
    (g : TopCat.of {x | f x ≤ c - ε} ⟶ Z) (G : ∀ i, TopCat.disk.{u} (k i) ⟶ Z)
    (h : ∀ i, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) ≫ g =
      TopCat.diskBoundaryInclusion (k i) ≫ G i) (i : ι) :
    morseCellAttachmentCell φ k hk hε hdisc hf i ≫
      morseCellAttachmentDesc φ k hk hε hdisc hf g G h = G i := by
  rw [morseCellAttachmentDesc, ← Sigma.ι_comp_desc (morseCellAttachmentCell φ k hk hε hdisc hf) i,
    Category.assoc, IsPushout.inr_desc, Sigma.ι_comp_desc]

/-- Maps out of {name}`TauCeti.morseCellAttachment` are determined by their restrictions to the
lower sublevel and to the cells. -/
theorem morseCellAttachment_hom_ext {Z : TopCat.{u}} (hε : 0 ≤ ε)
    {g g' : morseCellAttachment φ k hk hε hdisc hf ⟶ Z}
    (h₀ : morseCellAttachmentIncl φ k hk hε hdisc hf ≫ g =
      morseCellAttachmentIncl φ k hk hε hdisc hf ≫ g')
    (h : ∀ i, morseCellAttachmentCell φ k hk hε hdisc hf i ≫ g =
      morseCellAttachmentCell φ k hk hε hdisc hf i ≫ g') :
    g = g' :=
  (isPushout_morseCellAttachment φ k hk hdisc hf hε).hom_ext h₀ (Sigma.hom_ext _ _ fun i ↦ by
    simpa using h i)

/-- Continuous maps out of {name}`TauCeti.morseCellAttachment` agree when they agree on the lower
sublevel and on every cell: the pointwise form of {name}`TauCeti.morseCellAttachment_hom_ext`. -/
theorem morseCellAttachment_continuousMap_ext (hε : 0 ≤ ε) {Y : Type u} [TopologicalSpace Y]
    {F G : C(morseCellAttachment φ k hk hε hdisc hf, Y)}
    (h₀ : ∀ x, F (morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      G (morseCellAttachmentIncl φ k hk hε hdisc hf x))
    (h : ∀ i w, F (morseCellAttachmentCell φ k hk hε hdisc hf i w) =
      G (morseCellAttachmentCell φ k hk hε hdisc hf i w)) :
    F = G :=
  congrArg TopCat.Hom.hom (morseCellAttachment_hom_ext φ k hk hdisc hf hε
    (g := TopCat.ofHom F) (g' := TopCat.ofHom G) (by ext x; exact h₀ x) fun i ↦ by
      ext w; exact h i w)

/-- Every point of {name}`TauCeti.morseCellAttachment` lies in the lower sublevel or in a cell. -/
theorem range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell (hε : 0 ≤ ε) :
    range (morseCellAttachmentIncl φ k hk hε hdisc hf) ∪
        ⋃ i, range (morseCellAttachmentCell φ k hk hε hdisc hf i) = univ := by
  simpa only [Sigma.ι_comp_desc] using
    TopCat.range_union_iUnion_range_of_isPushout_sigma
      (isPushout_morseCellAttachment φ k hk hdisc hf hε)

section ProdDesc

open unitInterval

variable (hε : 0 ≤ ε) {Y : Type u} [TopologicalSpace Y] (L : C(I × {x | f x ≤ c - ε}, Y))
  (C : ∀ i, C(I × TopCat.disk.{u} (k i), Y))
  (hC : ∀ i t s, C i (t, TopCat.diskBoundaryInclusion (k i) s) =
    L (t, (φ i).morseAttachingMap (hk i) hε (hdisc i) (hf i) s))

/-- The map $`I \times (M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i}) \to Y` glued from a map
$`L : I \times M_{c-\varepsilon} \to Y` and maps $`C i : I \times D^{k i} \to Y` that agree with
{lean}`L` along the attaching maps: the form of {name}`TauCeti.morseCellAttachmentDesc` for
homotopies out of {name}`TauCeti.morseCellAttachment`, given by
{name}`CategoryTheory.IsPushout.cylinderDesc`. -/
def morseCellAttachmentProdDesc : C(I × morseCellAttachment φ k hk hε hdisc hf, Y) :=
  (isPushout_morseCellAttachment φ k hk hdisc hf hε).cylinderDesc L (TopCat.sigmaCylinderDesc C)
    fun t b ↦ by
      obtain ⟨i, s, rfl⟩ := TopCat.exists_sigma_ι_eq _ b
      simpa [Sigma.ι_map_apply] using (hC i t s).symm

/-- On the lower sublevel, the map glued by {name}`TauCeti.morseCellAttachmentProdDesc` is
{lean}`L`. -/
@[simp]
theorem morseCellAttachmentProdDesc_morseCellAttachmentIncl (t : I) (x : {x | f x ≤ c - ε}) :
    morseCellAttachmentProdDesc φ k hk hdisc hf hε L C hC
        (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) = L (t, x) :=
  (isPushout_morseCellAttachment φ k hk hdisc hf hε).cylinderDesc_inl L _ _ t x

/-- On the cell of the chart {lean}`φ i`, the map glued by
{name}`TauCeti.morseCellAttachmentProdDesc` is {lean}`C i`. -/
@[simp]
theorem morseCellAttachmentProdDesc_morseCellAttachmentCell (t : I) (i : ι)
    (w : TopCat.disk.{u} (k i)) :
    morseCellAttachmentProdDesc φ k hk hdisc hf hε L C hC
        (t, morseCellAttachmentCell φ k hk hε hdisc hf i w) = C i (t, w) := by
  rw [← Sigma.ι_comp_desc (morseCellAttachmentCell φ k hk hε hdisc hf) i,
    ConcreteCategory.comp_apply]
  exact ((isPushout_morseCellAttachment φ k hk hdisc hf hε).cylinderDesc_inr L _ _ t _).trans
    (TopCat.sigmaCylinderDesc_ι C t i w)

/-- A homotopy out of {name}`TauCeti.morseCellAttachment`, given as a continuous map on
$`I \times (M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i})` which is constant in time at the
points of a set {lean}`S` of the lower sublevel: a homotopy from its time $`0` slice to its time
$`1` slice relative to {lean}`S`. -/
def morseCellAttachmentHomotopyRel (H : C(I × morseCellAttachment φ k hk hε hdisc hf, Y))
    (S : Set {x | f x ≤ c - ε})
    (hS : ∀ t, ∀ x ∈ S, H (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      H (0, morseCellAttachmentIncl φ k hk hε hdisc hf x)) :
    (H.curry 0).HomotopyRel (H.curry 1) (morseCellAttachmentIncl φ k hk hε hdisc hf '' S) where
  toFun := H
  continuous_toFun := H.continuous
  map_zero_left _ := rfl
  map_one_left _ := rfl
  prop' := by
    rintro t _ ⟨x, hx, rfl⟩
    exact hS t x hx

/-- The underlying map of {name}`TauCeti.morseCellAttachmentHomotopyRel` is the given map. -/
@[simp]
theorem coe_morseCellAttachmentHomotopyRel (H : C(I × morseCellAttachment φ k hk hε hdisc hf, Y))
    (S : Set {x | f x ≤ c - ε})
    (hS : ∀ t, ∀ x ∈ S, H (t, morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      H (0, morseCellAttachmentIncl φ k hk hε hdisc hf x)) :
    ⇑(morseCellAttachmentHomotopyRel φ k hk hdisc hf hε H S hS) = H :=
  (rfl)

end ProdDesc

/-- *Strict reattachment.* Let {lean}`φ₀` and {lean}`φ₁` be two families of normal-form charts at
the same level, and let $`h i` be homeomorphisms of the discs $`D^{k i}` restricting to
homeomorphisms $`g i` of their boundary spheres. If the attaching maps agree up to these
reparametrizations, $`\alpha_1 i = \alpha_0 i \circ g i`, then the map which is the identity on the
lower sublevel $`M_{c-\varepsilon}` and $`h i` on the $`i`-th disc is a homeomorphism
$`M_{c-\varepsilon} \cup_{\alpha_1} \bigsqcup_i D^{k i} \cong M_{c-\varepsilon} \cup_{\alpha_0} \bigsqcup_i D^{k i}`
relative to $`M_{c-\varepsilon}`
({forward}`TauCeti.morseCellAttachmentIncl_comp_morseCellAttachmentIso_hom`). For an orthogonal
$`h i`, take {name}`LinearIsometryEquiv.diskIso` and {name}`LinearIsometryEquiv.diskBoundaryIso`. -/
def morseCellAttachmentIso (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
    (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
    (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
    (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source,
      f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
    (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
    (g : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
    (hg : ∀ i, (g i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
      TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i)) :
    morseCellAttachment φ₁ k hk hε hdisc₁ hf₁ ≅ morseCellAttachment φ₀ k hk hε hdisc₀ hf₀ where
  hom := morseCellAttachmentDesc φ₁ k hk hε hdisc₁ hf₁
    (morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀)
    (fun i ↦ (h i).hom ≫ morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i) fun i ↦ by
      rw [hα, Category.assoc, morseAttachingMap_comp_morseCellAttachmentIncl, ← Category.assoc,
        hg, Category.assoc]
  inv := morseCellAttachmentDesc φ₀ k hk hε hdisc₀ hf₀
    (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)
    (fun i ↦ (h i).inv ≫ morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i) fun i ↦ by
      have h₁ := (Iso.inv_comp_eq _).2 (hα i)
      have h₂ : (g i).inv ≫ TopCat.diskBoundaryInclusion (k i) =
          TopCat.diskBoundaryInclusion (k i) ≫ (h i).inv :=
        (CommSq.mk (hg i).symm).vert_inv.w.symm
      rw [← h₁, Category.assoc, morseAttachingMap_comp_morseCellAttachmentIncl,
        ← Category.assoc, h₂, Category.assoc]
  hom_inv_id := morseCellAttachment_hom_ext φ₁ k hk hdisc₁ hf₁ hε (by simp) fun i ↦ by simp
  inv_hom_id := morseCellAttachment_hom_ext φ₀ k hk hdisc₀ hf₀ hε (by simp) fun i ↦ by simp

section Iso

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
  (g : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
  (hg : ∀ i, (g i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
    TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)

/-- The strict reattachment homeomorphism is the identity on the lower sublevel. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_comp_morseCellAttachmentIso_hom (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i)) :
    morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ ≫
        (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).hom =
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ :=
  by simp [morseCellAttachmentIso]

/-- The strict reattachment homeomorphism is {lean}`h i` on the {lean}`i`-th cell. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_comp_morseCellAttachmentIso_hom (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i)) (i : ι) :
    morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i ≫
        (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).hom =
      (h i).hom ≫ morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i :=
  by simp [morseCellAttachmentIso]

/-- The inverse of the strict reattachment homeomorphism is the identity on the lower
sublevel. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_comp_morseCellAttachmentIso_inv (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i)) :
    morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ ≫
        (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).inv =
      morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ :=
  by simp [morseCellAttachmentIso]

/-- The inverse of the strict reattachment homeomorphism is $`(h i)^{-1}` on the {lean}`i`-th cell.
-/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_comp_morseCellAttachmentIso_inv (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i)) (i : ι) :
    morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i ≫
        (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).inv =
      (h i).inv ≫ morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i :=
  by simp [morseCellAttachmentIso]

/-- The strict reattachment homeomorphism sends a point of the lower sublevel to itself. -/
@[simp]
theorem morseCellAttachmentIso_hom_morseCellAttachmentIncl (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i))
    (x : {x | f x ≤ c - ε}) :
    (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).hom
        (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x) =
      morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ x := by
  rw [← ConcreteCategory.comp_apply, morseCellAttachmentIncl_comp_morseCellAttachmentIso_hom]

/-- The strict reattachment homeomorphism sends the point {lean}`w` of the disc of {lean}`i` to the
point $`(h i)(w)` of the disc of {lean}`i`. -/
@[simp]
theorem morseCellAttachmentIso_hom_morseCellAttachmentCell (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i))
    (i : ι) (w : TopCat.disk.{u} (k i)) :
    (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).hom
        (morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i w) =
      morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i ((h i).hom w) := by
  rw [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellAttachmentIso_hom,
    ConcreteCategory.comp_apply]

end Iso

/-- The comparison map $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}`
from {name}`TauCeti.morseCellAttachment` to the sublevel
$`M_{c+\varepsilon} = \{f \le c + \varepsilon\}`, induced on the pushout by the inclusion of the
lower sublevel $`M_{c-\varepsilon}` and by the characteristic maps
{name}`OpenPartialHomeomorph.morseCharacteristicMap` of the cells. -/
def morseCellComparison (φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (k : ι → ℕ) (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
    (hdisc : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ i).target)
    (hf : ∀ i, ∀ y ∈ (φ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ i y j ^ 2) :
    morseCellAttachment φ k hk hε hdisc hf ⟶ TopCat.of {x | f x ≤ c + ε} :=
  morseCellAttachmentDesc φ k hk hε hdisc hf
    (TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)))
    (fun i ↦ (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i)) fun i ↦
      OpenPartialHomeomorph.morseAttachingMap_comp_sublevelInclusion (hdisc i) (hf i) (hk i) hε

/-- On the lower sublevel, the comparison map is the inclusion
$`M_{c-\varepsilon} \to M_{c+\varepsilon}`. -/
@[reassoc (attr := simp)]
theorem morseCellAttachmentIncl_comp_morseCellComparison (hε : 0 ≤ ε) :
    morseCellAttachmentIncl φ k hk hε hdisc hf ≫ morseCellComparison φ k hk hε hdisc hf =
      TopCat.ofHom (sublevelInclusion f (c - ε) (c + ε) (by linarith)) :=
  morseCellAttachmentIncl_desc _ _ _ _ _ _ _ _ _

/-- On the cell of the chart {lean}`φ i`, the comparison map is the characteristic map of the cell.
-/
@[reassoc (attr := simp)]
theorem morseCellAttachmentCell_comp_morseCellComparison (hε : 0 ≤ ε) (i : ι) :
    morseCellAttachmentCell φ k hk hε hdisc hf i ≫ morseCellComparison φ k hk hε hdisc hf =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i) :=
  morseCellAttachmentCell_desc _ _ _ _ _ _ _ _ _ _

/-- The comparison map sends a point of the lower sublevel to itself. -/
theorem coe_morseCellComparison_morseCellAttachmentIncl (hε : 0 ≤ ε) (x : {x | f x ≤ c - ε}) :
    (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentIncl φ k hk hε hdisc hf x) : M) =
      x := by
  rw [← ConcreteCategory.comp_apply, morseCellAttachmentIncl_comp_morseCellComparison]
  exact coe_sublevelInclusion_apply f _ x

/-- The comparison map sends a point of the lower sublevel to that point of $`M_{c+\varepsilon}`. -/
@[simp]
theorem morseCellComparison_morseCellAttachmentIncl (hε : 0 ≤ ε) (x : {x | f x ≤ c - ε}) :
    morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentIncl φ k hk hε hdisc hf x) =
      sublevelInclusion f (c - ε) (c + ε) (by linarith) x :=
  Subtype.ext ((coe_morseCellComparison_morseCellAttachmentIncl φ k hk hdisc hf hε x).trans
    (coe_sublevelInclusion_apply f _ x).symm)

/-- The comparison map sends the point {lean}`w` of the cell of the chart {lean}`φ i` to
$`\varphi i^{-1}(\sqrt{\varepsilon} \cdot (w, 0))`. -/
@[simp]
theorem coe_morseCellComparison_morseCellAttachmentCell (hε : 0 ≤ ε) (i : ι)
    (w : TopCat.disk.{u} (k i)) :
    (morseCellComparison φ k hk hε hdisc hf (morseCellAttachmentCell φ k hk hε hdisc hf i w) :
        M) = (φ i).morseCellMap (hk i) ε w.down := by
  rw [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellComparison,
    OpenPartialHomeomorph.coe_morseCharacteristicMap_apply]

variable {φ k hk hdisc hf} in
/-- A left inverse {lean}`g` of the comparison map sends a point {lean}`x` of $`M_{c+\varepsilon}`
that lies in the lower sublevel $`M_{c-\varepsilon}` to that point of the attachment. -/
theorem apply_eq_morseCellAttachmentIncl_of_leftInverse {hε : 0 ≤ ε}
    {g : {x | f x ≤ c + ε} → morseCellAttachment φ k hk hε hdisc hf}
    (hg : LeftInverse g (morseCellComparison φ k hk hε hdisc hf)) (x : {x | f x ≤ c + ε})
    (hx : f x ≤ c - ε) : g x = morseCellAttachmentIncl φ k hk hε hdisc hf ⟨x, hx⟩ := by
  rw [← hg (morseCellAttachmentIncl φ k hk hε hdisc hf ⟨x, hx⟩),
    morseCellComparison_morseCellAttachmentIncl]
  exact congrArg g (Subtype.ext (coe_sublevelInclusion_apply f _ ⟨x, hx⟩).symm)

variable {φ k hk hdisc hf} in
/-- A left inverse {lean}`g` of the comparison map sends the point
$`\varphi i^{-1}(\sqrt{\varepsilon} \cdot (w, 0))` of $`M_{c+\varepsilon}` to the point {lean}`w` of
the cell of the chart {lean}`φ i`. -/
theorem apply_eq_morseCellAttachmentCell_of_leftInverse {hε : 0 ≤ ε}
    {g : {x | f x ≤ c + ε} → morseCellAttachment φ k hk hε hdisc hf}
    (hg : LeftInverse g (morseCellComparison φ k hk hε hdisc hf)) (i : ι)
    (w : TopCat.disk.{u} (k i)) (x : {x | f x ≤ c + ε})
    (hx : (x : M) = (φ i).morseCellMap (hk i) ε w.down) :
    g x = morseCellAttachmentCell φ k hk hε hdisc hf i w := by
  rw [← hg (morseCellAttachmentCell φ k hk hε hdisc hf i w)]
  exact congrArg g
    (Subtype.ext (hx.trans (coe_morseCellComparison_morseCellAttachmentCell ..).symm))

section Iso

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source,
    f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
  (g : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
  (hg : ∀ i, (g i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
    TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)

/-- If the characteristic maps are strictly related, $`\chi_1 i = \chi_0 i \circ h i`, then the
strict reattachment homeomorphism intertwines the handle-to-cell comparisons:
$`\Phi_0 \circ (id \sqcup h) = \Phi_1`. -/
theorem morseCellAttachmentIso_hom_comp_morseCellComparison (hε : 0 ≤ ε)
    (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (g i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i))
    (hχ : ∀ i, (φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i) =
      (h i).hom ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)) :
    (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h g hg hα).hom ≫
        morseCellComparison φ₀ k hk hε hdisc₀ hf₀ =
      morseCellComparison φ₁ k hk hε hdisc₁ hf₁ :=
  morseCellAttachment_hom_ext φ₁ k hk hdisc₁ hf₁ hε (by simp) fun i ↦ by simp [hχ]

end Iso

/-- The image of the comparison map is the lower sublevel $`M_{c-\varepsilon}` together with the
cells
$`\{\lVert (\varphi i)(x) \rVert^2 \le \varepsilon,\ ((\varphi i)(x))_j = 0 \text{ for } j \ge k i\}`
of the charts. -/
theorem range_morseCellComparison (hε : 0 < ε) :
    range (morseCellComparison φ k hk hε.le hdisc hf) =
      {x : ↥{x | f x ≤ c + ε} | (x : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0}} := by
  refine Set.ext fun x ↦ ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ | hy :=
      (range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell φ k hk hdisc hf
        hε.le).symm ▸ mem_univ y
    · refine Or.inl ?_
      rw [mem_ofPred_eq, coe_morseCellComparison_morseCellAttachmentIncl]
      exact x.property
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
    have hw : (φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i) w ∈
        range ((φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i)) := mem_range_self w
    rw [OpenPartialHomeomorph.range_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε] at hw
    refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
    rwa [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellComparison]
  · rintro (hx | hx)
    · exact ⟨morseCellAttachmentIncl φ k hk hε.le hdisc hf ⟨x, hx⟩,
        Subtype.ext (coe_morseCellComparison_morseCellAttachmentIncl φ k hk hdisc hf hε.le _)⟩
    obtain ⟨i, hx⟩ := mem_iUnion.1 hx
    have hx' : x ∈ range ((φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i)) := by
      rw [OpenPartialHomeomorph.range_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε]
      exact hx
    obtain ⟨w, rfl⟩ := hx'
    exact ⟨morseCellAttachmentCell φ k hk hε.le hdisc hf i w, by
      rw [← ConcreteCategory.comp_apply, morseCellAttachmentCell_comp_morseCellComparison]⟩

/-- On the cells, the comparison map restricts to the characteristic maps. -/
private theorem ι_comp_morseCellComparison (hε : 0 ≤ ε) (i : ι) :
    Sigma.ι (fun i ↦ TopCat.disk.{u} (k i)) i ≫
        Sigma.desc (morseCellAttachmentCell φ k hk hε hdisc hf) ≫
          morseCellComparison φ k hk hε hdisc hf =
      (φ i).morseCharacteristicMap (hk i) hε (hdisc i) (hf i) := by
  rw [← Category.assoc, Sigma.ι_comp_desc, morseCellAttachmentCell_comp_morseCellComparison]

/-- The comparison map is injective: the open discs are carried off the lower sublevel and into
the pairwise disjoint chart sources. -/
theorem morseCellComparison_injective (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source))
    (hε : 0 < ε) : Injective (morseCellComparison φ k hk hε.le hdisc hf) :=
  TopCat.injective_of_isPushout_sigma_of_comp
    (fun x y h ↦ Subtype.ext (by simpa using congr(($h : M))))
    (χ := fun i ↦ (φ i).morseCharacteristicMap (hk i) hε.le (hdisc i) (hf i))
    (fun i ↦ (φ i).morseCharacteristicMap_injective (hdisc i) (hf i) (hk i) hε)
    (fun i i' h ↦ (Set.disjoint_iff.1 ((φ i).disjoint_range_morseCharacteristicMap (hdisc i)
      (hf i) (hφ h) (hdisc i') (hf i') (hk i) (hk i') hε.le)).trans (empty_subset _))
    (fun i ↦ (φ i).mem_range_diskBoundaryInclusion_of_morseCharacteristicMap (hdisc i) (hf i)
      (hk i) hε)
    (isPushout_morseCellAttachment φ k hk hdisc hf hε.le)
    (morseCellAttachmentIncl_comp_morseCellComparison φ k hk hdisc hf hε.le)
    (ι_comp_morseCellComparison φ k hk hdisc hf hε.le)

/-- *The handle-to-cell comparison is a closed embedding.* For a continuous {lean}`f` on a Hausdorff
space, the comparison map $`M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}`
of finitely many normal-form charts with disjoint sources is a closed embedding. -/
theorem isClosedEmbedding_morseCellComparison [T2Space M] [Finite ι] (hfc : Continuous f)
    (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (hε : 0 < ε) :
    IsClosedEmbedding (morseCellComparison φ k hk hε.le hdisc hf) :=
  TopCat.isClosedEmbedding_of_isPushout_sigma_of_comp
    (isClosedEmbedding_sublevelInclusion hfc (by linarith))
    (fun i ↦ (φ i).isClosedEmbedding_morseCharacteristicMap (hdisc i) (hf i) (hk i) hε)
    (fun i i' h ↦ (Set.disjoint_iff.1 ((φ i).disjoint_range_morseCharacteristicMap (hdisc i)
      (hf i) (hφ h) (hdisc i') (hf i') (hk i) (hk i') hε.le)).trans (empty_subset _))
    (fun i ↦ (φ i).mem_range_diskBoundaryInclusion_of_morseCharacteristicMap (hdisc i) (hf i)
      (hk i) hε)
    (isPushout_morseCellAttachment φ k hk hdisc hf hε.le)
    (morseCellAttachmentIncl_comp_morseCellComparison φ k hk hdisc hf hε.le)
    (ι_comp_morseCellComparison φ k hk hdisc hf hε.le)

end Attachment

section Deformation

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

/-- *The handle-to-cell comparison is a homotopy equivalence relative to the lower sublevel.* Let
{lean}`f` be smooth and let $`\psi i` be finitely many charts with pairwise disjoint sources, whose
targets contain the closed ball of radius $`\sqrt{2\varepsilon}` about $`0`, in which
$`f = c - \Sigma_{j < k i} y_j^2 + \Sigma_{j \ge k i} y_j^2`. If the band
$`f^{-1}[c - \varepsilon, c + \varepsilon]` is compact and its critical points lie in the charts,
then the comparison map
$`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_i D^{k i} \to M_{c+\varepsilon}` has a left inverse
$`g` such that $`\Phi \circ g` is homotopic to the identity of $`M_{c+\varepsilon}` relative to the
image of $`\Phi`, which contains the lower sublevel $`M_{c-\varepsilon}`. -/
theorem exists_morseCellAttachment_deformation [Finite ι] (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (ψ : ι → PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M (EuclideanSpace ℝ (Fin n)) ∞)
    (hψ : Pairwise (Disjoint on fun i ↦ (ψ i).source)) (k : ι → ℕ) (hk : ∀ i, k i ≤ n)
    (hε : 0 < ε)
    (hball : ∀ i, closedBall 0 √(2 * ε) ⊆ (ψ i).target)
    (hf : ∀ i, ∀ y ∈ (ψ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * ψ i y j ^ 2)
    (hcompact : IsCompact (f ⁻¹' Icc (c - ε) (c + ε)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (c - ε) (c + ε) ⊆ ⋃ i, (ψ i).source) :
    ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk
        hε.le
        (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i)) hf),
      LeftInverse g (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
        (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
        hf) ∧
      (ContinuousMap.id _).HomotopicRel
        ((morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
          (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
          hf).hom.comp g)
        (range (morseCellComparison (fun i ↦ (ψ i).toOpenPartialHomeomorph) k hk hε.le
          (fun i ↦ closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i))
          hf)) := by
  have hdisc' (i : ι) :
      closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (ψ i).target :=
    closedBall_sqrt_inter_subset_of_closedBall_sqrt_two_mul (hball i)
  set φ := fun i ↦ (ψ i).toOpenPartialHomeomorph
  set Φ := morseCellComparison φ k hk hε.le hdisc' hf
  obtain ⟨r, hr, ⟨G⟩⟩ :=
    exists_sublevel_union_cells_deformation hfs ψ hψ k hball hf hcompact hcrit
  have hΦ := isClosedEmbedding_morseCellComparison φ k hk hdisc' hf hfs.continuous hψ hε
  have hrange := range_morseCellComparison φ k hk hdisc' hf hε
  -- The retraction `r` lands in the image of `Φ`, which `Φ` identifies with the attachment.
  let j : C(↥({x | f x ≤ c + ε} ∩ ({x | f x ≤ c - ε} ∪
      ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0})),
      range Φ) :=
    ⟨fun x ↦ ⟨⟨x, x.property.1⟩, hrange ▸ x.property.2⟩,
      ((continuous_subtypeVal.subtype_mk _).subtype_mk _)⟩
  refine ⟨hΦ.isEmbedding.toHomeomorph.symm.toContinuousMap.comp (j.comp r), fun y ↦ ?_, ?_⟩
  · have hy : (Φ y : M) ∈ {x | f x ≤ c - ε} ∪
        ⋃ i, (φ i).source ∩ φ i ⁻¹' {y | ‖y‖ ^ 2 ≤ ε ∧ ∀ j : Fin n, k i ≤ j.val → y j = 0} := by
      have := mem_range_self (f := Φ) y
      rwa [hrange] at this
    have hry : r (Φ y) = ⟨Φ y, (Φ y).property, hy⟩ := hr ⟨Φ y, (Φ y).property, hy⟩
    have hjr : j (r (Φ y)) = ⟨Φ y, mem_range_self y⟩ := by
      rw [hry]
      rfl
    exact (congrArg hΦ.isEmbedding.toHomeomorph.symm hjr).trans
      (hΦ.isEmbedding.toHomeomorph_symm_apply y)
  · have hcomp : Φ.hom.comp (hΦ.isEmbedding.toHomeomorph.symm.toContinuousMap.comp (j.comp r)) =
        (ContinuousMap.inclusion inter_subset_left).comp r := by
      ext x
      have h := congrArg Subtype.val (hΦ.isEmbedding.toHomeomorph.apply_symm_apply (j (r x)))
      rw [IsEmbedding.toHomeomorph_apply_coe] at h
      exact congrArg Subtype.val h
    rw [hcomp, hrange]
    exact ⟨G.symm⟩

/-- *Milnor's cell attachment theorem, in pushout form.* Let {lean}`f` be a Morse function and
{lean}`c` a value with a compact band $`f^{-1}[c - \delta, c + \delta]`. Then for some
$`0 < \varepsilon \le \delta` there are normalized Morse charts $`\psi p` at the critical points
$`p` on the level {lean}`c`, with pairwise disjoint sources, such that the comparison map
$`\Phi : M_{c-\varepsilon} \cup_\alpha \bigsqcup_p D^{\lambda p} \to M_{c+\varepsilon}` from the
lower sublevel with one cell of dimension the Morse index $`\lambda p` attached at each $`p` has a
left inverse $`g`, and $`\Phi \circ g` is homotopic to the identity of $`M_{c+\varepsilon}` relative
to the image of $`\Phi`, which contains the lower sublevel $`M_{c-\varepsilon}`. -/
theorem IsMorse.exists_morseCellAttachment_deformation (hf : IsMorse I f) {δ : ℝ} (hδ : 0 < δ)
    (hcompact : IsCompact (f ⁻¹' Icc (c - δ) (c + δ))) :
    ∃ ε, ∃ hε : 0 < ε, ε ≤ δ ∧
      ∃ ψ : ↥(criticalPoints I f ∩ f ⁻¹' {c}) →
          PartialDiffeomorph I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) M
            (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞,
        Pairwise (Disjoint on fun p ↦ (ψ p).source) ∧ (∀ p, ↑p ∈ (ψ p).source ∧ ψ p p = 0) ∧
        ∃ (hball : ∀ p, closedBall 0 √ε ⊆ (ψ p).target)
          (hψ : ∀ p, ∀ y ∈ (ψ p).source,
            f y = c + ∑ i, (if i.val < manifoldMorseIndex I f p then -1 else 1) * ψ p y i ^ 2),
          ∃ g : C({x | f x ≤ c + ε}, morseCellAttachment (fun p ↦ (ψ p).toOpenPartialHomeomorph)
              (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
              (fun p ↦ inter_subset_left.trans (hball p)) hψ),
            LeftInverse g (morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
              (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
              (fun p ↦ inter_subset_left.trans (hball p)) hψ) ∧
            (ContinuousMap.id _).HomotopicRel
              ((morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
                (fun p ↦ inter_subset_left.trans (hball p)) hψ).hom.comp g)
              (range (morseCellComparison (fun p ↦ (ψ p).toOpenPartialHomeomorph)
                (manifoldMorseIndex I f ·) (fun _ ↦ manifoldMorseIndex_le_finrank) hε.le
                (fun p ↦ inter_subset_left.trans (hball p)) hψ)) := by
  obtain ⟨_, ε, hε, hεδ, ψ, hψ, hψ₀, hball, hψf, hband, hcrit⟩ :=
    hf.exists_morseCharts_of_isCompact hδ hcompact
  exact ⟨ε, hε, hεδ, ψ, hψ, hψ₀,
    fun p ↦ (hball p).trans' (closedBall_subset_closedBall (Real.sqrt_le_sqrt_two_mul ε)), _,
    TauCeti.exists_morseCellAttachment_deformation hf.contMDiff ψ hψ _
      (fun _ ↦ manifoldMorseIndex_le_finrank) hε hball hψf hband hcrit⟩

end Deformation

end TauCeti
