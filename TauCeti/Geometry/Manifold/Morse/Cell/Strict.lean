/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Cell.Reattachment
import scripts.DocRoles

set_option doc.verso true

/-!
# Strict reattachment of Morse cells

Passing a critical level $`c` of a Morse function attaches one cell at each critical point on the
level ({name}`TauCeti.morseCellAttachment`), along attaching maps
$`\alpha_j i : \partial D^{k i} \to M_{c-\varepsilon}` that depend on the chosen normal-form charts
$`\varphi_j`, where $`M_a = \{f \le a\}`. In general two choices are compared by Milnor's
reattachment map ({name}`TauCeti.morseCellReattachment`), which is only a homotopy equivalence
relative to the lower sublevel. This file treats the case where the attaching maps agree on the nose
up to homeomorphisms of the discs.

Let $`h i : D^{k i} \cong D^{k i}` and $`h\partial i : \partial D^{k i} \cong \partial D^{k i}` be
homeomorphisms forming an isomorphism of the pair $`(D^{k i}, \partial D^{k i})`, and suppose
$`\alpha_1 i = \alpha_0 i \circ h\partial i`. Then the map
$`\operatorname{id} \sqcup h : M_{c-\varepsilon} \cup_{\alpha_1} \bigsqcup_i D^{k i} \to M_{c-\varepsilon} \cup_{\alpha_0} \bigsqcup_i D^{k i}`,
which is the identity on the lower sublevel and $`h i` on the disc of $`i`, is a homeomorphism
({name}`TauCeti.morseCellAttachmentIso`, in
{module}`TauCeti.Geometry.Manifold.Morse.Cell.Comparison`). If moreover the characteristic maps
satisfy $`\chi_1 i = \chi_0 i \circ h i`, it intertwines the handle-to-cell comparisons $`\Phi_0`
and $`\Phi_1` ({name}`TauCeti.morseCellAttachmentIso_hom_comp_morseCellComparison`, also in
{module}`TauCeti.Geometry.Manifold.Morse.Cell.Comparison`).

This homeomorphism represents the relative homotopy class of Milnor's reattachment map whenever the
homotopy of pairs $`K i : \chi_1 i \simeq \chi_0 i \circ h i` is stationary on the boundary sphere
({forward}`TauCeti.homotopicRel_morseCellReattachment_morseCellAttachmentIso`): there the
reattachment map is $`id \sqcup (h \circ \rho)` for the radial map $`\rho` of the disc pushing the
shell $`1/2 \le \|x\|` onto the boundary sphere, and the radial push from the identity to $`\rho`
fixes that sphere.

## Main results

* {forward}`TauCeti.homotopicRel_morseCellReattachment_morseCellAttachmentIso`: a reattachment map
  whose homotopy is stationary on the boundary spheres is homotopic to $`id \sqcup h` relative to
  the lower sublevel.

## References

* J. Milnor, _Morse Theory_, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Lemma 3.6 and Remark 3.3.
-/

public section

noncomputable section

open Function Set Metric Topology CategoryTheory

universe u

namespace TauCeti

variable {M : Type u} [TopologicalSpace M] {n : ℕ} {ι : Type u} {f : M → ℝ} {c ε : ℝ}

variable (φ₀ φ₁ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ι → ℕ)
  (hk : ∀ i, k i ≤ n) (hε : 0 ≤ ε)
  (hdisc₀ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₀ i).target)
  (hdisc₁ : ∀ i, closedBall 0 √ε ∩ {y | ∀ j : Fin n, k i ≤ j.val → y j = 0} ⊆ (φ₁ i).target)
  (hf₀ : ∀ i, ∀ y ∈ (φ₀ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₀ i y j ^ 2)
  (hf₁ : ∀ i, ∀ y ∈ (φ₁ i).source, f y = c + ∑ j, (if j.val < k i then -1 else 1) * φ₁ i y j ^ 2)
  (h : ∀ i, TopCat.disk.{u} (k i) ≅ TopCat.disk.{u} (k i))
  (hb : ∀ i, TopCat.diskBoundary.{u} (k i) ≅ TopCat.diskBoundary.{u} (k i))
  (hhb : ∀ i, (hb i).hom ≫ TopCat.diskBoundaryInclusion (k i) =
    TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom)
  (hα : ∀ i, (φ₁ i).morseAttachingMap (hk i) hε (hdisc₁ i) (hf₁ i) =
    (hb i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i))

include hhb in
/-- Along the boundary homeomorphisms, the attaching maps of the charts {lean}`φ₀` followed by the
lower sublevel inclusion are the boundary inclusions followed by {lean}`h i` and the cells. -/
private theorem hom_comp_morseAttachingMap_comp_morseCellAttachmentIncl (i : ι) :
    (hb i).hom ≫ (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i) ≫
        morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ =
      TopCat.diskBoundaryInclusion (k i) ≫ (h i).hom ≫
        morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i := by
  rw [morseAttachingMap_comp_morseCellAttachmentIncl, ← Category.assoc, hhb, Category.assoc]

section Reattachment

open unitInterval

variable
  (K : ∀ i, ((φ₁ i).morseCharacteristicMap (hk i) hε (hdisc₁ i) (hf₁ i)).hom.Homotopy
    ((h i).hom ≫ (φ₀ i).morseCharacteristicMap (hk i) hε (hdisc₀ i) (hf₀ i)).hom)
  (hK : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
    f (K i (t, TopCat.diskBoundaryInclusion (k i) s)) ≤ c - ε)

/-- If the homotopy {lean}`K i` is stationary on the boundary sphere, then the reattachment map is
$`h i \circ \rho` on the disc of {lean}`i`, where $`\rho` is the end of the radial push with radius
$`1/2`. -/
private theorem morseCellReattachment_morseCellAttachmentCell_of_stationary
    (hKb : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      (K i (t, TopCat.diskBoundaryInclusion (k i) s) : M) =
        (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i) ((hb i).hom s))
    (i : ι) (w : TopCat.disk.{u} (k i)) :
    morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ (fun i ↦ (h i).hom)
        (fun i ↦ Function.Semiconj.mapsTo_range (ConcreteCategory.congr_hom (hhb i))) K hK
        (morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i w) =
      morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i
        ((h i).hom (TopCat.diskRadialPush (k i) (by norm_num : (0 : ℝ) ≤ 1 / 2) (1, w))) := by
  by_cases hw : 1 / 2 ≤ ‖w.down.val‖
  · have hw₁ : ‖w.down.val‖ ≤ 1 := mem_closedBall_zero_iff.1 w.down.property
    -- The point `x / ‖x‖` of the boundary sphere reached by the radial push.
    obtain ⟨s, hs⟩ := (mem_range_diskBoundaryInclusion_iff _).2
      (TopCat.norm_diskRadialPush_one (by norm_num : (0 : ℝ) < 1 / 2) hw)
    obtain ⟨t, ht⟩ : ∃ t : I, (t : ℝ) = 2 - 2 * ‖w.down.val‖ :=
      ⟨⟨2 - 2 * ‖w.down.val‖, by linarith, by linarith⟩, rfl⟩
    rw [morseCellReattachment_morseCellAttachmentCell_of_le_norm φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀
      hf₁ _ _ K hK i hw ht ((TopCat.coe_diskBoundaryInclusion_apply_down (k i) s).symm.trans
        ((congrArg (fun v ↦ v.down.val) hs).trans
          (TopCat.coe_diskRadialPush_one_of_le_norm (by norm_num) hw))), ← hs]
    exact (congrArg _ (Subtype.ext (hKb i t s))).trans (ConcreteCategory.congr_hom
      (hom_comp_morseAttachingMap_comp_morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ h hb hhb i) s)
  · exact morseCellReattachment_morseCellAttachmentCell_of_norm_le φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀
      hf₁ _ _ K hK i (not_le.1 hw).le
      ((TopCat.coe_diskRadialPush_one_of_norm_le _ (not_le.1 hw).le).trans (by norm_num))

/-- *The strict comparison represents the reattachment map.* If the homotopies of pairs
$`K i : \chi_1 i \simeq \chi_0 i \circ h i` are stationary on the boundary spheres, where they are
$`\alpha_1 i = \alpha_0 i \circ hb i`, then Milnor's reattachment map is homotopic to the adjunction
homeomorphism $`id \sqcup h` relative to the lower sublevel. -/
theorem homotopicRel_morseCellReattachment_morseCellAttachmentIso
    (hKb : ∀ i t (s : TopCat.diskBoundary.{u} (k i)),
      (K i (t, TopCat.diskBoundaryInclusion (k i) s) : M) =
        (φ₀ i).morseAttachingMap (hk i) hε (hdisc₀ i) (hf₀ i) ((hb i).hom s)) :
    (morseCellReattachment φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ (fun i ↦ (h i).hom)
        (fun i ↦ Function.Semiconj.mapsTo_range (ConcreteCategory.congr_hom (hhb i))) K
        hK).hom.HomotopicRel
      (morseCellAttachmentIso φ₀ φ₁ k hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hb hhb hα).hom.hom
      (range (morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁)) := by
  have hr : (0 : ℝ) ≤ 1 / 2 := by norm_num
  -- The homotopy is constant on the lower sublevel, and on the disc of `i` it is `h i` composed
  -- with the radial push, which fixes the boundary sphere.
  let G := morseCellAttachmentProdDesc φ₁ k hk hdisc₁ hf₁ hε
    ((morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀).hom.comp ContinuousMap.snd)
    (fun i ↦ (morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i).hom.comp
      ((h i).hom.hom.comp (TopCat.diskRadialPush (k i) hr)))
    fun i t s ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        TopCat.diskRadialPush_diskBoundaryInclusion (by norm_num) (by norm_num),
        ContinuousMap.comp_apply, ContinuousMap.snd_apply, hα]
      exact (ConcreteCategory.congr_hom
        (hom_comp_morseAttachingMap_comp_morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ h hb hhb i)
        s).symm
  have hG₀ (t : I) (x : {x | f x ≤ c - ε}) :
      G (t, morseCellAttachmentIncl φ₁ k hk hε hdisc₁ hf₁ x) =
        morseCellAttachmentIncl φ₀ k hk hε hdisc₀ hf₀ x :=
    morseCellAttachmentProdDesc_morseCellAttachmentIncl ..
  have hG₁ (t : I) (i : ι) (w : TopCat.disk.{u} (k i)) :
      G (t, morseCellAttachmentCell φ₁ k hk hε hdisc₁ hf₁ i w) =
        morseCellAttachmentCell φ₀ k hk hε hdisc₀ hf₀ i
          ((h i).hom (TopCat.diskRadialPush (k i) hr (t, w))) :=
    morseCellAttachmentProdDesc_morseCellAttachmentCell ..
  have hcover :=
    range_morseCellAttachmentIncl_union_iUnion_range_morseCellAttachmentCell φ₁ k hk hdisc₁ hf₁ hε
  refine ContinuousMap.HomotopicRel.symm ⟨
    { toFun := G
      continuous_toFun := G.continuous
      map_zero_left a := ?_
      map_one_left a := ?_
      prop' t a ha := ?_ }⟩
  -- At time `0` the radial push is the identity, so the homotopy is `id ⊔ h`.
  · obtain ⟨x, rfl⟩ | ha := hcover.symm ▸ mem_univ a
    · exact (hG₀ 0 x).trans (morseCellAttachmentIso_hom_morseCellAttachmentIncl ..).symm
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 ha
    refine (hG₁ 0 i w).trans ?_
    rw [TopCat.diskRadialPush_zero]
    exact (morseCellAttachmentIso_hom_morseCellAttachmentCell ..).symm
  -- At time `1` it is the reattachment map.
  · obtain ⟨x, rfl⟩ | ha := hcover.symm ▸ mem_univ a
    · exact (hG₀ 1 x).trans (morseCellReattachment_morseCellAttachmentIncl ..).symm
    obtain ⟨i, w, rfl⟩ := mem_iUnion.1 ha
    exact (hG₁ 1 i w).trans (morseCellReattachment_morseCellAttachmentCell_of_stationary φ₀ φ₁ k
      hk hε hdisc₀ hdisc₁ hf₀ hf₁ h hb hhb K hK hKb i w).symm
  -- On the lower sublevel the homotopy is constant.
  · obtain ⟨x, rfl⟩ := ha
    exact (hG₀ t x).trans (morseCellAttachmentIso_hom_morseCellAttachmentIncl ..).symm

end Reattachment

end TauCeti
