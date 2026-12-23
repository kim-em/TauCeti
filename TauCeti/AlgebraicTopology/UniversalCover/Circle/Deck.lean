/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.AddCircle
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
public import TauCeti.AlgebraicTopology.UniversalCover.Deck.FundamentalGroup.UniversalCover
public import TauCeti.Topology.Instances.AddCircle.LocallyPathConnected
import scripts.DocRoles

set_option doc.verso true

/-!
# The deck transformations of the universal cover of a circle

For a real period $`p`, the covering $`(\uparrow) : \mathbb{R} \to \operatorname{AddCircle}(p)` has
a simply connected, locally path-connected total space, and $`\operatorname{AddCircle}(p)` is
locally path-connected and semilocally simply connected
({name}`AddCircle.instLocallyPathConnectedSpaceReal`,
{name}`AddCircle.instSemilocallySimplyConnectedSpaceReal`). So Tau Ceti's based-path universal cover
{name}`TauCeti.UniversalCover` of $`0 \in \operatorname{AddCircle}(p)` exists, and by the
classification of pointed covers ({name}`IsCoveringMap.totalSpaceHomeomorphOfRangeEq`, both
recovered subgroups being trivial by
{name}`TauCeti.FundamentalGroup.mapOfEq_range_eq_of_subsingleton`) it is identified with
$`\mathbb{R}` over the circle, the base lift going to $`0`
({forward}`AddCircle.universalCoverHomeomorph`).

Under this identification the deck dictionary $`\eta =`
{forward_lean (ns := AddCircle)}`(TauCeti.UniversalCover.deckFundamentalGroupEquiv (0 : AddCircle p)).symm`
of the geometric fundamental group sends the class of Mathlib's loop
{forward_lean}`AddCircle.zsmulLoop p 0 n`, $`t \mapsto n \cdot t p`, to translation by $`n p`
({forward}`AddCircle.universalCoverHomeomorph_deck_zsmulLoop`): the deck transformation of the class
of a loop sends the base lift to the endpoint of the lift of the loop
({name}`TauCeti.UniversalCover.deckFundamentalGroupEquiv_symm_mk_apply_basepointLift`), the lift of
$`t \mapsto n \cdot t p` to $`\mathbb{R}` from $`0` ends at $`n p`, and a deck transformation of
$`\mathbb{R} \to \operatorname{AddCircle}(p)` is determined by its value at $`0`
({name}`deck.addCircleCoe_eq_add_apply_zero`). The fundamental-group action convention,
{name}`TauCeti.UniversalCover.loopDeck`, gives the inverse translation by $`-(n p)`
({forward}`AddCircle.universalCoverHomeomorph_loopDeck_zsmulLoop`).

For $`p \ne 0` the class of {forward_lean}`AddCircle.zsmulLoop p 0 1` is the generator $`1` of
$`\pi_1(\operatorname{AddCircle}(p), 0) \simeq_{*} \operatorname{Multiplicative}(\mathbb{Z})`
({name}`AddCircle.fundamentalGroupMulEquivZero_fromPath_zsmulLoop`). So for $`p = 1` the deck
transformation of the generator is the unit translation of $`\mathbb{R}` in the direction of the
loop, and the opposite convention gives the inverse translation.
-/

public section

noncomputable section

open TauCeti TauCeti.UniversalCover unitInterval

namespace AddCircle

variable (p : ℝ)

/-- *The universal cover of a circle is $`\mathbb{R}`.* The homeomorphism over {lean}`AddCircle p`
from Tau Ceti's based-path universal cover at $`0` to $`\mathbb{R}` sending the base lift to $`0`:
the comparison homeomorphism {name}`IsCoveringMap.totalSpaceHomeomorphOfRangeEq` of these two simply
connected covers. -/
def universalCoverHomeomorph : UniversalCover (0 : AddCircle p) ≃ₜ ℝ :=
  IsCoveringMap.totalSpaceHomeomorphOfRangeEq (UniversalCover.isCoveringMap 0)
    (isCoveringMap_coe p) (proj_basepointLift 0) (QuotientAddGroup.mk_zero _)
    (FundamentalGroup.mapOfEq_range_eq_of_subsingleton ..)

/-- {name}`AddCircle.universalCoverHomeomorph` sends the base lift to $`0`. -/
-- Not a `simp` lemma: `simp` unfolds `basepointLift`, so the left-hand side is not in simp-normal
-- form.
theorem universalCoverHomeomorph_basepointLift :
    universalCoverHomeomorph p (basepointLift (0 : AddCircle p)) = 0 :=
  IsCoveringMap.totalSpaceHomeomorphOfRangeEq_apply_basepoint ..

/-- {name}`AddCircle.universalCoverHomeomorph` sends the class of the constant path to $`0`. -/
@[simp]
theorem universalCoverHomeomorph_mk_refl :
    universalCoverHomeomorph p (UniversalCover.mk 0 (Path.Homotopic.Quotient.refl 0)) = 0 := by
  rw [← basepointLift_coe]
  exact universalCoverHomeomorph_basepointLift p

/-- The inverse of {name}`AddCircle.universalCoverHomeomorph` sends $`0` to the class of the
constant path. -/
@[simp]
theorem universalCoverHomeomorph_symm_zero :
    (universalCoverHomeomorph p).symm 0 = UniversalCover.mk 0 (Path.Homotopic.Quotient.refl 0) :=
  (Homeomorph.symm_apply_eq _).2 (universalCoverHomeomorph_mk_refl p).symm

/-- {name}`AddCircle.universalCoverHomeomorph` lies over the circle. -/
@[simp]
theorem coe_universalCoverHomeomorph (u : UniversalCover (0 : AddCircle p)) :
    (universalCoverHomeomorph p u : AddCircle p) = proj u :=
  IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_apply ..

/-- The inverse of {name}`AddCircle.universalCoverHomeomorph` lies over the circle. -/
@[simp]
theorem proj_universalCoverHomeomorph_symm (r : ℝ) :
    proj ((universalCoverHomeomorph p).symm r) = (r : AddCircle p) :=
  IsCoveringMap.comp_totalSpaceHomeomorphOfRangeEq_symm_apply ..

/-- *The deck transformation of a winding loop is a translation.* Read on $`\mathbb{R}` through
{name}`AddCircle.universalCoverHomeomorph`, the deck transformation attached by
{lean}`(deckFundamentalGroupEquiv (0 : AddCircle p)).symm` to the class of $`t \mapsto n \cdot t p`
({lean}`AddCircle.zsmulLoop p 0 n`) in the geometric fundamental group is $`r \mapsto r + n p`. -/
theorem universalCoverHomeomorph_deck_zsmulLoop (n : ℤ) (u : UniversalCover (0 : AddCircle p)) :
    universalCoverHomeomorph p
        (((deckFundamentalGroupEquiv (0 : AddCircle p)).symm
          (GeometricFundamentalGroup.mk (zsmulLoop p 0 n))).val u) =
      universalCoverHomeomorph p u + n * p := by
  set e := universalCoverHomeomorph p
  set η := (deckFundamentalGroupEquiv (0 : AddCircle p)).symm
    (GeometricFundamentalGroup.mk (zsmulLoop p 0 n))
  let ψ := IsCoveringMap.deckMulEquivOfRangeEq (UniversalCover.isCoveringMap 0)
    (isCoveringMap_coe p) (proj_basepointLift 0) (QuotientAddGroup.mk_zero _)
    (FundamentalGroup.mapOfEq_range_eq_of_subsingleton ..) η
  have hψ (r : ℝ) : ψ.val r = e (η.val (e.symm r)) :=
    IsCoveringMap.deckMulEquivOfRangeEq_apply_coe ..
  -- The lift of the loop from the base lift, carried to `ℝ`, is `t ↦ n • t p`.
  have hlift : e ∘ (UniversalCover.isCoveringMap (0 : AddCircle p)).liftPath
      (zsmulLoop p 0 n).toContinuousMap
      (basepointLift (0 : AddCircle p))
      ((zsmulLoop p 0 n).source.trans (basepointLift (0 : AddCircle p)).property.symm) =
      fun t : I ↦ n • ((t : ℝ) * p) := by
    refine (isCoveringMap_coe p).eq_of_comp_eq
      (e.continuous.comp (ContinuousMap.continuous _)) (by fun_prop) ?_ 0 ?_
    · funext t
      refine (?_ : _ = zsmulLoop p 0 n t).trans ((zsmulLoop_apply p 0 n t).trans (by simp))
      simpa [e] using congrFun ((UniversalCover.isCoveringMap (0 : AddCircle p)).liftPath_lifts
        (zsmulLoop p 0 n).toContinuousMap (basepointLift (0 : AddCircle p)).val
        ((zsmulLoop p 0 n).source.trans (basepointLift (0 : AddCircle p)).property.symm)) t
    · rw [Function.comp_apply, IsCoveringMap.liftPath_zero, Set.Icc.coe_zero, zero_mul, smul_zero]
      exact universalCoverHomeomorph_basepointLift p
  have h0 : ψ.val 0 = n * p := by
    rw [hψ, ← universalCoverHomeomorph_basepointLift p, Homeomorph.symm_apply_apply,
      deckFundamentalGroupEquiv_symm_mk_apply_basepointLift]
    simpa using congrFun hlift 1
  have := deck.addCircleCoe_eq_add_apply_zero ψ (e u)
  rw [h0, hψ, Homeomorph.symm_apply_apply] at this
  exact this

/-- *The opposite convention gives the inverse translation.* The deck transformation
{name}`TauCeti.UniversalCover.loopDeck` of the class of $`t \mapsto n \cdot t p`
({lean}`AddCircle.zsmulLoop p 0 n`), acting through the fundamental-group action, is
$`r \mapsto r - n p` on $`\mathbb{R}`. -/
theorem universalCoverHomeomorph_loopDeck_zsmulLoop (n : ℤ) (u : UniversalCover (0 : AddCircle p)) :
    universalCoverHomeomorph p ((loopDeck (0 : AddCircle p)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (zsmulLoop p 0 n)))).val u) =
      universalCoverHomeomorph p u - n * p := by
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (zsmulLoop p 0 n))
  set η := (deckFundamentalGroupEquiv (0 : AddCircle p)).symm
    (GeometricFundamentalGroup.mk (zsmulLoop p 0 n))
  have h : loopDeck (0 : AddCircle p) g = η⁻¹ := by
    rw [← inv_inv g, ← deckFundamentalGroupEquiv_symm_op, MulOpposite.op_inv, map_inv]
  have hη : η.val ((η⁻¹ : deck _).val u) = u := by
    simp
  have := universalCoverHomeomorph_deck_zsmulLoop p n ((η⁻¹ : deck _).val u)
  rw [hη] at this
  rw [h]
  linarith

end AddCircle
