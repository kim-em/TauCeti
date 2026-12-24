/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod
import scripts.DocRoles

set_option doc.verso true

/-!
# Changing the height coordinate of a twist map of the open strip

Let $`\varphi` be an open partial homeomorphism of $`\mathbb{R}` from an interval $`J` onto an
interval $`J'` ({forward_lean}`∀ (φ : OpenPartialHomeomorph ℝ ℝ) (J : Set ℝ), φ.source = J → True`,
the target of $`\varphi` is $`J'`), strictly increasing on $`J`. The fibre map
$`\Phi(x, y) = (x, \varphi(y))` carries the strip $`\mathbb{R} \times J` onto the strip
$`\mathbb{R} \times J'`, and the conjugate $`\Phi \circ F \circ \Phi^{-1}`
({forward_lean}`TauCeti.openStripFiberConj φ F`) of a map $`F` of $`\mathbb{R} \times J` is

$`(x, y') \mapsto (F_1(x, \varphi^{-1}(y')), \varphi(F_2(x, \varphi^{-1}(y'))))`.

* {forward}`TauCeti.IsOpenStripTwistLift.openStripFiberConj`: if $`F` is a positive twist lift of
  the open strip $`\mathbb{R} \times J`, its conjugate is a positive twist lift of
  $`\mathbb{R} \times J'`: the deck translation only moves $`x`, an increasing change of height
  keeps $`y \mapsto F_1(x, y)` increasing, and it carries the ends of $`J` to the ends of $`J'`.
* {forward}`TauCeti.IsMonotoneTwistMap.openStripFiberConj`: if moreover $`F` is a monotone twist map
  and $`\varphi` is $`C^1` with positive derivative on $`J` (so $`\varphi` is strictly increasing
  and $`\varphi^{-1}` is $`C^1`), the conjugate is a monotone twist map: its twist is
  $`\partial F_1/\partial y \cdot (\varphi^{-1})'(y') > 0`.

A decreasing change of height reverses the twist instead (Katok–Hasselblatt, *Introduction to the
Modern Theory of Dynamical Systems*, Section 9.2, for twist maps of the annulus); for the closed
strip this is
{name (scope := "TauCeti.Dynamics.TwistMap.TwistLift")}`TauCeti.isTwistLift_stripFiberConj_iff`.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

/-- The conjugate $`\Phi \circ F \circ \Phi^{-1}` of a map {lean}`F` of the plane by the fibre map
$`\Phi(x, y) = (x, \varphi(y))`, for an open partial homeomorphism {lean}`φ` of $`\mathbb{R}`: on
the strip {lean}`ℝ × φ.target` it is
$`(x, y') \mapsto (F_1(x, \varphi^{-1}(y')), \varphi(F_2(x, \varphi^{-1}(y'))))`. -/
def openStripFiberConj (φ : OpenPartialHomeomorph ℝ ℝ)
    (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  ((OpenPartialHomeomorph.refl ℝ).prod φ).symm.trans
    (F.trans ((OpenPartialHomeomorph.refl ℝ).prod φ))

variable {ℓ : ℝ} {φ : OpenPartialHomeomorph ℝ ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

@[simp]
theorem openStripFiberConj_apply (p : ℝ × ℝ) :
    openStripFiberConj φ F p = ((F (p.1, φ.symm p.2)).1, φ (F (p.1, φ.symm p.2)).2) :=
  (rfl)

/-- Inverting the conjugate is conjugating the inverse. -/
@[simp]
theorem openStripFiberConj_symm :
    (openStripFiberConj φ F).symm = openStripFiberConj φ F.symm := by
  simp only [openStripFiberConj, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]

/-- If {lean}`F` maps the strip {lean}`ℝ × φ.source` onto itself, the conjugate is defined on the
strip {lean}`ℝ × φ.target`. -/
theorem openStripFiberConj_source (hs : F.source = univ ×ˢ φ.source)
    (ht : F.target = univ ×ˢ φ.source) :
    (openStripFiberConj φ F).source = univ ×ˢ φ.target := by
  have hm : MapsTo F (univ ×ˢ φ.source) (univ ×ˢ φ.source) := by
    simpa only [hs, ht] using F.mapsTo
  ext ⟨x, y⟩
  simpa [openStripFiberConj, hs] using fun hy : y ∈ φ.target =>
    ⟨φ.map_target hy, (hm ⟨mem_univ x, φ.map_target hy⟩).2⟩

/-- If {lean}`F` maps the strip {lean}`ℝ × φ.source` onto itself, the conjugate maps the strip
{lean}`ℝ × φ.target` onto itself. -/
theorem openStripFiberConj_target (hs : F.source = univ ×ˢ φ.source)
    (ht : F.target = univ ×ˢ φ.source) :
    (openStripFiberConj φ F).target = univ ×ˢ φ.target := by
  rw [← OpenPartialHomeomorph.symm_source, openStripFiberConj_symm]
  exact openStripFiberConj_source ht hs

namespace IsOpenStripTwistLift

/-- *An increasing change of height keeps a twist lift.* If {lean}`F` is a positive twist lift of
the open strip $`\mathbb{R} \times J`, $`J` = {lean}`φ.source`, and {lean}`φ` is strictly increasing
on $`J`, then the conjugate of {lean}`F` by $`(x, y) \mapsto (x, \varphi(y))` is a positive twist
lift of the open strip {lean}`ℝ × φ.target`. -/
theorem openStripFiberConj (hF : IsOpenStripTwistLift ℓ φ.source F)
    (hφ : StrictMonoOn φ φ.source) :
    IsOpenStripTwistLift ℓ φ.target (TauCeti.openStripFiberConj φ F) := by
  have hφs := Function.strictMonoOn_of_rightInvOn_of_mapsTo hφ φ.rightInvOn φ.mapsTo_symm
  have hmaps : ∀ x, ∀ y ∈ φ.source, (F (x, y)).2 ∈ φ.source := fun x y hy =>
    (hF.mapsTo ⟨mem_univ x, hy⟩).2
  refine
    { period_pos := hF.period_pos
      nonempty := φ.image_source_eq_target ▸ hF.nonempty.image φ
      isOpen := φ.open_target
      ordConnected := ?_
      source_eq := openStripFiberConj_source hF.source_eq hF.target_eq
      target_eq := openStripFiberConj_target hF.source_eq hF.target_eq
      apply_add_period := fun x y hy => ?_
      strictMonoOn_fst := fun x y₁ hy₁ y₂ hy₂ hlt => ?_
      lower_end := fun c hc => ?_
      upper_end := fun c hc => ?_ }
  · rw [← φ.image_source_eq_target, ← isPreconnected_iff_ordConnected]
    exact hF.ordConnected.isPreconnected.image φ φ.continuousOn
  · simp [hF.apply_add_period x (φ.symm y) (φ.map_target hy)]
  · simp only [openStripFiberConj_apply]
    exact hF.strictMonoOn_fst x (φ.map_target hy₁) (φ.map_target hy₂) (hφs hy₁ hy₂ hlt)
  · obtain ⟨d, hd, h⟩ := hF.lower_end (φ.symm c) (φ.map_target hc)
    refine ⟨φ d, φ.map_source hd, fun x y hy hyd => ?_⟩
    have hy' : φ.symm y < d := by
      rw [← hφ.lt_iff_lt (φ.map_target hy) hd, φ.right_inv hy]
      exact hyd
    have h₁ := h x (φ.symm y) (φ.map_target hy) hy'
    rw [openStripFiberConj_apply, ← φ.right_inv hc]
    exact hφ (hmaps x _ (φ.map_target hy)) (φ.map_target hc) h₁
  · obtain ⟨d, hd, h⟩ := hF.upper_end (φ.symm c) (φ.map_target hc)
    refine ⟨φ d, φ.map_source hd, fun x y hy hyd => ?_⟩
    have hy' : d < φ.symm y := by
      rw [← hφ.lt_iff_lt hd (φ.map_target hy), φ.right_inv hy]
      exact hyd
    have h₁ := h x (φ.symm y) (φ.map_target hy) hy'
    rw [openStripFiberConj_apply, ← φ.right_inv hc]
    exact hφ (φ.map_target hc) (hmaps x _ (φ.map_target hy)) h₁

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

/-- *An increasing $`C^1` change of height keeps a monotone twist map.* If {lean}`F` is a monotone
twist map of the open strip $`\mathbb{R} \times J`, $`J` = {lean}`φ.source`, and {lean}`φ` is $`C^1`
with $`\varphi' > 0` on $`J`, then the conjugate of {lean}`F` by $`(x, y) \mapsto (x, \varphi(y))`
is a monotone twist map of the open strip {lean}`ℝ × φ.target`, with twist
$`\partial F_1/\partial y \cdot (\varphi^{-1})' = \partial F_1/\partial y / \varphi'(\varphi^{-1})`.
-/
theorem openStripFiberConj (hF : IsMonotoneTwistMap ℓ φ.source F)
    (hφd : ContDiffOn ℝ 1 φ φ.source) (hderiv : ∀ y ∈ φ.source, 0 < deriv φ y) :
    IsMonotoneTwistMap ℓ φ.target (TauCeti.openStripFiberConj φ F) := by
  have hT := hF.toIsOpenStripTwistLift.openStripFiberConj <|
    strictMonoOn_of_deriv_pos hF.ordConnected.convex hφd.continuousOn
      fun y hy => hderiv y (interior_subset hy)
  have hφy : ∀ y ∈ φ.target, HasDerivAt φ (deriv φ (φ.symm y)) (φ.symm y) := fun y hy =>
    ((hφd.differentiableOn one_ne_zero).differentiableAt
      (φ.open_source.mem_nhds (φ.map_target hy))).hasDerivAt
  have hin : MapsTo (fun p : ℝ × ℝ => (p.1, φ.symm p.2)) (univ ×ˢ φ.target)
      (univ ×ˢ φ.source) := fun p hp => ⟨mem_univ _, φ.map_target hp.2⟩
  have hφs : ContDiffOn ℝ 1 φ.symm φ.target := fun y hy =>
    (φ.contDiffAt_symm_deriv (hderiv _ (φ.map_target hy)).ne' hy (hφy y hy) ((hφd _
      (φ.map_target hy)).contDiffAt (φ.open_source.mem_nhds (φ.map_target hy)))).contDiffWithinAt
  have hinC : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (p.1, φ.symm p.2)) (univ ×ˢ φ.target) :=
    contDiffOn_fst.prodMk (hφs.comp contDiffOn_snd fun p hp => hp.2)
  have hout : ∀ {G : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ 1 G (univ ×ˢ φ.source) →
      MapsTo G (univ ×ˢ φ.source) (univ ×ˢ φ.source) →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ((G (p.1, φ.symm p.2)).1, φ (G (p.1, φ.symm p.2)).2))
        (univ ×ˢ φ.target) := fun {G} hG hGm => by
    have hc := hG.comp hinC hin
    exact (contDiffOn_fst.comp hc (mapsTo_univ _ _)).prodMk
      (hφd.comp (contDiffOn_snd.comp hc (mapsTo_univ _ _)) fun p hp => (hGm (hin hp)).2)
  have hGc : ContDiffOn ℝ 1 (TauCeti.openStripFiberConj φ F) (univ ×ˢ φ.target) :=
    (hout hF.contDiffOn hF.mapsTo).congr fun p _ => openStripFiberConj_apply p
  refine
    { toIsOpenStripTwistLift := hT
      contDiffOn := hGc
      contDiffOn_symm := openStripFiberConj_symm (φ := φ) (F := F) ▸
        (hout hF.contDiffOn_symm hF.mapsTo_symm).congr fun p _ => openStripFiberConj_apply p
      fderiv_fst_pos := fun p hp => ?_ }
  obtain ⟨x, y⟩ := p
  have hy : y ∈ φ.target := hp.2
  have hq : (x, φ.symm y) ∈ univ ×ˢ φ.source := hin hp
  have hFd : DifferentiableAt ℝ F (x, φ.symm y) :=
    (hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod φ.open_source).mem_nhds hq)
  have hGd : DifferentiableAt ℝ (TauCeti.openStripFiberConj φ F) (x, y) :=
    (hGc.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod φ.open_target).mem_nhds hp)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
    (hasDerivAt_slice_right hGd)
  have h₂ : HasDerivAt (fun t => (F (x, t)).1) (fderiv ℝ F (x, φ.symm y) (0, 1)).1
      (φ.symm y) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ.symm y)
      (hasDerivAt_slice_right hFd)
  have h₃ := (h₂.comp y (φ.hasDerivAt_symm hy (hderiv _ (φ.map_target hy)).ne'
    (hφy y hy))).congr_of_eventuallyEq
    (f₁ := ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (⇑(TauCeti.openStripFiberConj φ F) ∘ Prod.mk x))
    (Eventually.of_forall fun t => by simp)
  rw [show (fderiv ℝ (TauCeti.openStripFiberConj φ F) (x, y) (0, 1)).1 = _ from h₁.unique h₃]
  exact mul_pos (hF.fderiv_fst_pos _ hq) (inv_pos.2 (hderiv _ (φ.map_target hy)))

end IsMonotoneTwistMap

end TauCeti
