/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Planar
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import scripts.DocRoles

set_option doc.verso true

/-!
# A $`W^{1,\infty}` function on the slit disc with no Lipschitz representative

On a convex open set $`\Omega`, a function $`u \in W^{1,\infty}(\Omega)` has a representative that
is Lipschitz on $`\Omega` with constant $`\|\nabla u\|_{\infty}`
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Convex")}`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`),
and on an arbitrary open set its precise representative is locally Lipschitz
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Convex")}`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`).
This file shows that on a general open set the local statement cannot be made global, with any
constant, even when $`\Omega` is connected.

The domain is the slit disc $`\Omega = B(0, 1) \setminus [0, 1) \times \{0\}`
({name}`TauCeti.slitUnitDisc`), which is star-convex about $`(-1/2, 0)`
({name}`TauCeti.starConvex_slitUnitDisc`), hence path-connected, but not a Lipschitz domain
({name}`TauCeti.not_isLipschitzDomain_slitUnitDisc`). Let $`\psi` be a smooth function on
$`\mathbb{R}` vanishing on $`(-\infty, 0]` and positive on $`(0, \infty)`
({name}`Real.smoothTransition`), and let

$`u(s, t) = \psi(s)` for $`t > 0`, $`u(s, t) = -\psi(s)` for $`t \le 0`.

Near a point of $`\Omega` above or below the axis, $`u` is $`\pm\psi(s)`; near a point of $`\Omega`
on the axis, which lies to the left of the slit, $`u` vanishes. So $`u` is smooth on $`\Omega`, with
$`|u| \le 1` and a gradient bounded on $`\Omega`, and represents an element of
$`W^{1,\infty}(\Omega)`. But across the slit $`u` jumps by $`2\psi(s)`: the points
$`(1/2, \pm\varepsilon)` of $`\Omega` are at distance $`2\varepsilon`, while the values of $`u`
there differ by $`2\psi(1/2) > 0`. A function agreeing almost everywhere on $`\Omega` with $`u` and
continuous on $`\Omega` is $`u` itself on $`\Omega`, so no representative of $`u` is Lipschitz on
$`\Omega` ({forward}`TauCeti.W1p.exists_forall_ae_eq_not_lipschitzOnWith_slitUnitDisc`). In
particular the precise representative of $`u`, which is locally Lipschitz on $`\Omega`, is not
Lipschitz on $`\Omega`, and the convexity hypothesis of
{name (scope := "TauCeti.Analysis.Sobolev.W1p.Convex")}`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`
cannot be weakened to star-convexity.

## References

* L. C. Evans, _Partial Differential Equations_, 2nd ed., §5.8.2 (the characterization of
  $`W^{1,\infty}` by Lipschitz functions, on domains with $`C^1` boundary, and of
  $`W^{1,\infty}_{\mathrm{loc}}` by locally Lipschitz functions).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped NNReal ENNReal Gradient

namespace TauCeti

/-- The function $`\psi(s)` above the axis and $`-\psi(s)` on and below it, with
{forward_lean}`ψ = Real.smoothTransition`. It is smooth on the slit disc and jumps across the slit.
-/
private def slitJump (x : WithLp 2 (ℝ × ℝ)) : ℝ :=
  if 0 < x.snd then Real.smoothTransition x.fst else -Real.smoothTransition x.fst

/-- $`y \mapsto \psi(y_1)` is smooth, with {forward_lean}`ψ = Real.smoothTransition`. -/
private theorem contDiff_smoothTransition_fst :
    ContDiff ℝ 1 fun y : WithLp 2 (ℝ × ℝ) ↦ Real.smoothTransition y.fst :=
  Real.smoothTransition.contDiff.comp (WithLp.fstL 2 ℝ ℝ ℝ).contDiff

/-- Near each point of the slit disc, {name}`slitJump` is $`s \, \psi(y_1)` for a sign $`s = \pm1`.
-/
private theorem exists_slitJump_eventuallyEq {x : WithLp 2 (ℝ × ℝ)} (hx : x ∈ slitUnitDisc) :
    ∃ s : ℝ, |s| = 1 ∧ slitJump =ᶠ[𝓝 x] fun y ↦ s * Real.smoothTransition y.fst := by
  have hfst : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.fst :=
    (WithLp.prod_continuous_ofLp 2 ℝ ℝ).fst
  have hsnd : Continuous fun y : WithLp 2 (ℝ × ℝ) ↦ y.snd :=
    (WithLp.prod_continuous_ofLp 2 ℝ ℝ).snd
  rcases lt_trichotomy x.snd 0 with h | h | h
  · refine ⟨-1, by simp, ?_⟩
    filter_upwards [(isOpen_lt hsnd continuous_const).mem_nhds h] with y hy
    simp [slitJump, not_lt.2 (le_of_lt hy)]
  · have h0 : x.fst < 0 := by
      rcases slitUnitDisc_subset_setOf_fst_lt_zero_or_snd_ne_zero hx with h' | h'
      exacts [h', absurd h h']
    refine ⟨1, by simp, ?_⟩
    filter_upwards [(isOpen_lt hfst continuous_const).mem_nhds h0] with y hy
    rw [slitJump, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
    simp
  · refine ⟨1, by simp, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hsnd).mem_nhds h] with y hy
    simp [slitJump, hy]

/-- {name}`slitJump` is smooth on the slit disc. -/
private theorem contDiffOn_slitJump : ContDiffOn ℝ 1 slitJump slitUnitDisc := fun x hx ↦ by
  obtain ⟨s, -, hs⟩ := exists_slitJump_eventuallyEq hx
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hs).contDiffWithinAt
  exact contDiffAt_const.mul contDiff_smoothTransition_fst.contDiffAt

/-- The gradient of {name}`slitJump` is bounded on the slit disc. -/
private theorem exists_norm_gradient_slitJump_le :
    ∃ C : ℝ, ∀ x ∈ slitUnitDisc, ‖∇ slitJump x‖ ≤ C := by
  set f : WithLp 2 (ℝ × ℝ) → ℝ := fun y ↦ Real.smoothTransition y.fst
  have hf : ContDiff ℝ 1 f := contDiff_smoothTransition_fst
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : WithLp 2 (ℝ × ℝ)) 1).exists_bound_of_continuousOn
    (hf.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨C, fun x hx ↦ ?_⟩
  obtain ⟨s, hs1, hs⟩ := exists_slitJump_eventuallyEq hx
  rw [gradient, LinearIsometryEquiv.norm_map, hs.fderiv_eq,
    fderiv_const_mul (hf.differentiable one_ne_zero x), norm_smul, Real.norm_eq_abs, hs1, one_mul]
  exact hC x (ball_subset_closedBall (slitUnitDisc_subset_ball hx))

/-- {name}`slitJump` is bounded by one, so it lies in $`L^{\infty}` of the slit disc. -/
private theorem memLp_slitJump : MemLp slitJump ∞ (volume.restrict slitUnitDisc) := by
  refine memLp_top_of_bound (contDiffOn_slitJump.continuousOn.aestronglyMeasurable
    isOpen_slitUnitDisc.measurableSet) 1 (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  unfold slitJump
  split_ifs <;> constructor <;>
    linarith [Real.smoothTransition.nonneg x.fst, Real.smoothTransition.le_one x.fst]

/-- The gradient of {name}`slitJump` is continuous and bounded on the slit disc, so it lies in
$`L^{\infty}` there. -/
private theorem memLp_gradient_slitJump : MemLp (∇ slitJump) ∞ (volume.restrict slitUnitDisc) := by
  obtain ⟨C, hC⟩ := exists_norm_gradient_slitJump_le
  have hgc : ContinuousOn (∇ slitJump) slitUnitDisc :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (contDiffOn_slitJump.continuousOn_fderiv_of_isOpen isOpen_slitUnitDisc le_rfl)
  exact memLp_top_of_bound (hgc.aestronglyMeasurable isOpen_slitUnitDisc.measurableSet) C
    ((ae_restrict_iff' isOpen_slitUnitDisc.measurableSet).2 (Eventually.of_forall hC))

/-- The points $`(1/2, t)` with $`0 < |t| \le 1/4` lie in the slit disc. -/
private theorem toLp_one_half_mem_slitUnitDisc {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ 1 / 4) :
    WithLp.toLp 2 ((1 / 2 : ℝ), t) ∈ slitUnitDisc := by
  refine mem_slitUnitDisc.2 ⟨?_, fun _ ↦ ht⟩
  have hsplit : WithLp.toLp 2 ((1 / 2 : ℝ), t) =
      WithLp.toLp 2 ((1 / 2 : ℝ), (0 : ℝ)) + WithLp.toLp 2 ((0 : ℝ), t) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit]
  refine (norm_add_le _ _).trans_lt ?_
  rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num
  linarith

/-- {name}`slitJump` is not Lipschitz on the slit disc: the points $`(1/2, \pm\varepsilon)` are at
distance $`2\varepsilon`, but its values there differ by $`2\psi(1/2) > 0`. -/
private theorem not_lipschitzOnWith_slitJump (K : ℝ≥0) :
    ¬ LipschitzOnWith K slitJump slitUnitDisc := by
  intro hK
  set c := Real.smoothTransition (1 / 2) with hc_def
  have hc : 0 < c := Real.smoothTransition.pos_of_pos (by norm_num)
  set ε : ℝ := min (1 / 4) (c / (2 * (K + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεq : |ε| ≤ 1 / 4 := by rw [abs_of_pos hε]; exact min_le_left _ _
  have hdist : dist (WithLp.toLp 2 ((1 / 2 : ℝ), ε)) (WithLp.toLp 2 ((1 / 2 : ℝ), -ε)) = 2 * ε := by
    rw [(WithLp.isometry_toLp_prodMk_left 2 (1 / 2 : ℝ)).dist_eq ε (-ε), Real.dist_eq,
      abs_of_pos (by linarith)]
    ring
  have hval : dist (slitJump (WithLp.toLp 2 ((1 / 2 : ℝ), ε)))
      (slitJump (WithLp.toLp 2 ((1 / 2 : ℝ), -ε))) = 2 * c := by
    simp [slitJump, hε, not_lt_of_gt hε, Real.dist_eq, hc_def, ← two_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg _)]
  have h := hK.dist_le_mul _ (toLp_one_half_mem_slitUnitDisc hε.ne' hεq) _
    (toLp_one_half_mem_slitUnitDisc (neg_ne_zero.2 hε.ne') (by rwa [abs_neg]))
  rw [hdist, hval] at h
  have hKc : (K : ℝ) * (2 * ε) ≤ c :=
    calc (K : ℝ) * (2 * ε) ≤ (K + 1) * (2 * ε) := by gcongr; linarith
      _ = 2 * (K + 1) * ε := by ring
      _ ≤ 2 * (K + 1) * (c / (2 * (K + 1))) := by gcongr; exact min_le_right _ _
      _ = c := mul_div_cancel₀ _ (by positivity)
  linarith

/-- *A $`W^{1,\infty}` function on the slit disc with no Lipschitz representative.* There is
$`u \in W^{1,\infty}(\Omega)` on the slit disc $`\Omega = B(0, 1) \setminus [0, 1) \times \{0\}`
such that no function agreeing almost everywhere on $`\Omega` with $`u` is Lipschitz on $`\Omega`,
with any constant. The slit disc is star-convex ({name}`TauCeti.starConvex_slitUnitDisc`), and the
precise representative of every element of $`W^{1,\infty}(\Omega)` is locally Lipschitz on $`\Omega`
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Convex")}`TauCeti.W1p.locallyLipschitzOn_preciseRepresentative`);
on convex domains it is Lipschitz with constant $`\|\nabla u\|_{\infty}`
({name (scope := "TauCeti.Analysis.Sobolev.W1p.Convex")}`TauCeti.W1p.lipschitzOnWith_preciseRepresentative_of_convex`).
-/
theorem W1p.exists_forall_ae_eq_not_lipschitzOnWith_slitUnitDisc :
    ∃ u : W1p volume slitUnitDiscOpens ∞, ∀ (g : WithLp 2 (ℝ × ℝ) → ℝ) (K : ℝ≥0),
      W1p.value u =ᵐ[volume.restrict (slitUnitDiscOpens : Set (WithLp 2 (ℝ × ℝ)))] g →
        ¬ LipschitzOnWith K g slitUnitDisc := by
  have hv := memLp_slitJump
  have hg := memLp_gradient_slitJump
  rw [← coe_slitUnitDiscOpens] at hv hg
  obtain ⟨u, hu, -⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume)
    (Omega := slitUnitDiscOpens) (coe_slitUnitDiscOpens ▸ contDiffOn_slitJump) hv hg
  refine ⟨u, fun g K hug hgK ↦ not_lipschitzOnWith_slitJump K fun x hx y hy ↦ ?_⟩
  -- A representative continuous on `Ω` is `slitJump` itself on `Ω`.
  have hjg := hu.symm.trans hug
  rw [coe_slitUnitDiscOpens] at hjg
  have heq : EqOn slitJump g slitUnitDisc := Measure.eqOn_open_of_ae_eq hjg isOpen_slitUnitDisc
    contDiffOn_slitJump.continuousOn hgK.continuousOn
  rw [heq hx, heq hy]
  exact hgK hx hy

end TauCeti
