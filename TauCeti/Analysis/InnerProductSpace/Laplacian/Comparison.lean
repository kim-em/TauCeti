/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple
import scripts.DocRoles

set_option doc.verso true

/-!
# The comparison principle and Dirichlet uniqueness for the Laplacian

{module}`TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple` proves the weak maximum
principle: a continuous, $`C^2`, subharmonic ($`0 \le \Delta f`) function on a compact set is
bounded on all of $`K` by any bound it respects on $`\operatorname{frontier}(K)`. This file turns
that one-sided statement into the two-function *comparison principle* and its consequence,
*uniqueness for the Dirichlet problem*.

Applied to the difference $`f - g`, the weak maximum principle says: if $`\Delta g \le \Delta f` on
the interior and $`f \le g` on the frontier, then $`f \le g` throughout $`K`. Comparing in both
directions gives that a solution of the Poisson equation $`\Delta u = h` in
$`\operatorname{interior}(K)` is determined on all of $`K` by its boundary values on
$`\operatorname{frontier}(K)`; specialized to $`h = 0` this is uniqueness of the Dirichlet problem
for the Laplace equation. The maximum and minimum of a harmonic function are attained on the
frontier, so a harmonic function is bounded by the supremum of $`|\cdot|` over
$`\operatorname{frontier}(K)`.

## Main declarations

* {forward}`TauCeti.le_of_laplacian_le_of_le_frontier`: *comparison principle*. If
  $`\Delta g \le \Delta f` on the interior of a compact set and $`f \le g` on its frontier, then
  $`f \le g` on all of $`K`.
* {forward}`TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier`: *uniqueness for the Poisson equation*.
  Two functions with the same Laplacian on the interior and the same boundary values agree on $`K`.
* {forward}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier`: *uniqueness of the Dirichlet problem*
  for the Laplace equation: two harmonic functions with the same boundary values agree on $`K`.
* {forward}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO`,
  {forward}`TauCeti.eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto`: uniqueness of the Dirichlet
  problem on a closed set, compact or not, when the difference of the two functions is negligible at
  infinity against a superharmonic barrier, or tends to $`0` at infinity.
* {forward}`TauCeti.exists_mem_frontier_isMaxOn_of_harmonicOnNhd` /
  {forward}`TauCeti.exists_mem_frontier_isMinOn_of_harmonicOnNhd`: a harmonic function attains its
  maximum and its minimum on the frontier.
* {forward}`TauCeti.abs_le_of_harmonicOnNhd_of_abs_le_frontier`: a harmonic function is bounded on
  $`K` by any bound its absolute value respects on $`\operatorname{frontier}(K)`.
* {forward}`TauCeti.laplacian_add_mul_sub_norm_sub_sq_div`: the barrier
  $`\varepsilon + C (R^2 - \|y - y_0\|^2) / (2 \dim E)` has Laplacian $`-C`.
* {forward}`TauCeti.le_add_mul_sq_sub_div_of_neg_le_laplacian`: a function with $`\Delta v \ge -C`
  on a ball of radius $`R` about $`c` and $`v \le M` on its sphere is at most
  $`M + C (R^2 - \|x - c\|^2) / (2 \dim E)`.
* {forward}`TauCeti.abs_le_add_mul_sq_div_of_abs_laplacian_le`: a function with $`|\Delta u| \le C`
  on a ball of radius $`R` and $`|u| \le \varepsilon` outside it is bounded by
  $`\varepsilon + C R^2 / (2 \dim E)`.
-/

public section

noncomputable section

namespace TauCeti

open InnerProductSpace Laplacian Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Nontrivial

variable [Nontrivial E] {K : Set E} {f g : E → ℝ}

/-- *Comparison principle for the Laplacian.*

Let {lean}`K` be compact, and let {lean}`f`, {lean}`g` be continuous on {lean}`K` and $`C^2` on
{lean}`interior K`. If {lean}`f` is at least as subharmonic as {lean}`g` there ({lean}`Δ g ≤ Δ f`)
and $`f \le g` on {lean}`frontier K`, then $`f \le g` on all of {lean}`K`. This is the two-function
form of the weak maximum principle {name}`le_of_laplacian_nonneg_le_frontier`, applied to the
difference $`f - g`. -/
theorem le_of_laplacian_le_of_le_frontier (hK : IsCompact K)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ g x ≤ Δ f x) (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x ≤ g x) :
    ∀ ⦃x⦄, x ∈ K → f x ≤ g x := by
  intro x hxK
  -- Bound the difference `f - g` above by `0` via the weak maximum principle.
  have hdiff : ∀ ⦃y⦄, y ∈ K → (f - g) y ≤ 0 :=
    le_of_laplacian_nonneg_le_frontier hK (hfcont.sub hgcont)
      (fun y hy => (hfcd hy).sub (hgcd hy))
      (fun y hy => by
        rw [(hfcd hy).laplacian_sub (hgcd hy)]
        linarith [hlap hy])
      (fun y hy => by
        rw [Pi.sub_apply]
        linarith [hbdry hy])
  have := hdiff hxK
  rw [Pi.sub_apply] at this
  linarith

/-- *Uniqueness for the Poisson equation.*

If {lean}`f` and {lean}`g` are continuous on a compact set {lean}`K`, $`C^2` on {lean}`interior K`
with the _same_ Laplacian there, and agree on {lean}`frontier K`, then they agree on all of
{lean}`K`. A solution of $`\Delta u = h` in {lean}`interior K` is thus determined by its boundary
values. -/
theorem eqOn_of_laplacian_eqOn_of_eqOn_frontier (hK : IsCompact K)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hfcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 f x)
    (hgcd : ∀ ⦃x⦄, x ∈ interior K → ContDiffAt ℝ 2 g x)
    (hlap : ∀ ⦃x⦄, x ∈ interior K → Δ f x = Δ g x) (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x = g x) :
    Set.EqOn f g K := by
  intro x hxK
  refine le_antisymm ?_ ?_
  · exact le_of_laplacian_le_of_le_frontier hK hfcont hgcont hfcd hgcd
      (fun y hy => (hlap hy).ge) (fun y hy => (hbdry hy).le) hxK
  · exact le_of_laplacian_le_of_le_frontier hK hgcont hfcont hgcd hfcd
      (fun y hy => (hlap hy).le) (fun y hy => (hbdry hy).ge) hxK

end Nontrivial

section Harmonic

variable [Nontrivial E] {K : Set E} {f g : E → ℝ}

omit [Nontrivial E] in
/-- The Laplacian of a function harmonic near {lean}`x` vanishes at {lean}`x`. -/
private theorem laplacian_eq_zero_of_harmonicAt {x : E} (hf : HarmonicAt f x) : Δ f x = 0 := by
  simpa using hf.2.self_of_nhds

/-- *Uniqueness of the Dirichlet problem for the Laplace equation.*

Two functions that are harmonic on the interior of a compact set {lean}`K`, continuous on {lean}`K`,
and equal on {lean}`frontier K` are equal on all of {lean}`K`. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier (hK : IsCompact K)
    (hfcont : ContinuousOn f K) (hgcont : ContinuousOn g K)
    (hf : HarmonicOnNhd f (interior K)) (hg : HarmonicOnNhd g (interior K))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → f x = g x) :
    Set.EqOn f g K :=
  eqOn_of_laplacian_eqOn_of_eqOn_frontier hK hfcont hgcont
    (fun x hx => (hf x hx).1) (fun x hx => (hg x hx).1)
    (fun x hx => by
      rw [laplacian_eq_zero_of_harmonicAt (hf x hx), laplacian_eq_zero_of_harmonicAt (hg x hx)])
    hbdry

variable (hK : IsCompact K) (hne : K.Nonempty)
  (hcont : ContinuousOn f K) (hf : HarmonicOnNhd f (interior K))

include hK hne hcont hf

/-- A function harmonic on the interior of a nonempty compact set and continuous on {lean}`K`
attains its maximum on {lean}`frontier K`. -/
theorem exists_mem_frontier_isMaxOn_of_harmonicOnNhd : ∃ x ∈ frontier K, IsMaxOn f K x :=
  exists_mem_frontier_isMaxOn_of_laplacian_nonneg hK hne hcont
    (fun x hx => (hf x hx).1) (fun x hx => (laplacian_eq_zero_of_harmonicAt (hf x hx)).ge)

/-- A function harmonic on the interior of a nonempty compact set and continuous on {lean}`K`
attains its minimum on {lean}`frontier K`. -/
theorem exists_mem_frontier_isMinOn_of_harmonicOnNhd : ∃ x ∈ frontier K, IsMinOn f K x :=
  exists_mem_frontier_isMinOn_of_laplacian_nonpos hK hne hcont
    (fun x hx => (hf x hx).1) (fun x hx => (laplacian_eq_zero_of_harmonicAt (hf x hx)).le)

end Harmonic

section ClosedSet

open Asymptotics Filter Set

variable [Nontrivial E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}

/-- *Uniqueness for the Dirichlet problem on a closed set, with a barrier at infinity.* Let
{lean}`f` and {lean}`g` be harmonic on the interior of a closed set {lean}`K`, continuous on
{lean}`K` and equal on {lean}`frontier K`. If $`f - g = o(h)` at infinity in {lean}`K` for a
function {lean}`h`, continuous on {lean}`K`, $`C^2` and superharmonic on {lean}`interior K`, and
nonnegative at the points of {lean}`K` near infinity, then $`f = g` on {lean}`K`. -/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO {f g : E → F}
    {h : E → ℝ} (hK : IsClosed K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : HarmonicOnNhd f (interior K)) (hg : HarmonicOnNhd g (interior K))
    (hbdry : EqOn f g (frontier K)) (hh : ContinuousOn h K)
    (hhd : ∀ x ∈ interior K, ContDiffAt ℝ 2 h x) (hhΔ : ∀ x ∈ interior K, Δ h x ≤ 0)
    (hh₀ : ∀ᶠ x in cocompact E ⊓ 𝓟 K, 0 ≤ h x)
    (hfg : (f - g) =o[cocompact E ⊓ 𝓟 K] h) : EqOn f g K := by
  intro x hx
  -- Every continuous linear functional is nonpositive at `f x - g x`, hence also zero.
  have key (φ : StrongDual ℝ F) : φ ((f - g) x) ≤ 0 := by
    have hφ : HarmonicOnNhd (φ ∘ (f - g)) (interior K) := (hf.sub hg).comp_CLM φ
    refine le_of_laplacian_nonneg_of_eventually_le_add_mul (u := φ ∘ (f - g)) (h := h) hK
      (φ.continuous.comp_continuousOn (hfc.sub hgc)) hh (fun y hy _ ↦ (hφ y hy).1)
      (fun y hy _ ↦ (hφ y hy).2.self_of_nhds.ge) hhd hhΔ
      (fun y hy ↦ by simp [hbdry hy]) (fun ε hε ↦ ?_) hx
    filter_upwards [((φ.isBigO_comp _ _).trans_isLittleO hfg).bound hε, hh₀] with y hy hy₀
    rw [Real.norm_of_nonneg hy₀] at hy
    simpa using (le_abs_self _).trans hy
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  exact (key φ).antisymm (by simpa using key (-φ))

/-- *Uniqueness for the Dirichlet problem on a closed set, with decay at infinity.* Two functions
harmonic on the interior of a closed set {lean}`K`, continuous on {lean}`K` and equal on
{lean}`frontier K`, whose difference tends to $`0` at infinity in {lean}`K`, are equal on {lean}`K`.
-/
theorem eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_tendsto {f g : E → F}
    (hK : IsClosed K) (hfc : ContinuousOn f K) (hgc : ContinuousOn g K)
    (hf : HarmonicOnNhd f (interior K)) (hg : HarmonicOnNhd g (interior K))
    (hbdry : EqOn f g (frontier K)) (hfg : Tendsto (f - g) (cocompact E ⊓ 𝓟 K) (𝓝 0)) :
    EqOn f g K :=
  eqOn_of_harmonicOnNhd_of_eqOn_frontier_of_isLittleO (h := fun _ ↦ 1) hK hfc hgc hf hg hbdry
    continuousOn_const (fun _ _ ↦ contDiffAt_const) (fun _ _ ↦ by simp)
    (.of_forall fun _ ↦ zero_le_one) ((isLittleO_one_iff ℝ).2 hfg)

end ClosedSet

section Bound

variable [Nontrivial E] {K : Set E} {f : E → ℝ} {M : ℝ}

/-- A function harmonic on the interior of a compact set {lean}`K` and continuous on {lean}`K` is
bounded on all of {lean}`K` by any bound {lean}`M` its absolute value respects on
{lean}`frontier K`. This is the two-sided consequence of the maximum principle for harmonic
functions. -/
theorem abs_le_of_harmonicOnNhd_of_abs_le_frontier (hK : IsCompact K)
    (hcont : ContinuousOn f K) (hf : HarmonicOnNhd f (interior K))
    (hbdry : ∀ ⦃x⦄, x ∈ frontier K → |f x| ≤ M) :
    ∀ ⦃x⦄, x ∈ K → |f x| ≤ M := by
  intro x hxK
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · exact ge_of_laplacian_nonpos_ge_frontier hK hcont (fun y hy => (hf y hy).1)
      (fun y hy => (laplacian_eq_zero_of_harmonicAt (hf y hy)).le)
      (fun y hy => (abs_le.mp (hbdry hy)).1) hxK
  · exact le_of_laplacian_nonneg_le_frontier hK hcont (fun y hy => (hf y hy).1)
      (fun y hy => (laplacian_eq_zero_of_harmonicAt (hf y hy)).ge)
      (fun y hy => (abs_le.mp (hbdry hy)).2) hxK

end Bound

section BallBound

variable [Nontrivial E] {u : E → ℝ} {C ε R : ℝ}

/-- The barrier $`\varepsilon + C (R^2 - \|y - y_0\|^2) / (2 \dim E)` on the ball of radius
{lean}`R` about {lean}`y₀` has Laplacian $`-C`. -/
theorem laplacian_add_mul_sub_norm_sub_sq_div (ε C R : ℝ) (y₀ y : E) :
    Δ (fun y : E ↦ (ε + C * (R ^ 2 - ‖y - y₀‖ ^ 2) / (2 * Module.finrank ℝ E) : ℝ)) y = -C := by
  have hw : ContDiff ℝ 2 fun y : E ↦ ‖y - y₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
  have hfun : (fun y : E ↦ (ε + C * (R ^ 2 - ‖y - y₀‖ ^ 2) / (2 * Module.finrank ℝ E) : ℝ)) =
      (fun _ ↦ ε + C * R ^ 2 / (2 * Module.finrank ℝ E)) +
        (-(C / (2 * Module.finrank ℝ E))) • fun y : E ↦ ‖y - y₀‖ ^ 2 := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ContDiffAt ℝ 2 ((-(C / (2 * Module.finrank ℝ E))) • fun y : E ↦ ‖y - y₀‖ ^ 2) y :=
    contDiffAt_const.smul hw.contDiffAt
  have : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hfun, contDiffAt_const.laplacian_add h2, laplacian_smul _ hw.contDiffAt]
  simp [laplacian_norm_sub_sq]
  field_simp

/-- *A lower bound on the Laplacian bounds a function above on a ball.* Let {lean}`v` be continuous
on the closed ball of radius {lean}`R` about {lean}`c` and $`C^2` on the open ball, with
$`\Delta v \ge -C` there, and suppose $`v \le M` on the sphere. Then
$`v(x) \le M + C (R^2 - \|x - c\|^2) / (2 \dim E)` on the closed ball, in particular
$`v \le M + C R^2 / (2 \dim E)` when $`C \ge 0`. -/
theorem le_add_mul_sq_sub_div_of_neg_le_laplacian {v : E → ℝ} {c : E} {M : ℝ}
    (hcont : ContinuousOn v (Metric.closedBall c R))
    (hv : ∀ x ∈ Metric.ball c R, ContDiffAt ℝ 2 v x)
    (hΔ : ∀ x ∈ Metric.ball c R, -C ≤ Δ v x) (hM : ∀ x ∈ Metric.sphere c R, v x ≤ M) {x : E}
    (hx : x ∈ Metric.closedBall c R) :
    v x ≤ M + C * (R ^ 2 - ‖x - c‖ ^ 2) / (2 * Module.finrank ℝ E) := by
  -- Compare `v` with the barrier `g y = M + C (R² - ‖y - c‖²) / (2 dim E)`, which has `Δ g = -C`.
  set g : E → ℝ := fun y ↦ M + C * (R ^ 2 - ‖y - c‖ ^ 2) / (2 * Module.finrank ℝ E) with hg
  have hgd : ContDiff ℝ 2 g :=
    contDiff_const.add ((contDiff_const.mul (contDiff_const.sub
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).div_const _)
  have hint : interior (Metric.closedBall c R) = Metric.ball c R := interior_closedBall' c R
  refine le_of_laplacian_le_of_le_frontier (g := g) (isCompact_closedBall c R) hcont
    hgd.continuous.continuousOn (fun y hy ↦ hv y (hint ▸ hy)) (fun y _ ↦ hgd.contDiffAt)
    (fun y hy ↦ by rw [hg, laplacian_add_mul_sub_norm_sub_sq_div]; exact hΔ y (hint ▸ hy))
    (fun y hy ↦ ?_) hx
  have hy : y ∈ Metric.sphere c R := Metric.frontier_closedBall_subset_sphere hy
  simpa [hg, mem_sphere_iff_norm.1 hy] using hM y hy

/-- *A bounded Laplacian and smallness outside a ball bound a function.* Let {lean}`u` be continuous
on the closed ball of radius $`R \ge 0` about the origin and $`C^2` on the open ball, with
$`|\Delta u| \le C` there, and suppose $`|u| \le \varepsilon` wherever $`\|x\| \ge R`. Then
$`|u| \le \varepsilon + C R^2 / (2 \dim E)` everywhere.
-/
theorem abs_le_add_mul_sq_div_of_abs_laplacian_le (hR : 0 ≤ R)
    (hcont : ContinuousOn u (Metric.closedBall 0 R))
    (hu : ∀ x ∈ Metric.ball (0 : E) R, ContDiffAt ℝ 2 u x)
    (hΔ : ∀ x ∈ Metric.ball (0 : E) R, |Δ u x| ≤ C) (hout : ∀ x, R ≤ ‖x‖ → |u x| ≤ ε) (x : E) :
    |u x| ≤ ε + C * R ^ 2 / (2 * Module.finrank ℝ E) := by
  rcases hR.eq_or_lt with rfl | hR
  · simpa using hout x (norm_nonneg x)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hΔ 0 (by simpa using hR))
  rcases lt_or_ge ‖x‖ R with hx | hx
  swap
  · -- Outside the open ball the bound is the hypothesis, as `C ≥ 0`.
    exact (hout x hx).trans (le_add_of_nonneg_right (by positivity))
  have hxK : x ∈ Metric.closedBall (0 : E) R := by simpa using hx.le
  -- A function with `Δ v ≥ -C` on the ball and `v ≤ ε` outside it lies below the barrier.
  have hside (v : E → ℝ) (hvc : ContinuousOn v (Metric.closedBall 0 R))
      (hv : ∀ y ∈ Metric.ball (0 : E) R, ContDiffAt ℝ 2 v y)
      (hvΔ : ∀ y ∈ Metric.ball (0 : E) R, -C ≤ Δ v y) (hvout : ∀ y, R ≤ ‖y‖ → v y ≤ ε) :
      v x ≤ ε + C * (R ^ 2 - ‖x‖ ^ 2) / (2 * Module.finrank ℝ E) := by
    have h := le_add_mul_sq_sub_div_of_neg_le_laplacian hvc hv hvΔ
      (fun y hy ↦ hvout y (mem_sphere_zero_iff_norm.1 hy).ge) hxK
    rwa [sub_zero] at h
  have hup := hside u hcont hu (fun y hy ↦ neg_le_of_abs_le (hΔ y hy))
    (fun y hy ↦ (le_abs_self _).trans (hout y hy))
  have hlo := hside (-u) hcont.neg (fun y hy ↦ (hu y hy).neg)
    (fun y hy ↦ by
      rw [laplacian_neg, Pi.neg_apply, neg_le_neg_iff]
      exact le_of_abs_le (hΔ y hy))
    (fun y hy ↦ (neg_le_abs _).trans (hout y hy))
  have hgx : ε + C * (R ^ 2 - ‖x‖ ^ 2) / (2 * Module.finrank ℝ E) ≤
      ε + C * R ^ 2 / (2 * Module.finrank ℝ E) := by
    gcongr
    nlinarith [norm_nonneg x]
  exact abs_le.2 ⟨by simp only [Pi.neg_apply] at hlo; linarith, hup.trans hgx⟩

end BallBound

end TauCeti

end

end
